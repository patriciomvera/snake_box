import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s32023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 123156108132504) (lf 1080992560946429980) (lf 123156108132504) (lf 123156108132504)) (node (lf 112713566560397) (lf 8412724220483030745172) (lf 112713566560397) (lf 112713566560397)) (node (lf 893005) (lf 7674755344256643710998) (lf 893005) (lf 893005))) (node (node (lf 1138699) (lf 524299) (lf 1138699) (lf 1138699)) (node (lf 1351139264657915916) (lf 125351036977210) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 5704818709) (lf 630578722877046792) (lf 5704818709) (lf 5704818709)) (node (lf 8121147495) (lf 1044939578295173158) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812111379) (lf 100065759117336) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091751) (lf 1053954470104891456) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241755165) (lf 828752500516749320) (lf 6241755165) (lf 6241755165)) (lf 3195157)) (node (node (lf 828750302635278484) (lf 8456192028) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 11953940561512599404548) (lf 136354072559706) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 127558718603460) (lf 855785093665898508) (lf 127558718603460) (lf 127558718603460)) (lf 3227975))) (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 15235113123) (lf 954863182198341686) (lf 15235113123) (lf 15235113123)) (node (lf 7449731143) (lf 1117009264277127252) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090831) (lf 7674755346455666966554) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 253969) (lf 15033524320) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 954875276826345530) (lf 16040468655) (lf 16040468655)) (node (lf 118211661586583) (lf 855774097408770084) (lf 118211661586583) (lf 118211661586583)) (node (lf 2039929) (lf 127555698294832) (lf 2039929) (lf 2039929))) (node (node (lf 10182981044251920580612) (lf 1116976278525181976) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622839) (lf 1035947767908483136) (lf 16711622839) (lf 16711622839)) (node (lf 123710025162959) (lf 1071984263790706696) (lf 123710025162959) (lf 123710025162959)) (lf 3473693)) (node (node (lf 18143888236557) (lf 15033171996) (lf 18143888236557) (lf 18143888236557)) (node (lf 56630687883331) (lf 15436071014) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407277777063) (lf 7010438369321756573716) (lf 131407277777063) (lf 131407277777063)) (lf 3408215))) (node (node (node (lf 4630585349) (lf 100059182235659) (lf 4630585349) (lf 4630585349)) (node (lf 127005875364007) (lf 12214845494) (lf 127005875364007) (lf 127005875364007)) (node (lf 101553901350691461298487312) (lf 9150639020528540401750) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1657386792527724592) (lf 7231979448788838760480) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1695883) (lf 112159515197516) (lf 1695883) (lf 1695883)) (node (lf 7583834161) (lf 117656200593466) (lf 7583834161) (lf 7583834161)) (node (lf 8120885273) (lf 5534653800828964536328) (lf 8120885273) (lf 8120885273)) (node (lf 14093884496544902529118) (lf 936859785516154954) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 84023517546408279781031942) (lf 9150539907251877609496) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823216705591) (lf 116561923440716) (lf 69823216705591) (lf 69823216705591)) (node (lf 12986944728738600452128) (lf 8781316788803793485836) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3375405)) (node (node (lf 4228112411) (lf 112158642372636) (lf 4228112411) (lf 4228112411)) (node (lf 58829979623499) (lf 9150548943038434689100) (lf 58829979623499) (lf 58829979623499)) (node (lf 136904835916005) (lf 1044925283435839508) (lf 136904835916005) (lf 136904835916005)) (lf 3514795))) (node (node (node (lf 73735) (lf 1008906378532012043) (lf 73735) (lf 73735)) (node (lf 95668988559498) (lf 8265123229802647207990) (lf 95668988559498) (lf 95668988559498)) (node (lf 6107603027) (lf 1026943868799320160) (lf 6107603027) (lf 6107603027)) (node (lf 1007715) (lf 8781505953182282924068) (lf 1007715) (lf 1007715))) (node (node (lf 3288604689) (lf 1117019160754192486) (lf 3288604689) (lf 3288604689)) (node (lf 1466533) (lf 13690830912) (lf 1466533) (lf 1466533)) (node (lf 122610245001371) (lf 6124994647185017716744) (lf 122610245001371) (lf 122610245001371)) (lf 3211529)) (node (node (lf 18143619768329) (lf 1008906378532012060) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033730115) (lf 131955623329876) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 7010501415318493364236) (lf 15369789603) (lf 15369789603)) (lf 3309887)) (node (node (lf 35736342749213) (lf 1053962166686400540) (lf 35736342749213) (lf 35736342749213)) (node (lf 1679437) (lf 1035940072937799756) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 7674539171474529533974) (lf 131407411765419) (lf 131407411765419)) (lf 3162479)))) (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 1335331) (lf 131949851967516) (lf 1335331) (lf 1335331)) (node (lf 114362968260748) (lf 9150593983432754987092) (lf 114362968260748) (lf 114362968260748)) (node (lf 69826572574823) (lf 828750302701420570) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 614411) (lf 119856096297024) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 8456241210) (lf 3288719399) (lf 3288719399)) (node (lf 14295908500) (lf 738667312957390860) (lf 14295908500) (lf 14295908500)) (node (lf 8523800663) (lf 1071984265803972646) (lf 8523800663) (lf 8523800663))) (node (node (lf 12013707411) (lf 83567179153432) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 1026937269984591936) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701911) (lf 1044926382142177288) (lf 69825498701911) (lf 69825498701911)) (lf 3211543)) (node (node (lf 1269787) (lf 119852807749660) (lf 1269787) (lf 1269787)) (node (lf 125907840311491) (lf 128657893703776) (lf 125907840311491) (lf 125907840311491)) (node (lf 127558718357668) (lf 127555697999884) (lf 127558718357668) (lf 127558718357668)) (lf 3195211))) (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 827429) (lf 1116992771199598646) (lf 827429) (lf 827429)) (node (lf 14966989007) (lf 8634085150467459645526) (lf 14966989007) (lf 14966989007)) (node (lf 131407411994799) (lf 1044925284241145888) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385031) (lf 15704580202) (lf 385031) (lf 385031)) (node (lf 12819226791) (lf 1053954470104891450) (lf 12819226791) (lf 12819226791)) (node (lf 135804116066455) (lf 101166881923120) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905708339384) (lf 8781505959779352690736) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14295408787) (lf 117657945423896) (lf 14295408787) (lf 14295408787)) (node (lf 34638576115739) (lf 1053965465221333056) (lf 34638576115739) (lf 34638576115739)) (node (lf 1008928926708973774) (lf 6051198665889813790732) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3244321)) (node (node (lf 51129505521685) (lf 16107044892) (lf 51129505521685) (lf 51129505521685)) (node (lf 12027736550504854511622) (lf 136355548954736) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 131407143526599) (lf 6125012668180596998164) (lf 131407143526599) (lf 131407143526599)) (lf 3342681))) (node (node (node (lf 4630683653) (lf 4295196683) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981531652230) (lf 8412634131997808754742) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 132506252353743) (lf 8486511200076538052698) (lf 132506252353743) (lf 132506252353743)) (node (lf 132506789224625) (lf 1044926384021225508) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1433759) (lf 1053959969877868630) (lf 1433759) (lf 1433759)) (node (lf 131953275027600) (lf 119855223881786) (lf 131953275027600) (lf 131953275027600)) (node (lf 8120967193) (lf 6272523563778688778248) (lf 8120967193) (lf 8120967193)) (node (lf 3187075) (lf 1044943977952362558) (lf 3187075) (lf 3187075))) (node (node (lf 118209782161559) (lf 9150593950447406153752) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015575691422) (lf 125358016593996) (lf 105015575691422) (lf 105015575691422)) (node (lf 123709957996704) (lf 6493929530858903093260) (lf 123709957996704) (lf 123709957996704)) (lf 3506477)) (node (node (lf 6375858207) (lf 1026937269984591900) (lf 6375858207) (lf 6375858207)) (node (lf 99740291233317385788735498) (lf 8634058123372137234508) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957033582820) (lf 828759098391920660) (lf 131957033582820) (lf 131957033582820)) (lf 3457381))) (node (node (node (lf 1122439) (lf 100064014286859) (lf 1122439) (lf 1122439)) (node (lf 1053937981793255562) (lf 9150611981338590085174) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698586323) (lf 9150621013826612281444) (lf 14698586323) (lf 14698586323)) (node (lf 2023651) (lf 828759099599880230) (lf 2023651) (lf 2023651))) (node (node (lf 10805715085) (lf 1117024657037197323) (lf 10805715085) (lf 10805715085)) (node (lf 12416491669) (lf 15033172032) (lf 12416491669) (lf 12416491669)) (node (lf 122060489179290) (lf 8191029983444245594120) (lf 122060489179290) (lf 122060489179290)) (lf 3178765)) (node (node (lf 2214797333) (lf 100064014286876) (lf 2214797333) (lf 2214797333)) (node (lf 13356277955) (lf 123159664394326) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 7010510422517748121612) (lf 15772442819) (lf 15772442819)) (lf 3440961)) (node (node (lf 35736342732817) (lf 1026943867054456860) (lf 35736342732817) (lf 35736342732817)) (node (lf 51132458688525) (lf 9150666036628746534988) (lf 51132458688525) (lf 51132458688525)) (node (lf 130857655943338) (lf 1044923084546768918) (lf 130857655943338) (lf 130857655943338)) (lf 3342703)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 954863182198292534) (lf 11208532131) (lf 11208532131)) (node (lf 5436465227) (lf 9150611997831264501844) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 1044928582373425178) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1663115) (lf 136348770959424) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 14630469690) (lf 4228243499) (lf 4228243499)) (node (lf 1761367) (lf 855760902866583564) (lf 1761367) (lf 1761367)) (node (lf 7986667575) (lf 127555698245674) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161207443) (lf 1026904284635545624) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 116556688949312) (lf 135802505322663) (lf 135802505322663)) (node (lf 105785658228184424664186958) (lf 1044931879700398088) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3326231)) (node (node (lf 85232590957989897410068490) (lf 128649974513692) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377182341) (lf 126459138850916) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219142) (lf 1044939576550342668) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3490125))) (node (node (node (lf 1335443) (lf 819738698689216523) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 117659958689846) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 8634103164865969160278) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317913600174) (lf 7674593220167616217120) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 81605370723245044590002182) (lf 16644137080) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 981901273039798330) (lf 1450033) (lf 1450033)) (node (lf 1108003719927611542) (lf 999903578733396030) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1040507) (lf 1071984266475061296) (lf 1040507) (lf 1040507))) (node (node (lf 14295408773) (lf 126454038577176) (lf 14295408773) (lf 14295408773)) (node (lf 11585104751532957843482) (lf 1053967664244621376) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1008928926440472734) (lf 828743704692031500) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3260711)) (node (node (lf 10478164982626875817996) (lf 963882476215304220) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 127008023109831) (lf 8265096220299510841420) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805189808295) (lf 6051252713483388846100) (lf 135805189808295) (lf 135805189808295)) (lf 3490139))) (node (node (node (lf 11074084997) (lf 112159514787868) (lf 11074084997) (lf 11074084997)) (node (lf 3288653833) (lf 8265096208204882935862) (lf 3288653833) (lf 3288653833)) (node (lf 132506252353681) (lf 8634103167064992415834) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124760752) (lf 828759099465662500) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1187857) (lf 1026940571136852058) (lf 1187857) (lf 1187857)) (node (lf 1499315) (lf 1117018059967332410) (lf 1499315) (lf 1499315)) (node (lf 1794139) (lf 5682263782215928414216) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 1044946177512521798) (lf 3260675) (lf 3260675))) (node (node (lf 7895918115861830975622) (lf 8634112137980363456536) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015575691422) (lf 136353133035596) (lf 105015575691422) (lf 105015575691422)) (node (lf 6913040483) (lf 6272586616372495335436) (lf 6913040483) (lf 6913040483)) (lf 3424567)) (node (node (lf 14966595743) (lf 1117009263874179100) (lf 14966595743) (lf 14966595743)) (node (lf 129206375243971) (lf 8486511192379956658252) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 127555698065428) (lf 1925227) (lf 1925227)) (lf 3424615))) (node (node (node (lf 1122313) (lf 128649974464523) (lf 1122313) (lf 1122313)) (node (lf 2885984269) (lf 9150639002936354357302) (lf 2885984269) (lf 2885984269)) (node (lf 14430134467) (lf 1117018060370149476) (lf 14430134467) (lf 14430134467)) (node (lf 1859763) (lf 882806693175001126) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 136348771008632) (lf 11879456905) (lf 11879456905)) (node (lf 34638307581975) (lf 16107044928) (lf 34638307581975) (lf 34638307581975)) (node (lf 6241869909) (lf 6051252706886319079432) (lf 6241869909) (lf 6241869909)) (lf 3326221)) (node (node (lf 84122774184073) (lf 116553870163996) (lf 84122774184073) (lf 84122774184073)) (node (lf 13624729795) (lf 131955757547606) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426180) (lf 7010528436916257636364) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3547567)) (node (node (lf 87045020344130017658339344) (lf 1117015860944044060) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 51132458639373) (lf 8634040113371674230868) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315742821) (lf 6494019608349008805910) (lf 7315742821) (lf 7315742821)) (lf 3457393)))) (node (node (node (node (lf 548899) (lf 3441021) (lf 548899) (lf 548899)) (node (lf 11476983971) (lf 1116992771199549494) (lf 11476983971) (lf 11476983971)) (node (lf 5302214727) (lf 9150639019429028773972) (lf 5302214727) (lf 5302214727)) (node (lf 110620845065368920025317422) (lf 127555698114586) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 79174300680324) (lf 14228185172) (lf 79174300680324) (lf 79174300680324)) (node (lf 7449600047) (lf 15704342586) (lf 7449600047) (lf 7449600047)) (node (lf 52232641372183) (lf 936833392740794394) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 7674701312056231444522) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 10201071640) (lf 1220629) (lf 1220629)) (node (lf 9076626847213796245654) (lf 1117010363385823296) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105785658223678075989245982) (lf 8191210127429340741640) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3277083)) (node (node (lf 119857371897994) (lf 13690830876) (lf 119857371897994) (lf 119857371897994)) (node (lf 1026937276495052932) (lf 15301853284) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608643271) (lf 5682272796012252938260) (lf 128108608643271) (lf 128108608643271)) (lf 3244369))) (node (node (node (lf 1089541) (lf 10201686040) (lf 1089541) (lf 1089541)) (node (lf 88859811120685952352403462) (lf 126456051843126) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1712209) (lf 8634112172065223917654) (lf 1712209) (lf 1712209)) (node (lf 62129856946225) (lf 7010555469509138186272) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1433745) (lf 981896878281670732) (lf 1433745) (lf 1433745)) (node (lf 62126769446959) (lf 1117009263874179130) (lf 62126769446959) (lf 62126769446959)) (node (lf 8120885333) (lf 999913474338046032) (lf 8120885333) (lf 8120885333)) (node (lf 1007725) (lf 936856486981271620) (lf 1007725) (lf 1007725))) (node (node (lf 84022336846697872777953286) (lf 10201579544) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823350956091) (lf 1080992560946430016) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510338129) (lf 7453151215494289850380) (lf 6510338129) (lf 6510338129)) (lf 3522857)) (node (node (lf 2214846487) (lf 1035940071326973980) (lf 2214846487) (lf 2214846487)) (node (lf 1035945575865442438) (lf 8855392030659290234956) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 9076843046387410583718) (lf 828750302298767380) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277151))) (node (node (node (lf 13221601413) (lf 136348770959388) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 954863185017077814) (lf 1400875) (lf 1400875)) (node (lf 8855446076609906966672) (lf 1053962168028708954) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1007735) (lf 127555698196516) (lf 1007735) (lf 1007735))) (node (node (lf 5435957261) (lf 123153758814219) (lf 5435957261) (lf 5435957261)) (node (lf 12282388627) (lf 1117021358502264890) (lf 12282388627) (lf 12282388627)) (node (lf 104576584825608357357961242) (lf 7010429355525432049672) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3482023)) (node (node (lf 1253401) (lf 12214255644) (lf 1253401) (lf 1253401)) (node (lf 175926223028256) (lf 123159530176596) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913024035) (lf 6125039685380314759180) (lf 6913024035) (lf 6913024035)) (lf 3440955)) (node (node (lf 12819095703) (lf 1117010363385823260) (lf 12819095703) (lf 12819095703)) (node (lf 8634004080183119200394) (lf 8634103159368411021388) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 109412288176133265261412394) (lf 7674755343157132083220) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3391851))) (node (node (node (lf 684626317392527492) (lf 136348770959418) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7315169293) (lf 524346) (lf 7315169293) (lf 7315169293)) (node (lf 8043744303020015894674) (lf 9150666053121420951658) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958565) (lf 999900283486847014) (lf 958565) (lf 958565))) (node (node (lf 14027202705) (lf 1116976278524887064) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 963882476215304256) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510321741) (lf 7010483398720960593928) (lf 6510321741) (lf 6510321741)) (lf 3260687)) (node (node (lf 88520954912905) (lf 125351036928028) (lf 88520954912905) (lf 88520954912905)) (node (lf 15235375299) (lf 125358956118106) (lf 15235375299) (lf 15235375299)) (node (lf 128108474425541) (lf 7010555458514021908492) (lf 128108474425541) (lf 128108474425541)) (lf 3260741)) (node (node (lf 123705863954585) (lf 1117018059967332380) (lf 123705863954585) (lf 123705863954585)) (node (lf 100344827939107644646129676) (lf 8634058127770183745620) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194637) (lf 127555698081814) (lf 7584194637) (lf 7584194637)) (lf 3391859))))) (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 123156108132496) (lf 1117021358502264860) (lf 123156108132496) (lf 123156108132496)) (node (lf 114912724033677) (lf 8486511196778003169364) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 6051252716781923729434) (lf 1957999) (lf 1957999))) (node (node (lf 106507) (lf 1138752) (lf 106507) (lf 106507)) (node (lf 1351139265060569100) (lf 126450682822714) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 102762974726246480931749908) (lf 666609718516678668) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147479) (lf 8781505954281794551846) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812127763) (lf 7527091320773662916632) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091735) (lf 1117004865827602496) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 1044925282630533128) (lf 1826911) (lf 1826911)) (lf 3227925)) (node (node (lf 828746454143238280) (lf 524316) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 11953940565910645915652) (lf 14630764634) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 127558718603428) (lf 882806691430170636) (lf 127558718603428) (lf 127558718603428)) (lf 3260743))) (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 8338730055520019054755) (lf 963870381587300406) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449862223) (lf 9150566962934502342742) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090799) (lf 6125057710773940551712) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 385041) (lf 15301927012) (lf 385041) (lf 385041)) (node (lf 11745452199) (lf 981896874993221690) (lf 11745452199) (lf 11745452199)) (node (lf 135804653068487) (lf 101166210785318) (lf 135804653068487) (lf 135804653068487)) (node (lf 206716307161204) (lf 1071957878195994672) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10182981046451145187332) (lf 83571339952152) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 136901614297241) (lf 1117012562409111616) (lf 136901614297241) (lf 136901614297241)) (node (lf 123710025162911) (lf 5534689831825006821388) (lf 123710025162911) (lf 123710025162911)) (lf 3490077)) (node (node (lf 51129505521691) (lf 15301640220) (lf 51129505521691) (lf 51129505521691)) (node (lf 12027664488512300269574) (lf 131957099724906) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 135805324288199) (lf 7674521155976508391444) (lf 135805324288199) (lf 135805324288199)) (lf 3178841))) (node (node (node (lf 1409392645) (lf 100064886702108) (lf 1409392645) (lf 1409392645)) (node (lf 819750800901554310) (lf 7822338321638029361206) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12396716473473078771728) (lf 1053959969005453398) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507192074449) (lf 7674701306558673305632) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1302663) (lf 981901273039798279) (lf 1302663) (lf 1302663)) (node (lf 11879694480) (lf 1008926169741606970) (lf 11879694480) (lf 11879694480)) (node (lf 8120967253) (lf 5682227753418909384712) (lf 8120967253) (lf 8120967253)) (node (lf 14093884496544902529086) (lf 127556906319946) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 118207768879251) (lf 8043744270026546003992) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823216705567) (lf 117661435084876) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025113761) (lf 5682272791614206427148) (lf 123710025113761) (lf 123710025113761)) (lf 3391789)) (node (node (lf 6375596059) (lf 963886874261880860) (lf 6375596059) (lf 6375596059)) (node (lf 99739700883462732043010058) (lf 963882478899740748) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803303) (lf 828753600833699860) (lf 136905372803303) (lf 136905372803303)) (lf 3375461))) (node (node (node (lf 188423) (lf 1026920777309929483) (lf 188423) (lf 188423)) (node (lf 1053937981793255562) (lf 8412724203990356328502) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 6107619411) (lf 9150621011627589025888) (lf 6107619411) (lf 6107619411)) (node (lf 811059) (lf 1071984265669754916) (lf 811059) (lf 811059))) (node (node (lf 5436088337) (lf 1080992562758418538) (lf 5436088337) (lf 5436088337)) (node (lf 12013838485) (lf 14227767360) (lf 12013838485) (lf 12013838485)) (node (lf 120410684874907) (lf 6493929528659879837704) (lf 120410684874907) (lf 120410684874907)) (lf 3227913)) (node (node (lf 2214797335) (lf 1026920777309929500) (lf 2214797335) (lf 2214797335)) (node (lf 5033746499) (lf 136353669906516) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 1044925282898968588) (lf 15772475619) (lf 15772475619)) (lf 3350935)) (node (node (lf 53328528793629) (lf 1080983764853276700) (lf 53328528793629) (lf 53328528793629)) (node (lf 44535388921925) (lf 8855491109851092566092) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 6493974572352735019030) (lf 129207851638955) (lf 129207851638955)) (lf 3244399)))) (node (node (node (node (lf 155655) (lf 3473785) (lf 155655) (lf 155655)) (node (lf 2617548835) (lf 136347898544156) (lf 2617548835) (lf 2617548835)) (node (lf 112713499443340) (lf 1008922873220038740) (lf 112713499443340) (lf 112713499443340)) (node (lf 62129856897071) (lf 7010483408616565243930) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1155211) (lf 128652189450304) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 13690830906) (lf 4228259887) (lf 4228259887)) (node (lf 117112082825364) (lf 747674512212148236) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523800631) (lf 828759099868315690) (lf 8523800631) (lf 8523800631))) (node (node (lf 14161191059) (lf 10201022488) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 1053958868151468096) (lf 105015642841239) (lf 105015642841239)) (node (lf 53332690001951) (lf 6494019600652427411464) (lf 53332690001951) (lf 53332690001951)) (lf 3227927)) (node (node (lf 50031738724379) (lf 123151745286172) (lf 50031738724379) (lf 50031738724379)) (node (lf 125908377182403) (lf 131956428636256) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 1071957875780075532) (lf 1892455) (lf 1892455)) (lf 3244363))) (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 15369281699) (lf 100064014368822) (lf 15369281699) (lf 15369281699)) (node (lf 16040730831) (lf 9150593984532266614870) (lf 16040730831) (lf 16040730831)) (node (lf 1080995317913796814) (lf 6494001599448057430048) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 385055) (lf 15704612970) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 1080976068271767610) (lf 16040452263) (lf 16040452263)) (node (lf 1108007568553951430) (lf 855780694075883568) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16712122552) (lf 7674728336952530599984) (lf 16712122552) (lf 16712122552))) (node (node (lf 10268876933) (lf 119856968712216) (lf 10268876933) (lf 10268876933)) (node (lf 34638576050203) (lf 1117015860944044096) (lf 34638576050203) (lf 34638576050203)) (node (lf 8265145767599913156766) (lf 6124985642184786214924) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3277089)) (node (node (lf 51129505521677) (lf 16643981340) (lf 51129505521677) (lf 51129505521677)) (node (lf 98531217821735768159698950) (lf 16107159664) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 127008828350631) (lf 6272586620770541846548) (lf 127008828350631) (lf 127008828350631)) (lf 3359067))) (node (node (node (lf 4630814725) (lf 9328656412) (lf 4630814725) (lf 4630814725)) (node (lf 8486322024707295297670) (lf 9150503894947532996662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 132506252353741) (lf 9150593986731289870426) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507124957392) (lf 828755800930730020) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1695903) (lf 117656200593419) (lf 1695903) (lf 1695903)) (node (lf 16107577488) (lf 1026943867054456890) (lf 16107577488) (lf 16107577488)) (node (lf 1549291054145634328) (lf 6493884492663606050824) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 3195139) (lf 8191291221909447508030) (lf 3195139) (lf 3195139))) (node (node (lf 118209782145171) (lf 1008889887871205400) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819284142) (lf 126457528238156) (lf 12819284142) (lf 12819284142)) (node (lf 123709957996704) (lf 7674521151578461880332) (lf 123709957996704) (lf 123709957996704)) (lf 3522861)) (node (node (lf 10805829787) (lf 1035944469373550620) (lf 10805829787) (lf 10805829787)) (node (lf 113813212455107) (lf 8855419052257054507084) (lf 113813212455107) (lf 113813212455107)) (node (lf 136355080093924) (lf 7010555462912068419604) (lf 136355080093924) (lf 136355080093924)) (lf 3539301))) (node (node (node (lf 1237127) (lf 9328656442) (lf 1237127) (lf 1237127)) (node (lf 3288686629) (lf 1026920779055136822) (lf 3288686629) (lf 3288686629)) (node (lf 14295916739) (lf 8855491123045232099428) (lf 14295916739) (lf 14295916739)) (node (lf 2023635) (lf 7453277330577507614758) (lf 2023635) (lf 2023635))) (node (node (lf 11879456909) (lf 131950456062064) (lf 11879456909) (lf 11879456909)) (node (lf 1351829) (lf 15301640256) (lf 1351829) (lf 1351829)) (node (lf 120410617757850) (lf 1044917586049024008) (lf 120410617757850) (lf 120410617757850)) (lf 3195149)) (node (node (lf 1677893641) (lf 4295442460) (lf 1677893641) (lf 1677893641)) (node (lf 13624713411) (lf 125358687682646) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 7453232280287582666764) (lf 15772442787) (lf 15772442787)) (lf 3473729)) (node (node (lf 53328528777233) (lf 1035951066443415580) (lf 53328528777233) (lf 53328528777233)) (node (lf 44535388872717) (lf 1117004866230616140) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207784521898) (lf 6272631657866327261206) (lf 129207784521898) (lf 129207784521898)) (lf 3375473)))) (node (node (node (node (lf 548875) (lf 3375485) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 963870381587251254) (lf 11476967587) (lf 11476967587)) (node (lf 5436465223) (lf 1026937271729553492) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 828759098794573850) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1155085) (lf 13690830855) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 15033172026) (lf 7449468971) (lf 7449468971)) (node (lf 6376054855) (lf 855760903269236748) (lf 6376054855) (lf 6376054855)) (node (lf 16712130791) (lf 1071957877793341482) (lf 16712130791) (lf 16712130791))) (node (node (lf 12013756563) (lf 1035911484024504344) (lf 12013756563) (lf 12013756563)) (node (lf 7010591510958326464662) (lf 1026938369496236096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105784551419033653416149022) (lf 855785093397463048) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162395)) (node (node (lf 120407194820755) (lf 131948912050204) (lf 120407194820755) (lf 120407194820755)) (node (lf 1026937276964839618) (lf 128658162139236) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13208400242012121219110) (lf 7674737324360576057356) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539277))) (node (node (node (lf 1597587) (lf 819738704393715736) (lf 1597587) (lf 1597587)) (node (lf 3691372583) (lf 119858981978166) (lf 3691372583) (lf 3691372583)) (node (lf 14966972615) (lf 8855464093750886432854) (lf 14966972615) (lf 14966972615)) (node (lf 1080995317645164718) (lf 1044926383752790048) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187979) (lf 1106046) (lf 1187979) (lf 1187979)) (node (lf 401455) (lf 1008922871206674490) (lf 401455) (lf 401455)) (node (lf 1108007568553853078) (lf 127556100464702) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007723) (lf 882809992917844030) (lf 1007723) (lf 1007723))) (node (node (lf 954846693886673028) (lf 128653061865496) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104749883086422042) (lf 1117018059967332416) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1004422578034032798) (lf 7010429357724455305228) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3309863)) (node (node (lf 10478164980977407000588) (lf 981896874993221660) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 963883583311200390) (lf 8412670172889455689804) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266394310) (lf 6125039689778361270292) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3162463))) (node (node (node (lf 13221568645) (lf 119856096296988) (lf 13221568645) (lf 13221568645)) (node (lf 3288637449) (lf 8412670160794827784246) (lf 3288637449) (lf 3288637449)) (node (lf 1080987069898670284) (lf 9150612001129799385178) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 132506722107568) (lf 7010555471708161441828) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1140957193) (lf 1117012563684425818) (lf 1140957193) (lf 1140957193)) (node (lf 1466531) (lf 125352782102586) (lf 1466531) (lf 1466531)) (node (lf 52233044189211) (lf 5903624711100845686792) (lf 52233044189211) (lf 52233044189211)) (node (lf 3318163) (lf 1071984268219891786) (lf 3318163) (lf 3318163))) (node (node (lf 7896026202252887867526) (lf 1116976278928293912) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015575691422) (lf 13691240524) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181475939) (lf 828747003226963980) (lf 7181475939) (lf 7181475939)) (lf 3522871)) (node (node (lf 10671579287) (lf 116556688949276) (lf 10671579287) (lf 10671579287)) (node (lf 129207314784459) (lf 8634085144969901506636) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 7231979442191768993812) (lf 61030076604459) (lf 61030076604459)) (lf 3457383))) (node (node (node (lf 1677860873) (lf 128652189450298) (lf 1677860873) (lf 1677860873)) (node (lf 7315218469) (lf 1053942376819408950) (lf 7315218469) (lf 7315218469)) (node (lf 14430134419) (lf 9150639029324633423974) (lf 14430134419) (lf 14430134419)) (node (lf 1728691) (lf 891813892429758502) (lf 1728691) (lf 1728691))) (node (node (lf 14026940553) (lf 83566776254488) (lf 14026940553) (lf 14026940553)) (node (lf 11437260579116744491030) (lf 16643981376) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6241869901) (lf 6125039683181291503624) (lf 6241869901) (lf 6241869901)) (lf 3162383)) (node (node (lf 88520954929289) (lf 117653516009500) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161600707) (lf 136353804124246) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418382426148) (lf 7453250294686092181516) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3178821)) (node (node (lf 87046200935750735069642768) (lf 123153758814236) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 59928551661581) (lf 9150548947436481200212) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742797) (lf 1044931880639922198) (lf 7315742797) (lf 7315742797)) (lf 3482023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473789) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 100064014319670) (lf 12013854883) (lf 12013854883)) (node (lf 6375989323) (lf 1053958869493825620) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332299202606) (lf 8191210137324945391642) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 918813498284261508) (lf 14362402902) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11879702699) (lf 16107044922) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038389123694614) (lf 792721503199559712) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16577781943) (lf 1044946175633473578) (lf 16577781943) (lf 16577781943))) (node (node (lf 46731190542357) (lf 918817891968090136) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651826838) (lf 117656200593472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025195735) (lf 8781505937789120135176) (lf 123710025195735) (lf 123710025195735)) (lf 3293467)) (node (node (lf 119857170497674) (lf 14227767324) (lf 119857170497674) (lf 119857170497674)) (node (lf 8412670172895966150788) (lf 128658296356966) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 128108608643239) (lf 5903633724897170210836) (lf 128108608643239) (lf 128108608643239)) (lf 3260753))) (node (node (node (lf 872488965) (lf 1026904284635267083) (lf 872488965) (lf 872488965)) (node (lf 100617059360931) (lf 128655075131446) (lf 100617059360931) (lf 100617059360931)) (node (lf 62128917192781) (lf 9150621006130030886998) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 1044931881311010848) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1695889) (lf 1026932874555457612) (lf 1695889) (lf 1695889)) (node (lf 532529) (lf 116556688949306) (lf 532529) (lf 532529)) (node (lf 5839167513) (lf 1071971068376105040) (lf 5839167513) (lf 5839167513)) (node (lf 893021) (lf 999906881764573252) (lf 893021) (lf 893021))) (node (node (lf 84023517438318590189256710) (lf 8412634115505134338072) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356211759) (lf 1117021358502264896) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510338081) (lf 7674512144379207122956) (lf 6510338081) (lf 6510338081)) (lf 3195179)) (node (node (lf 4228128799) (lf 1053954470104891420) (lf 4228128799) (lf 4228128799)) (node (lf 8486466157489704943750) (lf 9150539935839179931724) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 7010483405318030360596) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3318163))) (node (node (node (lf 11074183301) (lf 9329164316) (lf 11074183301) (lf 11074183301)) (node (lf 7181131819) (lf 8412679167994082541622) (lf 7181131819) (lf 7181131819)) (node (lf 1080987069898670224) (lf 9150666044325327929434) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974947) (lf 1071957877390688292) (lf 974947) (lf 974947))) (node (node (lf 2214731785) (lf 1117018059967332363) (lf 2214731785) (lf 2214731785)) (node (lf 1515699) (lf 128651317035066) (lf 1515699) (lf 1515699)) (node (lf 104576584816600607743361050) (lf 1044916486537379848) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3547567)) (node (node (lf 18143619768341) (lf 918834384642424860) (lf 18143619768341) (lf 18143619768341)) (node (lf 175926222913568) (lf 125358553464916) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504023779) (lf 6272613637970259607564) (lf 15504023779) (lf 15504023779)) (lf 3473723)) (node (node (lf 14966579351) (lf 117656200593436) (lf 14966579351) (lf 14966579351)) (node (lf 8634058124478226456714) (lf 9150611993433217990732) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 109412288167125515646877738) (lf 5903651740395191353366) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3441003))) (node (node (node (lf 79174032212100) (lf 8456192011) (lf 79174032212100) (lf 79174032212100)) (node (lf 1351106279309082636) (lf 112155286831162) (lf 1351106279309082636) (lf 1351106279309082636)) (node (lf 1744981) (lf 1080992561886003306) (lf 1744981) (lf 1744981)) (node (lf 958549) (lf 127555698212902) (lf 958549) (lf 958549))) (node (node (lf 7674638256168252833928) (lf 83571339657240) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11437512784544503480342) (lf 981896874993221696) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510321693) (lf 1044923083607244808) (lf 6510321693) (lf 6510321693)) (lf 3293455)) (node (node (lf 101715631349897) (lf 128649974464540) (lf 101715631349897) (lf 101715631349897)) (node (lf 1613893) (lf 126458467762266) (lf 1613893) (lf 1613893)) (node (lf 128108474425509) (lf 7305703363693911605260) (lf 128108474425509) (lf 128108474425509)) (lf 3342661)) (node (node (lf 123705863905425) (lf 125352782102556) (lf 123705863905425) (lf 123705863905425)) (node (lf 100344827939109294114897932) (lf 8855419056655101018196) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 925805) (lf 8191210135125922136086) (lf 925805) (lf 925805)) (lf 3424627))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 1008894837821472912) (lf 128651317035036) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114362968260804) (lf 8634085149367948017748) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856929895) (lf 6125039693076896153626) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 221195) (lf 112159514787904) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 128649974513722) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 666609718919331852) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147447) (lf 1044943976341749798) (lf 8121147447) (lf 8121147447))) (node (node (lf 10134659219) (lf 9150404799263056248856) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 112158642372672) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034775) (lf 6494001586253917896712) (lf 53332690034775) (lf 53332690034775)) (lf 3277077)) (node (node (lf 828750302635278472) (lf 112155286831132) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97926681115943859833552900) (lf 125359358771296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1044961022799544484) (lf 909828289194442764) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3342663))) (node (node (node (lf 1597573) (lf 3408255) (lf 1597573) (lf 1597573)) (node (lf 1351717) (lf 1026920777310011446) (lf 1351717) (lf 1351717)) (node (lf 14027448523) (lf 981902374967394390) (lf 14027448523) (lf 14027448523)) (node (lf 132507192058031) (lf 6493992592248802672672) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647185) (lf 15436144742) (lf 647185) (lf 647185)) (node (lf 12819226795) (lf 1008918473160097850) (lf 12819226795) (lf 12819226795)) (node (lf 122609976533143) (lf 101166210834470) (lf 122609976533143) (lf 122609976533143)) (node (lf 136905775456441) (lf 7231979457584931782704) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10268876947) (lf 112160387203096) (lf 10268876947) (lf 10268876947)) (node (lf 16711622809) (lf 1026943867054456896) (lf 16711622809) (lf 16711622809)) (node (lf 122610245099727) (lf 5682263784414951669772) (lf 122610245099727) (lf 122610245099727)) (lf 3178785)) (node (node (lf 15944730714125) (lf 15435874332) (lf 15944730714125) (lf 15944730714125)) (node (lf 12027736546106338197510) (lf 136355146301546) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 135805324288167) (lf 1044917586854330388) (lf 135805324288167) (lf 135805324288167)) (lf 3227993))) (node (node (node (lf 2483134469) (lf 3892543499) (lf 2483134469) (lf 2483134469)) (node (lf 1035923583015338118) (lf 8043699250522946633782) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12396716473473078755344) (lf 9150666042126304673878) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 132507192074417) (lf 8191210140623480274976) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1433735) (lf 116556688949259) (lf 1433735) (lf 1433735)) (node (lf 16107577518) (lf 1026940568519524410) (lf 16107577518) (lf 16107577518)) (node (lf 6510256153) (lf 5903588682303826657288) (lf 6510256153) (lf 6510256153)) (node (lf 14093884496544902398014) (lf 127558248497246) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 100615985504407) (lf 8265105198911463276568) (lf 100615985504407) (lf 100615985504407)) (node (lf 69823216672815) (lf 119860458373196) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101313232) (lf 6051207673089068548108) (lf 15101313232) (lf 15101313232)) (lf 3440941)) (node (node (lf 4228112407) (lf 981901273039798300) (lf 4228112407) (lf 4228112407)) (node (lf 99740291179273090748661770) (lf 8412697194487219961932) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 7010510426915794632724) (lf 136905372803301) (lf 136905372803301)) (lf 3391845))) (node (node (node (lf 319495) (lf 1080963975187660854) (lf 319495) (lf 319495)) (node (lf 128654538793098) (lf 1008906380545622070) (lf 128654538793098) (lf 128654538793098)) (node (lf 5839151171) (lf 9150666047623862812768) (lf 5839151171) (lf 5839151171)) (node (lf 679987) (lf 828755801064947750) (lf 679987) (lf 679987))) (node (node (lf 5436219409) (lf 1117021359777448042) (lf 5436219409) (lf 5436219409)) (node (lf 1515685) (lf 14362001472) (lf 1515685) (lf 1515685)) (node (lf 122060489244874) (lf 828744803935240200) (lf 122060489244874) (lf 122060489244874)) (lf 3260681)) (node (node (lf 1677910025) (lf 1080963973643681820) (lf 1677910025) (lf 1677910025)) (node (lf 5570617411) (lf 14228111444) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 6494001588452941152268) (lf 15504007363) (lf 15504007363)) (lf 3375425)) (node (node (lf 35736342732825) (lf 1117012562409111580) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535388921869) (lf 9150639015030982262860) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857656139978) (lf 828750302432985110) (lf 130857656139978) (lf 130857656139978)) (lf 3285391)))) (node (node (node (node (lf 548871) (lf 3539321) (lf 548871) (lf 548871)) (node (lf 2885984291) (lf 12214288438) (lf 2885984291) (lf 2885984291)) (node (lf 114362968211596) (lf 8634103163766457532500) (lf 114362968211596) (lf 114362968211596)) (node (lf 69826572574799) (lf 828752501724708890) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1269899) (lf 131948912050187) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 14227767354) (lf 7449485359) (lf 7449485359)) (node (lf 117112082825364) (lf 792710508083281932) (lf 117112082825364) (lf 117112082825364)) (node (lf 7986798679) (lf 7010555475006696325162) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403111059) (lf 918817891968040984) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 1080980466318344256) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451415) (lf 828755799051681800) (lf 69825364451415) (lf 69825364451415)) (lf 3277079)) (node (node (lf 85231410240267290920763402) (lf 125351036977180) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377247941) (lf 136354475212896) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391780423) (lf 7231979437793722482700) (lf 65428391780423) (lf 65428391780423)) (lf 3342667))) (node (node (node (lf 1335435) (lf 9328361479) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 112162400469046) (lf 15369281669) (lf 15369281669)) (node (lf 13893198023) (lf 1008923972731666518) (lf 13893198023) (lf 13893198023)) (node (lf 1080995317913796782) (lf 828753601639006240) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 647199) (lf 16107233392) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 1117004865827602490) (lf 16040583343) (lf 16040583343)) (node (lf 999917328870719638) (lf 104465953628222) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905708339384) (lf 8781541988576371720240) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 117108257235077) (lf 123155503644696) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957909034) (lf 123153758814272) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1008928926708973726) (lf 6272559594774731063308) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3162407)) (node (node (lf 51129237020685) (lf 1032220) (lf 51129237020685) (lf 51129237020685)) (node (lf 118211393151171) (lf 16644030584) (lf 118211393151171) (lf 118211393151171)) (node (lf 135805726941383) (lf 828747003763834900) (lf 135805726941383) (lf 135805726941383)) (lf 3391835))) (node (node (node (lf 9463472261) (lf 1105948) (lf 9463472261) (lf 9463472261)) (node (lf 3288653861) (lf 918834387998048310) (lf 3288653861) (lf 3288653861)) (node (lf 123709085556881) (lf 1008926171754922074) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507124957360) (lf 7010528450110397169700) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1695919) (lf 117657073336406) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 1053965465221333050) (lf 1466419) (lf 1466419)) (node (lf 1549304248285167640) (lf 1044912088490803208) (lf 1549304248285167640) (lf 1549304248285167640)) (node (lf 3219847) (lf 7674737355146901635140) (lf 3219847) (lf 3219847))) (node (node (lf 118209782210711) (lf 9150611964845915668504) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819284126) (lf 128656551526476) (lf 12819284126) (lf 12819284126)) (node (lf 15101198496) (lf 6051225687487578062860) (lf 15101198496) (lf 15101198496)) (lf 3359031)) (node (node (lf 10805829783) (lf 1053958868151468060) (lf 10805829783) (lf 10805829783)) (node (lf 129206509478091) (lf 9150566957436944203852) (lf 129206509478091) (lf 129206509478091)) (node (lf 136355549880550) (lf 1044931880505704468) (lf 136355549880550) (lf 136355549880550)) (lf 3359079))) (node (node (node (lf 1368199) (lf 1138746) (lf 1368199) (lf 1368199)) (node (lf 3288686605) (lf 9150620988537844842550) (lf 3288686605) (lf 3288686605)) (node (lf 14295916691) (lf 9150639028225121796196) (lf 14295916691) (lf 14295916691)) (node (lf 2023603) (lf 1044931881713664038) (lf 2023603) (lf 2023603))) (node (node (lf 14026940557) (lf 131949851967499) (lf 14026940557) (lf 14026940557)) (node (lf 101167016476820) (lf 15435874368) (lf 101167016476820) (lf 101167016476820)) (node (lf 999919527894007962) (lf 5903651732698609958920) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244301)) (node (node (lf 2214797321) (lf 475164) (lf 2214797321) (lf 2214797321)) (node (lf 14161584323) (lf 126458199326806) (lf 14161584323) (lf 14161584323)) (node (lf 1876069) (lf 1044926382410612748) (lf 1876069) (lf 1876069)) (lf 3506497)) (node (node (lf 53330676293661) (lf 1053965465221333020) (lf 53330676293661) (lf 53330676293661)) (node (lf 51132727140365) (lf 8043744303011894837332) (lf 51132727140365) (lf 51132727140365)) (node (lf 1071985919098699946) (lf 6493992586751244533782) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3408241)))) (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 1026920777309962294) (lf 12013838499) (lf 12013838499)) (node (lf 6376005711) (lf 9150621005030519259220) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324303) (lf 7010555466210603302938) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 5167620109) (lf 13690830859) (lf 5167620109) (lf 5167620109)) (node (lf 4228243495) (lf 15301640250) (lf 4228243495) (lf 4228243495)) (node (lf 6376054807) (lf 1071933684980760588) (lf 6376054807) (lf 6376054807)) (node (lf 16712130775) (lf 7231979454286396899370) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161240211) (lf 1116976278525132824) (lf 14161240211) (lf 14161240211)) (node (lf 9076653869361651925158) (lf 1053959967663112256) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658228184424664121374) (lf 127555697967112) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3195163)) (node (node (lf 86871821664394) (lf 136347495432220) (lf 86871821664394) (lf 86871821664394)) (node (lf 954875284410613892) (lf 131956697071716) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 13208400242012120989734) (lf 1044946173620207628) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3178833))) (node (node (node (lf 1597603) (lf 83572212318232) (lf 1597603) (lf 1597603)) (node (lf 6912598055) (lf 123157516910646) (lf 6912598055) (lf 6912598055)) (node (lf 16040714439) (lf 9150611998930776129622) (lf 16040714439) (lf 16040714439)) (node (lf 1076488969238724782) (lf 7010528447911373914144) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187975) (lf 1032203) (lf 1187975) (lf 1187975)) (node (lf 4362477615) (lf 1053958868151468090) (lf 4362477615) (lf 4362477615)) (node (lf 9076798001593970114710) (lf 936857581996605510) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007707) (lf 127556101013566) (lf 1007707) (lf 1007707))) (node (node (lf 1237015) (lf 131951596797976) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 125352782102592) (lf 1564735) (lf 1564735)) (node (lf 1843297) (lf 7231790286609372577804) (lf 1843297) (lf 1843297)) (lf 3424553)) (node (node (lf 1302559) (lf 1008918473160097820) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 8486457149184428113996) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9076870068535266394278) (lf 6272613642368306118676) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211615))) (node (node (node (lf 10000375941) (lf 125353654517788) (lf 10000375941) (lf 10000375941)) (node (lf 162730942447652) (lf 8855392018564662329398) (lf 162730942447652) (lf 162730942447652)) (node (lf 1008921229322190992) (lf 9150621008329054142554) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 974965) (lf 1044931881579446308) (lf 974965) (lf 974965))) (node (node (lf 2214731789) (lf 119855223881739) (lf 2214731789) (lf 2214731789)) (node (lf 1466515) (lf 1117019159478976570) (lf 1466515) (lf 1466515)) (node (lf 52232909840411) (lf 6493920521460625080328) (lf 52232909840411) (lf 52232909840411)) (lf 3350935)) (node (node (lf 7896026205551489900678) (lf 100059450884124) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35738356162593) (lf 117661971955796) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 7010456379322219577356) (lf 7181492323) (lf 7181492323)) (lf 3359035)) (node (node (lf 12819095707) (lf 981902372551442460) (lf 12819095707) (lf 12819095707)) (node (lf 129207314768067) (lf 9150593979034708475980) (lf 129207314768067) (lf 129207314768067)) (node (lf 109412288176133265261609034) (lf 8191210134026410508308) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539303))) (node (node (node (lf 9739988966106397196292) (lf 131948912001035) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315218445) (lf 9150666024534118629430) (lf 7315218445) (lf 7315218445)) (node (lf 14698569923) (lf 9150666050922397696102) (lf 14698569923) (lf 14698569923)) (node (lf 135255098540210) (lf 909828290939273254) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 11879587985) (lf 10200776728) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578662) (lf 1032256) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241869853) (lf 6493974564656153624584) (lf 6241869853) (lf 6241869853)) (lf 3211535)) (node (node (lf 101715631349911) (lf 119852807700508) (lf 101715631349911) (lf 101715631349911)) (node (lf 15235342531) (lf 14362329174) (lf 15235342531) (lf 15235342531)) (node (lf 107598678076771388835266596) (lf 1044928581433901068) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3195205)) (node (node (lf 87046201075363972919820304) (lf 1053967664244621340) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 100344827939109294114947140) (lf 963886876946251860) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 893035) (lf 8781442895090918227990) (lf 893035) (lf 893035)) (lf 3539313)))) (node (node (node (node (lf 1106053) (lf 3506557) (lf 1106053) (lf 1106053)) (node (lf 15235080355) (lf 12214337590) (lf 15235080355) (lf 15235080355)) (node (lf 7449731147) (lf 9150666041026793046100) (lf 7449731147) (lf 7449731147)) (node (lf 110621361574202983892762670) (lf 1044939577489866778) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 112159850864778) (lf 15033171975) (lf 112159850864778) (lf 112159850864778)) (node (lf 11879702695) (lf 16643981370) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631495) (lf 855771897982861344) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577650871) (lf 855785096081817648) (lf 16577650871) (lf 16577650871))) (node (node (lf 10182728842672787832836) (lf 1026904284635594776) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076653868811560468630) (lf 1008926169741606976) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195727) (lf 7674737322161552801800) (lf 123710025195727) (lf 123710025195727)) (lf 3326235)) (node (node (lf 981871590588432522) (lf 14362001436) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276964839556) (lf 131956831289446) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805726957799) (lf 6493929535256949604372) (lf 135805726957799) (lf 135805726957799)) (lf 3342673))) (node (node (node (lf 1409359877) (lf 1080947480969019403) (lf 1409359877) (lf 1409359877)) (node (lf 127005338427555) (lf 131953610063926) (lf 127005338427555) (lf 127005338427555)) (node (lf 12396644407632502292496) (lf 1035945570495938646) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1657386792662171728) (lf 855785095008075808) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1302667) (lf 1053954472319729740) (lf 1302667) (lf 1302667)) (node (lf 925745) (lf 1026938369496236090) (lf 925745) (lf 925745)) (node (lf 8120967255) (lf 1071978764957499486) (lf 8120967255) (lf 8120967255)) (node (lf 1711434936395595868) (lf 1071964475802632260) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 84023517546404981246148614) (lf 9150503878454858579992) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 69823350956087) (lf 1117024657037197376) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332689952801) (lf 8191020978444014092300) (lf 53332689952801) (lf 53332689952801)) (lf 3260715)) (node (node (lf 6375612447) (lf 1080976068271767580) (lf 6375612447) (lf 6375612447)) (node (lf 1663051) (lf 954875279644983372) (lf 1663051) (lf 1663051)) (node (lf 9076870067985174806694) (lf 1044923084412551188) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342687))) (node (node (node (lf 13221666949) (lf 12214919222) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 9150548930943806783542) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1080987069898653840) (lf 1117012562812010586) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 974931) (lf 7231979450987862016036) (lf 974931) (lf 974931))) (node (node (lf 3288473609) (lf 125352782102539) (lf 3288473609) (lf 3288473609)) (node (lf 12416606373) (lf 1117024657037197370) (lf 12416606373) (lf 12416606373)) (node (lf 122610245066955) (lf 5903633718300100444168) (lf 122610245066955) (lf 122610245066955)) (lf 3383707)) (node (node (lf 13745439023113) (lf 954863182198259740) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 126458065109076) (lf 1597507) (lf 1597507)) (node (lf 15772459235) (lf 828750301761896460) (lf 15772459235) (lf 15772459235)) (lf 3506491)) (node (node (lf 14966841503) (lf 1008926169741606940) (lf 14966841503) (lf 14966841503)) (node (lf 8634058123378647646346) (lf 1026932873683042380) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962059) (lf 6051225692985136201750) (lf 131407411962059) (lf 131407411962059)) (lf 3457387))) (node (node (node (lf 83572078723204) (lf 524295) (lf 83572078723204) (lf 83572078723204)) (node (lf 1351139265060618276) (lf 116553870213178) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 51132995625029) (lf 1117021358905032810) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023543) (lf 1071957877524906022) (lf 2023543) (lf 2023543))) (node (node (lf 1204243) (lf 819738698957897752) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1026932871938015296) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241820749) (lf 6272631650169745866760) (lf 6241820749) (lf 6241820749)) (lf 3326223)) (node (node (lf 6789122479188201341064) (lf 131948912001052) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 55531042086981) (lf 128657491050586) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 1044931879968833548) (lf 125909316706469) (lf 125909316706469)) (lf 3162439)) (node (node (lf 88521290481808) (lf 1117019159478976540) (lf 88521290481808) (lf 88521290481808)) (node (lf 114912724082885) (lf 9150566961834990714964) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315693645) (lf 7674737329858134196246) (lf 7315693645) (lf 7315693645)) (lf 3506547))))) (node (node (node (node (node (lf 286725) (lf 3424633) (lf 286725) (lf 286725)) (node (lf 123156108083344) (lf 1117024657037197340) (lf 123156108083344) (lf 123156108083344)) (node (lf 936861435992506508) (lf 8855446078252865290324) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574827) (lf 6272613645666841002010) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 352267) (lf 119852807749639) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 136347495432250) (lf 3288719403) (lf 3288719403)) (node (lf 14295908548) (lf 720652914045222924) (lf 14295908548) (lf 14295908548)) (node (lf 8523800679) (lf 1044946175365038118) (lf 8523800679) (lf 8523800679))) (node (node (lf 10403094675) (lf 819738703521300504) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 1008922871206674496) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701915) (lf 828753600028393480) (lf 69825498701915) (lf 69825498701915)) (lf 3162391)) (node (node (lf 828750302635262088) (lf 116553870213148) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 117111747289283) (lf 126458870415456) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909249589412) (lf 936849886958714892) (lf 125909249589412) (lf 125909249589412)) (lf 3162443))) (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 6778298403) (lf 1053942375476887606) (lf 6778298403) (lf 6778298403)) (node (lf 14027448519) (lf 8412724221582542372950) (lf 14027448519) (lf 14027448519)) (node (lf 131407411994831) (lf 7010501426313609642016) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 385035) (lf 15435874315) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 1026932871938015290) (lf 16040452267) (lf 16040452267)) (node (lf 135804653068439) (lf 101166881873968) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712122600) (lf 1044939578966261808) (lf 16712122600) (lf 16712122600))) (node (node (lf 117108257235091) (lf 116558433779736) (lf 117108257235091) (lf 117108257235091)) (node (lf 136351858475160) (lf 1035951066443415616) (lf 136351858475160) (lf 136351858475160)) (node (lf 122610245099679) (lf 5903624713299868942348) (lf 122610245099679) (lf 122610245099679)) (lf 3211553)) (node (node (lf 18143888187405) (lf 15704342556) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736550504384708614) (lf 15704506474) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 128108608413863) (lf 6051225691885624573972) (lf 128108608413863) (lf 128108608413863)) (lf 3277145))) (node (node (node (lf 4630618117) (lf 9328607260) (lf 4630618117) (lf 4630618117)) (node (lf 1035927981061849222) (lf 8265060179407863906358) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 123709085573325) (lf 1117010363788755030) (lf 123709085573325) (lf 123709085573325)) (node (lf 132507191877809) (lf 828753601907441700) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1695879) (lf 116557561708628) (lf 1695879) (lf 1695879)) (node (lf 131953275027600) (lf 1117012562409111610) (lf 131953275027600) (lf 131953275027600)) (node (lf 8120868889) (lf 6051162634893771505672) (lf 8120868889) (lf 8120868889)) (node (lf 14093884496544365527102) (lf 130857454469230) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 118208171548823) (lf 8265123213309972791320) (lf 118208171548823) (lf 118208171548823)) (node (lf 96111964126363120197550110) (lf 123158993305676) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101313184) (lf 6272568601973985820684) (lf 15101313184) (lf 15101313184)) (lf 3457325)) (node (node (lf 6375596055) (lf 1008922871206674460) (lf 6375596055) (lf 6375596055)) (node (lf 99740291233317385855918090) (lf 8486484170782192386124) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1117024664621465828) (lf 1044926382947483668) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424613))) (node (node (node (lf 581639) (lf 1080963973643681803) (lf 581639) (lf 581639)) (node (lf 128654337392778) (lf 8634103147273783115830) (lf 128654337392778) (lf 128654337392778)) (node (lf 14430150867) (lf 1117015861346893920) (lf 14430150867) (lf 14430150867)) (node (lf 111830139851395718072385586) (lf 7010528451209908797478) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9731940489) (lf 128651317035019) (lf 9731940489) (lf 9731940489)) (node (lf 1515669) (lf 14630469696) (lf 1515669) (lf 1515669)) (node (lf 122060489244826) (lf 7010438362724686807048) (lf 122060489244826) (lf 122060489244826)) (lf 3326217)) (node (node (lf 18143619751945) (lf 1116992771199516700) (lf 18143619751945) (lf 18143619751945)) (node (lf 6644359235) (lf 119861129461846) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 828753600296828940) (lf 15504007331) (lf 15504007331)) (lf 3408193)) (node (node (lf 53328528777241) (lf 119855223881756) (lf 53328528777241) (lf 53328528777241)) (node (lf 42336231399437) (lf 1053954471447314508) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857656139946) (lf 7010483406417541988374) (lf 130857656139946) (lf 130857656139946)) (lf 3309935)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 2886000675) (lf 918834384642457654) (lf 2886000675) (lf 2886000675)) (node (lf 1695823) (lf 8855464092651374805076) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 828753601236353050) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1400971) (lf 136347495432203) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 14362001466) (lf 3154468903) (lf 3154468903)) (node (lf 14295793812) (lf 792710508485935116) (lf 14295793812) (lf 14295793812)) (node (lf 7986798647) (lf 1044931881982099498) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013723795) (lf 954846689523875864) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1117009263874179136) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451359) (lf 828759097586614280) (lf 69825364451359) (lf 69825364451359)) (lf 3293463)) (node (node (lf 85232590831888008332066826) (lf 126450682822684) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125907840311429) (lf 15033417824) (lf 125907840311429) (lf 125907840311429)) (node (lf 61029808136231) (lf 8191210129628363997196) (lf 61029808136231) (lf 61029808136231)) (lf 3457357))) (node (node (node (lf 1597579) (lf 83572212072472) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 116560447045686) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972619) (lf 8486529212276024311894) (lf 14966972619) (lf 14966972619)) (node (lf 8855513644349823500462) (lf 7010510433512864399392) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 647215) (lf 16644104312) (lf 647215) (lf 647215)) (node (lf 8781505959783715651750) (lf 112158642372666) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1108007568553951382) (lf 936853183950094398) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16712007864) (lf 1044949474571059248) (lf 16712007864) (lf 16712007864))) (node (node (lf 14295441557) (lf 125354526933016) (lf 14295441557) (lf 14295441557)) (node (lf 11585104751532957909018) (lf 1035953265466703936) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1008928926708908190) (lf 6493920523659648335884) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227943)) (node (node (lf 10478164982626875818004) (lf 954875276826345500) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 127008023044291) (lf 8043735291414593568844) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 7010456383720266088468) (lf 131407143297191) (lf 131407143297191)) (lf 3473755))) (node (node (node (lf 10000343173) (lf 1138716) (lf 10000343173) (lf 10000343173)) (node (lf 2617548809) (lf 8043735279319965663286) (lf 2617548809) (lf 2617548809)) (node (lf 132505178579089) (lf 8486529214475047567450) (lf 132505178579089) (lf 132505178579089)) (node (lf 1085498367650955440) (lf 1044928583044513828) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 7600842271574581133446) (lf 1008926172627337306) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959873587) (lf 1053967664244621370) (lf 3959873587) (lf 3959873587)) (node (lf 1549304248956272664) (lf 5534689829625983565832) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 3252619) (lf 7674755370644922777670) (lf 3252619) (lf 3252619))) (node (node (lf 6715326495144419672198) (lf 1026904286380720152) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12819218590) (lf 131955086458956) (lf 12819218590) (lf 12819218590)) (node (lf 1859683) (lf 6125012663782550487052) (lf 1859683) (lf 1859683)) (lf 3408183)) (node (node (lf 12819112095) (lf 1080980466318344220) (lf 12819112095) (lf 12819112095)) (node (lf 120410282221763) (lf 8412724216084984234060) (lf 120410282221763) (lf 120410282221763)) (node (lf 136355549880548) (lf 855785094202769428) (lf 136355549880548) (lf 136355549880548)) (lf 3408231))) (node (node (node (lf 1630343) (lf 125351036928011) (lf 1630343) (lf 1630343)) (node (lf 7315267627) (lf 1035927978309894198) (lf 7315267627) (lf 7315267627)) (node (lf 14698602707) (lf 9150666049822886068324) (lf 14698602707) (lf 14698602707)) (node (lf 1859795) (lf 855785095410728998) (lf 1859795) (lf 1859795))) (node (node (lf 10805715081) (lf 136347898544139) (lf 10805715081) (lf 10805715081)) (node (lf 1499191) (lf 15704342592) (lf 1499191) (lf 1499191)) (node (lf 6510321755) (lf 828747002958528520) (lf 6510321755) (lf 6510321755)) (lf 3260685)) (node (node (lf 88520954929301) (lf 112155286781980) (lf 88520954929301) (lf 88520954929301)) (node (lf 15235326147) (lf 128657222615126) (lf 15235326147) (lf 15235326147)) (node (lf 59930162274341) (lf 828755799320117260) (lf 59930162274341) (lf 59930162274341)) (lf 3522881)) (node (node (lf 53330676293657) (lf 1080987063388209180) (lf 53330676293657) (lf 53330676293657)) (node (lf 59928820162573) (lf 8412679184486756958292) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584194667) (lf 828753600967917590) (lf 7584194667) (lf 7584194667)) (lf 3441009)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 15235063971) (lf 1053942375476838454) (lf 15235063971) (lf 15235063971)) (node (lf 7449747535) (lf 8855491114249139077204) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291503) (lf 909828290133966874) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81000833945388945089052676) (lf 14227767303) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 15435874362) (lf 7449468967) (lf 7449468967)) (node (lf 5839052823) (lf 936831193717538838) (lf 5839052823) (lf 5839052823)) (node (lf 16712130743) (lf 7453340383171314171946) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 83571339903000) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925142) (lf 1080981565829988416) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 105785658228184424395685918) (lf 1071957875511640072) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3244315)) (node (node (lf 981871590588432522) (lf 8456241180) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026932878448541828) (lf 136354743648356) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407277777123) (lf 8191291194421656813580) (lf 131407277777123) (lf 131407277777123)) (lf 3211601))) (node (node (node (lf 7158066364012550996100) (lf 10201653272) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6912663591) (lf 125356540198966) (lf 6912663591) (lf 6912663591)) (node (lf 16040845519) (lf 1026938371241181270) (lf 16040845519) (lf 16040845519)) (node (lf 1974385) (lf 828759099197227040) (lf 1974385) (lf 1974385))) (node (node (lf 1302673) (lf 1138814) (lf 1302673) (lf 1302673)) (node (lf 4362477615) (lf 1080980466318344250) (lf 4362477615) (lf 4362477615)) (node (lf 6510272597) (lf 936859781019861066) (lf 6510272597) (lf 6510272597)) (node (lf 1007675) (lf 909834889216999492) (lf 1007675) (lf 1007675))) (node (node (lf 47832447000599) (lf 136349643374616) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356244535) (lf 1117019159478976576) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690051105) (lf 7305577262904345001996) (lf 53332690051105) (lf 53332690051105)) (lf 3457321)) (node (node (lf 2214846491) (lf 1026932871938015260) (lf 2214846491) (lf 2214846491)) (node (lf 1035945575395639430) (lf 8634031101774372962380) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 8781695141208057757862) (lf 6493974571253223391252) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3244383))) (node (node (node (lf 11074117765) (lf 136347495137291) (lf 11074117765) (lf 11074117765)) (node (lf 162730942431240) (lf 9150539923744552026166) (lf 162730942431240) (lf 162730942431240)) (node (lf 1080978823360118928) (lf 9150639022727563657306) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 958515) (lf 855785095276511268) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 1117015860944044043) (lf 3288473613) (lf 3288473613)) (node (lf 12282388643) (lf 1080992560946430010) (lf 12282388643) (lf 12282388643)) (node (lf 104576584825608357357961290) (lf 828743704423596040) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3449251)) (node (node (lf 7896026205551422750854) (lf 100059853537308) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926223028272) (lf 119860995244116) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024067) (lf 6051252709085342334988) (lf 6913024067) (lf 6913024067)) (lf 3391803)) (node (node (lf 14966579355) (lf 1026938369496236060) (lf 14966579355) (lf 14966579355)) (node (lf 8043708269824413548682) (lf 8486529206778466173004) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261609002) (lf 1044939577087213588) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359083))) (node (node (node (lf 684626317392527492) (lf 136347495383051) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 3288637453) (lf 1116992771602710582) (lf 3288637453) (lf 3288637453)) (node (lf 14698569875) (lf 1117019159881777254) (lf 14698569875) (lf 14698569875)) (node (lf 991349) (lf 936849888703545382) (lf 991349) (lf 991349))) (node (node (lf 14027071633) (lf 954846689523630104) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578646) (lf 954875276826345536) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510321749) (lf 828750301493461000) (lf 6510321749) (lf 6510321749)) (lf 3244303)) (node (node (lf 101715094462601) (lf 123151745237020) (lf 101715094462601) (lf 101715094462601)) (node (lf 14161633475) (lf 123159932829786) (lf 14161633475) (lf 14161633475)) (node (lf 13134604257418382180388) (lf 828759097855049740) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3227973)) (node (node (lf 87046201075363972919787536) (lf 1080989262411497500) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 100344827939109294114947084) (lf 8265123246295321624660) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194661) (lf 855785094336987158) (lf 7584194661) (lf 7584194661)) (lf 3359091)))) (node (node (node (node (lf 1138821) (lf 3539325) (lf 1138821) (lf 1138821)) (node (lf 12013887651) (lf 918834384642506806) (lf 12013887651) (lf 12013887651)) (node (lf 6375989319) (lf 1080980467258097748) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090855) (lf 7674737332057157451802) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 112159649513604) (lf 15033171979) (lf 112159649513604) (lf 112159649513604)) (node (lf 12819243183) (lf 1032250) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631447) (lf 936836691275677728) (lf 122609976631447) (lf 122609976631447)) (node (lf 1117028512710705334) (lf 909828291610361904) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 83418980732527781374738436) (lf 1053925882802470936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12416639129) (lf 1026940568519524416) (lf 12416639129) (lf 12416639129)) (node (lf 123710025195679) (lf 8191291192222633558024) (lf 123710025195679) (lf 123710025195679)) (lf 3375389)) (node (node (lf 18143888236565) (lf 14630469660) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 136354877866086) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 828744804740546580) (lf 131407277777095) (lf 131407277777095)) (lf 3391829))) (node (node (node (lf 2483101701) (lf 83571339624459) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 136351656640566) (lf 127005875298467) (lf 127005875298467)) (node (lf 12396716465226540220432) (lf 8855491115348650704982) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1657386792662171696) (lf 127555698163744) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 1433739) (lf 1117004867103031372) (lf 1433739) (lf 1433739)) (node (lf 7583834161) (lf 1053959967663112250) (lf 7583834161) (lf 7583834161)) (node (lf 6510272537) (lf 5460866824533992112136) (lf 6510272537) (lf 6510272537)) (node (lf 69826438225983) (lf 127556637884486) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 84023517546408279848181766) (lf 918817895323631640) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 69823350956079) (lf 136347898544192) (lf 69823350956079) (lf 69823350956079)) (node (lf 6510223393) (lf 1044916486805815308) (lf 6510223393) (lf 6510223393)) (lf 3309867)) (node (node (lf 2080595991) (lf 1117004865827602460) (lf 2080595991) (lf 2080595991)) (node (lf 50033081294923) (lf 8412679180088710447180) (lf 50033081294923) (lf 50033081294923)) (node (lf 132506789404901) (lf 7010501419716539875348) (lf 132506789404901) (lf 132506789404901)) (lf 3408225))) (node (node (node (lf 13221798021) (lf 981884780365135883) (lf 13221798021) (lf 13221798021)) (node (lf 129204361715875) (lf 963870384271835190) (lf 129204361715875) (lf 129204361715875)) (node (lf 1728595) (lf 8486529217773582450784) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 8191210142822503530532) (lf 974899) (lf 974899))) (node (node (lf 5435957257) (lf 1080990363466727526) (lf 5435957257) (lf 5435957257)) (node (lf 12416606357) (lf 136347898544186) (lf 12416606357) (lf 12416606357)) (node (lf 122610245066907) (lf 6051207670890045292552) (lf 122610245066907) (lf 122610245066907)) (lf 3178761)) (node (node (lf 1677910037) (lf 981884780365135900) (lf 1677910037) (lf 1677910037)) (node (lf 4765294659) (lf 128657088397396) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 7010483400919983849484) (lf 15369789635) (lf 15369789635)) (lf 3522875)) (node (node (lf 1318945) (lf 1026940568519524380) (lf 1318945) (lf 1318945)) (node (lf 8634058124478159274122) (lf 9150621000632472748108) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962027) (lf 7010456384819777716246) (lf 131407411962027) (lf 131407411962027)) (lf 3506539))) (node (node (node (lf 83572548509830) (lf 1105984) (lf 83572548509830) (lf 83572548509830)) (node (lf 1351139265060618252) (lf 117653516058682) (lf 1351139265060618252) (lf 1351139265060618252)) (node (lf 6241820693) (lf 1117024657439916144) (lf 6241820693) (lf 6241820693)) (node (lf 8523817079) (lf 7231979452087373643814) (lf 8523817079) (lf 8523817079))) (node (node (lf 1543675923) (lf 819738699360550936) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 1035940071326974016) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820701) (lf 6493992579054663139336) (lf 6241820701) (lf 6241820701)) (lf 3178773)) (node (node (lf 720660063086346376) (lf 136347495383068) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11953868503918561476612) (lf 131956025983066) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 128108474179749) (lf 8781442889593360089100) (lf 128108474179749) (lf 128108474179749)) (lf 3211591)) (node (node (lf 1008894837821472912) (lf 126452293746716) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 114912724082829) (lf 981901275455766612) (lf 114912724082829) (lf 114912724082829)) (node (lf 893029) (lf 8191246163922941165590) (lf 893029) (lf 893029)) (lf 3539315))))))
set_option maxRecDepth 524288 in
private def p32023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40fe07c903d8852033a4aac955067a25aa03bc17100ed1c163f28704a07718ec21f503986aa07c281bc0871f9540d63be86de9f6f01840448fb7203d40ce3fa90318ee21dbc1ad502f80da169c1dc502d9fd607da7d0c77f0f1320443c44781811e0a6c06743db81220f6a28cc6bf0a311bde0588fa102751bce05886f30dee203c40086df0f0201d400483a2a0570c3c1a943df81220f7a814c06d053a033a813cfcd03ed40860e08085204140961aa8982a04710a4299502182060bc47e55019a0320f7a80fc41100c20d8c1d2501d80c20e9280dc795087d406601480ce8dfb1bf4058501780c2058409d50158ba60f22802c53d2009404e3718798a0231bcc05847f9902e1fe4333500f863e0c5a806c53d0885402e31b82c89f2b192416346cf81621b3c0fb46cb803602c47ca86ca8e7f1eec39f4269811e09a2804c2a10c691dde40087768f0b1d8c3c250078c8a0b2237ac6f501613c5e0588f170879401605884431e2f3c5c37950038542192a800c03d00c2036c0cf80751fff1c0408e4f9d84223e727fec6e30dd93fee27784630a0a13627c1c06d1f053fe614f834e9fef3f847fac2551fe71cdc4054fe18cee3f827f8c2bb06b53fbe19c83569fdb20943abc8170ead3fae38587289fd31e743b186f09f7f022c0758fbe9fcf201c3b446d58daa1e727f2c6a31fc71af4402881710291cde3f987369f070a747c14fe18cfe1a8a3d6c8170f593f7e16083569ef31a1435147558eaa208c7bc48079012201a37dc6fb01611e7e40b879e9fbb0d5c36ec6dd0ea93f6e22586508d8b1a2428486c49fb307541a94fd7859e0d041974fd581d23e22410c82310421efa380c70110221b827e9c42b019d3f460738fb88e7702c47ca873a9f9f014403e472f90021cba7e6c7290dc720043714fcb80c602c47d081409f93208c3aa4fc781960d4a03cc04f00f11bae40886ea9df7199c35e8efb0fed3f167e086c49f8719dc3df8fc18d7a3bec4104fbf80ae02627dec8110e753eee0db81a10162025c379880f0dd13ee6045804d01313ede3c286d581621b5437e4fb58dee02c27d9c35f1f6302c41d286f71f5f20043c04fad885e14ca7d5c36309320eaa7d4c1031f3d3e9e0288f1c9f4b024421280ce9f473e840584f9f9f3e02c2385c8010e153e8638588010ded3e7e37c8f4302713e260458f888e0f203c38346c980c61b227c5c0b11f161b7a7cec2a900da0c0412147198fca1c627cdc1bf02713e6615483188e5b203c3964f9780d201da38ac8110e2909a610982688efb203c3be4f9590221bd27c9c72503e51b3e7c58724833302340cc46cd816e0b0a364c10301621bcc37a86f70d921b3436787250e2a1c2c0f9818f0a0a04ea398c105029d1c3638687e50e613e46383880f0dbd3e3e3938f3990221c02399c0911e711b4e36987329f1b20943ecc8170fb10676046810d03393e2e40786f29f13015404c4f87816e3e1605c83529f0708441214f8180da0aa410882449eff20a43f8c63f0db31b643f84f7d80a63c32773c08d03390d3633f8ee686970d34064834a8ea7032c1a746db8db61d4a7bdc21b043a19d27bcc76506b13dde0a48318835f062c0d747bf8cfe3d9a36bc8070dae1da41ab45418d7a15043df88149eeb1a5c19086aa9ee71db41ac4f71842e00da36ec6dd0ec93dbe1098f6d80ae08ba7b5c68b0d893da63b2874d90461d323dfc8170f7d3d9e35886c49ecb04bc2444d0d826e0bda3fdc7fb0ccd33be6898d0d065633ba3aec7b10f821d723d5c8230f553d8e3d5882310053d862e186a69ebf03d41614f5d8dae1d4417b4f5b854a09827acc2a304c53d5e1e9840488bb1ac4360863d1042208c3f5445388a602ec22e4f558d160cf417a4f53804200cc1ca4f51842609827a7c4a5093a045a7a6c06901e201da03ec06900f93c561b88f149e970244216837107bd3d2621981db094a14aa7a3c06f076a1a641d9407980d203bc0bc80789e8b1e0c7a1c7e50e193d061da85a38b32168c33a4f3f83a214ba063c0c1018e00da79ec6bd0f8e202440c4217842a085c33a44ad8d3212b4037842d07693cee037842d07653ce621783de9e6f03bc0e6817303f93cd6325865305423cce21b80ce9e6319a433784ae9e5f10a4796c1d10a553cae07781cd02e607fa794c0ef00d205ec03b47b3901e1eca103c16f020a04ca100c207016e0802793c5431e4b10a422d4f238b9e3c862e486930d553c7e03480f100f53c76034807a9e3703d41644f19887a1df478bc80f0f293c56048842d07ad12ce259866b09593c4e25784ad0d323c42782c09106d63c12788c4270a5b01bc1b483b48a5314b406585289e1f109c22d4f0d80d203cc03d4f0b83a2150c214852e9e1301a421383b49e0f01a407980789e0b0ff421283d69e07109c1d94f018d7a0d5c40a88170ecd3bfe116822b006d3bf627986b5078217cc26b86bd0f563bee41188129df30a9c1324ef78432098277ac6770d4615cc779c8050f8b205c3e24ef18d7a1d1c3f9881a9ddf19cc33581d303aa0c5a776c6b509e60f0426d4eeb89de1362774c6770cfe1ac42de86031dcf1a8c36188031dcb208c4104ee386461aaa0cbc115032d3b86235846d006d3b7e2fd82bf0c813b7635b82cf066e0cb276dcae5097a2ba276cca31097a28d276bc2bf0bf609f276ac23704a9) (ReplayFast.packedGroup 6 0x44960ea90e6a2471f743ff51219f921c7a88fc55d0b0544763c787aea2370224041911aa22b02240439114a23710ec1fb5119810a020c0f681b0a22f10a422880cea22b154c2ed511388c2136a7ecc2a51fb11c863c78720a223022420e87c0a21f022c07480cea21b0da41d9510b80b2026a884c3db07be0dac206510781ee41ba882c6eb0efd205e0318499102e3d140a051038ac61792880c041074a43fe81a8074a1fb0a7c7ca50fb809a026a26fc1d3021a06520cbc4df032d43e60898194a1ef03c487ac0531e3943ce0e282f1027143c62bf8396a1df11bc28d84e4a1db061c0a750eb820e43a60e58194a1330da42529098a1cf06540cc811509c9422607a9088a1cb03c403f46478c8e116a82cc56b20b1438e15090daa1c300cc084810b077616b62d485ad0ce9437e07a81fca1bb03240fe50db8c8e0b2286cc0f503fa032416150d786ea0dcc33a473b810e0a44195873aa1ab40541ca50d3884e0ed2868c467090d1b3606486cca19f05dc03f4f9581f23e52866c4330775432e20a87c0a19303ac7c450c780760fac862c0751ffb3ff404b5089839a4222861c1db029d43067b483569f271c1c7c950bf8aba160285ec04f1e3942ee1509006a08b01ac82250b985263ed285bc0cd08a942d614f81dd207d42ce0ee8f32a16314fc21e50af86be0e8a856c621019d42ae14f82c2a15304140ab505d83b201ac82e50a782a200cc1d950a583e6025c3758726a14740541cc50a1886e41ea799c2ad1e65427e2ae85eaa13b1c0c376509ba02610f284cc43307650476840811ca12f1b8c03a50958c6e1722849c04f00f942461f58096a11f013c828508d8a7e07ca845c42708a942260ba81fca10f3f244095085806a0e5a841c217045d3fae29d849503e63fac09d50818e0e1bfa83fc499028141f63e08f92a0371f0480d507b855a18ca83cc481023d41de2809016a0eb10d4296500d81ba4032839c0511f2d41c61af83a4a0df150c101506d820a053a835c5f70fc141a63ca843ca0cf12441d9506586d20e5a820c0ed0806026a810c57f203b0da41cc50178d7a1dbc1ac501586de0db433a501183861f02806c63b082e10fa800c1cf03f93f5e0bc8fc5809e3e5a7e1c1591f9d3eee18d81509f3705847cd4fb781da026218dc69d06290c4e189866d06351b260e186c89f571ac47e24f6b81aa3eea7a0c06f1e813bae20c8fb6895b12b4257482381be10f240fc4152019207604490148a33108c28c481b852a408240bc41b1f552056080900090231ac47e1434d8d620d32407cedb15e501ee037807a901301bc82048018372405a3fdc41320391fce35b8fd68fd31ac47b5407580c201d22ecc6b30bb1176e35985da8baf1acc2eb45d58d66175226bc6b509ad15d633c8574831f02140c74191810a06421d3c067074d0e9603383a4878b02241e243a380ce0e8a1d5c06707550ea603383a88473019411c414180c6050209dc063027504f6031813c827f018c09f413980c604e21e1c08907850f1e04483c6812f020c04b44838cf6120a12ec08704b90f2604483c88d4719dc35146c18d621b02196c6b70659136e35a84da89b31ad426c47e78d6a3baa199c6b706650cc635b8330865f1adc19746c38d621b0a363c6b10d8d15de33c85768ae319e42b845738cf215ca03bc06b00ed1f9640487fa8fa320243e8475190121d4239ac8090e691f1e40487c68fc3205c40a4743902e1d0a3d2c8010f491c0e40087028f83203c8084787901e1f823b8c80f0f0d1dbe3b8876e8ebf1dc43af474b8ee21d2a39cc7710e711ec63e087b08f231f043c847238f821c8a3eec7f30fb91f4e3f987d28f1f1fcc3c747c98fe61f22368c8230da11f5e41187d68f9b208c3e647638ec61fa23dec7630f791ea63b187a88f3b1d8c3ce477b8ec61dea3ddc7bb0fcd1ee63f287b88f4f1f943d3472b8fca1caa3bac8110ee91af640f86bc9033207435e4815902a1af2409c8130d791ffe40d86bc8ffb206435e46678ffe199a3fbc7fd0ccd1b463fb866680371b4400d43478656070414883469f37040c0318f9a831b06dc0c6506381ce01347cb502f884e40ba7fdc6b51ff51b1635886c4a0c31a543554f59811e3d627adc08f1eb53d460478f509e0701bc7814f0f81e63c3a793c0f71e4d0f5e04883d6813f022c04f424380da090a1ecc09107b10f7604883dc849701b4125424780da091a122c06d04890926036824884c3023c1304263811e098a132c08f04c93bde0478ef684cf023c13343b580de0ed20a7c06b029d0556035815482af01ac0ab407f80d201fa04dc08b01350276045809c82a701ac0a9415180d605420cbc08d032d06560468194833702340cd43b780de0eda1dcc06f07710ece03783b29ec31a4c7b04f3b86e23cea78fc0511e3d417e0798fa6a0bb0ab47e9505b80d607340ba814e8e630734035816f0e6106360428101033e063282cc569006d1d1e3f98746a0af07340fe40998116026282ac17700f9414e34a86a6a0a3056403e4f2f8a863cba827c057209b022c0748098877701bc1dd504b83a214ca3b0c7bb0ec11e363b1878c9e9b01447a64077809e01da389c80f0e254126019839aa08f02340eb903ea08b07340674f07842208ba39dc73b04b93be60478ef88df3014c78340b18df202c2821c0511e51410607c8427019d)) (q (ReplayFast.packedGroup 6 0x10c9444cf3849a33ca950c2c103ed4a7e0dc80e10ded4a761778fd8a5373d141d5529988f219d294bc1c7252b126409d529387fa3c14948d15f07294a3e0d380d5012d4a3602181a5023d4a2e3818716a513069c85252878cd6122284ec04301aa4272942c581250719bc24644b58d3212d2940cd2b24ff094469744418daa110293ec25b1db949ee38887bd0a2d49e612c8edc904320847f05277818a02d416452758bc2098a939c2db0ce949c63c18faf1e863ed4007813aa4df154c2f88572a4db156c2c1526b8cde19a4258524ba4963422934c55b0b0d499e2708ee69ed702147b545bb8aa215c22dbc5bb0cd216da84ec1a72139499633f86c0a4c70f4c2f251c785e20a547d14ced86721efa668c363078533160df91c69987330c6698cbf03423342661ccc3198a06946764cc3834e067c661509d812e427408f5261808201d41c087750dc1497e2ff91e8a20b441404b52478d2e0c84923525d85820d6a880c35f2201496e0b18ce4a4b3056c6725257a4ae05840b38d9ea4af36e40ae8de4a4ab08e43868140a4a70314061806d00d60d3c1895251867a1fa4927c357249b1dbc415524b849a34426d2c16102ce369286dc0c5016a436a924c251049e3942923c06d00d60b4418c52458ab616e2921c6e50f060e8c0048074a48317842f185b2a47f01a478e807f003e07e406749d793ae12f44f4523d80a601f2014c025005200bc01a8ee1091548ee3bb878a818f031c1da5239886a0ed291bc5a7239d40ae154902aa46b02ec05c8634a4671004918c36b07ad48be08081a5031d48b614680d71f6948ae7bd8242a45313540c85227837e040c0a0522588e2488e1bc8674a44305bc0a8521f89c23c5290ec28f0471486e08884a102ad48660e28140a42f19d490ac4310bba0de41ec4bfb89be12ba3eec7dd09e213d44e747dd97f613fc4f147af8fba1eba909c151063948460368245005a033a907c8050f8a15c2906c60107e9482e23392098d3a19d2903c6970b921a9a902c5530ae1480e234854309ce43ac8af5201839e465a7c6c5d51f1a1b028b9c55d213e45cc2f251ff87a6102a8b3c5830b02017c8b351fd8ffe1e3c1fd51fb8d3a12aa824c021209147e62ff822905760a0a8fbc33d06b147d602c809ea3e7399473a85d31cf947c63e387eea3df08dc73d51ed9d2236241368ea0a3d7024404584089adf09dc6b751e9845215da8f3c6930d5122ee30088ba9b77180c3614dad8c3e19326adcdb91b5a068469848b98a0213d445c4d439ab636ec1958d42a3cb36c40d08d28a3c719dc1a0834c9a87022c0468d431b753f96138826b1af1394e6b0826d1ca5381e048808b089610226dac6771fc936ae2a985729ab7023c6d58d5b034206946da4d5b9b56022c0478d2d033e356a45dc091011e17d42ff88ba9bb70f0426b4d99812202346cc4d0d8d2234326ccc46909d5350e70382f11b32376c0d38d42a3c304d417b51238b8a1a9a2cbc5970ce9381e045808d1c0a36a40d38d4e8eb71f743ad47f18fe21ffa3e4c7ff0f9215c26d5c08b011e02346a88e07034e36aa7aed1230bad22f67e086c2917722f484f88ba91c717d42fd88e29b77022c0468d559aaa476c6dd81a51abd1d3e3ab874e9c173d744134d559aaa382a8efc6db1019421e0c59087065d47763e287e10cc215ca6d7c80d0d4535566d781a71aa9476e0cf81a11a65476615182190489475e14e91cea3ab1ac42fa86110fc220948de51d3843e088433a51d1810e0a1c37d51cf842209128e6c531016e11621b6c36d08ce0e528e5c41d06c6163c1d551c98b1e0ea28e3c1030ded47168bc83dea387022420d87c0a383059409f51bf8a72145a8dec6870d8546ee07a91b9839e033a8dbc649058946d607a91b383a2033a8d8c435077146be324842708ad46b614d8f50a35713c478048219042200a8d4c5771de73bcc351519d80d646728d3c3e507c634d28d2c2bf1e01468e31f86d9101543fe87f83a2a3430594691519f899e1ea4373519d80de12ca17dc0f701d234ea179c2f30cbe0bea8cdc03b07ca025a8ccc4d5078541e60249078a32f023c15280cea32b179c7a551938902132a380c4810e0201d28c8c0ff02063492380c701023d1bde03186f6a31f017c01b518d8d3619d28c5c0bb017218c28c4c0cd0176461e12280231e3946160e9810d02ad460e21983b8a2e310b48b84fa383723e8c09f5181853a0b1a390c501012a0fec39081b2859703ac04d42c5859602e4162517f846e39ba8bec5510ae545ee34b85c50d5145e623784e6a2ef181c361517588d2121a8b9c2a71ea145c61b883b4a2df0b9c355516d8f8e1f6a1cec69522c10e4e1c98025073945ae076809aa2d30164200916786d60e528b2c6a722c719a42c15161864a1aaa8afc469091144562f89114a2bb11a4246515b86720cc28acc69d062d455e233848aa2ab19bc2c1858100be0db41ca515388ce12228a8c38d091d453e16882eca29b1f5c3a0514b871a161a8a4c1070329451e225854ca28b1a740a48316a28715742f2514187a6139289fc69d029212ba89ec0b7032944ee2b08036a27317d42ed5137854a0d3a89ac7750f2d0fde21d85f907ed44ce2b0855f006d446627d9118a26311a4272512f83aa0652889c4f1222544b67f38358a257112c2a25129857e09fa893c37b0809) (ReplayFast.packedGroup 6 0x4f9e15f87f08f571eac26c53e58c0e4caa356c3230d594f8e3438b6ca7c30afc31f53df857649429eec7e1104a1b029edc6b10d6631f29ecc42f07b14f5e40587d30b254f5610993bca7a7156c2c253d183de0d6a9e7c023006a0e529e6c49f0ce946362ad918c98b31acc62c44c5926e13145c653cb857a09f29e4c7311e254c8e15d8356a60f4f24983932316c54f265ac8b8d09722da29e3c3b30b6d29be33f86850d0229ba9e2c5550c0a175a9e1c4c9097a24a29e0c92d09822da2765c0bb0a55390e7218ecb0a7e3912721c53b0a72390a9dfc56104454cd699a840aa77b0a6c13153bb823e4ee67c781f29ddb204c3d58eeca76f0dac1ec4be78bea18045f34be38bea2f8a7d4c0631f514e8e2fa93a2a76b17d43008be4a767170435653b1a49e1b0a9d7d1a31fc14eb62dc85b5275710d41d953a98a1a1b0262cc6b10d6a31629d3c7e10ece0d6a9d2c3790b014e8e2fd8c7897c717ec3008be2a74313ec27c89ba98d717ec2ff8c6aa73f17fc4fa539d85763fda9cdc33d0d894e6634d85670ce930ae286850718554e5e9cb8c4b09ea27c29cbc4ef09f627929c9c66f0cd64e4a9cac98909de262a9c9c23f0b794e461bd8ef2a71f11a4243915f06d601741cb538d8ab616fc2c04be18cfe1a045f0538b8d3219d27b9c7231ee52f565ea89bf09f227c25eac50109f62f529c4d38909f213ec4db5389979e14044f4538788d2017c02d848c97ef0aec78049c797ee13bc27a89c697ef2fdc27d89c48daf1b5c35153858c060ac43284ef38be23bcc90253838bfe1f824eec4ff09e213dc4ee5379884a4de29c0c7c70ed14dfe02f8398a6fb184434386c0a6f708a477a537988960f6a9bbc4c314c54dd61268d2aa6e713dc4b047cd8f9a200a9b8c5510d023bd289dc5890b060e3c89d5003a006194a9b7d24f265540268048652a6db130c4d0536b8d360c629b4c76f1fe1448e34a9122a3f711bc8fd5367889615229b2c5c30d514d8e225864aa6c307947f8535f8d021a8a9aad35507b14d7602b809ea4470ddc911535b8b8a192a613c4b90986309a9aac0cd01764d529acc64b0c9a0a749abc0f905852f662ff860117b14d56161934685033bc41405353812a0fe640c879107f12ec61ca8586936b26d45d889af09f2271a5d8c4fb0a022ec24dac4fd09ee13fc4da535180ae026a9a7c9d10a022eea57bcaf70a02261a9a6c1ed202d4d2e19e9016a693156c2df8582a68f10942188650a68b10941ec534386e210b41ec4c29897230a29a0c6b30aa617c499fcf3d0ae54cf61568650a5d74bac259533b8d2616f299cc18b13454cde344850d1f554cd61ef842508193d8e7b184da8ebb43ac2a343338eba0cca999c1d5069d4cae345833d0d851fe635985550d021fe4995533186f20dac2c05319a632209a997c4c317114cb62618b8a833b074c0ce53138d624c4a995c8050d45489691283dea64f17042ad9326a6531a1c30486c0a64f1a4c2d953258c0e18445ce5305898a4c12991c4bd16a94c862398674a63f3f9c35150a9a15206123f2c7e50fb6176a98ec33915a14c6e1d985bca5a74b4c5d15319900e3f8298bc60923794c560e580cea6271f844028fe09f47018c7d153118bee1af2987c4c3172d4c3633f8ef4a6170a9c326530983da2cf2983c4c3096e2dca982c4b712514c0e0e58202a60317bc2f889f69fdb3fb436152e38bde17c460750f180be43c2876c1db21d93fae0de8fea8e77070439d52e180924b8a944c0df2599490e06a9288a47f037c9214fe581de48fa729cfe51ca548b6041922ca39b10a48e647218c021c828dfc415237d205e0e38816a1c310d48704eeb81be3baa799c08b1e654a36080928ca453070c91451c988424722848c0d9212146be07c91aea3770a7c8dd511b8bf2446a863c0d9218d207e071881e903b107440e45198392146240ac16710290d3633b834c8437086c97052c780be4b1a95dc41125754ace0eb92b2a5ff075c933528f80864a3a910c1cd24414bf60ec902aa30303c48c052fb867a1fa2883c1d1220d4be6078807aa563166c95852f7854a3d420cbc1d7032d3bde1518ef6a5eb10dc15380cea5e7201c35152f18b821a9a977c21104854bb6778827ea5d747ec39852e98e8609fa973c2290bfe45f2972c29d04914b8e24081208de71bcc001801321fd4b8617e8246a5bf08441234f919f2201d21d3c35f074d42a60aa90a9030d4b76076809ca5b710c415385e10c5d4876107921c936713c427f84fd13654b6634686830d1231da96bc0f901ea152a96ad2d3174218145d352d38c12181c5cd52d18d36156c2d952cf8d3a129418c51f1a3e218fa799c06901ce3cca966c53f08854b2e386813ea1f7039c87d52c9809e04140b88132a58f15fc962c213045d4b0e23484e6a583075c8a441af89ea06ba95fc567006d4af61b48f02a5770d841f183c2a573167c91c4f5984323d6295bc57f00be08ba95ac0ef00fd4ace21784e10a5d18b619286a887a315a41e885e48c5718ac066862ca56319a43378f7b255f0a7412252ad80b2026289ac3eb008e0364209835f226a42bc3bf8faf0eea1e641bf84c5087944d61f5804701b212ec25f837f226a10f2955c0531f2d4aa603f807d01764a9e01283b2a54b17f42b8520f8d02154490786a299c3093467052a382761c2479c8120a513))) (q (q (ReplayFast.packedGroup 6 0x36760b381611b39548e2ae85e6aa434934a4c551f8bc20f627fdc18b1ff50bd616782f49f9b036c0f88fcd00e954760ae815b19f55166167833705e94ebe2ad806f00da5162941d2830b0d4de615e85fb275d44269bc9108aa37474c13155198b5e51ca91fc413247d50460ad95188bab17c42ea49dd8be250424e3c9dd138d48162f892049e670774799511b89f2446a564c6b11591535e35894d6a44304149104ee38d2e3b8a84bc15f212d3de633b8f78a38f01948e34f9f80c63e7a364c0850d9149c60319270a5e31a4c9785519837252aa87fc04100e920060b0923f1e86200400b800521fd545e0428cc4aa2b01447b853838cf24e0a8eec67923b9544e27987fcaa232034a87c76f2645543602e8394a25b44b4351550b854246d2804d0090c954cbea1f851b265e2d7aa84c5070fd1541e06480cb0c6154162f38ef70b79540e045809108155406046809109d553fe0a5926aa9fb052c258949d095d53ee0a58318a9f3106c26a8cd0a8fb51dca3e54f7866e0d5aa7ac149227e19cc8ac41178cd619b408b54f38abe0e2c2c054f18b12160c2af8394a9df2bb43088aeea9db059c0ad8ce2a9d719c43348316a9d31c5437054378cfe50daa73c5030a8d23f619c88fc9d7b15748b38ebca9cb07741a7546d88d211b47734c4b83963b9a615cc2b28da312aa4dd49b167d538e737824f1a2552be2b094aea7db1a749f64c3da5b230f2a70c2111eed537e31194c90ca1537612d827ca9b72b8c25c8ae4a4b3146c8bc5257a4ae33dc92c8cd6a9b309ac1ab54d78d6e1acc56d4ac98d6a1adc56454d5871600a2554c6010bea2aa2a58c61f0bcd2c0630085f516014c8634c93209d7b525ca584d6f9d1635bc7254ebb9d663aec35f8ebca9a7394c7468d7104ee3932a5bc091296d534619c832ea99f10a429854cd816602fc161543d8b6e50f479d54cb85360992904c46f24114f1ea1e93c6a97b0334a5e54c985360a842f354c78aba4d2430f91ad0bcd531614d8260a7ef02dc9fb54c383a60542a60c05f0b0136b62df8daca97f520485554bd81760b0a848c047212152ee1098266a973074c086814ea86b07547734c23984650d462054b786d600daa5aca9309862a32a59c503104152c68a1855d28f652be0118035176152b609d800f0f8152ae07f813aa9530ddc1eb54a786320c540ec8150a7e75254a3e93f2a84b02dca1254a58c06179aa1bd2d9286d528e0a48f7722b252861548244a93f0ab431a549d88660ed2a4dcadf066e29daa4cc33906b1525e2ae91430bd6084ca3d549585a24822a49c3cf080952461ea91429f773eec189548f945e28d42618a3ea8df1a6ca3b8674a8bb5174a37548da8f219d2a45c3391419522619b8adaa78718041414d0f84ce51ec8a14d019a1e34029e0d3c32781521e15d827aa90b0aec12a5483822219d2a40c0b9016e0d3aa3fcc7d04b62b7aa3ec69d264151ee2f5862304c151e616982d5006d51de16b9476a0830164820546983b606123fcc6770ff1343ea348d0ea8ef0b6401b547588521152a39c2ab048951c6a38892709922d62a38c4c7098624b2a37ca87068228a2a36c509184513162628b62a8d72b643088ad4a8d3094c1268d06a8cf3454750946584a239eaa31c69d08e60b6433a54618a064992982cbad260a2d92363c6c7237a31542838c629eef1a747bb545f8ce60c52509c339067a284a9ffcaf315c6130c574530589862e3a4a3c3390659251619b89169287250c4a3850d1289492698293fe9a1f39a49248d0e8de7019c3794a2194fa0d04510545d867a0ce450c545b8212042c33a542b8cfe50aaa2cc5c10d2616e2a2bc1d10a6151560e7834ea8a708dc7aa5451821e12c239dc20f0e75513e19c9316a63313cc99b4c3d8d0230f2932d31924c9512ea258b64a89b2b8c48c84bb15c9512e5ba84bb12715126303845ca88f0a6c163544596c624dc25d8b728797102488483cb0e65510e19e834ca8832d7c2638932a87f2d7c25c8b6ea87b1a642da543b8962430c255543995ca287409b8918a86f1a1c61d45d58aa61752680cd011c8e0944728543587822f02a19c69b0b6950c635886b3183550be19e8356a85b0df45a84dab845236aa3d5c7ab10254bb69768282a8571a243458a5ca853493436154278f121e5aa12c0bb0a65508e41286c2a84311842318bf2a83f113422380ce97df12f45f74eed8d6613cc77652bf8d3219d42b2c565257d30b625c8c2ca83b1a149bd541b870e1232a0cc05f072e00d411744d98cca13629bdc5530be24deaa0bc7430ecd504e2ff9412a23b3fa421e46d7857e1b5a76ac7cb0e723b521fad11d07e95056214852aa6df0cf4303936ea3e302c43dc85129b5717c416091f11b55504e33c91a4a033024480c53658d2e0c849b24c6b8bea31aa4a1c5070a12250aa08c5530bad3cf63598f3d24094bb63a587caa0670afc9764641a0661902a07c2bf1dbe4fe69fc8356a81b15543478605281708dc2c95409885e14aa3d7c7af0ba9501e01a8478a80b14e41fa4bd98bea2f62a01d0d707754d0633c9340a8030aac91553ff96aa12fc49353fd96d212ec49653fb817614c29fcc6d90ed54fde0658454a7eb0aec76a53f388e23bfa9f8c1ef26d34da435e43db885e0f6a9f7c2bd0c7d4fb62388674a7d7181c9d75127877a449a9f4cf390efd) (ReplayFast.packedGroup 6 0x1b1e361867f0d8d354e6a98d5a95034c745994a1594d62cd419b8ad2928b251451283411501251619e83391429248e24e84a31ef5241e47e8945124523f647e890699ef33dc0b28de49bdb5174a4d4d9b82ca05ac0b68d9a9a9337b4138826b1a9137b66a2826d1bd957e62548674abef51dc8ac55f5828e060a6dccd552bea354c6dc55f586aa354c6e44dd9abea37641f38d3aabeb0fac1f18d38abe7058409f5519886a54642d78035077557c60dc8497027d4b3620992ccabdf03fc7cf55ed87c655442e987970f120f12aa8c3e32aa157ae06f8443202601d27f4cfe9087d552630f9548abd31bdc93895e7802e0e8a6b6ce591cf6093c68a4ccd83f2151a47fcd6d199923f647e88fea677158c99d55e58d0e50a225dc99d0976266aaf1c481124d522e19e948a9637296455d83371621297e5608a5f066e2c6aaf0d4c90c461932aefc6b10d6e2a7a8fcc1ab23f1540ea818b470a022682a81c4fb09f226629f1c68927c51ab634b86aca3cb459c1c94bb589fe14045da4eed867256aa703c5f31dd935ce2fa88aa919f119c9c5485189a2233c27988509aa31dbc7f74889844a221618f914e90e70afc7ee486b9096222c444888510d6096c048808b011e023404a8d731aa20f040c58872919f13ec27a88b91c0e233a70bc38d2a05380e015801f026536c612d88788f5f04bc8a944d7878217cc3d784d69b4f062c70b4d598cda19c42d94d578bf6469267fd1e51b4d332e6ab8e03034a36c2664c1a51ab1331e6648cff198e09ac6654cff84da09c467f54d38116023ca6955dd8166007c78e4d0b834207ca67ec7852b1d33266648cfd04ee342aaedc0bf017a0d3aaecd17121a61022559c6b30be614043f04977956625dc27b8970956713ec27f8ab2a9db00cc23a8b0789d653b42724987960e13ec4c355d793a213dc4f855d589f613dc4e45395a72a13d42788970a72b25d427f8ab095874e5456184fb12e94e5627a84ef12ed31364f384fb18992c769ca84fb09ea2c72ae9c4f90a0225daae8c08f0122427aa14c339285252623f8c6770fe1573e27d87e0a0f710c483d55cd81fe04f28d4c5f723511f5636d87d4ab971df43d15035a06a54a2ae4c6eb251d490e0de9242ab8f1df43b955c58806442a882c0d92a520f9488255c38dd6025aae0c1c5295556fe06f90feab7b07e429185469e7b17c479e512d8d0a44b2addcb85261e2d6aadcd50b0c9554960249524ab6f1a6c18e55b58d161ac41a088bcab67158c2f3540b8d1e502aad8d55325ca19328bdc32122f537e673d8df905e23ad2ad7d2f30eb156b608392feab571adc7805451a8a250eaad4c22924dd0dde1bb84dd07bd569e23484892b4b13ac96084e4a10b008c84255a380aa027aad0c38d090d51f6a3e8036aa1710dca8553b986821a1417a91df1fc1492e21b842f2205392623794a885eb08dc17a4d039c92492c6814e499c9209441278e549c9339241298e6c9bbf14f40fa419780c2037414380b0824711ec0d385350086048c0ef81190a6a4ee406a8043034e4eec8a9854d22be151c0cb84290a66076c0ee8ddea77703fc0dc93ba824703540dd812303e54ee60d380d5251a06dc9dc523b86c20f1491d8380ab3f015c8b5559d8cfe3bcaac9d15300ba121aa58c341059e0cb26edc4631bb538262b194b09aa7564c7048d52ab37191496d5599820e042c273559788961012acac61f2205564e0d38d529a9f069c0cf8d4ea8bf19aca2f4e11810e02147085591892e5042ac7c1bb01c61bf2ac6c68f046e5162ac5c42707713f7676e83371fb93b4e92691f69da3151407b85469d0f19ec27f87e09b673a1c768858f1da535766ae8d2a9b533c0c0128f1c9abb36a40d08db29aa735740cf8d529c13069470455898ba622aa6b6c2511ad9561e01f8074a4b705b492d4ce382da058c6714cdf82da058c66f5585849209141838f7aab0700bc1cb5581820604eaabfd1d304c155f621784e12461048e3948703024555ee2179230aaf308642d08244aaef144c07e84d11dcd0dbe1b78396832f151c0cb8488aaeb166c33a557385e204faab8c72b03ed55be24b84caaadb00ec03a556b8d0a1a0c51855698222055a9dbc425276d559e167832ea9db075c0ca4d9d83b6055266acd9d29da3352ab2c93d178204dc525502d837240b409c55639efa15323bdc77b0de15586079807ea11b038c846555f8ab617042c1555d84320a8c12154c3821a530aaa6c42d06e20eea927d3170582493a2c2d54d09d6139c2c2955b86d64f62aacc4230c39555e1e984eaaaab04140a9555385560922aa8c411087d538619086970d51528e18f82d129c2528aaa7c6810c221b02aa6c66f09ce13ac1bc93d8aa9710bc1eb47b58a26063c38a87b4aa93158c2da5547a68e18842f255458c42179aaa1c33504620c52aa0c4f50fc154fe33b8501262554f63039378aa77017ca5b54a3863e528aa9cc4d51c1d382e3458e0b0fd140ee072903a80970d84025801aaa6f3dec12355358b4e14b2a74c03d0202067c06d818f29d201d2a99c21b0776500c01a8307048d54c60e38495295554be20f90aeaa5b104c24b90aea07b03cc03481dd207954ae077854caa5310641b183a2a18b04040db818e84cb0f9c862422184ca098411085e4aa4f043497f4701807a1c0283fc1c720fd54961af848106fd)) (q (ReplayFast.packedGroup 6 0x8446948253058634bab23cfa31a4d591669b84990b1606d4177813f0e221e14a99563b9a52094c69f963b1a5d590eb1e8cbf02b202dc03f56418f721e0ab1fc15900fd58f68d0816d039a349aa99c49907514ade1648d2e9f4734fc65f80db1a6606d406480611f460bbc977955d049234a469685a70b4234dc6a084212c3e1b8cac34fa39a7e32fc06d8d330196032495b8d2904a634bc698963b1a820a64b1c8d370b4e09148ec95331a5a124449180871a7a108c7d1563b816e42eab1cc1b505321084b1b84991a7a075c6929191010a3e7ab1bd2711f46021cb1ac0131a5a0eac2c591d8a56f34fc65f80db0192084491b91cf1a6e162c2d08d410842440495b8d34ac670bbc12156319a7603e41298d2eac5f10d41dd562d83b2055ab00c28b053234bc6a080f9085640a2997c0f520894a6e2088361078940f615480f30f0e349c0dc95dd1efa3c7481e8d35004634f41af82450932162c94d813ea3a3162c9978d3b054634b4043829d1a5e0aac6a08063050a033405c91d12c3e1f043dd8faf0e4a58b430d861d0c6e174c69f8d390b4e34dc1d5835f2c02115ab16c0cd01921afc69e85310a6a150c693835502c607da997c2a31a5a021c14e8d2f055635040318285019a032407284170c761bf437a87630e2a186430d85d30d7e34e469e853309a21384692919124ab0cac0c84015838a018c17880111f6a3f2c397801504710046007801124a9489e142829d053e34ac699820f05e208e438692268c2b350405c84170842108c20e8d3b1a6e34f469c95b31e96454c28d8f251ec24c1430a932f174955ce07e8194a907168469f531d821e520a965c0f91a7610442098415082e34e469b8d3d1a820dc425293aaa43f104420984151a7234dc69e89232a99401620a9004a1fb34c47ce8d289e134c747844f178922348c0dc817b9efa34d40798f1d1f4e01446948d37049a356c6978d3f0f0643f47a195731a6501460288d29049a34bca4d8d231a6203c403f817b1a4e06e40ac8d3f0416019401292b91a820a5c78b8d3b21fa434c7818d330b16124417892cb04713c5e69181b900fe05640718f170a7e105c69c8f3b085a45c424886992a2e3494a56843d07c2487c72484aea95b1e643ca870b29593c5e208808901c643d403f8f1d234e009495c8d412c5634ac03282971a6205dc691853f03723c5ab15c5a723120ed2b14c06901e2033ab13cd272c2e0564030807101a2061c18283031a5634cc14a81bb0f82000caf58637058914ae07c8d3b01ea349c06880bb016e34d48d390ff0dbe1b9c3b8879d257610f426885350a7a14ac69e562583760a2c3e05623832a3492b0fc08705223ed2b0bd6172c3e58860ba8d30ac2f05ccb1096171a7558860a48413082234dc79d8d38ac3f0524207818706120bfcb0b8d3b1a7e104c20b8d371a82167ca015617ac2e03e40798d2f197e061cb0ec3052c3709446955617829205140358de5197e061c182830905fe34acb0b8d372c33435c7815617881e10642108d391a82024406782a124fd58561b88f02ac23093cb07cd31060a34aa8c7d015231d462e69883051a45401e071836300ce10440448069200e34bcabc960f0f161e647da81bb037a06e40db8d331a7a348c69292cd011a104431b863b1a8242cc8c585d1079213440ce500781c60d8c208806901e243dc8d396111a7a401c0dd81b9036e34cc6918d25011a42cc8588d410f323ebca9483a50922163c8c2830f1a55401e87b8d3501e2038c1b180670822022480383a51f5e1e647da9551050a402a803d0f7234e03c4071836300ce104404490b10f2e1e543c487c1078a0a1430990071a81584e0ed8150ac2343dc8d380e3082214f421e87991f5e124ca94560f9f5e54a4248960f037206dc6918d251bca530ab07d57900ce022420880e30f821e541b18faf074a162c071841121624b348d386370c7643d46a0960d817202ec3195579850a0a1c144828d1a5a34acabc8d40ac1703bc1298cbeac07107cb018d3ca0571afc8df47e3997e1e1e077807f02f634c21fcd02b1a56084407287870f2a1f8c7d787bb0842019c22183f90b1647648e78d2d0552474469981c51a46091c285c3051a610fe621087fb203e0ea41fc8d390a16406c69e4377885e0ddab04c3011a61581e1778d2d1fb23492b02c24d04a234a465f9043a056417c69d502b8b1e1084072863b04a232fc69890431a4e4b343cc8faf074a0ea41b183f9092634e48158d3ca76f0ff49db56038832104c69c8d3b012240f2b00c3fd1a6957fe2708f4aa25f043489752fd894a3cea815c1b9036e3494a938d22a037104c81587e30f0e3ebc3ca83a520760d741af83e1203634d2815c28d0c76039420986190ba240ac1d28faf0f32110c29a92b31a4a07040df8d3325fa348a815c1b506ba1ccc2708d25038206fc699902b1a45406e69f957b09c2349487881c1037e34a46998d2326ea0c3c82d8d3087f30d7c69a801306ba34fc146863b01ca104c03386fd20361e743b183e108860fe430c858b0b1e34ac8788d2904d657f68ec8d2c9907094c69443f989f20d8c1af8c83190a17cc1fc505babfa349c82d810d1a4a0704afd55fd837657ee1a58d32a1134224693549b81e251766f2807ea63b00947864de582ee34c26adc58f06be10841d545978b3a165a262d4710989) (ReplayFast.packedGroup 6 0x4e4e16b9393273155de20b8421083a34ec69b8d3901222022a8ccd2f055634fc2d09423a39e320a9bac1c500c608d40b09423286a1b7c371877d0e0e57cc09c8491001e005c9ba8d412a3234dc20987fb2c3e162cafe5435846a01d2a11c1c500c608d40018009000a00fc09c8d290e221c2c8eb87850b161fec69b85af1a824dd620b82991f69422669981c51a4606ec84452b7886a029c1509629003e4be2662c49502c6019404481bd082a14fc11a80a705121bf466286f70f7a55dc692518189221344289417b81f201fc05380692bba3f4c6a08f1d230234ac0bd80511a6d05ee3c38d2702b23c5c69e81bd2936348c24c817aa30319248c04fd385423f4a8e3c24d20be34a284dd09b1a5640b48c8d6051a5d426e020835f0842162c1d287850dce3ebc033909b1a5e037412980751a5246847ce83051a66557482d90f3ac3e34b284dc29d20cf3e5469f503d81b605b403a502d8c060e7c8db85b69e2f34fc0798429088a34dc3c38d2700d2029c78b8d2f2bba033c81490b5054234ac6998d410376526c691849702f53c5e7be905f01e610a42228d3700d2029c69a835f1e2e34e404880cf1a6255e43c38d2701c234a48678d230372125c7c884211a820aac9ba4f91a4e20e8a78bc4451a6e55e43c38d2701c203cc04484191a62433c69181b9092e57a2222c445004a34fc7868c85804a4be469795790f0e349c07083711a7202241b48d35006634ec2038dd9082214fc21e88930f2e1e543c487c12c4a4aec0db8d3309a250d46924445a93a11143f8cd2b0fc7169c69f4599814e0a1414687f0888b10cc1d984a51a461274248949d0b1601a405387e31a76111411a8d3f0b32167c6a082972a2e00546928d3300a2023478e946f1f091fc6b148d2e888b1f8c69d841708891f8e21983b3094a06d4222c1471a810926369921c836b1e1c78b8d26828f4ae469f40a7849234acaf88d3b014e105469e81dd1a66076c69182f103a2349c0eb91910fe234dc2088d3906e2105c6a082350a7e058c879902d0e22419c3ce8637088a0f849a18f150c3e149cb1740a7abe234ec11a82491a5606d464281470fc6349c0538f911a6607640ea81dd1a46464469e853d02c612547f586f702760a5c388879d0f521ef440f843d099e132c8df85f91d0e19fca114f91abe234ec11a81471f2232fc05387e31a4e09246958065036a0a54058872b207a348c0ed8d3d0a7a401431b90672c8607da833c0b701920d5495b503d849234acaf88d3b046a0a543f88d37002a124481e40a7abe234ec11a87f11a6e092469580cb011202140538d391a4a0dc40e981d51a4634cc83380149f231f8c69395f11a7608d41248d2b21360214001800f1a4a074c0ea8d231a6605847c890f2a13734fc3f18d272be234ec11a87f11a6e092469580cb238e35042cf852d1a6a584414a828f051234cc6968d2f03ba591cacd8d3d21fe376429e909aac23032c3f88d37238e35042cf852d1a6a57c469d8235049234ac03281b51f6a1b8cb1e90fea38f57c469d82350fe234dc1248d2b00ca06d4065963d052e3ed4371824f21fe01d46948d3500720da42bf83b322a640723f1d5f11a7608d41248d2b036a1e1c0e681cb039e32fc6918d25232234cc042829505e258f47cf423581be038c3f141478b1608d465f87871a4e1fc469b95f11a76092469580cb016e0ed41dc9171004a0da41b984911a72101c7cb8089234e05640a38d23238e34cc0ea81dd1a4a13b469e84d5168908d62c587f11a6e032c11a83b506d2584469a4235849208d46955611ac7a09246958065036a43fc36f82370e0e1f04042800f1a4a04e40e98d22a52b01d400483a48fe357c469d87f11a46073469381db1a7a14f42a59643092624b40a38b688fe357c469d8413049234ac24b87f11a4e1e1c0e581cf197e349469980df10351fc624b95f11a76104c1248d2b00ca06d464280e30a7e058c94a87110e161e143ce87a90746472421e92cd0996133c00985f909fa3ed414487f0abe3584469f529582c6092469595f1252a5912b08c2491a56592465f905f1a5203241269610ac9703247ca5649849234ac69f80c904a25842b23c1cf03b2349c0b08d22ac8b0bc4699563ba4ea34e2b1cc0e101ba1f8e3f18d26a52b06d40ec81d503ba348c8c892951a794a9eb048d32a317169c1225187a35a34b281ec0cb016e4a9c78e4249816e032481e8d23230e09248c582430046487e6f28f96a31740f48c55187a07a348c05b80c902b258f465f8f970046142c121503da30e40f465f963d0491461e05b80c90486008c8c381591f2e58f465f51878192090c01180b71e3a092281ed1870b1602dc69f85a10b4e350469b963f084202dc87a8d3505de1e1c69380c9243e34ec81e8d332c720384b08cf951a5d487e210835f01c658e41d28d330f0607540ee8f43232241fc69e5187816e03248c34fa388423502124c1b5019232fc69f9645239e09148ec82491a5258ec69682ef04a658446a08087052634bc6918d3106023e547d18d3b1a4e487c06f81cb23223e7ab22cd3f197e01840da80b70192162c2d085a71a8234dc21096451a4607640e981db039a34cc6928d3d1a4e0a6435f808501b61bec3dd861b0c6e0af495b56459a7e16846a085a71a6e1084b2496451a7a07740e89646ac9332fc05b80c90486)))) (q (q (q (ReplayFast.packedGroup 6 0x4f47868cbe827b04f46978033076a09443f8413d800e34ec01983b50766009c01580a70daa03e44048fd30f021852003c033076a162c1d980651a463d6c11a85ab1a7a1cf465f873b027a4684697870f1e860d4c36986e51a5601d400382388e7b1e1c22281631a4d1cee01983b300ca04f47a191a10dca1c6cb0d45ab846a00cc1da858b076611cc24880651a463d6c07e81c7082a3f2c04280111a4a34ac08985aa8e3758e487f8d352a6a34fa1a9c031014e1b5414e8352827b019469180fd0922468409e46d580ca348c07e80330daa0a7414f829b1a5634cc69683b3076a12442c592190e1b1c3490e46d580ca348c7ad80fd0066009c01580a7019e58a406880f5197e349c0b081b91f3e02146928113022a3d0469f4353aaee35042d78244868f0a74018963282ab3f2c03dc2ef048d01ce38d876105e20aec1a340658042055405c80651a820a8469782ab1a56094490f8cbe80cb0d4c0aa810d1a4a0214088810f1eb601ec697829d0daa01cc69f80650b4634da032cd2b00ca108437a8235205a34ea039c6d502aa01ec697829d1a5601940868d25053e34cc14d8d2d06560d4c0428f5b1e9e1bd439d8d370b1e526c6988cbf01b601cc693817512251cee0aa80cd00660ed236ac10d1a4a055403d8d2f053e34cc14d8d2d06560a74695820f06a603347ad80fd00663ef438a825d032217442e984d107be34e203dc07b1a5600c408781111a7e34c418282470b4a55d203dc155017200841289605197e01ec69b45b1849a410c694435382aa03340868d25004e00ac0db81c11a4e34cc3c391bb05524a0465f415582aa34cc05383530b5b0c0c69845198606416a227d00b0c3105562d88d2b00ca043469280851eb603f401881c102aa082c2d68719089e103c21a843708621bf469b8d3d1a721e3426a922906c60cac28c83c8889f0554088810f089e165c69f444f8056009c05380cf0b5a1c640aa820b021a34940e085b11a56044408780fd006600c422790cd0daa34e439d82630e6634b426892548dab00cc0aa90cd0e7a34dc105810d1a4a02147ad81c10b6234ac032810f022200ac01380a7019e113c37e878d06c618d403280a70ba20f2426891bf0cea177c36a51bf894e14ca866c1550416043469280851eb607042d88d2b00ca00cc08781110056009c05380cf089e1bf43c685ad0e3203f40188d3d219a34e426a9229065634b413185df0ba219d41e483631a6e12a4b1750cd9a4a1cec27383de8e7701942e885e10dab1cec696444f889e34f420f841b1a6e34e4b1786d52bf1113e053873d1a6e104c69d844f083234e2227c633089e114490a8675094e14c239ec4a52c5d16b60aa820b021a34940e085b11a5601940428111021e3d6c01980b10e7a34f48668413082234dc69c84a50b5a5532866c033021e04440aa810d1a4a07040428f5b0b6234ac032820b016200ac01380a7081e033c39e8d3d1a7640fc07990059a5e1eee1288cbe8e7b107c69b85ad2471082e013802b014e034411a80cf085634ea0aac10d1a4a16c469580270056029c6a0815501a208d40678d3b084e10a42128d371a7a34e426a8493041514662e882631a59082e8e596410a3105566a0810d1a4a07042d88d2b00ca02147ad90051e9e02c47da87b91f5e0554248820b239234da105c491021a34940e08033094a34f435f91bf21a634ea0aac10d1a4a02147ad81c10b6234ac0328f4f0df61eec3698033041634f40aa858f076e34da0aac6bf0b6234ac7ad8031014e55642e882631a5a4874177873d02a9082e7a78033219a34dc69885b11a56163c032810d1a4a02147ad81c11f6a1b8c7d7820b1b3a05640bb9295197d082e2d88d2b0b1e01940868d25010a3d6c0e086fb0da60bbc90e82391a5a082cb028d29235a34ba7a7c10f021a108c210841d1a7a34dc69c8f4f2a9940166a085b11a5601940868033014e471434c869b02aa1cf48028417084234ec7818d36a00b17442c58d411a4a07040428f5b0df602c43dd87190e56187435f8d3d249605640e080fd004e00ac05380cf0a6614c4268853503f60644693833903ed1cf60868d25038216c46958065010a3d6c07e80330062098c696820f06561cf412e8d310ba605dc69c8cbf200a02c438c8251032234bc26894bd07bd47166a0810d1a4a07042d88d2b00ca0214088810f1eb603f40198021006219d42b1855b04c634b4107832b0e7a09742e98d39200a02c438c8191045e13446948733045234f435f8ad2a00b043c08680330846105c2108d3d1a7634dc7a78f028e7b02147ad80fd0e7a3ef438c86f50322108420e84d11a6e3d2c69c45b18a1640122d5c5ab0b6219d2802c03104853d6e7ad82850062090c7ad90051a820a6495350059eb60a14018948304893d6e69582951a660a3c69680311eb51b5621885dd2389143e0e4905b060634ca10cd005124634f410e8219006a008c1da8d411a5a0a4c0438235017610b469c85ed0ba6143c78e8cbe8a1f14e420b8061171243bc96a8ba716fa110c28786d4a00b00d41db472d837a4012104c603041200d40188023014e162c2b3921b05de0b5c9cc869b047e12842da8d2b02a24be414b823902b232fc39686df1e0634ec11a90ff049e34d4694857f210a3cec204521b8062008c053815724361a6410b8f7b1a5234ac97c824f197d) (ReplayFast.packedGroup 6 0x470a0aac35503ed04f607c8fd2814332fc050813d21b634ba050c155014e0284150903e82ab001c016801f005e024469c8d3f083234dc2cf80c6827b01b4b0d40a1997e019669782512a3234aa00cd2ef1905001e053802b004e00cc0328d23000e34dc00c8d250142103c210841f0832104c6a08d3d1a7234ec27083d71e164acc693941f05560a840b18d2b1a5e3c5c3dd40a1803234940328d231eb603f4013802b014e04f469e8239014209246a08191086e033c0aa8d3b05f6411c0798d271a5e32fc0b0929e82ab09246a081551a5604f469e80270056082c69387872a164012105c0a1049235040c8813d1a7a082c11c80071a6e01946918f5b01fa00840dc880106221bda124c13d1a7a02841058239003234940038d3700ca348c7ad80fd0042009c01580a7049234bc8238d3b0496349c0dc8801197e58a4078842f1f2e34e40ac80890ded092e050813d1a7a009c1248d2f005652f48da4249800e34dc0aa8141ac0a34aa050c23902aa34ac0038d3700ca348c7ad80a1049635042c780151a660a7c8c840a1819a08e40aa8d2b027a34f40038d3700ca348c07e80a1046a58e469d8d2f0b560a8414d81411a8234b4387858f0491092e11c81551a5601946918f5b01fa0ab41538d331a5a071417890368473001c69b8065092e348a0aac0071a6e0194691849702aa01946918239053a34bcb1c82a91a66071400c8d25022a044c8e8869904950c460ac807d197d05560328d23000e34dc24b8239053a34bcb1c80651a460aa469981c5054634b40438f5b01fa00c40aa42398032349408a80330042009c01580310486091411c946e849719d411cc59b1a7d082e013802b014e034411a80cf085234ea09ec031027a34ac10582a92c6604f4695820b0552019469181c7000e34dc24c80191a4a04540898f5b01fa00c483f87110f0a08e47e580870112004c6968d390756162c7ac824b0bc60c4433a423980620d1a105c13d1a5600c4699820b047258e4697829d068f1f8c2c58244847334cc11c80071a6e03f40328d23041641fc38887850e1604f469581c709320064692811300c63d6c0188fcb2c3e004c69683ab0546162c0c8824b1a82456435f88ca8473001c69b80fd00ca348c105907f0e221e14385813d1a56071c24c80631eb608e47e5961f2c6908e600c8d25022a58e4697829d2b0a162c3f1420b827a34ac1a38d2f2c720bbc0328d23038e001c69b84990a06006469281150062091c12184b523a104f60328d23027a0bc41a98d32827b04f469780071a6e082c6a0858f0472019469181c709323d6c07e87e300223f2a1a9c13d1a5e001c69b820b1a82163c11c80a705de0d4211cc0071a6e019469180fd05360a7c6968d3305e21c3483f420b827a34bc0328d23038e001c69b84991eb603f405382a1041606447e582ef0da506460188087011258ec696413d80ca348c0e380071a6e12647ad80fd004258e41288cbf0322350409e90510ded04f6018813c8323001cb028d36827b021c0448d2d1a7201ce1539274803301cc00c8d4106a634ac0328d23037e02140038d371eb603f4013802b014e0a841058191019e58a407a80f9197e349c69d816108263e7c177813c832300646a080651a4606fc04280071a6e018c7ad840f086210dc37e8d391a7a1e141b18499074501ce69780651a460d4c695819105e234cc17780730e750646697807306a634ac0038d37032234cc11c96030f7508e669796390ec10646039963906a634ac0328d23000e34dc0c88497103506460038d37004e00ac053840f0826033c69d80f30f7501ceb1c80191a820d4c69580650312045c69181bf000e34dc07e80a7019a0ab41538d331a5a0bc419580730ec2064420f84d11a7a14cc23984b080330d4c69580651a46001c69b80190c2a34bcb1c85b1047232fc17886d51a65185600c80071a6e0d4c695858f00ca348c14d8d2d092e489a00cc0071a6e0d4c695858f00ca348c05380190c2a1f8c369c2f1069234ca30ac0651a460d4c695823905e234cc00c873a8473001c30a8d368033001c69b842106a634ac2c780651a4606fc04280631eb60bbc3f186fb0dfa1b4c3c2823900320e923f1c0071a6e019469180fd004e00ac05380d1046a033c69d8429084a34f440b8d3886a700c41a987e32c724abc69747e386a61f8c018807b0ec11f8e0038d37004e00ac053840f0842107c2098d411a7a34ec155903f019e03cca8c8cbe86a700c41a982a92c12090a1a9cd3f06a608d4b1c8d3b1a5e0a747ca43538b1634cc69f859b0b420d4c0038d371a82185621086148ec3001c69b861580ca348c04281bf01fa3d6c24b8fca86a7001c69b8d410842019469181bf010a018c7ad80fd006600c405382ef068e34bcb1c82432aba1bd437e80cd1a5a1c543c2832b032213442f383df1a720d8c91483ab1a7a1244299400780ca348c00383531a560bc46998615197e0bbc05386d506911cee05383488dab0a7c93f43538fc60d4a30ac61500ca00cc01084451e3a02ec1d98f4708e612ba30ac02120a116ae0328d23004e00ac05385aa86a700cc1a983b48b5742d407c8d3320520bc46954353800e0bbc0328d23006203341258d2b027b0bc4afd4007800e10cc69e80651a46103c0e384271a7608d407e8f5b085a34e404484951f95001e01080071a76)) (q (ReplayFast.packedGroup 6 0x10e400380a702a20194158962101f501960bd80651a56050600887ba80cb05ecb1c8011197e0184003806d00ca02fc14282ab05460aa46a08d2d1a66021c0a08d3b082e18ec0da8d3704a634fc694821107f208642c585a50c36186435f85d31a6234f469c820f20363ecc69a4219802232fc0bd963900ca0a141558d41054634b40a08d3b036a34dc1298d29082e021c1888d30836b050469d8065054634b41558d41019a05ecb1c8011197e34fca9a85a71a6a45c40da8d38828334fc0bd81411a6e169c81790d306ea086496f93ed043634c210cc011190632fa0a0c011197e086403282ab1a8205ec1298d29028234c210cc0650556350405f806d02f6169411e8011197e001c1298d291a62083c84d8d34841f0b748c7406580da05ecb1c8011197e0184053820f1a763e9469c8089043234dc20c836304a601946948d311a82473c7ce92ef060a0a342c58d331a4607147d842359f5e0e9210cc20f1a7601b40538427019e00bc69f85a721a5083e69f817b002232fc053820f1a6e104c10c858b0b4216942cd8d41051a18ec1298d291a620fe47ce92ef060a186c30c8d3305fa348c2e886bf0cea071469e8eeb1a7210bc26e9018843305ec0089423197d083e2d385e30b4e029c21a921082f7004465f8d2f1a7e092421f8d3b02f634ac14e85a70b6105ee21f8d3b1a5e092403780a70a1e05ec20b84111a8234e41508091019d05ee6978d3f02f642ec6a0417b9a5e05ec10c8d2d051e10fc69d8235002232fc0308599010e3ed4397921d05de1bf43de850f049201bc00380a7041e34e404880cf053e34cc1788d2302ae1244252902b1a79083e697817b043234b4147843f1a7608d40088cbf00c216640438fb50e5e487437d873f0dfa1d8c107844f0ba60a7c30e825d068234ca2cccd310da634ba287c2191a5a0a3c0088cbf1a6210fc69d82351a5e09240bd8061019a103c219842d086a34f469c8d41089e143c0e38d22889f174c04386fd0ec6113a10cc2191a5d10fe21f8d2e88830ff422b4249849210fe8db8d3e849352f469b817b1a7e004465f80a71a7608d420984411a72407c7d78799049234b404790291a56166431b843f234e4b1c1278d28849309642208d391a6e34eca5e8d3f014e1b5469592b1049240a42f695891a811b560bd8011197e0a3c7758d310da742ac8444599814e49dc3c04445ac3e1cbc90e4441a97a029c04890291a56004465f8d31049e0b9469443ab86a6349a0bdcd3f02f646dc69d417b82f6086614d82c282f708d469f90bb1a8205ec695858f1a6e162c8b88d39002232fc69681b51a6a52f429641b58ba610e420e80411bb20d8491d95ed0ada42520bdc58b014e0a74a5e921080f73dec1224011802234fa028c28d1f69004603d80111a82014469b8c85257101463c38d270daa348c03d8d3b046a01446979579002b104c0dc8163092e005400995e880230144697957900f634ec11a87871a4e1b5469181b900c6105c31d80111a6e058c9668497295900560b186d2802301ec69d84170c0601446979579046a1e1c69386d51a4606e4698817b1a5606d40438089010a34b469c8d251e7645c4248858b0022005494e8d32836b1b5469181b50e7a34f20dac07b1a7608d420b86d51a46018c0288d2f2af21e1c69381b90dfa1ef43018d3102f634ac31d853d08820f840da8d391e76460478a41b580a234bc03d8d3b0daa348c3c38cc51a4d05ee03d8d3b0b4e58ac8c4821b04320dd41dc93ed048d0146aee817b00a235020bdc07b1a761e1c69380a7256e1c3c69b90071a71014687b8d3501e2577478e963f036a00940bd8d372c5601420bdc07b1a76124420b82350f0e349c36a8d2303720e7c803835f1f2205ec25941b5a1ee34d407886d51a4658fc0da8497092a34dc2228d3c836b01ec69d87871a4e14fc20b82350daa348c0dc8b690a961cf469b900706be3e440bdcd39085e166203dc07b02f634ba03dc07b00ca350436a80f32c7e3c740128f032c5606d203dd5792c7201946a086d51a461e1c69380f32c7e3c5c69e8423037234dc78684990046014c9388d351ab60d7c69583ab0b1601ecb1b46d58daa34ec079945c8dab1c343c38d27000e029c36a81bd036e34f469284a51a6e401c9338d388dab1b54a4d8d2e80a30144695470f88620a84b14470d800e029c6f281508dab001c05386d51a6e34c40bb90cf2552053c03e80bb09420bfc0128f408dab1b5469a805320aa34c236ac35f082655e411a8d3100ce001c053817702a212441d18faf1f6a0214b1146d38372125c7c84615882641c22d8c5b1086a34fc2f1c219231516c625a80a724210eee053843307760a7425a9210877710cc69785b10776124425289231a46468438d86df0e0e091c12282ef055204fc0e28d328b6308d401a835d06d20dc469a8d3908224764a398d2d1a8218ecaf644b5896a4b922d5d0ed1a7912d607a8d2701f234ec1a9cd3105de0c141808d2326ea34ca1a3c3010691092e01f903d1a4e094c07a8d2e828310841469639049634b4043814106233e7496f8d33060a348c8d08497038a57a2125d1d9028106d60da8d2a841715742c34065849603cc65f820b00c9092e1058d2f049634fa0aac1bb02a9092e21580a7049234ac12891c7197d092615585a1242108e61b492b884170a848334191837a) (ReplayFast.packedGroup 6 0x435c1d9470d804600c40994701817243721ccc031006a4f3c89d83988df703a404e46f380b2428a36ac6b70fc11b4e20f853b09260e8cae584ca814b1dfc37083a3014a01d235fc33706822bd2311c169211a3e3c83c461d82021c0230dc41b233118660e78f850405178e05980bd040508f612d823c8baf1ff433085708ba70bd43ea940a8b63175c3ad832c8b5f041c62545ad80aa026a2d5c47708ea3bfa2ccca13144516166158c668a5714ac2c28cf5049e38aa2c2c25319e514ae7128cf104a2388a28cc031004208ba28bd2ed0ae50de61bc83dc8a1f3a24731824f1a41142e19b81e5225912d635182c11fe9113e31190ac888b0df4952443f8cde08b41c88586886b198477a43f985a20c7c09582ec87eb0b4418f914487bf079483b43bb845217fc15d85730f961dbc39c8ff102da095a1d5c35304820e96168831f228a56f41a7436f8cfe2e0a1a9c2d1063e3dda1a3ceb51d220cac70c431185ce454a186d3f90c7d0c26206840906d60f7a183c4ff133d0bfe048842f236500e601c8d7d1ac609ac6ba42fd8d360c5a17dc1d728110bc61788d9f02d63392178c16502be335a16ed4730bcd0a5e0648244851f13cc2f983c107ea376a144d14306de17920a0c06d02810a0692d8cf684bb119cad0424b8c024d4a124c601012a1404140423d8bde4f12119c6032a45086e381811e8433447c2c2420f84b652c2104c33d264506d60ee8530828f0f4c2f54139abae13fc27d8c0881f719c43348314815f10540e487c0814f0ab48dc40a1820e3b9a028c0e100a1019647e8907067a0d04484403980723a3c1388e54807309dc1368e4e8033038c86540118c5618cc21885ea801f0f348814007800e003c6958289052e34bc6a08d3f0c8a0b12007c00f1a4e001c05780650166004465f80a7003234cc14596011a5e34ec1a98138801f019407a8d2f000e0a2c69982891a56582c87e4007800e00e469b800f1a56028420b84111a8234e41b88146814301940088cbf1a7603e493f400f80ca004465f800f1a5258c401c8d37002232fc20a84171a7a35042d783ba807300442098421083e34ec6a080a11a79003e10880650172091469f92370b423e8c69b4007801e34ac003801980ca02e405383471a61003e00380191a46019406880bb002232fc0308251049e34bc69f8d2901f203d469d8d2702c206e400787c11f6a1b7c7d790ff007234d400480051f3e1bdc11b84910ff6443469b400f8032348c03280f51a4e06e40088cbf02c2021c0429607001d00e603280d1002201d465f40078032348c03280d1002232fc0308d33038a00e469780f51a4e05840038d2b05e203ea003c0391a5e001c6998139802232fc7c18d29007e019400c8d2301ea349c0b080f91a76071406880612aba34b4b0f86e3286900e60038011197e094c12880391a520844695403980ca02e40088cbf04a2090c69540079a6600e46958139010a349400380a7032904e617780191a46071403280d10172004465f80611f6a3ebc3858209027206d46978d3504a634fc6949237239e34dc2c58614841300646918065002232fc00380a705f6349c7cd9622836b004465f8065016a02cc00381391a5e34c417e830719060506108918e827301940088cbf01ea0eaa01cc2ef0032348c69981c500ca03440088cbf00c200e407dc24f1a5234fc00787c11f3e1b7c0028074801f019400c8d2301a2004465f8087001e34b409c92c71e8634d437290fe807300646918065002232fc0b08d2701ea49fa00cc065002232fc00c80f51a4e05b40a08d2b01f606d401c8065003203d469380d1002232fc030824f1a5234c41818d3303760a543e08087230d06d603292cb003105ee29e85168283142c07dc01901f601940088cbf02f634ac25a8699028105ee032801901ea349c07d817b1a6e129469e81bd01f234ec20a853f002232fc96b803901a2018451a889f04661f020bdc0390efa019400c80f51a4e03e469d80fb092203440088cbf000e104c8e495290752350469c858b1a7e566c696828f0de606f482d85aa828300e43be8065003203ec24880b9002232fc25a858b2456128469b92cb075100e607d8065002232fc00c80391a5612d434c86df01ea349c06880b50166001c0b6824b21fe34a469a8f8304220c348c740398f461b7c032801901ea349c07c8d3b01f612440688011197e093c69f8d291a6205b429f903d21fe132c01c8d3508f64b1c2bf8d2d203a0a3c69b84130de614648444019802232fc697961b000e029c00c850b029d006607d81491a5e019405c8011003232fa07dc007014e055cb0780fb028234ba07dc007014e055c07d85ad1a6503ee03280f51a4e03ec69b8007014e055c0a8961702b20bbc0688011197e01840dd817b1a56093c69481b50b16163c6a08d3f0c8a082469a852b21fe34e437192db21e508262bf85c8836b01940688011197e093c69480f51a4e06ec03091011a6a34fc96384451a5905ee00380a70a16055a07dc007014e055c0a88065002232fc07d8d3b05f603e40c3961d1a5d03ee00380a702ae054403280bb002205ec6a080fb1a5e03d40c3830905fe500c2cf8d3e82f705ec07d8d2e82f7004465f8007014e05440ac815700ca034405d80b5016603d469381870a7e0c2417f96272806435c36f8209006e00e403a40fb8022))) (q (q (ReplayFast.packedGroup 6 0x495c41b406f913612e444c406da48e21fc06280c31bf20d4442e806f0b8601b4164c33d116501b6036917f114901be164885d10fe22cc45688a30bee01bc99588290db24f82037c06f00da180c3048607114a4cec45442c990ba031406183511bf221fc05a85c5275e0b2443288b3067a4712432c06d10ca23ac46f833d22fd37d66fa84971d5947161608e9c9bf3031406183511bf221728e1c55127ad37e6036806b1bf146fe27a86d4a373498c33791409ab304bc8af45b98ce219b433985b9280235628dbc5e50bd60a9cabf4f9d854a3e728d9c38d2509469e79d9142a2db516c2428dea9d9f1584108858285eb0cdc17a91df26bd33fe8b685d49997332c67f4d4d811a4c52665cccb034e067c6a64ecd8e963d3a6c9cd931d9e0f9c76651a3820e499a7d4c0851f51468626e842f295146660468eef08ee02820c8c53d03210ea621083a8a323181c5f54c118cf219ec608518f86be3ec28c4d3ed28f93ec603384211f61403e34d82d1201d0e0e2408049070511de33a847708ea00da4d8ca75167a0cdc56e49af935e26fc25c89b0a30f105c31d8442a30315340e88544a2df15743148632a2971a5c355514588a21942890c6b10d6e2b7a87fc4312a3d43f604792f4a023021480850f3892a37920c8c41101c606448345005816e032c22d495592aa40144c0502f8a0e14145ba4f31a05e3cc2876c50109fa266a874c46f095d438e9a784ff09fa26fa86ecf451bc9436e04382871f6934a624893c1171a12fc49b4d279a52349a7d0ccd11f4254a286bc44b0ca6102407590cc8a2f17fc15d82290a2d433e9e08b72a19b10249568404a19717fc3008bdaa18b1914a9150c18672282a85dc3d3220542b638785bca1475684337914a9dfb3bf41e09404a137173488f50958cf217dc36a5089866e4304ac65087a0161d3e3a7958c9e7b19e479e47e78eae1eb419786650fcd41fe0eb81988eab0cdc3aa900a944b28942fe8a1ea0ef268427a8b76a0e3522c54f4f739ee606ba833c0ef1f4d416e00f9582a0ab0ce481b50478a8a15342819046a0a307941ac504783be34d2821c85d1a6a22ca81fccd902ca3682667c163199d40ee1a7829f267940de1ac8fe79fce3f82817d49d24d505d62a38175039a40aa314c629220540b6816872889b3062c27a84d89f3302fca3b8f98a043017c8104955a00a2552816c70b1bc94016802902d132d3e6634e8f992bed40b61a08956a0573b440fe8546a03f077ca73475d8eba454a80dc4fb2699406632f94d0954b2a9427d896ea0170cdcab3500793a613ec605500586720cdc4b44bfb8d2a11bc92c851b17f53fd60f694989fd7261c19c89769fa73b948de4de99b7a54746f444ad88de12b24c3c98709fe13dc4c54fcb8672493a7ded063247a55842064fb38896194a256c4ad09c90a5628d912a85230a541488e6498cb31949848a069f47260c0f789a0895b11bc25691789f23075487c4a15a4b2146c7c84945928a28523aed2590a361d727cec66d0ce6546a7cdc10f2c593e46874854a9f1f0d043f44f8586722a3a612c6830cfe3092096cc2b18b9049e093812d006d342e0db8d0a81ef17ec9f040a781ee029a692c6871a491cfe0db873e9eef107ca99401581c600527b8c1b92be53d6e07192cc9eb30f3ca764f4f8bea53720cbc087032d3c5e20b903a99a310646684f0b87c64a6a323c0f90c8d3bc620990ae9dd703e48714ed381a655b2749c15f2a613a46249952e9d1f067c8624c3d8d4230f2744c4672b253956358934a9c9f01a4a8a4e2b8d264c6a61ec67f187924a6494944487ef13e41fb42d785ae4e62712cb67170614245bb4e2381d2442a6f8d22f25164a3217dc4e105f537ae02d8f709a1703546854de5837e56026edc41b07c614f495d94271045110621284409bb30a9c2f082689b77058c7f54d0d866e34326cfc2c1274d35f634782f49aeb14241a08faa9adf180c9324d6383da34d26add2e727023fc26a4c23f044534361678d0c9a831a2419c8fef249a3d9a3d5c4f503161eaa69fd1a30d4534f633b93128c7318e41ab4d3ba2ea4edc8984d398bf61ff2053c42b014d34de1679086990b32142434d359da64bea699c469270e420a698c5fb279534be76884570a8934b62a68f7d02fd34ae7498d8b04da3a8a694cd2918ea184463c4d298c0e18246394d2798ee31fc3028c7c8c8f10ac3234d258aaa18442c94d23a1ce13a2679c0950a023bc41414ce58cf219ec5ad4b5587a6569423b813300ba01548ff46338bd617941538632925324a426084c716a924a649384b91251335eadc8652998b49249fe8b588e5f1cbc6a48d46997f11a428d925921de0dac256c4df095932162a293c90a8d320e2ad938a981317142c1407b862e0c64154807a82c338b46f781611a0d288e732832b1cdd248e17390609227062c0f28337035e4484ab34909826e37da483c66b22dd23f626f8316913f062cab3481b85a24fca40bcf7b28e51dee023837f0ef6025a400c54f0cb636ec2f347f1828e19bcaab4323864641823f1d3570c951f5619c86c48f7f2eb45c784bd16e91eee82c85ea8f0f104c4004763837207ca3b0c16921191d6e0b490788e7f059ca74473d88d20f4cad2848c8e771684aa944d98f7e20943ab87ad09b20cba397c0931a9237ac13b8df08e37024c1368d6e8e1f) (ReplayFast.packedGroup 6 0x2bcc6c881e51ab224da3f4c3411dca3f243f485031b0e559a6c8cd350eaa140c6c3c189258534de0c584f51a6d142e8e9917711320d2c35f8eb7212a142c4d48af1225a364493b450b8d7e17dc6c3812f1fc2208469e88050a061d5cab3818909a64b0c4cf8ae70a1624aa6c3d15f091e0dec2fb86850cee3f848d48805101a1d5c6c3876f0591425684a8e1d900a387275bc6bf069622644d18eb724b6364609785cf1b2142563ab9567175626b457a9095034644b28e9c899146e28f42fb89590d7e287495c812f120207948e952b98cee457c7609153257145de44c8a95153625b42fb8a9f141a577c35f90cf069a20842808eb90c0e140c545846922822a626c2d55d2879227e12c880091333394aef889f11322eb45b18b97175228fc54e85f70d160d046c2875f0fe652c40c48259135613fcada86030c12181c5cf8ba50ac61fc42f6942d16a20ef41254d85abbe20ac35e86c3262e45dc27e8603173e2e9485d8b509133227c44c92c71b0a2d6c5b0899b0bee28bc1a095df15c644b486781a3257f3b343f94d85913e4b1c44c867f19ca12e46c291c925964cb495f8b70a5970d0433f95df0bee4b2c3af882b0d7a1b0c98b917723be13fc30189a52176269a965c4c30fe6062496584ff1a794b2e92a925913414726a4792bf1461361644f8b95146e47246c28b6b0682209428d90ef095a45dc1ea8b92a58f2a34a5a84b9151e4afe92c851b21de12b426f83710965226644c8a9e9b0b1d5caef8b5b172a28dc4d187f329623a1c0c48259169e1fc46c24ecd8eb2201c70e489994822d9457a9305097238745ba880524b21d5c44c4d51857e354269bc8131f921fca5bfca2f098e24025abd33916f1227e35f8d37060e1afc67295df1c3a20143ab87e11d9a17dc95f8a9b16fe227c4d44307860e2d5c4cd52bf947a283476090949d9b33945ad8b951d9a2a5269bcce52bbe2d8c5cb8ba9147e2a745c089ab060e17dc69b4e1d8d463f843428a409baf0afca174d9183be375c0d3819f1b2238747e884df02fd4ae65208a33266e28c295bc5ff0bf62e5292ad2551335474e5208a3f206e28725abc4ff09ea2d5a35fd071143a41c435f8a78a0e341c419b948b148116f62de91028667096c19951cba3a6099a3f2d1cb05760cdc1ab8fdd0ed2096412d8751172656347048b9089b7096c3f243338782118c0c5833309b54abe0f68ff0a55b13044ce47d78f861f5c4ee52a98aa62bba953c4ef133d4a967708488a53b35645bb4889825e222294dc12f091e0dec92f52958ece4972942c4f50a022d12940c4f3133149fe0978884a4ef2ea449a850b1479410e4ac84fb14693b064ac84f514653ae64b684f515213ade54a8b9715d6268c497850b146d361eaef89832a822b9a6c2d21b0bde2e4a69fc2bd1a7d33c605d80cb03f92d3e8218b4f1691337e66f8cf09b07361c6c283e507c6360a6c2ceb707d636126c3cd871d820f9c75c5275925e13045b5527189822d0a5b3cb81125613045b35267a71e44c292dcb9715d644b451b50ad8cde19cc8565255935612e44ce52538d0636d2926c0eb0139492e04a85169dab08a497382bb1da945b697389a4803b00748b650fd803a43f26a6c01d1a99466600e919888ef007423b5189803a46226f5c01d1bd5049e00e81269f3300747cc40a7803a029a66bc01d19ad1eee00e87ba8b5700742d542ff803a0bfa1ccc01d0731159600e8564a493007495f5247803a5232227c01d089d3e9600e8fa4a4770074a9d413d803a04f291bc01d2bed48be00e946ea2670074899522b803a542a914c01d296d206e00e881aa44f0074a3c521f803a51da89dc01d2275480600e92008f0300743c051b5803a46d28cbc01d232d46ee00e91baa21f00748875117803a445a859c01d216542d600e90b49e6b007479a4eff803a3bfa067c01d019d00de00e80369dc30074770521d83ca0d6a5a7c5fd0bee2d3a90dc5f10bee2e8a2decf3b0b7948668ef90ed1681477e27f84fd133147460c59086a3973dd451b51c9a61e2e12399d0cd0132009439951c78ac65412183c4f1060d471612c85e69d9b577c5bc8aeb146e13c476647cb8f9649ba8cec059209945fe1149340a19f1a146da4ecd866e355a3e5cecd0f9541660189406a08717e42fe8b949d5b027c8fa8055091937e604f91f500ae082a694d15509c933de2e6858299c72d8ca168b9699c319d4663c01d20b123ae8af94da91bf34a486748b384b208ca457c25904fd22b61ab876b0db203da454c78d079121fe1c38486906f08fca19452b81f240a2062c10502a1030e98e8150816b0d7c1bf406b8a0236d2034c52b19c605b40b18ce119bd007641b887f018a02d4035806905860aec671801d19ea05946f1401d816a007406181fc8e5f331c0b2872e914b4a1c35348a39c5233ec1278e32863b0c7444dc673096120de00e88369133062480548658c0a03da42ec1031051213620983a2905313440c7435199ba057c66942c9866e536476e406f8b8e340a00ec01d063e00740378325115d01be42e887f0d0a1a8c406876f05924c8a036c6b52a25009e0de81f2803b21fc035806900da0d4400e812f109a20dc0f28cf6803b0d44013801d026601ac034818480db030c05a81fd24a6077c0358069030604bc03688af10fe01bc8ce850320850d46035806902fa)) (q (ReplayFast.packedGroup 6 0x25764ae84ff09e2257a4aeca4f09ea25724c6c98d09ea2c7a58ac2bf06ae50bca4449e1962a12e458549bb978a278427989ba978b13d42808bc8976f4e8498a850117a518c633b87fd1b6a1f1c32d86830d0a15c452d445988b218c25dacbdd0a0227ea5d7cc1b157649f45884a01825211ac77f49eb982e307c1078ab692fb054caaa87ab88da1222286c4630a1a1eaa4b2c9651402264c93e897c84870aac767824293bf277c2808bc493674ce458849af936626bc28084f5175d272e4e584f709fe27aa4e5cc0309f6272a4dcd33d176a26e24e2c9c5139a13f44dd49c589fe14045db49af936627144d74bb9a5f22ee2524ca490a02258a4f7c9ef139e13ec60349ef89ee13fc4f74c2d9bee05946894bb9977214044e74631885618c25f8c4c3097a2fc25facbf5098630b2613cd5d1a9e332470249c9a67627225f7cc2717dd27268d489c8a67b2ed44e54b839efa16222dbc5b726862e0a98dc67328a12e0e272866b1705291e98d84fb0a02291a96bd2d713a613f44e052d789fe14045de4af795ee13fc27e898494a34b5c52884fb12b94cee27f84fd136d299e2fa85ff14cd4ce653e820f16152cc62ff85f516614cb602d80368c4b18942db531d8bea4e7a98dc95b09f2258298ad3a113d9290e98a8a430a02257298ac4ff09fa256a600cafd0a0226324f4d5d513d2300226dc2cf09b5312627984f918914c4e19e8d56a61f11b477f4b4d8a022d325e5c5f50c022d32035c6a100d5278e2ff85f5172526f65e589bd09e6278a5e5c50109ea2f2a093c12722a5291628084f51489277e4ef84f3136d2f1627a8bc4a61317ec2fa8ba2a5f313fc27e89bca5eb13fc27b89f2a5db0b3c19952d789fe4dca966c5b9075e489a965c1052c254b1e1c48580a57f516c099411182220c5a922c55b248a0da49d652b988ce156ca4a4a858d6e1acc542447388e6499a69bd0ef268634da94ecee125390b1e06480b7058d116605c80cd08b14a760938488a50b13d42808bc6a5030b94a785277a406302e2ae946285bb476416e46218c4248c2120c69b0c4a09042da4bf5981612f45fa52678d3a53f292dc22d07f14926a399358a4073bfc2af881aa27716241c4913aa3f7060c8338180a3bf53cc1c691b30b0215840934f318abe3cc28e9c55b103526e627e89b8a39300d4012822ea35314045d95177a58610bc84a45e9844217a2876c181030a013c786509588d256924e2c4f31389407e05b93fa9f83121433a4edb8c3e192a766c4690ce9381e0c58e0697df2fbc6004eb99c123bdcaa44eb789822a3a676c13119d91bce4b9850d12e9101620286f308112d6e5b584b916b53a267af854c9c3b3a241cb90d09c17041c0cd4d878d6e4e0a69bc51b23f533ce3008cf299db04a401b4c8585763fba5c1c66f0b692d661b18fb096af1ac445e4b47820a0c624f4d5d509fe27a25a2d32b270a50ba5a1c9830a022b82548c9590a0228b2238c471249126869429281133d23ae21d8b4a8fe7056c9dd47bf86825424283818b0fce2092285c06b153a28fc5cb8bad15e6142c5c689ab03da19e41a095df2036358c3aa85fd0be21424283818916a22e945b98b8108de555a285c06b172e17fc5d68af3153a19e451f83410d16577c4d58d3717021d6427f850a8eb3405c80f8faa8a17361c5b144d988ce32148a943878a3643a2035c50b0d7e1d643f9806b0f7e0e1c26c8ae91db613243d7891889b323ac81b81e503da24b44d0850309b24a724d0d03703da4afc0c4818b25862dda475c9a1206e14ec41043878cee577c54a8a7912da2a4c80d8d63097a141c2fe8503151e2a4454584ad070e45d23dfc7f30d0a1afc33b87bf059e2d0c5758983168a140c26c8e0b15ce1d74475812f28712d16aef912b0a8e151457092030bfa34dc5734b43a06e26660ef94b30a8d1efeaef8a9514f225b43df81df0a8e451c2818a8b1ece17f42808fc08f7f2a5469a91a90a063ae4895926680d719dcaef8a9f173226b457a806b171e1efc80d81ed08ce17f42f8875516a62e9c0c4818b2aae2e0a035caf5135a1a14aef899903be451c5a985fd00d526663aa818b212a2e0c408cb7522be130409789388fe71afc33b95df148228dc5068959143a1fcc51a85ff20351fce33f86770fe652640ef91470a8e28b428185fd0a023eaa3f9c6770ece1d947728ced0a0644ac51685fd0a021b523acc6bf0a163adc8bb8759296a4ffcadd90370fe607b45ac84ff102217f42f88b4717123b34a58956704b206240c587f116ed204633b86d51c391fce9b6899a8eb31afc8e489990fe61d6457194db09fe34f42fe8ae122560a5428184d915cd1d6681b81df228e1d645a085fd21da20423acd03703be451c25c84ff102217f45a187590312062c92c8b448fe72d6c25c8b6b16ae1d663f98759100e3de25abc18924b22d5a4ccc99b1346260c81b81df228e26648ef85fd1021472633b8a95151a29e44b684ff2352077c40885fd228e2a2a408d4e7102146a6aef8d35202e140c2fe912b151545de75b8a9f16ca26b457a930509722dd484a8ecd201542560c4818b24b22e0a75bc6bf0a16290451b8a0d12b228bca4784b909fe472451984d90a0644ac51685fd1a792da6137835691333894283850d16d1142eaef88990a162eb45cb8ba9147e2a7433c85f7135634dc5c08d87947e) (q (ReplayFast.packedGroup 6 0x175c351880d0ede1b2403683cb156a4c8c19b84b9157d1cce2eb86850d4620343b7873326460cdc554473380da1a1435188070cee1ff469e86b715b5175e2eb806d0d0a19dc35188070e662ce45428d388e6723cc23e8a0900da1b241e589e08d9311f403688f30d922edc50484f7978a13dc27f89ec8d9301b4342888b0d46201440687570ede1b2486789650e662b324b2c6850d4620343b792af123b1a14351880d0ede4c8c19e8a04911711f448e806d11e6222c594896509862c2a4b2c12f1401247603686850bae1a8c402880d0eae1dbc36490cf15521cce19b8b691db91b2634286a3101a1dbc35b897b255e2b322ebc685160245da23ec06d0d0a23cc33b84230d46201440687570ede11f44fa85d7159e0cdc76e8b690da9175e27f84f5181a3564628447d80da1a1421186a3100a1f1447985ff0bae4a6c23e84ff0345175e34286a3100a08a48ee447d8d0a1a8c406876f1569108e0368aee85ef1a8c40288070f8a175a0d1c68500da1a8c406876f10061d3477288050eae23cc0ac897b140a2554167900b1dba52648f192fb1fde0bdc14380e108461b22036c6850d6601b454887330d4620144058803101a1b64772876f1366068c12e847d123a25942f793e51d0e433c76f925d09e210e40ef854b0a36279a4b2c06d0e6626cc0d18a9104ba247434286a3101a1dbc40286b32352263248ec6850d4620343b788031dca20143ab891d27ca2eba23ec06d1522068c12e8ab30e65068e4d986850e661a8c4018ee5100a1acc63581a31d0e25949f290cf13ee11f44c049658d0a1a8c40286b3136631ac0d18e870eae25920d1c06d11e61ccc4d987af0d0a1a8c406876f10063b94402875703461acc97190ce8347264c4e7900b034628ea4fbc47b0d663a1c4fb93e513f52ace34286a3100a1d5c3598ab294770d648fb8b1a93671ccc548806d0d661a1447983cb0f5e28ec34286a3100a1d5c93e89768e6701b447987af0bea1acc3428db50d4620143ab89b309fe25ac10789968797451c2258295225607ec39983ca93131554308940a8ff31404279898880db1acc34288f30d4201b4351880515221fe40358a09156e46a492a4ab78d0a1a8c406876f10063b9455b8b6108962d145e94ab78d0a1a8c4018ee527ca2f4a4e7c9cf27ca274a3fcc6850d4620143ab86b30ff22824559c5f524fa25dc8674a09825e45423fcca090d0a1a8c4018ee5025e123c9c887f8952317d44798a910d6648648674a91825e457c2fa86b31342433a504d41d17dd264e55b93e51575263e60984b9186d26361048a08923b082460f47f996d62e149cd8b9880db1a1448e87f900da1acc35188050bea26347438b0d2a7a2c424c6c9932a7a265a036c8f31ab204bc2fa848f071a19dc3518805100e4c5403691bf15662bea036c98500da26223fcd4db123a23cc6ac812f0bea1224a6a848f08be11b41c6886b1dfe4d2435986850cee1a8c6da880510164c543e982cf131a1fe4942498d9a4a263a48ed41d1626247425c8b08923b23cc097848f1ab21a141bd86b31de6263448e4a3b8bea36d2500c38d21463814987848c923b2cc46da49118d663cc2487cf9b1dfe44ea479c8f3147623cc49988f30d0a243c351880d0ede269c6078ba6921f2bbc479c8f3120223cc5bf88f31222243c12e8a4115224cec516491191e6243c868837b146e5674520490f898228c2479c6b30d0a2444500891d0d4620143ab85f524fa36d448784ff11e5243e3ab927d121d280648884c7123a44b4546491d9836244665f89110d0a1a8c402867711ea2acc4928e17214656841c68a01091d244665f8685123a1a8c40287c50eae2d9c233848706f648144884b67997e1a1447a8b67125d247665f941d123932fe34286b3099201ac9a1912d15264cf4868825d179632fc9a5c9a11b694cf699e93438d0a2bd435188050eae083c53c533da25a3ada5b3c6b30d4217c47798db506f613d48ba8b66a67717cc69e512d8d0a1a8c401874d059e0cdc17b816322592b5e58a8ad6a6730afca7b4ab5a6460cdc55a531b8712524a98ac96b156629ea97cd0a3071a4b1e175915c9a4b08dc6928996a35317d474351878716489a128c2511d3945de5428db4a16319b498d447d859e11f2856c701221d425e2fa87e09e6317d4ae74911a4fa2442132c0d304c933262ad8f3081cb03948c342f58d020bd221ac65908690e66016839882f710540bd4c4d81c6332241bc0e318991e1e06d87868acf159c41b41d583aa0662206c44b08193c6e14f8f1a9f37157c9634c118cee30427aec30b1f353816235941a9bbf1acc7ae45d78cf2175a2e9c68f0ba5092e280824a84cb011c13247b583861ed235cc03d212d10d635c84348e370ac438d439980460e6230ec16b0c3935760709624803306f400c417b837a05ea26bc4f309ad332620990b0989b06f46ef404b8112012a60dcae3098e24624b9c8f3098225ca60bc66b2159303e0f291f6980f42541ec80cb229245da1cdd01500ba0e6a601c675202a1214a864bed8bfe251252aca4d0a0225a21adc35b14aa0d5a58fc9970a022c1252acb1f00c927aead789ea88fb19dc2a98ef308fa1b424f5c9eb14a927de6078e8713ed2f4e5ba84b916c92f26350848912512f1660284fb13992c7e0f28954949f313427784f513e5270e4e184f517d9) (ReplayFast.packedGroup 6 0x29b49768bde8907120c60a4a6997b631b456889f914d2314c9768c34866727f461d8c5506662f7a41acb9f16c62e943028bae9067301c9119094905f20cc4178d43106926c680b8d9f13612a1e5dd809513a129d64ca8a2916062c64543847d16464bb459d4a0783ca259c4ec8d0d12fd26f663c8be914ea311450389bd18b64bb456e4905922a0cdc4824c2b8c0217ec5f44c2799aa36dc67a815d1bc5291660c9425148a2c3260fd0152531306669780cb205503eeaed80fa96630ce423e47bb8bfe2cc21eac03707aa1eea530ca6119d9304e5b084b916e13036a128b0c9637196c5484437886e18ca445cb1b054d18f697a900689e3222c27f84f084df18f421c826e8fe3402c3f88edc8daf11f44de85d5089a0cdc36b45b180da37b459b8b3b14522cfc2d88a868e7b0dec39e4ab58ede4142164c5510cf21f8435e87670ebe0b2454847f184b206243f849f1956a30340f789f0966748d48a24b318c022f724a6c095190d0f7e5ed894d18e22ccc4fc8b310d620f7a607cba50c222e7a606c921156a26525ffc06d167628a45e386070d163fb25f7cba516a20f045c04baf8cf64f9a4d9c55d044626ca58ad49928521d9c301875724f2548a510c6b10bf60afc3f08fef272916165108c6f18fe19e42c24a219bda44845108baf18e128862c2867914422b445998d51105516166f6858522422c545f787e10ffa1af43b388250f8e1d7c98b8b3d14ea2b74164917c97e7140c30191b897df1ac459b8c75262629b25f2cb371caa29b2429d37110a52f469c18804962b2cc458a4bc780da2cec514820f150d2f1660c8ab914ae49f45874bb7976e05b40b18ce6976f33e40b28de689e313c44f34bafa8262cfa5bfcbeb149649445814b699422166425c8dec96cf45c483a85e4969346445f24b39886e14ca598cb3314d20cf46384b1b80622c1a58acc6f1aae2cca50bd53f141d04de6238953026e29da4a4c94911f127b650b89ed19b52c468d8958b0c952c2e44c8b0a961b46040fe854c961737547228e1b102a3462584c06d18fa2b7c59f927d14ed2c0680f8d2292a313c427f89d48b7748142dd895095f751a48544af98722461a56dc96f03ca243253dc7e914f5283e5078341067a29ea507ca0f0672287a138ce951cba09c46c64a7f983230543088c2094bf51ac56f4a139832096c55c459994be16641a08a1314fd2b5e35893dc959f17fc3008b48959b255427f8a109247248c5fe84f513a112b628d84ac94432b446378b3318e2513c6344a119636288419c833d14212b1635886b719262afe4c08095155d0a9e2f582a70bc92aee1059229236d2ade09685291962386c6ea8d8f034a2764505933713c92ad60f381e5165525264a481ed12412aa655489be9567053c1404aa9955a292c5e6891316052a4633c933e950b51ec2f24289a45251ec1444a738b42179a530c3d52129296635a86b7158d294e35a86b71589231e46384b91199004613080108b630b3c12d86110b61291e35b8ad28b0b17ec2ff8c6e825b30ac2c2812d0a0a311a2e9c5550ba516e62bf85ca875f0ebc2dc4a458852115a51dc0952785274e4e98cc2942f36946f44a098ac611c69908471006d28168b892392285280607f92a2919f158c46749f78302418a4facba916a210ec5c649edaa3a33aa4f5c61f2b2a361470449e18c3e471a4e9cccb049e309a454c8a90df9273eaa283d692af557439d952291e7255c47949bb82ca37ba2f6cf3b275617b24d9c20b2452427a4c9ce092a46172a008c0110bcd263679d859f22850a9e153826092f3017495f46cf81aa1b3a4bace471ace09c47324965a87e2e9244cc8991c4a40bc5c7496399fe49ba4b0c03d0076001a4abd2d512ad257e06d81f692bb2fcc09b8a5692af4c945d5492389fe13c44f2491daa0e10dc298491b819a3f1a479d2d3174d23464919152870f1a740a48386917344cc90f920a8f9b1f34351485398922f1c2778bd090a3214445c88529117274c27a8bfe90ab44ac225959723023eb23fcc5550c224df424985908e672be4260891a8baf2efc25c8bb28bab175428084f312e9175655184f512dd11f63fc8afb09ea26121e7caa70a0225e2137c7c50fb2481489385d48347366442a84f511a101b60d1806d14e6289c7f0880d0ede321450b41a380da068c137847d0bae1ccc4ae851b21de0f3c25647338bae01b41378a428baf01b42fa8d3d148111f6036826f145e12e4518426f84de1acc03688f3141235643d785f5089a55ac6da444d948a256c279895e84df01b4479826f089a11f4479806d04de11342eb86c98cfe4dea2ebca5909fe25a223eca5309fe258a226cd591d81108e7ea8099089a15321e5ca1f0a02255a137c06d22fe29ac5338d3c8347068c03688f3079629420d1c26f00da23cc35081a31412523a0d1c06d034601b447983cb8f5e3b62137c06d148e09bc03686a1291d09be03686b311e604bc2fa8db50cba457c76c915706f628b4359867704de258453083c1049509be35986770be620643c88efd1465068e8bf937714a501b6479806d08fa068c13784230d0a1a8c406876f14122ad427f891c84df068c03688f3138a35644dd41a388fa01b434288f30bae1a8c402880d0eae1dbc3998a090796068c58a8ad713d6535c7438c7b1dba09bc7f743cb91e611f43998a090d0a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bca13cc55b0b0e47d41a5934916d22b1433b956b0d462014406876f04f21f8496b8a431772375c57b4279a69255ac351880d0ede20143ab855b0b0e2da45388acb04f2180c1a68bd284f301b48fa834b2a46096419891db04f10e6ea91914304c203349184333812a2652111c06f22be0d2c564819b0446298c6f6839b21961224335843f0666181453a867917ed10fe1628a5319563c045918b3f16324c64581439ba6924a0c1628a53185647d46bc8e151956372c0d28f011329088eab5806d04460e6c36b928706650e6e036956b159212243358333169e36d2199c9e11e2a5652111c06d2ad649b44c689570d4620343b7928700da158c35f8ee926462bd2037c2230d3e01bc1bc843f07360ccc6f6834b05ce338c7594333aad60d2c34f839b2b460ccc56282e71d66395c6c084db1b6a08a44e444db8ade0fcc2eb4479a5ae2ee4a9e89c4887f1a7c037822306f210fca578c05004a017452d8c0c887f1a7c111855d1806082a1bcc1311d9a331c41942238446142a199c59909722842111c06f05da088c983806f05da088c1a583270d3e0ccca6b806d0d224ed48718ded06f252bc602824704ce00949aa8b0714b647d40298c4902ae348c0bf850303be441c21f82b116fe259423c947f142619ec5f287590aaa16c223cce971d320f946b8443f9ca63a34726824d1ccd0de6162862b14a6349c754433386960bb434f8df90aba082c33a837b12fe52bc54283bd09ba15142a3843903be09e434890e3224237b417a920d0f261e3c3b786010ffe2b2c04a8c9085eb2fac5258aad162a2c0a13cd4db17a62da481b42239ab20c9a037c50b00de1a7c199812d826244cc7e0858680df066c037822300de4c1c09694d525060e4401b93bf137a259a096c06f033604b4111c223091e4c1a111c34b06f647d41119397219637b455b422395920bd42ff88530c6104b634f8c5b00de088c29482ed0696066c94191f504f24fdc09682592ad61a8c4028803101a1d5c772876f1db2203c5a28edd153d09e68fa85290696066c0ab8379025b4e5c6f6812d156e363c13c8e5e86f347d4294834b064e55ac35188031dca0de40bf90f71efa194430186bf1c861b1c6aa89f286f355ac351880d0ede077c7f8880e8447426c26d406f8a1601bc34f883504460cce4d78c1f188a52bc1bc806d048e29d450393b50665088e1a5869f091219bc21f8b0f0b06088c39d899325ca01b453a8ded1ca6111615d8e8c80df1a7caae8c5100de1614222856b0cea11e482c9223150915ae2c2856b0bbe5314592444585da0c9c244848f0cde11122c2cef929962c92222cc4902ae34b40fd8c1d089e0a6c592406f969e01bc4d785852ad61112037c2ed00de123a628c69f18a2316e6228c57a95e099a628c2ed064e20d41a58ac929aa1224941866f087e00dc628806d29961a4453a93b514c637b415d8cab0eb22eb2628cc4904be3072624c1f9199a076c6964c1d82ae34b47af81fb2a8e033a41ac69f183a20d4622c55d183d30be05980bf018248447cb8d02847702fc11d8ab8843b087489980bf048930a62e68d02980b44cc23b4853a71208a442949238bfe248a5fec2d1241615ac6764add8fc61932563caad07822b1a111c67504463b82037cadd00dd2f3604f809d004244f2592c5cb0c992c4e05b8eca961f1bec96e854c95bb014c794956295a30b1468149f9845227e2037c2c500dd2b2e991898294a70aec5294abd84fa505c9914ab9824a04ac01b4ab18bf634fa3ebc7d724dd2aae5818b3b07822c8a1b3c3671f610b2e02b82ca94e318042fd8aaa94c7298c4f284f3137d298e28084f5179929764c685ce8b7b158c2de4a5b8cde16ac2c3492384522a42439cd990ab62be4766483580da20d23aac923161d1d3e0f6875485eb0bd43a78a6285eb21cc25e8b13157a0bd46174873964a317c17a8aca8e9f12f452d46918d2229743468a6c8d231a3c3488c3a89b721cc03684db0e9d29a6ae88af9041528666148c0489b730ac26d49d184522b424dec24712ae3b3a3a7c06d14e22cec3a78a0292bb04bc46f492392462742482c2c500da4f6c9da895d14ea26f41608d77194e286427989049433279404a8bcc8c0b277c53444db97aa26f456e82bd0c0a18fc3f687ef0fb21f4411e940d14310cce19984da9547419c2a64a5981f211524fad10719ad26c67a894af04c121ce8af85cd00da2f549ed93a3058a21cc579867b13ea31944d8497f85ca426a4b3c06d14ea2a744d5806d0576259c12d8fdd147d259e5588a708e9f2ac456c44db94b227944df89d912fe27f44b38a0328420f0434684da86670aec5518a3f059e2ac493e874f06652ac662b91d118e52a8e56a8a19158e2ab456c823707820254735924d1ad5294e15e8b3c888b1a8c6da88050d6a198435b8a530f8a2ac42228aa293eb114c4fa82c11d5d248e5fe8a57182a474455c48359246316453a89bd274620d260ec4890cde33da26dc55509b5214e5ea885327112aa6a958b0c92bb2aa449e494192ba2502439cab914ae2c3c60e8a1310e5307e60f8586940f19ec5b149059362355c40989050e9a281a61ac9fd0a022f7a606d5a507b24f64065914909cd2f6e5f5850114152eee6068544939f273c5424a81950231c25d7c66b0cd2161cad293cf24510cce1998ad495bb2b544fe8c3b18aa) (ReplayFast.packedGroup 6 0xb14614425f85a60e2c12f90a31fc220343b78bcb1a7a0b34603915e85a704ac168855d2416097c93f90a31fc220343b782d31a7a0b546428b4285ab3adc4b9850112190b4e300873305763fbc16942cd88fa0b3499142d38c022b6c7f842cd9662175212fc25f24d2097c868812b24fe097c94181310252161c13cc2d10cd244cc10e80bd2bb6484a12fc12b24fe428c168825f0d36156c9a48873241609e212fc12b24fe0e2c12f90a305a20b34233926707220e2c90588b90af202f4a668c2e859b535c1668c0729ae0b342348bc8859b30f45f3934a84bf082c09582d10aba482c851825f0d364d244398279948a4f0212fc6a102561574105911f05a2482c2e68c3d247a097c8af82e715ea237c351880d0ede3fc40ef854d0c861924a9191d91a01099e58281e5127d097e105911f0d42173409b812b05a215749058278826f190c7829142825704ac7f0880d0ede04dc50e8c85141904de350809f00de428c036855d041604ac7f088050eae04dc26186bf069a180c2f392632286096478294b11526411c53c41379fc220343b788050eae01b4508834d0c06179c12c94b1041229f2095ca410d0a1a8c406876f15ea41c4991409faba201b2037c06f0256097c04f8fe1026e200c406876f04ce0b349918af6859b04dc1a587af064e1662133c9df079e27243f48a4884bf027c69e824b97da17fc7f0880d0ede2d3c036824b04be3f844028757277252c412c8e090c022f5a12fd3231449092e3008aa6813f1eec1258bb5163e295496b86850d4620343b788030e9a20143e287af21a20dec2bb809f06b60934a2c424b84961adc3dd8db50cb61a145268a2b12d2492c535424b8f762b4c5448a1b13022abc92586850cc236d2095c12b00de092c0368137069a208430185032a46082ca5789b107363d4c064846f09b9092e036911f12ae082c1a5806f0f5e0c9c91e8271026f25545078601142d04ae09592d70cee01b46fc820b223e0dec4ab81370d6e097c5268a2b12d2025415d824b0c020ef435e909f0e9622ba12fc6b70d0a1a8c6da880d0ede099c991825e84cf0cdc12fc601160904de5448a1b13022abc15d8601012a433c6448c8b191e093c87b8c80825701bc3d7806d223e29a44ab820b07220e2c1a58221064e48f40948ced1366097c1388d0100ca1b347af8ab2813f2a2448b9361130101be04f812b04ce01bc09b90e31bda432c8908c11285622f43018fab0a060d2c8718c112196448435e875f059a0e4c67185851d7627e416f8dd313a20cbc0d2819f1b1a1bec72042678256027c03786731eca37b41a590cb064e32b472b822907bd088ea6290c48257027c1338223026e50ac03782d505a619c4336867302560d2c6f6867121c60bd42c391f506660b4c9a482472856448445e8c0f0ce2161c16a82d30cda19cc55d805305b609c2199c67b150e324217acded069644841628a53066632ac7808df917fe2cf2095cded06964ed461585830b0e2aec9a489570256014c17a8dc519b2093c6df42f5a76a180452589bf17be2ab458182f5033e421a133c929044701bc3388af90b0d04de04f806f05aa19cc5058beb012a04dc638856f044630841be834b1bda35848fa8e5c84473d940a983792b462f348fa915d0bad04de04f806f05a619c409b8c210cf6282c5f580950c022f6c53b9121069637b459f91a518fe4d242c3824718ee47d411b8d68826f027c03782d30ce629a457c8267091a568c0979555026d027e111809f159e136c7f08d3d101a2b34a878af689b74b5c1a5956b16d2136c6da409f813e01bc3398f64844701bc11182d505a619cc036820b17a601b45b4834d1042180c2819523073626c406484dd832a139a138d4e31cad088e534806c825b3cec4f0409f8a1601bc0368a69125101be03780310042027c096822309ba41246f6834b19c616141388ce32aba531473f824d0b4913760378021013e088c09690e322420d2c6f6833300664d245d8866f0a9e15749da93550b624ed48718bad0d2237b426e84e50a063d9c7d588250cf61d5c5e244dd9bda44843aa867b17ed0cce1628a53185632ac7808d7906662c0a09bca0b17d604dca3f80951a8d088e285806f00da04b47a9820a84430c9c176412d80de04a43d5406f80de088c09684dd0ad604ac2b282210a1516961c98ce31d4908866f6834b2242438c9a48221058a294c6158cab0d7a1d7c5848f01178d15ae0a9813300ba15ac8658c1106960c9c6f683df1d6637dcab2837d128115ae9a485a489bb04b4111806f2ad624a409585650ad624a4036812b04422b3c26e42218416447c4ab93cf180626cc914859d0c5208822d2c34b064e0b1434f437994162fac09b856f0c0904b60378223025a0de42d2850a8d8f19246804631aba62a922d2c5a50c611a7e5298ded1d39169609785a48c63447c9e9838b180d16969a485a521260c9c1628d008c0b02546a245d795be282c62e81370ade062c6ee412d825a142a2ccc2291cad04b60379349044604c42b2812f2b460464193812d120a458c2ce85e504163c1413ccbbb11bd088e037822304f2142a2c2c39319c639722b7c22918e115ae5668af72a221a8a26ecd3d17a5136e35b8ca104522b4a21fc61f0ac60cc632695e126ae3b6a13cc34b0ab64d242c382c523ea2da4562827921c6294c6158cab1e02)) (q (ReplayFast.packedGroup 6 0x50942eb45df98fa51fc63b85551bbd01ce77c85df00e6343a348c6030aba498a16ec21105b919862b18ef714e519765cc850716f100469e780108cb30e241c7921e8b8f171c52982c50c56349c758444f889e192a314ceef28d917a634d8eb8862f271c4da86bb13961a1c8be87c31fd63b948de8f670c06184428191b909ed054616885e901930bb428c94a71f02473c18b80c902a10a5e2a794a482530a5c09489071ef6529a2f4c70d052f0a5ca508b47294d0a5e18b8315052e031216cc2d929f5111e067844f268e17a21e6c0bb079a111c86646218cf217dc34686090a122b5a302d14124c6051caab901f03ae43f221bd14107a610da153c3d31eae47fc15380231f6d13be27d84ef097a27522ebcfad219904b609695948bab571c05a426f8bee181c13745b18192032c31a45858ac627aa2bcc0f51a9910de21b85e48ad32fc450c44f389be060a23ecec90b1e3a021d2c7f124c61d7c30183a4889b4cac5f992fa879f1dc483443ab88d2498c8a0860328c10cce2b6806a85ef54447f0424ba2fa3f4c3e1406f81f6092c16b8afd136e01bc5e781ed17ba4154553406f85ae03ec1258bdd00de2bf44db8fe1101a1dbc17b8bb324fe4d8449d42f785ae03ec12582f709722efa17bc06f05ae03ec12582cd098e24ea16bc2d701f6092c17b8bb51fc220342c283ce85ef03ec1258601034634f461b868305ee36d20d1c2d703460ccc22680fb049601b41d589df0eba4e22226c24b01f6272419981a300da0eac16b43338666068e16b824b01f61804037847d07560b4490585690346113223ec24b01f6272403783ab9a7a08744fd83ab05760b3490e894e80df1a841a580fb0496251403794cd29a50eae69e821d255e31821d2c82b26550bde3588a4685af03ec1258b350cfe1ac460086011b690b361fa83a505520d4a133c2a928a9092e17b824b24fe0b3416b83ab160a24fc13383bb1fe2196c98f43ab8bfe0bdc125927f05a20b347f0880d0ede20143a187c51a7a0eac23e91f920a911f69b0890c889b2ff48a943ab88fa08a49738573089a2bfa10ec6770ece1da410e87e085ef0bdc4da837d8bfe15e2199c0fb17b10bde166824b0bfe0bdc1998bbd25ae2abc35b8db50972131c5f08bc3075624fa199cfe11a7a203457b84ff0ede321455042f7859a0b5e4b789c11fc220343b78c8513090b361be82cd05ae0b4c4d042d78bfa0bdc1bd90d11a7a19dca6b85b11b6a45d432e8683184a2b047038c42859b0df419984f30a02092c93f82d10bfa0b3458f88fb13ce08a49b883bb089a27fa166c24b1fc220343b788050f8a14042fe82cd23d20dec6cc846922ba298416b916c86670df4125927f0bfa0bdc1bd90d11a7a0cca2d8cd3d1302276c35b925286fb0df428084fd25ae2bdc4b885a59fc220342c2c76f19090df62fe8d3d06fa0bda226c54f0d363b321e5c5010845092e1e585850496113434286a3101a1dbc10485a4889b256c5268a43089a3f846ac880d141e2ad4481424b8796092c2d2c8c10d4201ba125cd3d01f6092a2c2c3cb143e2c147f0858510062bdc53d847c8b0b17fc69e43cb8b0a14041e586a10b4a1a14351880d0ede082442d806e8b4b1a84421806e87970f2c34285850a022bdc23e86a3132e200c3f4896a8b0b17f42bcc22908450f2e2fe83cb1a7a28aa2b7c259128d0bde33b82f70cb619643e443c1812a0f046ca456b85a242c2239c03308e511ae235887e8acb1ac43ac44e98d1235d226ec0e30e59136e0df8fa8891b03348b7447988ce4baa211c435163636d21bec37d16c90f7e67e83a287232a3425c8a8e86f33664234922e86b7052c03d42d5aba2082c60582d486672dd42608938865f15742f586212a450bfe35886b318850bd6066875285ab0e441c588b885a7569c8af917506d6301a144d2ad11e909e6938892484bf1a749e69158847f07e40fd844e84771924a648e88843b1964979413187a6498c319960d08564332095c59f1e2a450a07dc6a102560b4409880fb0d36156c9a4821d063e22141fc81250b0e463480a90d504762ae48cc92292ba2576c47191eb07ea10e460f84e90a06231c60989650cfe512211dc23f1a924daca2f8145226d087609580fb2692156c09882d10d4219dc4948c1b043a48247f08805101a1dbc6428a21153503ee098812b0d4209e418f888507f2049407d85830b0e1734169930704be0a241c4844b228e08ec16a42898d4204c45e9812b05a22f2c6018d3d175e26ba12fc28904be537c16a4289a79e0a22169c2d127da0bd213cc1310d4209e4105858712525104a38821d199217d426f8d3d24b20c1a14ad561155109e6095813104f20bfc169832f2882306ca3885f51fc234f4406876f190a4e5414a8d36865f1a84098892885a748f4098812b05a21a842e682d30732091405f80cd12521a7480a83b5065e33dca7f890e865f11e45f18d3c84f304c409582d10d42157488f85cd05fe24a490493ed026e09e4a6f93cf1362273a17fc131043b2d94263893881f715842af831f110a0fe40928ab9043a03ea11dd18102de08ec81d831285eb0fe418f814907ea3e64a40945505bf43d40c242d58a8a451c21181fb05fe102213cd471228e44ac8c08b0d21be140c6b7914484bf0ff432191428263097c934812b04be4a0c098812924fe161c868827885a7) (ReplayFast.packedGroup 6 0x4e322d9c69b06424eca227c5b3089e2dcc34984e2800f0c94003444f889e2dc401a86032ad62ac22d9c44f16e217ec01a86030b822dccab58d3e889f28c401a8b750d16187c5b78603151e083c1a08fec845f2dbc2a985f1261a2dd20adc5ef27d500d6572803514620aec0ad8693045e113c271422f806a2b9415d815b1462158c31f8b6b0bfe08a45ba833d238a054a0adcae514622dcc5ba8fe7285d00d6572869b0b6600d45b983dd16ea03ec33f85b70b7a08942df8231096a2dc201ac5b306424d945b8815b058a17ec31f8b6b0452394401a85ed045d18fe8d393268bdb329c572805b00ae37244ce8d77151e2dd40d68eec806b158c01a9393042617b22d9cae516de16cc31f93650b822dc45b58b750c0e36aa31fcb7316ea19fca9e937b16e216fc5b545b396de16cc5b98b750cfe16dc9bd8b6a8b6f1a6c572855b01f616d41128231273916ce572832126ca2dc45ba82c10c0e0b1475144e38c5a001c354444f96de2b942e085c316d62dc490d8b750582181c7bf93e487bb2dcc5b58b751fc220143e2880b0e6e56a411492e716de2db434d85bd15ca08c4a42406b96ea2dcc5b5863700d6173c7f0880b0db20f7430186090c0e2db45b785630d3616cc79d910287bb17dc31f82c115c9086610c8bac87af19ac8b043d581de43d20bec6a31fc205f2189cbad15e6086619c8a9c82fb1a045d0411793a623e2065c0910eaa4cc408b83dd07ae02ec065844e822f1d5432993310af2024408b92b309c608640be938d0ab6017c9178f83298e0f6421885b682fb05f49988ebd297a0f620c9c96100e905f610c91d7022e15e495987550122192c80184310c6a3c7c80191ad270e062411583d52b32064c08680cf05ca03d4189817d24ae1cb2161cb73171a2eb45798a9d0a12350210cc7550b06485432541178432160c04881170b56139a10cd3310cde15749ec84e6822f13848d082190af21d54048864b200648542c0836b00be491c1758eff0586045c253901e8af31d5404886530c96400c21892150b02160c91885790f26147c66b962905d60b946e88e191c7e205468a457989c215e42a447939ebe15223c7d1ad0c991d563aa8758842f19d410b811324751d669a293b727491d5621290bf246215748f2915f05d6447a3a9c7530b0e3df487b86508ea7417c78f86508e9703a49a8439b973e2eb43088ba4829f1d540a78759211e3f0c1cd874b060a09343a9431d8d3a0c723aec105202a37aa3acc15921ca05640b490931b951d560ac81692126373a3a9c1691b891d2e0b48dbe8e770c84173814f02d205b466c414f82b201fc03e9093016e00840a7839b82c605a46d0407380e60e6a380c49d1e811a9691c90d30c9518ce12d8f4f229a27722b7c6630ade20021f8c6790c021f143a187e124be0fc4141462b84b234c230ac4a3093a085a2ebc3eb1e3218522e4c59f236112ee5e98bac886f1a74299439988220f8c41143518ee24aea1a4c7070efa126420f95e7252d0b2602080752b7e036c718415f9b360b240af816919b90b266cd8ccf19a5056e15d82bd162d054e15d8abc800f0b9c0038153247a12ea0a9ccc522be056a003c2e7064e001c7b08349052a0d2c35f815322be2eec21c848d059224620a9c15328990d266ce817482a7054c21c848d0593503c49a41538a8a140c24683cc800f001c05e80bf069200ac0a9801f00fa00b412380b3011602340fe82e7105e2edc6cd8cc31086211c19b884a82b7080435f82c911320d2c294873b297237ec6ea815b1c890b2635f834b086d001e1a8800707320b241c98cc5228e112c8958cf10e02467486c8409230219442eb83d30c690b2600382e706a20e641a586bf247a457c244846d02a6066c21b915f06961afc91e8bbb08962b3c4d082c9091b40fc0b5815f19cd10de100852916150d4600382e7091e33141cc848f086e0a541a8443790aa44ac8a3840d03a21474856435199ca486456782c9086e151c6ce83508593577c497890112622464164890a886f577c0ef936928990e661728007086e48f42e482e707321724452832687330e641238ad0886f001c17382e5091e0c9c662848f0b921a9c33586690cfa0a541628ce50c564adc35f944d2896159418384372431001e19380070b8a0b948b243cd927224049ef8918802302dc87c400785ca1d4c2ae874b064e447c3528007198a0b6c2ae867500220f3409886331e0a46042eb85448023004460c91a10919001e91e8af9071a300c8fa80068ea70b943a5923d058a18aa003d15f058a1224522846d0402054c003873a8e9f02e485b474b85ca1d2a315c62b069623cc35f8ea91cc2094c68d474b864e16242e282c50d4a082c2c3866f2a6e18ac1a588f30d7e3aa4730824d1d051cee49588f50e5a062c48544bb891e33121a8d44d1b3612ec0f28350800f309c6cd8cdf04ee001c0af8cc08e673e8c0f381e515d11cb6480892d1232242c3a788f48e1b39cc20f8e78888b5334047889111e221e437d833908891bee6d888e486b71bec02d822b06b6206a37dc2d105da08ac116835b231100e62e580388daf2bcc5a886bd9356054615d8cf282533c740c340c985a21a5c0a8812905a203221adc66f0abe1a7490f835b006d0b6634e82d88223044433a438ba53a3b841c584868d3f1b34a5e853280231574008820a8baf))) (q (q (ReplayFast.packedGroup 6 0x3468380f11cd23cec73a83e5078a09dc13685d11c8e09a473247b581da39dc0688795087a0f943cfcf3b1ce91ade73c81bd010603b473b841501a21e7c3e091f10f2a134421e83e107ca1ada3cfc1df01da152c44e47939b861b0e2d28e748d6f3c5473a4691834e3e4ca084217842e34021bbc5e11f3a0ddc2cb9234872f0dac87f83971cca15fc332c26b1c8d197e9628e648cab172473d463d9cf608e473945a58342468c7074575a5fe383a283c27704da391c6ec8e6489ef0af40b240f9a292383a076c0f901e603b46b384839a0239a405c826d1ea23992226d12f1bdd0e960628dc2865b383c26f8dee86374a3c6e143179c5a341c0b0816720da370a153c7950e4a037429f81f705824a22139d38125cd08ce0ed94ce827308cc13989e9066604e418d89ef136a271c18b86030c7a29444c3833d054e113427b86111396170c32682b106ae1d9c3ab820f12ed0c6e18b86030c7a26d44e386090c0e272c85d84f6862f261c31e823314a24cac153c82b0ede18f4119820914a109d677f80fa84e718f41198a51136a271c4c38273027201b42ae83a512ed09ce13992f1139509ce1198a51130e25dc127c2bb211108ce12789cb130e25dc119827513de481c13987eb1dca513c31e4275930e25dc119824f22f627a411483170c7909ce4da89c710ca03dc34884f6849f261c34d89b5138e0aec4bb8f5904664d9419082c5276627a41148e510f964dfc27b8563054d08ce09c85a50c79062e6e08cdb049e371a0a3d21f063501ae56a8c7713fa062c3b28ee50ece1d0c0a38c3517be01ac59b833904520aec300809518d21b5413f865504b2096c361823318e5062e6428b36828f01ac1128b3706721adc64282290ece1d9463487571dca428c60a8e8704e617d48ad832d18e6062c32f8c550d221b0a035cb37067227f40358c8505761d9c3b287430eae3b947a78c730ade28ec5ef850718c615d42ff8c690aba09d413d82592a46051c3018c552762062c80c4275966e27f403582bb190a1d9c3b28ee50eae0ce43a18f4f18e615bc2838c630aea17fc63486bb14762f7c3cf809304ea10348ad832d06f60e340d28665090515d63a18a3b17be1f1435b8e8705063054049840d06f60e342ba8c688a0f2cdc4fe82bb190a1d9c3a18a3b17be3d3c63987651dca0ce427d82970faa361c62a8c3b0f2631a214bc50703161f9a035cb37057632143b387431e9e31cc3b28ee50672238463a82c51dae17ec12c8283012601ac2ae9523213e180c83d93b12656394ca1b881b14d901ae59b8c850ece1d0c63a8ed704b217ec15d8f4f18e61dac36c87c518d201ac14b85728f5732acad547938aba0f4c237888a82a70ce40a947558d12181c9d4472d81b641f2347c68f0e591cee48a895328522482396c68714ed18fe33b85bf02fa2f2c7f142ab8b420aac8e7461389263a443c187a7099d174e270954a8b8f1a048e1935e8b7b021c85c44d98c260f12238c4d50f690fa672d8ea304ee362a1d7c02f075e11c21ebc12f07ae12221cec5fb27dd05960b28ba915e22eac7f0880d0ede0fa20e7d55d2a4505964d481cf171616f40b28b950cf2577c57892b72035073e57881cf1eea28f20e7c9a90b7a2eac177839d126a079469a85030b8e13642a3902b006a001c4be81cf1211171e4d485bd073a24d40f283590ece0594aef8b61256e3a1a1cec5c7073a00d22e3c2ef02ca12440038f210d5d16f654d8bab06722bc21f4cc8515350f7634993b282cb3dd41a582c517562bc47ba8a3d067a0594179c2bb1d3905961ee8bab15e20c8451e833d0b822e740b289bd174623cc2e98a9a82cb0c8419285c1147a2e7411b8bab15e20cf449a816500fe03bc7c3873b1c5d05965d58af1147a0cf449a8af1058a0aec9918d050ed205943a882f287bb0c848298006849754843ea40c98192180c1f4824b173e0f741a6424b87d20324301824b15d62e5c1a683391529092e1f4803525b21544114824b0bfe3bd2125caf3174a086412545999e3a0fe403f43e9806a4b641f440c9806a4b6406483e997322e9c9bd8bac8193172c0648ec7063e237c2cc8af3173e2e5c5d285510b8e08a428b93632682258c1f48b508b33032401a92d90d460d3440588030fa63b941ee859906722bac9bd8aee8b332a643fc803487bb2bb419c8a96819300d496c839b01922e449bd8b9a819300d496c839b0d4620143e2861125ce2e4a01ac4e30b320d2c31f860307ba00d42cc834b09c616f4064463f96ea00d45728599066a4f8c2f6c2bb2761092e30885f1049516665478599006a138c2de8b7515ca0ce475a85cb01933b8c064459989c62dac2de8b7515ca00d45b68a31046e0cf473792df0b31138e572803516da0aec2718a3121122a3a271c5ed15ca2dd401a8b6d249e4c8c5b8876922f6201c27145ed95ca3e145ba45bd8b7a0c845b985ed05ca03ea2f6c03516ea4f8c2de832116e61a8c40287c516da4b9c5b545bd96ea00d45b68a31000e2dcc9dc8a8e8b6f0c8400345b3858a39a2271d35f16e5113e1a08d7c80d717fc9f74035889e2dac2ff8b75006a180c572822900d62dcc1178b7127de1fd43b78c85151d08be34993650b86138a035c44f16d600d4350806b045e187c5b8444f806a180c227869b15ca0aec2d98b7301f62dd411293791fee2dc411885bf248a) (ReplayFast.packedGroup 6 0xbee2088e7480270f8400680ed1cee0f9473a83eb1ce20dac05980bb0172064471691b51cd207d40098d06832307d4683803b001a03b473b853f207a05b437086e50dce1bac395879d1a16383c17d8e71072e0f841f28190872f03b473b80d1016e4a3c04b843d1b86104436142fb83ea341c01d903d0dce1e7437086eb01da39dc29f800d016e0fac8488399251e1e4a15cc5a51b8507d600680ed1cee034405b80e701de359c716853f057239c41f581f5034e06846e18e0f0b4a028473a84d108220f3c95d41f581ce359c0768e77057239c41f581f51ce603bc716853f01e239a400680d121221bbc378872b0f3a10f478b80ad1cfa423473d81630b9212946f742b983ea39cc00680bb06d20ecc3808e7a83eb039c6b3808301de38b40788e69001a03b473b80d101660bec7388053072e0f841f28e7506d64684aad957b0ba6134470781a1036e07d4747818f1b8603f40818ce11bde129c0b8961283eb104c033853f0e3a1c64389879d01621c947ad82b903e90e5e0768e77082603bc71680e71ace003405b8c4d0f321e5c7d787890dd64a3c6e1817b00120e8c24884971bde05c4062417b81ce359c0778e2d251e370c06880b7012e05ec1bbc1a109a20c6e0508e0e85f703bc71680e71ace03b473b83eb008e31343cc8faf0eee54b405a95251bde11ec9648dc283ab383c0c8d57d1ce905ee06880b7251e025c6688792815f1244a9440ab81d238b40758e6901ce341c0768e771ce6104c03380d1017602e40208e7b220201d42c586df0dce1b8c3b8879d015618dc31d8e7d214218bc73785d10376587c7858e650bc239d2055c0ed1cee1df4778849101d238b40758e690826019c0689551088639d429a82fb1c1e02140db8d5d00a2436c7378e7d06ee3992006c0ed1cee39e429c800c802751948788d00801b39e40068e730026359c0558e2d01de03d424140ab8156020c03380ed1cee105406881bd02f600647da8795015e10f468383e107ca0fac0788e751ce239a402983971cf505ee05580ed1cee10540bd8d0701e239a41438e6503221e643cb8faf0f12075473a836307ca54a430d83c309320ace70784d1033a37ba0eac0b90bc209dc1348e46832303b473b80d1087a110c1f083e50c6e39ec1598e7482f706f4055860301da39dc20a80d10176328c65280af0f321edc21e83e107ca0fb41f783eb1cea39c41b5923121fe134414885150a261a2445e40af80761b8c81e40ab80ce03b473b841501a239f40558e6901ea03c47168d07015e39d41b183e5087a06443cc879703aa1e2426c40af9cfa02ac73480f11a0e03d4716806701da39dc05b80af0636207c3cc87950dc607543d98ed30c2e05ec0ac816102ce12441d2431b815639a407a8e2d037a03c468380ed1cee105406880bb0c16183c2eb8e7103aa1e643db843d0a2a0f84268923083ab02dc7d786e307523ddc76984911bde05640b383a4815f341c01d8e2d010603b473b80190dbe40f2055c08300ce03b473b841501a20a3407287950f8202bc80881c71cde11347074013801a39cc0338e7901da39dc07580e91cd238b40098e75011202ac73e828d0c761372055ce7506c603a471680eb1cd2039c683806701da39dc73c841501a2180c0558e7123ea0f8421e81910f2e0a2c3c48e6f29f2449470740ab80820e641f187990f2e064412987770f120a1c1c087d71e15004e0748e2d037a03ac734806701da39dc20a80d1002610f422180e507c218dc73d8e7d0566399486d81d51f5e02aa159d0ff25b6167491141d581d639a41af8e7100b20e5a055c0ed1cee03ac73480e51cfa105406884430c6e039c68387fb0b165832009c0e91c5a039c683806701da39dc20a80d10f321e547d782b300321eec808801302b2058470783a30922530a006ce79001a075473a80ab1ace0ace07380eb1cd20a341438e7d1cca376468040ab9cf203b473b841501561bb437886e30f3a167c73480f501e216a2055ce79001a075473a8371016602ac68380f101de39a4716828d050e39f473290ff0bc20f847a58277251e391c6e1959904264cb2055c2b31cd203d40ea8e75015603b473b841501a202ec18d86df0dce1ecc3ce843d07c20fac78a86b71ce10c6e18d8e2c83ab03b473b84150f6a1e643cb86e30eee1e2437581d51cd203ac07a80f11ace16a67168d07063700ec81e41d581da39dc145828d050e39bc73e8e650f7a359c1f282771c8e084c0ea8e710472017ca328d0701de16a418d8e2c83ab4aec26884d503aa383a2d4c0bb01660da401b83b51e8e16a4a2d47bd81ce341c73d8e7d01da39dc11c8e7100820f8c1b08f0b0702094c3eb47b581da39dc068843d07ca0f8c6b38e7101d639a414687b4801b03b473b8e79082a00346b380e701d603a4734859f1a0e38b40768e7701a205b43ddc0610f321e543718019000601d22cfc0ed1cee034422180e50c6e39f473d859f2c1900360768e771cf2105406880bb010600346f78063038e1f0437e87950f7a10f41f083eb07ca39c473a8f150d6f134428984912219003604180ed1cee39e420a80d1017602e4059800d1c5a03bc9978d071cd2018435b9011015e383c8978e6e8f6b39f411c8e7a8d6f03b473b80d10f2a10f4072946507d639f411c8e70801b020c0768e771cf2105405c86b709221ed43b8801900c2)) (q (ReplayFast.packedGroup 6 0x21c143819709ba1cac9504011800a02e4009400d82b20b4418b4001800639e401f8e2d037a03b473b853d082a03440418055087a1e5c3ca879b0dd61cac006883703e6025c0ac8001008a00ec00c8e471a0e3d3415a8e68801b00346e1803f1c5a004405b81a1063501560768e7707d60154738400d81da39dc0018e79007e38b429e841501a2010c0d3800d1ce2015488e809680ab00440768e7701760f841f292311ce900fe00280bb016e02e488780f51ace039473440118006001433984e700220012006c3eb223a4242001c00501da39dc0688003018a38b40c8800d1ce203bc68380c30592010436f86e10dca1c4c375872b007e383c02a90911f9a07cc6b3853501d62c4c73484d106aa063c737810302f50156001942501e2359c0628e2d007e383c0cf8dc300aa00140068e7101de030c05580ed1a0e0b2436f87711cee02cc26892bb1cea0dc4913403f801a39c407680c501de030c68382c90dbe1dc40028e77016e044c77392ff007d03c60068e7101da031407780c31a0e0b2436f87711c5a001473b80b7034205847078e7502263b9c26892ba81df03147168005016e039c6b380ef001a39c40768e7701ce359c0028003018a38b40c890910dd21c4c0788f5d1f2250946f7885d1c1d03c607880c51cd238b48128e6e81df06840b1400d81de341c0738d6701e200320c8c1bb037239bc0bdcf5d1bdd03be0628e2d000603b473b80bb01de37bc0aa910d1ce505860d382b882ab125c3c3410f8e7e383a077c005000602dc08782d102ad030e0628003000a19c433680b702b2030c0b040e584ee09b47238e65042a0982062c0b7017202ec8878d67016646d4006c00d1cd100fe2688154801b0014336867301720312001c00501da39dc248800d1ce2000c0728d072b7e1b7c373877d0e0e1dc43ce8ef11ce612946f7803f1bca39bc70795c10226370c0778e2d0b5e13442708155a57639d2077c53f07324bfc73a40e5800600347388491000a03b473b80d1016e039c07780e51ace38b473984a51bde14fc0dc86911b860554376870b1bca058e87c8e0e82ab03b473b9091034203a69608e0e8007000c0778e2d01ca39cc25281631bdd03960068e7101ce359c02380ed1cee0fac2488ef10efe1e24375817a800705640068e71000a03b473b8d0701ca39cc20980e9021e430c18591351cde000c6b340e99a0e0394002866d1135039625289ba801b03b473b800d082e104c31e8e7c818b09b4abf8e648027087c130400d801a00140628d07002605b44dd816b1c5a0c2c3988dc2818b001433686730166014c06284b106d2487c7c340c581de38b40738d6701e239a40298491000a19b433980ed1cee02cc185810f094a50ec73981711b86069c02191051cea0dac9148e4f043e1c6a009c00d000a341c0098def06163e1a009c0ed1cee004c716853f066a12440688ca3194a06e401f87110e161e743d48729251210f426581f70bf213f48d2403f802638b42488f7105de0d2a009c491000a02ec05b80b9221e359c76986df0e0e004c6f78de51f22383a009c0050616043c86181fb0c31003624880050ce219b433980bb017202cc73780031ace003471680ef236a341c734828b002607040e28e0f1bde1294739803f1da61b7c3be9529042e39d201fc16b21d6370a009cd0700c2020c00280d10f821b7c6808ed302d60b8c6e1400d9cde00346838053001a341c0788e6906aa0a2c0dd80031ace020c248800501da39dc05b80b30a7e004c0ac816902c6370c6f784a520da39cc90f806706ba0f7a009c08310fa1b3a006c1bb0006359c041849101da39dc0688061007614fc0b6800d207a1b7c37287070f821cac19d8d0b23820cb2001c0ed1cee034407380eb01d2341c7348e2d06aa06ec0068003054d003629f816d204e40f2002c0ed1cee034400681f51a0e004c6b380eb01d239a4716853f02da0314738815501ca001401f903d1cde1b941aa81bb2ae1039620b8413082239f47398e75093a128c2009216807f05540098d67018a39c402c81f51a0e03a4716816d01da39dc29f80eb1cd200340688005207a57ac37386370c761e7473e8e7b087a42841f0836d0b2d00160aa8491018a39c40098d6701d238b40fa8d07001a03b473b80b3007a00fc6e18e47000a39f40728e730f0e37bc253849f0eb903960628e710026359c07581f50472519a002c0050012000c0aa849103ea341c0098d6701d238b40b680ed1cee14fc0758e69001a0a34072929f0f3237bc7d784a5074639ca0aac0ed1cee064473984130026359c0fa8d0701d238b40758e69001a055481e8003054e0e5c73742a782da01840dd8d5d054d05560768e770026359c0fa8d0701d238b40b6853f01d639a400680d10dca1cac1cb81551cdd0e5e05d854d036906460628e7101764432062c1f51a0e004c6b380e91c5a05b40768e770a7e03ac734800d01560b2437286e70e561e741cc8e750b3e02b44af83551cde3e1c9678f3a802707d4683800d01da39dc05b83971ce2004c0ac89bb02d644d46e18e73094a0312009c3971ce2004c05980bb001a02e40c88e2d236a39a40fa8d0701da39dc76986df0dce09dc13687710f3a391c732900d04d239f42e885e11e1639d21cbc0b30176003405c81911c5a46d473481f51a0e09dc1368e471cca017c962857f28c9) (q (ReplayFast.packedGroup 6 0x4af483080c5090a081422595a100190816788842700ba000483284570b7e39ea04bc0971ace04ec1b4800900260f841f28e75085a3c5425683b28027001476986e70f3a1b9439580d3001214d421e8415082e104473c8e7d1cea4bfc04885071c1e39a468580131c5904ee1b48005000203f408281071bde383c0df82051ace005409d87110f3a072c10ad0411cee00042d680090a6a037c01d420586d204146f781071c1e06fc07e80090a6a001400a813b0e163d0c39486e51a1638b403c8ed31a0d07de2138f4083eb13440cd40cd8f321b8c0664103801214d4002810283ab3df468341cba1ea341a01dc3e108020bec21e402781a60014769803b0dca39e43958026838b39941368e68832f06e43b1849702aa1c920c8ce7d051a39a2023ce0f008e002429a800502f6431c1328ed307c239dc73a86e5084a1cac6858e2d0a861cc4910869d1c92496478a84aa82f73b4c0698ffc82df025c6b3416d850a033a07acd07000a3b4c07a4163a082359a0acc3e51acd05563be87070746005c09d409780023e2201dc0e3000a00ec76986e10dca1bac39580972336342c1f081d4820756fc373879d0205049e685804e8207030c41140f59ace519c7df8d6c818700041f080c2819b3b4c027cf891acd00362e78e7a8013003400484c5260e00041a993ff291e4c1419e8e6f21560aec7344009801239c40068001009e418466280cd1cee42f429484d1000a341cadf86df0ee24aec73a842f28ae51a4298404f9cf2418402740f18a76467c81e404f8d42013c0788e2c809f488402740f1801239c400280010a76184c7398f3b1cea0d8420d80f11a0e010406d807511321b7c26887711bb60f0c73b83e1211503c60068cc502e2013e6f78495006900260278e73001203c473c8493006903c60068009260e33140278e73006a03ac24b8def02de452c57d40cd8852533ca2b81db21d90026248804f1ce6039c68380f107c203347a180f51cee0024716805d001a001400093031c1e37941038dee8013104c62687991f5e1b8c1d18009207903d6002840307fa359c0558e7481e3013c739800d000a0004a86836b1cea02ac074d10b1acd039e02e80011e3903363728005247e3b4c73b84031acd031e2be8d6c809f0174006901d06d20e541f0804f1c1e03140188109020a37bc063855b2642516c3499306818f0da40029171076e0ed4a4e9075140a39d424880cd081e39e46f284d50e121e241e3826323e50316062805d203a0da41ca8001121e09d47c495d90b8216fc52985b2818b01741b4901d005a023c01580c11c0657440638e65076639ec2e0835300da1bea027c001001a4c0c26f810700ba0b7c099400d800a00340274015892212541d984331cf1003600a8e7301ce0da40068e7701da341c06f80c51bde0014000853f0a7238b473c843303a20ecc24892c11c1e37947a186e51da6561c6b38e470116185409381fe81cf03b4683800d1cee005473980c51bde11ec0028e7122ea56fc36f870701de14fc0738e2d092203a2077c0052b7e1b9c3ce86e50f4e132c1cc84910f3d03b600090bc818b003473b80151ce603bc73c853901da031479d40efa13245d47a440ed9cea39e48988b77033a54e2062c00d1cee00547398005094a39e429c804f825e24b200ac00d1cee00040768015018a12440068e77000237bc0778d07009e04bc7cb40ef800a48fc0aa8f431c5a03a66f285af1c1d00560628491001a39dc209839f000a00046cc80ef1bde12cc2938525019e0a1400a8e2d00f2341c06f951701d103be0068e77000203b6076853f0a7238b473c81d102de0812076c0c50922003473b847b000a24b426581710f4e48fc68340c5806a04bc06240eb892e03140b88dee81cf14fc29c8e2d1cf210cc796407f800a3b4c37286e70e561e7403f8493092e39e46f792211c5a14fc6858c4d1c1e0f942e98e7480ff001476986e50f4e1b7c38380ab099639d429f85391c5a39e491085d300fe37ba072cef1008e0fac2ea40d19fa2101a062c493092e39e49658dee81870fac01fc5ad1acd0036000800d007e39c40618e7506c2422ca3a8e791ce611ec00284930da600d423c8e2c81870034000842508a900fe0068001211639cc02e800527ee1d3ca3a8fa51cf239d4249916b1ace02ac78e8d06801b0004235800d1ce6109c01f805d090a0e347a3845b21063c7405dc6c71ad900fe243866b0ce6119cb0c400d88d600fc243917508ce003201fc03f1c5a11ec002840307fa359c73a83630176030c68380ab0da612441198e78818705c437c40bb87fa39d401f8e2d07c211ec6f7849706c6001436995291f4239e43c184d1085214bc7a181d700ff3794707403f800a00fc201848507fa359c73a807f00f205bc6838def016f125c055d0351da501fe0028001040a072c0e881cd12724b0c73c8f13128500fe0028e71090e45d42338f2f0b5e488473c8e0f1bde125486e8e90801b3c0c7398035092e124c6f78e7903b65052002c00102b200347168005007e341a02ac2a108624112022c00120ad00fe82b89ba803303647f480968027105c20a8e7d245639e2008c3eb0ef500360b68d07000b0564001c07f000302dc002803f0002359c073800d0002359c0738d0701d639a40018e79007e38b40768e7701a2004c0088e64802701840de853d082a) (ReplayFast.packedGroup 6 0x42c716853f004e341c0298f9725fa0602085c0f506d200040e58105812200246e18043000a3b4c0bd83e11e2a174c26880f91c1d03d631b8e7701b200246e1804301260014739841300320f841f28e7501220dac0858e2d01ea174c8d0957b1c1e122426881051a0e03e40c9410586d6041207ace771ce6104c31b8005000239e429c95eb0886341c3ca834901ea37ba085c4130012370c021801907ca39d41f080d9000a14fc7ad879b0e5607cc68581bd1c1e174c73c4109800243d2083c0091b86069c29e8026820b014c1ca4103810600246e18005000203fc0e386f729560a143848d4d0dd64a3c71640f98012370c0d281010dbe1c4c0c780010386070473c8e6f085e48048dd81c481eb05cc95540f19b5239ca076c0091b8603fc0d38043000a0474a0840e98012370c0cf8101000a03a483c8d0701d639c2028c0011f4a10940048dc30e2e06340288e690f020a7c51140518012370c08081b70e2e063c26880011f4a03b473e8005018a39bc15280511ce60dc47a591950ac6434a028c1b7010a019c210805081db001415082ad1cd2031473740eb86d6014c94940e98012370c0db87611cee036c30e8e711e0a134439f40d1836e00246e181011bde034468380db0d72187438b8e71031e039e2688f0481a3077c00481811bde370c08080050df239c483c86ff0e0e56446f280cd9ce61244b0a40c581c240e2061c0ff093249ec94b40b59d224fa483c40af8ca63c7c2c140a187c20f941ca80591acd025e1b483b3081e3cec73a8e771a0e037c0048dc3007a14d4002800100ea1b9c3ce843d07c20f94074407f8012370c00281db03a2075c6f78e2d1c1e067c3b140799fa2359a027d5bf20260e6201fcd072b7e1b8479c92e0802703445a040098002002403f8e71009e37bc082803f1cee030c03c92c9002501e686892210a9900fe01f8e7300fe109c03c809721a2121c33586730e1d025e0278def2592025c6834079807e39cc21380090a6a001437287a700f20ecc24884cf1cf6013c6f78009007e39cc1d984a1094a41847a082e300de44ac07d800c80f31b843ba86df007e39cc213804f1bde01fc7388005000200941ae837106e639d424392c9040e341c716806101b639ec03c85ad08ae46bc6b386431cd20f9c1328e7d051a2b840f0911080f301fc738804f1bde002424392c91a0e01041f09147070215b4791407789be383a027c03f1ce6001402780330212042c0838e0f00ee01e473b81f701ea1b7c38380151bc901e603b8d07009e041c707803f1ce601fc7388005020656fc20b86df1cfa1c1c87084911bc901de0278001024a3f12027c0771c1e013c03c80ed1a0d01e6716807f1ce2002429a80050002011c372872b024d013e03f8e71001200040508e790a8639dc06180790027341c009804e814301dc7078005000243cc7a186e5012e3f5c6834097800a02ba03bd0eb258239e40e38495026a01fc73880090a6a00140008e2d217a341c0c28041008e03c436f86e50e0e1e9c09f84cb05de11ec036813303362d5402d806e808f010481e403f80fe002429a8005008e11ec243810b007e37bc24b956f0f461df438383492a52379473c85751ce900fe004804700fe121c085917521a211ec738835f0a6a00140009221033a38b470786d31cf2584c0b88d070082036c03a86e10dca1dd439580b51a160f8401f40478002013c1cf80090a6a001403b8e77008e37bc24b80350966146c2918543014238b40628e0e808f025c03f8093008e102a04bc07f1ce2001400085ad1ace025c73a83e7019a37bc9648d0704ca3b4c05586df0922124c3b892211cf2334471681db06ed033604b8e75083200042d68d6700fe39c41f38005092e42bc7d0878309a23d0c6f28e0b1c1d025e00085ad1ace01dc73b839f001214d400280471bde125c04b870d0a8638b406295ad1c1d03168168d0a808f01dc73b807f1ce2002400292c91a0e3b4c36f877d1d2239e42a181db2a4e38b40b08046812f01fc73880090a6a001424b90af0f063d0c3dc8de51c1e041c97f8e79038e07d4289407780fe39c400485350002104c06180d9020610f4683879900ee3ebca968dee80ff002429a8005012e39cc03f8e772082359c0628e7501ce341c76980ab0dca124c24b872b1cf237bc2a181db1c5a342c07c40c580fe39dc7be8d0706d60ff48208d67012e39cc0028ed30dca1cac3d380c508f65432062c0090a6a0014ab784cb1bde12442498105244239e497f813a80ff025c73980050002104c03f87990f2a1b8c0628e75019a359c7698d0700ee3f140bc8def1c5a125c0dc8154819b10042d6407f812e39cc03f80cd0826002429a80eb1a0e037c21e83e12a1904ee7078d0b1c5903ae21c800900023f140bc854c819b104c000836b1cea03143cc81cb001214d406f821502b210f2062c0051f5e1b8ca94849101d6341c057ced302dd01fe7398413001214d4000807f00660dac2358e752216359c06c83e5002610f4683879902763ebc057407f88f639cc0028001018a04ec68380cd01be104c0048535042a10f46b383e100fd04ee73980eb00690316242847b1ce6104c21c80090a6a001424884cb0f461e943be87992a5239d409d851b018904ee975854a818b10bcaa5923307c2359c06c843c812f025c0738d06812f04ec00480971cee))))) (q (q (q (ReplayFast.packedGroup 6 0x3647398067007603968208e768077005c73a80890002038c29f803b2b1d036684c89f6818702b473782990376005c73a80890012370c0028481008e341c061800b019a01e2068c0171cea0d840048dc3009200141bf87730ef21dc438283c3023e13440cf80cf833a383a066c3e72139030e00b8e75011202b473781bb0532011c68380091b863f446b380d507ce572437a404780c2036c7c58046815b39e400b8e750012370c00081dd012610a48cb8e65015a39c4024848106c2030c683806101b6011c36f86e10dc61dc43ba837f07ce359c04590b31cfa16f440e81b703720aca061c0091b8602b473884811cf2005c73a80050002030c73e8f332166359c04683e7213a040470740c38012370c0568e71009239e40ee8001012610a48cb8e6503be005c73a8293018642d4046808b1c1e354c6b3882d07ce3daa061ce651cd2417c33240ad9cf2077400080930852465c73290411ace09b4734829f1f2a39ea049c0171cea00246e18005000239dc00880e30a7e359c0498d07007a013c81e8e710dce00ee02c879d0076026a049c01100f102468318e711ce6015684c8180802300246e181a7002101363c492bb09a214a201fc5c323cd00c694b84990e221e1485740178012370c0188d6700aa100473883ff1cee005c7078101000202640048dc3000a013401f40558062359c000809c802f033402a8e770062359c1de8fd11a0e037c00b40558062359c028c3ff25b900c60048dc3008600c471680d5034e01540088e7900a2383c2708f051ce21204a938def0fe614d49594051806238b402a8e790012370c0d38011020206dc06881db00a21c0c3ad80e91ce21c9c7828715105101463948050806302440048dc3000a00c468380d31da6024c70781a50c3a03e400880e71ce1024e0188d07000a024c7398ed30dca1e9c37087750dbe1df41de80ef1cf200246e184e1015a3c147978e71092212041af90af074e13341c184210b8d02b61de803101de39e42708d07012639cc21780d30012370c73b8011035a549c79f80cf1bdd024e1de803101de39e40e88d070126383c270819881270dc40048dc3034a0412018c0091b8600140568371021239c424080c31e06024c00184911bde00c4707928d21023792018c0311895030e05681091ce210b40048dc31cee00441f581a51c1e3cdc6f780cd01b2105424a810280630dc42168f4722e23cec04880310042045408984af141257fa056c009015a39c407580c2815b39cc0018def092e00246e1848101ca39cc1af80091b8612040ef8043000a328c652849701ea03f485780ad140103f624080430efe1e0c3ba87a706fe132c27c83f30a8103d67498f451d21030e73980091b86001473b801101b206940d68e0f1e6e37bc06780f51cf214e406140f589c210bc79f40cf8012370c00285350186033673c84e120fd030e24b8413038e0d2406187950f46110c21e84cf0bf234f2001c173000501561de80ef0012370c0218005000203540de81a70a76429400881f307c203ac3948e711f5e3a4402a8e72812700246e1800100aa0ff4738848107c20dc42168f4722e23cec04983bd000a11bc0668e7921d245e4067845b0a6a03bc07a92431c5903d60e98173205503be68380d3002d033e0048dc31ce212048a9840d1ec24e3426295bb227e0ccc5b140cd89a200246e18005094a13846f78e0f037e37c202ac371085a3cec78a84ad08a9005e73a80091b86341c01e8061000a015473b8539082a01d4af586df0dca1df43d380cd002e39c42408e9101de39ca066c7b30efa105429c8e750012370c002842d086239cc73e849307521634304884d0996133c30586a30a220d9423f90111ec5005e02a8e770a72341c20a80050012370c01e80750dce1e7421e83e10dbe1c1c7498def0dca1e9caf5863701220184000923109a2457c06680cf050a4044707810d07264f3c00b923b1ce603ec24984ce819b00246e181cd03a6043c71640559a0e0004212805508aa00246e1803d000a00041f083ff1ace05ec0d381a51c5a031e9818e0e80ab10e40048dc31a0e00f4002805507c20ffc1fe848f0896359c738848102f605940d385fb15c60afc32040559a0e002400080c71e0a457c02a8440818f14d40048dc3007a0014738848100ea1b7c372877d0f4e3a4406684ca80ab00348f280c70725014e0048dc3007a001421284271cea39cc2498027a06a01d2006c6c70012017c2bf800d08960e4c82d9085254900362bf8f210019006614d93568023009c00c9467003239a4008805300be15fc136865e8033009c683801100a6017c0048dc301ea0404707808d01fe37bc00580fd003239dc06c8043000a00040bd8ed307c20f943718e7506d648a42e982131cf2399420a81071c5a015478d8e7d1cde07242de4053804e006402940f58012370c0218005004e341c7ff8ed280a7024c0008d01288e25d200bc3e102ca005c1c98f3b0876017c24880fb099d009e0848010802f0dac9488f14802339dc73880050012370c84886ed0e0603642409079002e004200cce7701b200246e18043000a006473884812122004437680170435006631b8e770012370c02180271cea0f942088018804f03d41b486371cee00246e18043000a009c73c8539082a0064af583e11a0e3c540299290804f03d473b80090002) (ReplayFast.packedGroup 6 0xda48a99061076240841c98a0501f6349a00ac00d1cee000c73d82391cfa0da400b8e7500120ecc29690ef22a641840509021072603ec095934916922fa2006ce7b0026000c0008427002a422c0068456802b000400195c51ace4af421380171cea39ec11c8e7d083a00246e183e1002a37bc84c84a11cf2454c27290210036116c29a80cf02020694238401b802602ea00ac001000657146b38427002e39d473d82391cfa10740098d07001638b400d8e790a86005200dc0131a0e034c0048dc3007a00140e381032956383c38481a52b85004e08480091b8639c400b8e75003639dc1f1848100260024247401b9efa000c213800b1c5a005c0048dc3000a39c4240801b1bde07340b98f2b214e418c24790ef1ace23dc0ce81a51c1d006e73880011f4e391c03c80091b8603fc0318481002e39d41b08049011200140148027003500a600b8e7506c20f9c0048dc3090201240148227070900a60048dc301fe120402480050ef2009e38281208007010c0148e73001638b400b8e750012370c00280311cee000c7958d07007a037c0134003801638b40148535000600c473b80171cea39cc20c803b1a0d00c602180291ce6002c71680171cea00246e18005008a14d401881731a0e02ac6b3952920821e0c73887a723250116021800b1c5a00a400b8e751ce60d8c0048dc3000a00047958d07007a02ac6b39529014a41043c187751ce21e9ca92848107c213349a882d68087002c7168029039a00041018e73092639e40058e2d0052005c73a84190a6a150c73b803b0006341a01dc00b1c5a005c73a80091b86001401e80df009e01d473886e70f3a10f41f083e51c46359a018c00b008a38b2014ce731bde125c73980171cea37bc01495290012370c07f80171cea0d8c20c800500021dfc3c187891e860f14ae692971bca57041778e791c1e39bc04690b31fb247ca00ac00b1c5a001400080531e4e100c00a8d6701a6545c06340298012370c6f780ff002e39d47398419001638b4002800107c200a473b803b1ce200c40298e78807737bc0148e7707c239cc0058e2d000200ec6b380431a0e014c73c81c70096035c87b8e6880a7150ca3a404b8086341c24b80091b8603fc00b8e750832019c0448005000252ac37b870b1cf643dc00a8e6908ae48b42158e7c8087005c73a8005016d00ee072802987c2005c73a800b1c5a0f941f18d671c4639c2005c00b0125004602c80010131002e0048dc3002e39d400580111ce2010c7078089083606f401d80471a0e137c01440438202067c26a875b25163a3a01dc001007612440218d0701e2124c0054043802201c4021403b802200ec021ce7103be00246e18005030e12042478926807700ec6f780091b86010c0808076808700ec6f780431cd23c7c72380a901460044738800b037a005c73a80091b86001400080531cca0a44149820d1cde39f4025905d0c8e1cac046808b0a6a353c0f94053807637bc0218e69050a0044738800b0012370c002808f00a639f414c8e6f03b2202473980b50012370c0d3807880a7005c73a800b083600246e1813d0c8e074c29a8e0f033e11c2021c00105160a1c1468e6f1cca39f4047905c807700246e194110076341c076807880773d0c37280a30012370c0088e710092001403a40158c92190c0c84011801600246e18011007637bc07f8015014636ea00ac00b007637bc00a80091b8603fc00b8e75083606f404480050dee4a7c06d8e6921ee341a00ac4910932005201dc0111efa341c01d8e0f011a074c06d8061002e39d4005841b037a022400280010a76014c0b6872c8077341c06d80091b86018400880171cea002c20d81bd0112001426a8e8f0e321c4c0588725050a07c415b93571cd1005695e8e72802300246e181a702c5002e00b8e750012370c73c800b083239cc0088d07007a40f436f8707007639c484c83691bde0054a08403b9cf2005c73a800b082239dc20e8e7d0012370c0088d07007a40f43708775000212041b0837f07c20f9c1df8d670e7e022c70781d721fa04f47328e6904d64d44723401183be39e400b8e750016106473984111cee107473e8009002239c401484a50ca900a60048dc30902077c00b8e75000a37bc0c080ff20c603346b3401180aa1be2005c03b1cfa02b473781bb1cf2005c73a80890012370c000800b1a0e00f406d903d01ce1b94148872b21fa010c03f81d71ace14fc7078e77033e18748208e70801700ec73e80ad1cde39e400080c50016030c14582911cd243f4008964b1cf500460048dc31cf200ec73e8001015a39bc062800b01860a4487e81d71c1e067c08081db1bde06ec0ef80051cee004429f86231ace065c048400b9cf2077c00b8e750012370c031800b00ce37bc73980291cee00446b380d91ce212041f180d08053019c73980631bde12940048dc321323c0c73880290902225a062ce7903be002407180d501c239dc6b38e69011604f40ed89f6818700ec73e80ad1cde06ec00b8e75011200043e0872500863ee46b34043837600246e18005034e00440628eeb1cd100ee0568e6f0376005c73a80890012370c14c80c31ce200ec6b3804301aa00440ea80e780c2039a01dc0ad1cde0a640dd80171cea02240048dc30076341c030803d01b6039e7c5903c8077030c73880ad1cde0a6473c81df0012)) (q (ReplayFast.packedGroup 6 0x3ec00b94bd00da1b3405b857b103614ca05bc01700da02dc36680fb0c96408c2399202816f16fc2ad82410fc502d64df8a0313b20a3c4f240b18c06194432685bf0b8a45140328017013a0e6c056c0fb0153171402240a38c9a17140328651222e112429991450b7e027483f80170026028c1a9843708e65584054830324060b9c0af811681530abc18e849f2395028e32680650b8a005c1a58327055e1ebc1728c568123536c5e98339072101c60488c4080cb451c009c0a300ca15fc0388012814f096c0a940318bea34f2009c01300ca00c405180a5002e0116324857f044a0baca6b848f008900c6acf80a28027028c03280a5209e004c2df86510062005c02c8225045608b41c594d7008b029c03a40138a8a011403280a320ce16fca5e86cd0af614cc86c82e505c20baca5181830026129c33a4045808a028c83394cd21b216ac17282eb09e613aa022c0650146005c16594bd0d9a0ac405283d9221200cc23a90d91ab228540ca94d709ce140c02280a7a43218fa032c0650a86335ca66865280cb005c89585450eb202a403280ad014e0cd4051904f014a077c00b8851117602bc435821d06b102be42c88e5117e0f0446940ad80ca3b44855864c81570d1c7618ac715b101960518545015a019405594f503f2005c89580a9209e15e417594bb21ce0d1c6c48ec51ba2386455f81a50de502b60558017014a002e036800a80cb028c7689073015607f40e682e105d60bc486c864d00620bf40328eb481570b9405140a99a7601da052c5c520a6029435740a3814630242e290530cd21aa4052d4e1000d024e8698f110125028e07d801703be4d24050c06b01370e6c5d68af32bca2a7204bc6872761024e1ba8586812315540488bc1188e308c2f986111f190246343868d188d01fe59d8b23167e2c0c2aa861109ad01162718045175901de3ac8d2880e73a8c72d82531a2d016605f80c10c6900c600b8b330b6207f200bd5d10aba005c22594df0062077c02c8fb32a8e36b432885c51fca180c11f8073071a0e3c1c48b67233a15fc20483d30bc244ac82580fb00d615aca2a807700f20b9c10392370d7e30b203cc221292a127c397407792a61a1c39d40738062005c2ae858700e3413c20640598062005c2ae844b29be3d7a018d147002f01c42e280591b5a005c2ae9547077237e401886432a46476403980fb044a05f4402880d0e861dbc33b825900ee2b845a98c85151501deaef8601049209f415d898280e701ac5a889ab15e6025415d8d7b1afe163c6b2403180b201c42e28dad002e138c96c8df92bbe1944301803101f601cc5a88bad13562bcc19a8501012a180415d8c8d117900c6038857f044a016432886030b8a36b400b84e325b237e42b6863700ea05f4406876f0062260c4d68c8512d900c60be880d0ede202c3e98737100e19dcaef807711262b845a9889516960aec9918ff124ca00c412b921d067e07a426e92611d5501de28086010ff901d6aef8b5113562bcc04a82bb191a1af2039c0fb16a226ac5798095057608646bc4071a23e15e48b94063927a025447c405980b2157411d40598af215742f591430c8a46b488f401780c6005c82f8aa2802f018c2ae95d11036016416e94970af208ac11182e506961afc00b82511a25018e038855d0b0e160c0318643026e524425640718aba161c168920924160cbca57807280c7157402c8587224603ec2c195d1137a37b41a594df0a9a460411d83d5088e07ec193827080c31e3ca914059a98e36b202ac21300a7098c9de930a809f2cfc63381ed1415013604a8a3b03661c8c3a4404b846e0002024cf7d015d01165798d411539010eae895db0889010634087cd0b2500ee7f0880d0ede18e41a640318742155c2c840298c064ec2013c3211d41009619c86070d124ec200dc2bb002b0cf49d84013893e55a2008c5ff100a202c40687c50e860fc439b876f24be0a0c12b8ff1008206ac0bd400d9a06205c7588d2104a6398a005cded1d6900261a9834b013e1112002c6810d1d000e6f68e3c800300040068e710026000c0058e2d002e39d40048dc3000a455c2408927030612a400883e71ace0f843558b630e96068a008c001000a002400691571b8639c424089270026060c0a195f5002e39d40088e7908360d84683803d06fe1dcc3b883c30c3613447738e0e802300040068e710026000c0048dc3000a129424e81830916578a000c00b1c5a000400a8e77002239e40e8906e8023000c00883b3004a004c683800b1c5a001400d8ed3209a359a00dc0171cea106c00d800300220ecc019800d1ce20d840058e2d0dbe1dc41e1861b09a2312c707401b800600441d98025001a39c400b8e7500020f841f3809b1acd005600b8e75001a39c40098d07000a56fc02786df0dc214d43b8804d257640bc73c4011801a39c40098d070006005c73a8005084e10cc73b8e792b7e013c01a86df0a0a0d42006c0131a0e000c1b4800d09224af41d98e77081e10cc00a400d801a39dc00b8e75000639ec11c8e7d083a004c6838011002b39e429c803a8023004c01a80110006002c716800900020744252818303fd004600a800d002e004420440158a6a004c683800d1cee005c73a80031cf608e473e841d0012370c01e8005002a18dcaf54015802a00340018e7b047239f40098009012e) (ReplayFast.packedGroup 6 0x24dc01389332bbe00ac2ff89310aa2356c5488517035623d2008c56d002624e47f095df002101c60388937123224e41608fe1101a1dbc039407192320b0431b85fb058a242c038890126720cdc3b387572ace0624485891912020cdc1e6834b0a063a743d585b709a645e449540719216246403889311f9624e2038c93912320c8448585fb004e24cc64283390ece1d943e287571dca15bc1ee802f002615ca013c027120201c403b8165073a1fb43ab891924fa242a013c02700e301dc0b286071271009e03b8165057a01c41ce87ed0f8a56a4017807b12621704162802680f701dc0b2839d0fda1f6411e890a80f317d4053407780ee01c449c86111ec224c203bc077002600bc48c82bb0c66242a03bc0711272246400d917b120101c649b891912723f84406876f00e201ce7f7890a80e30aec48c40658582056a031d1d306b500ae30f802a80371a2c00d40619c2e477a007c627001d016652e85cc80ab1ad428640538bf644a2010d0611dc615342a38afb1e1a43b401081db02ad0136a4c8f691a19001e19082e922a6001a022c2c51d3900ee5c68bad153a26ac579803383da092a017ca9517322bac19c802f05ee2e5a017c02f0fca2baa017caeb02ca2e6454a8339005e2e5c410803b206e34f429b804c805f00cc54a92b7005d00ce0228a9517320ce40b28b8500660c84125803505820c8c1008e3d1c6e0b1c7fc4045952a28dc95b89a3008a01360178b84808b2e6419c95df1ac6406c0f6865d1b223392019cb8503da268a017c16517320afc7f78769100e3f845cb82c51eea2e647f787651dca1d9c3ab8339146e0d2cab38f8f0f563a740c484d3000e49645bc402d80c2447a015c5630b860cc200fc6a3100a202c3a186d91dae22cc07b401d9be634440ae8dcc802f4c8c9748766802708a44974011900a0aec0089382801b0f8416b400980121714006806500a6438c5b1867b002e003400485c50b7e01ac5d28bad06264752004c00900ca0074015801300662c1a009c013001200ac8778065003a139400f80bb08a20154a80851f0a3a011488b8439076613ac8c28189001a005c96e8053003a13942818035179600b408c815f02fe0f32016d219003a00b41bd85890b02089433486a716a226ac04a88ff009900b60178689005901567d38b82808b090c295864c805b13942818625005e486401680450562193430186c115ae209c33d86570ea228bca298b5c80a70194004801705a50116016802f24a225643908a2c805f26b43908b52805b2b84390898280574cc4015401f80ca002400e801f26920b848c6401f80ca002400e800d002e00b421c875909d6062400f86690d2e16041bd802f0232457c7a98b06805f2d4439089aa803f00240328017005a0b4c00f402d8012004c00b85490a3a402200fc065002e002400e875900ee13ac28f90f9160e137c03d8021250100762349154801b004c2a380650012007c9c6800d003a1acc33b85030a3630f4351880510063b9484b92d72a9e26e2015c0650026005c9ec93450a91007e03280fb0afa15fc00680091ea645548b38b06801b019407d800908d235641758fcf1d5a45742bf800c803b005c032801d05a6002200ec0090026007428d8546803b005ca1f400d80260b941758d151c7e36246e881670245002ea608582801300240098546801300247b080090b8a002c00f80170d3e00742d8864c8013005c032800d00160024281869f005616fc8c1806b00e200b40ed85b11bea0aec03f8463164500b659c90230ca100ae005942500ca1a7c04e800d003e140c00980170c9a007432981d70b6210e49a4938d06f602d417282eb1aa50076a1290231e69003600b806501f6003402a800b0d3e194cacf82e523d9003600580170b7e1a7c00e800d0ca1007603280170d42002ca12809d008a03ea006c5b11671002e009854d00ca005c228809d001602a400f801d0012002c00686430c9201cc015858706f6005c00f8065224603ec9da8a63003a024c004800b001a190c2288649013a148c88b843918b20b6c17380a322a60a8c9e78247059a01e449e8063192a47f2015c01f003a03ec04980090016003432186490a4619bc3348cc900e6028c1829536801b1924321845100ca0274ab08f091f4e1d4c935817707d1002e2288065003e448c04e8017003a1484004800b0ac24924015864d293e00347d390f50b1100362af86690cde003411282e5045a051c03680748057002c8918017003e00742b0924900a6148c88b845100120a8405b90ab01560b942c48f7d0a1d002e228801f2246005c00e85210b060154005864d016e42ac17280aa8017160ca4f881b05ca002a00ec699271a156c9a485bf00ca00ac8a994f3003900ae02f855b072a45549e79495075d007e00b806507b600ac89194cd003e01643268651011602b4021401f811600bc00f85bf271a02bc1ca92b900d900ae06080bd0a65002605880bd018214cc05880bf017a00ac0168603002e448ca66864d0b7e091406180fb00120b8417295db1f76027a061c8e111e2184447240b1816202ee009854c8163180c05880b70176192485a86cd089211443c0902901560194926801707b6004c17282e720fe4d242c4806b14be024c87b8db313a62aac860847c8157019400b83db20fe02aa05dc5c520a64d6c3669022816f))) (q (q (ReplayFast.packedGroup 6 0x497c39e899080ff3f84406876f100a1f1433f807b00ee32149bd925f158618c439e897a80f704e41be4077845215b403b83330bfe108c27d813924fe01bc03d8805101a1f143b7926f0ae6153c0168b1d165a0eac594407b8d463f8432d8b2d0776252a03bc5ff0666108c27a813926e2472403b86a30cfa34cc1b7407789f604e42ff8805101a1f143b785730a9e00b458e8077164d00b60168ff080ef4e1c1bc400d801a089403b85fd079600341128077086a01ec4c589f305763f841f8880480f7003411285fd09f2108a03bc00d044a01ec3588c61166a27ec0f6807680f718041f09389001a089433b87e1100a01ec7f089fa80f719dc67982bb1fc22cd203bc2bb1fe2505c51d40038696000a039c9f11291019632c857d231101562e785cb0c3e264a025cbef153a369c5c0403180da019402a8073006201dc02580fb025e496c11592a48097012c03d8c310bee30fa03dc5f10bde30ca025c06500aa012c69e8c43186e22249a0407780ba0194039804b001201dc69e8c43186e3cf49a0837b044a45d442a806e80ef017400480730bea17fc61840318096233401888c880e7019402e80550096356462c925313c60024984407180120592032c06516b601c425c86830d462014a18804b270501c602582ff00e201cc6218bd11fc101ce03882ff0096154c491407180ca012c6188031131d019601a84b916be00d403285ef0d661a0c0258db480cb01cc02ec05500960194097805d00da0b4418f927f09120894314866b091e017c783945f063252040a282030132354c4eb931d08450196025856900622fd202ec0fb045a08ac097806d063e122477080b30bc604a202ac011098200d2025c04b00aa0174038806509721a0c03b8ef306f6019434186a3100a202c36c86a1135e13c442a826f0fb901de5fc84f5139901c602e8055009600d434186a3100a200c3e28ee500e2269c779926f06f60894037899f135a21543aa816480e313d45be84f5098224ac19986830d4620143e2888924dd01964a889c280bb015418389a1005e11ac70b95a108da09d202ac6a100ca25948ba8ba700aa00bc4d3838d1699015619986a100ca25948ba837b22be017423488ab0d7619fc7f088050f8a15c42bb854f044a01bc235812f00aa48bc26085ba80cb012c35d80650aa601c433f8fe1261a3bcc402880b044a0dec36c806f22ea01dc1378c1280ef44ac2818091104101c6350881109750196025807117a6536c5ad806500e700246094071a2be45d409782890a0209e41c6927480ab1aec1998ef306f2483c61c404b809604e4350895d22bd012e2779076808f329c78040339c5238cc1268e3a801f13ec28486890d62124429a8637001e0f842fc843b0066012c304860d0c1e01c402a8fab0daa204c40c84e90a8212fc1a183390f421c8c3c881eb223601cc02381890652068426d807b07ee117c23283bd079213b43c688870df9011e28484fb001e17e421d853509221a241f080330096183430786b100e23eac2748541097e0d0c40c879103d6446c31b86090e4601cc03b86d50f4212dc02a809307ee0fec0d983bd06f6011c8c78361023257bc24d807f0792117c26f878d091613b446186fc81270254007407f9bfe3c3c674407b89360d9c3684077812a0f841fd8d97008e43ec68f407387c212448e6901f00e614c4217843300ee06841fd837b008e463c6c990fb1a3901de03b807b09be38845ac8e1e80f738045ac8dfc80ef125c7cf95731c3d01ce1f081d703b601cc6f095ef012a06ca039c19f0342136c6d185ad1a9501c600783e10bf210ec025860f0c1a14d424886890a1213ec019863700e214a48e684d100e6079c0f581e300ee06d42988caf03ae076c1a08c9909b6325a03bc42f086632dc65a808900ce0d8c4544073892214d4038852909a2003c1f08637239a17e421d804b0c1a1824344850909f600cc64f9457085e10cc65b8cb506c60f2411a878a80e3003c1f0843b0a6a142431b84531971012e284868908b900ce31b85d10c0e2b5c01991cd123a32ea019ccbd08b232e2007c00f097a13ec2848689009619e42fb8fab15ae13a419c8607097e2cec48f8ee3144d003e039803309f61424344849100ee01c42b1800f0d26012c33c85f700f62b5a025c04b005d01ee30183d10bce179471583b30cc24902038c071009601ec41287d5165e19e42fb8055164101ee038804b09f61ac43d680271ff6313a03bc0730066012c31b84910a6a0f4c03b81310cde450480f8f25219901de1e98563001e1a4c302867308d2101422d9005160101ce0198071009612f4248853500d6158c039860508d24c1a039c4bd0a121a2403988251ece2a0433c85f700aa2e02039c4bd09f61ac43d680271ff6314a038c04b09f61884017404b8066012c25e8073097e01c2039c53500763b8c35f404b8d8a20ac3b78825052e12dc7fa8ae725f22b8a019c03315c100b62ff874323f24772013c67920d5004e1399322802300b40098937004e24cc008802f0aba01c40b28009107203ec40d88de805b004c008802f00e20594013893312020c9c01685bf12ae012c498402d80260c9c480802712660044017855d00e2059488f95e10b0a4bbc8f7893080272464013893300e20594008802f0b8a24e48bd89010036180c0164011923201c40b282290022) (ReplayFast.packedGroup 6 0x3f6c019402d806a3dd401d86830d4620343b7802d15ea26b49578b8e805b1a0c351880d0ede12f45748c851525008e7098e8b06563a7200ec023013e0b9400e4023a9c2007402180230072014403a802d00fb003401740758086004400e80230072014439994e111622bcc4d58b8d1fe201d43b340519f6643640284075803a010c00895df09f612fc9c1803524ee00ba028c2d126c6435c9b382e507a61774a5f825f0d3d00e6a70801d044a010c008935d00722bcc4d5807503ca43640284039803a08940218039001200bc56794190846486496389a080733f3c00882010e66027467d82e902d636f2011d4e1003a0894021801100460024100873300724d745e5950300a2087469e8ff115e901465798bad13562d444a680508073010c0118009003a5384016c09d05d246cc2624023a9c200741128043002200bc4f180a700464c3401692a880472e9c2a98022805b3f849868805101a154c3b7802d134d00ce017867913c60894aef803308461b5a019d1c9243226846998e1d0d360322011d30d07762bd200ed4e1008600440548023058a13dc00e8d0300424ad47de9481006601bc189814e803b0b9c0218011060a0c0400e83131d4d00760378fbd0039008e05482e700860044011926d0bd200bc051806f1f7a00e418289ed040243647d9403985ce01fa011c0a905ce010c0088023249200e457989ab00d60c4c0f2809b0026447c01740398086577c07d806f02fa00bc7de88051a06062c3e290d922da228c0d493828047010c05482e70022008c03e803900ff340c86c88a302d2062a01cc04300fa02a41738011060a3bdc03f89ed21b2413401c40a98086453c04f90931ada02a403fc58326921584924404380fe0fe444281250d5a02ac07d8583008644ca055c31f00fe02a601782291cb1028e11480a680ff01fc051409f858a027a03fc31f0152528c01a82eb162201fc8fd818709be413c6e88ebf1c32362424981a51d8a213c4fa40a98d5a089418f82eb087e47ec05381490061029e5798bad174a01e454e40a3858a0c7c04fc4f71d4101fe03f8f1f0ca5027600882010e6638fa049d4ef0c223fc44d381ed1711024654b8ba1190a2bb2044c5cb00121732043c49f02e902169b390b31fb5020e2e585cd0b72002493f930681030b442d185a7094256da03fc0f3004101ee0f6903080ef17ec0f695cf252901961008e36808f32a40234053858a326a028c6b102a100867d38598802f0194010801700a2201402986a30d02229c2b186831fc20204465881b01f5019600b8051100a2204351865b1fc2020c28b88dc80a7014c0288805002e3de4434405380a220147f0801680a3014c44080a700a1014e3a18881002e020c04380fb044a521a028c7431102020c04394868043008400b806d010a022402891150fb61f7c40387c70f623f84351920500620dec8688053118a444c263836f070e20fa029c017118a130c46c4051810a021c473888100a2005a010c01711020084042808711ce01467f088050eae0242010c01700421f6c4038fe11169008600b88810112020c04380210bde176c32d86a3100a1d0c0294021802e220402888a7010a021c010806500ee23747f088050eae456c4374077802e01b42ad93490b7e0904044808704d23a6c70893330195019603280168043005c010806591da3f8440287570125008600b8051114e022404380650cb6198c35188050eae01dc01086030bea176203bc881010e23744a3886e80cb022404391388043005c036869b0102156c9a485bf271a090400585b50ace4b4432c8065257a11dc01093d50c9d014604480870aaa44e2010c089010e3d2c8c58e9a802f220404e80850106021c15d801700ee09fc35d81b10e461db47f840178576028c04e807f010e077c0f681e500f6005c7ee8a92802f01fc051805103be02740f681e500f608a415d8083010e008441d8009107e20f419e85fb002d008603f81df004101ee430883100430c94010405185760274041808704f601dc0f2805080ef1d1c3b58ff080a3027415d8083010e09ec3a4872322321d1c3b580a300fe014403b8325107e0824418407780ee1d1c3b587411f92021c76e820910f501de041886110ce002401f809f10c5014615d8083010e09ec3a3876b014601fc7ef8051064a20fc19e883080a318dc16280a3013a020404280890106021c6538ca91aee3a7c7098e8b1ca201ec9ae80511ede13d40d480771b92138498d95991dfd028e03f80850106021c34b80a30c6e0afc02982c50e8e1dac1ab833506420b4447e8e128147028c03f80a922f6029e0428087057608a446e886f014e456a054c8ed10ea0aec04980a78dba3fba051c07f0d2e0c841688083010e0aec13d87450e8e1cd43b582552a860d5a04fc8a70aa2145a04ec849057601fc0438f7510823f7442240958cf24c42049c085010e21d48ad888c8123456c438407f911e02444748083010e014c03f87408123215c447809111ae446438f807f9f9201fa048c88f11de002446d808710ee08a42ff815280ff21dc4478085010e456c477407b8106021c2fd903280ef217c19e88d4801b0ccc006807b00ee17fc2b682d104524dc44ff869b132e108c5278d331d9a49fc2a783bb11f500367f088050f8a17fc33f86b11b6a01ec03b856d001a01fc4c28b1d26f6)) (q (ReplayFast.packedGroup 6 0x19e400195df0bfe406c4d2401780062e845c38017006a142451c8aed1ac6269200bc001014a05940018a3917422e1c576833d002e0974475940e802f000c5d08a3915da0cf400080a502ca577c09c8b5d0cf6355a001c003001a2bd452082bb21122a7a009c8d10271002683b84fb254d000e00481650006003450e948b249d00260018001014a00bc0048013001a522a004c00d1439000e3438001046e000c01780a502ca18241ce87ef0fd61d443e88ee5281616549948663073e140c17c8135093212cc01a4003a5ce3b543e1874d089e29e2000c00d0006000403640058bea2e9a000c0170006003407d8225000a2874342800102ca2ac47bc8603100a548c3a1862a8003000c0068005143a2bd400085bf15da4ee453c4005800603ec112800d0032059400480010b7e05f4406876f264600147f8833d146a07b44ac4001801a16140004019803203ec112800d14821a1400f401981f6089433f801e802f00342854003801a2eb45798a3f0576006c10486030ece1d5c54e850b1fba083c12c95231749000600c8af500320004001855d2bc22b7430190bf00920074ad8801d143a007453790bf223e08942ae8b6700464d7c8f7823724ca0d3440182e900823fdc7428d091b8e07241a2874d0cc6155c2ac8067083e00f406e82f901fe005a011d1e31505006600080030aba578456e86030032510c00e8a39003a00241a6833915264d7c406876f255e255200cc0010006447c112801d0012001615d8ba126be0014406896900f62992002d3f51fe64d7a000c0030aba578456e8603003a56c4052800900d60004002804f14ee08dc15d8e331ebe39b2002c01d014a0aec6f680968003447c052801d145208dc172800080070024052801d00da01ac001867b000a26545958b3f14522cec48887cf13110016052801d00da01acad8834b1bda00640028adf049e29da00cc60308fa192c32680190045001615d80968007007403695b1014a00240018005004a2b8a002c0a5003a01b40358005001253cc03086a5276a2f541a58ded08fa32cc5ab85de804b295c53f801b1841000e00e8201064e01cc001402380122c448b886a5075a427c7cd8a59201100862ad81cf0b69005e00b86ca801b008c0108031001a0c840108ba5175a2bcc01180350576028c54e82c3005e00940384023805a008c0178021001a0c8457a8af30d922bba016c00d0642008418f8011005a2e9c5d28a9909920ce45c4899920a900b6011802f0aa6003418f83bb0021008e0118021001a0c8400e85bf02ca00b407d8af3175a0c4c5d282c10bde181c186402d8046156c0108225103621b444188b700f222aa011c021001a0c7c0088321003a172c0448733014203ec00e800d0642022418f80110b960084aef82d1044a15ec053920b103619dc09c88831ae64fc44504021801a0b940068321003a008401a8023006e172a011c021001a0c8400e869b025a05942e784f700b203ec8e38af30626180c4564021801a0c8400e95df05a200b42b188cf241200840b285cf09ee03ec579831316c62e042fd867b235500860168563292a1a74011800d063e004400e89e11c12128404082a5290252fca2a802100d100b6006831f064200742e5808905aa1312011c00d063e0044190801d060a008c0198ef700aa427c016820b05aa168491e91690b9a19143974023801a0c8400e802300670aac77b802daa460152011c035001a0c8400e8ef700aa03eca918af3175a0c4c30186890bd9003600e8f75001a00b401a80331dee008c3308055006f022407d803a8047003401b8267005a00cc8a78037244243ac01c8f75003a008c80794eb0b96020c2c34037807200b47ba803700622bcc18982f2806f00b401a800d1eea0aa4a728547006d008e019914f0022424c0114039807200340168f75297a1b3414e8f5f0a5600d42a6803780ba00ea019c00d1eea0074112803700be015c11685cb0b9e1a6c2d389e10066029c206807c806f0034108801d05560894016803504623dd401b85cb23ae09148ec80890af602e42f3803b013205f4405880d0e6e1dbc12a8091057634ac0498af4806f007400682ab042200e401680351eea0b4434d859b008600dc0888f0725ee548c11282311e0e029c2df868302ca13dc25a8ff715e9010e34d82d1001a488c00e82ab044a00b401a82311eea3c1c2df914309ee095405387390d0636ba016c00d005a0aa4187948128aa00840c28281002100b601c802d0d3a00347ba801d05a245641fa814d0296004484981951dee014401182c5297a4324958852b0c8a482490585e7061248944bc806f0096360c4df4023801a3bdc0218a7919de008c1298e4b1cae0cac706405180b6480c7834043801a3bdc15d8f751d3a008c189896d153e3f9c90e4039811a023caed886d1106533415d8022805b00b4aed83f5007100b616882ed00c614640164039811a022c05980bd2bb6220ca66884f03fa36e2016c2d1001a3bdc17682110d3a3dd400e81412406172c8e48f6d00aa166c0199209266900367ba801d05a200b434e835305b20c54aed803905da480c97b94bf290200bc2e78055200200cc0518085001900e6168802d0d3a0c541a9909305d652fc680402d85a200747ba802d01124dac34d831503b252fc17a9481226e0d3c01082ad1a02305c8c685cf00aa) (q (ReplayFast.packedGroup 5 0x2bb44d28a3916ba13fc19e867b0aca002405285ff005d001e000800720c200d4008800d000600241178ba115da2a5c4d28a3903ca0132004c00d06961afc27b8044800f00440068001000a16dc34a8bfb06220c1c00382e705b6002414a86bf0696123400581750ac64f32005c00d00062bb45ae8a97134a28e408d8912800f003435f80070016001400085b700220034173834b010e1232005c2950009001e00680010b6e1a54008834b0d7e001c83190e5256a053c8e58d5f1c7209b471a4007800216dc34a83110022001c2a79272800f00040028bfb20a6000caef8307001e19ec0058a79152e25b400385c303ca31ac80b400f801a000c0008b5d16ca266c5718b5f145e001c2e181e525c6339472a400b801200341a58001000a2fec82980032bbe19ec0058461059e003c08d89a5135a269c00385c30d164c0477d4009800200145fd90530006577c5bd8ae7133e001c2e181e5005e00240b2400f859e19ecaef846100261a2c007866703be1b6c8f08bb680272bd448989ac801f0b3caef868b0fee1b443918765035e52644c1400b801a28744ac8a3303ca046c7b94007a5e20002002c00d000a002c0038229005d002e1a586bf0002395c192801104021ccc7134005800a2bd450e898315d229e435f8007005e13ec00b82250002002c0b282e5007d002eaef85f7012a009c3af882526822a44a58889f15dd001e0028ae9130628744418af5002e000405285c10ab6002c0b28a79001e1efc01a8ae708de4b346414005800e2e3c00b80012bbe26b40f68005005e0294162816509ee01dc64d8ca7064a0802002c1ed09f6000434995df0cf200240b285c3005618b4002801a801349743b78094800f0024003868b067a005c00e816505823f7c9b780150ece2e2430187572b660964a588a928013001c009801103de0cf400b83590eca3b9400c801d02ca4f9499586030402007c2b19103004200241e9950280430cf41ac87651dca4cac30187690ea21d9c00095df202e009c32b8c9d005e3d5448d85c1266208c49e3401f82ca07bc4d384fb1caa0afc029401d9ec20002009c007067a006400b800107ae0c9409c803f02ca0b041628046800f004c0b282bf00320004162800707ae0c9409c86bf008d001e00982c502ca0afc51a8019002207bc9e8876700ca005c82180012bbe1f849c1867b005e28bc003955e802728d400c8001002e1a4caef80a50b8600bc33c822f0c5a004c00dd3f10021006600b8001003217ec0b280a50056299a00cc01700021a4c19e868b00324adc98485c109ee00a401040198002029401589e2802f000c5d08a39170e005c0178aed067a) (ReplayFast.packedGroup 0 0x8003000a003400383d7064a1aac33e86931742)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32023 : (runProg 6 (evenMask 217) (s32023,get4 s32023 0) p32023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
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
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6367 := (m.poolC false [17, 30] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h36 h44 h52 h64 h84 h90 h94 h100 h108 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s32023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R Z5051 u78 78),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1957,Z5768,Z1957,Z1957⟩,⟨(R u62 (R u22 Z2792 22) 62),Z7278,(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩⟩,⟨⟨Z194,(R (R (R Z4423 u36 36) u96 96) u100 100),Z194,Z194⟩,⟨(R (R u22 Z1101 22) u30 30),(R (R Z5515 u93 93) u96 96),(R (R u22 Z1101 22) u30 30),(R (R u22 Z1101 22) u30 30)⟩,⟨(R u44 Z2151 44),Z5955,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u57 Z3020 57),(R Z7603 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4801 u36 36) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1372,(R Z5604 u96 96),Z1372,Z1372⟩,⟨(R u62 Z2368 62),(R Z6796 u28 28),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3413⟩,⟨⟨(R Z595 u108 108),(R (R (R Z4978 u78 78) u93 93) u127 127),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R Z1735 u36 36),(R (R Z5685 u36 36) u100 100),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6992 u28 28),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),(R Z5433 u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1996 7),(R Z5788 u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2854,Z7383,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4488 u36 36) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5532 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2230,Z6367,Z2230,Z2230⟩,⟨Z3071,(R (R Z7695 u28 28) u52 52),Z3071,Z3071⟩⟩,⟨⟨(R Z464 u26 26),(R Z4836 u96 96),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u90 Z1424 90),(R Z5627 u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2432,(R Z6883 u52 52),Z2432,Z2432⟩,Z3455⟩,⟨⟨Z654,(R (R (R Z4995 u36 36) u78 78) u100 100),Z654,Z654⟩,⟨Z1779,(R (R (R Z5701 u36 36) u100 100) u127 127),Z1779,Z1779⟩,⟨Z2646,Z7044,Z2646,Z2646⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4063 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z961,(R (R (R Z5453 u36 36) u100 100) u127 127),Z961,Z961⟩,⟨Z2054,Z5812,Z2054,Z2054⟩,⟨(R (R Z2904 u52 52) u64 64),Z7453,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4552 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z1200 20),(R (R Z5558 u93 93) u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R u44 Z2252 44),Z6714,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R Z3232 u64 64),(R Z7754 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z519,Z4866,Z519,Z519⟩,⟨Z1566,(R (R Z5653 u36 36) u100 100),Z1566,Z1566⟩,⟨(R Z2478 u64 64),Z6900,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3527⟩,⟨⟨(R u7 Z719 7),(R (R Z5011 u78 78) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1879,Z5723,Z1879,Z1879⟩,⟨Z2694,(R Z7093 u52 52),Z2694,Z2694⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4343,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1070 u86 86) u93 93),Z5481,(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u57 Z2089 57),(R Z5842 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2942 57),Z7538,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z342 7),Z4704,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R (R Z5587 u36 36) u96 96) u100 100),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨Z2336,Z6751,Z2336,Z2336⟩,Z3352⟩,⟨⟨Z551,(R Z4959 u78 78),Z551,Z551⟩,⟨(R u1 Z1666 1),(R (R Z5669 u36 36) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6950,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3611⟩,⟨⟨Z761,(R Z5032 u78 78),Z761,Z761⟩,⟨Z1924,(R Z5746 u127 127),Z1924,Z1924⟩,⟨Z2761,Z7183,Z2761,Z2761⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z811,(R (R Z5055 u78 78) u127 127),Z811,Z811⟩,⟨(R (R Z1974 u110 110) u118 118),Z5772,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2830,(R Z7297 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4440 u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5520 u93 93) u96 96) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6047,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3030 57),(R Z7632 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4813 u93 93) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,(R Z5611 u96 96),Z1377,Z1377⟩,⟨Z2407,(R Z6816 u52 52),Z2407,Z2407⟩,Z3424⟩,⟨⟨Z599,(R (R Z4983 u78 78) u96 96),Z599,Z599⟩,⟨Z1744,(R (R Z5689 u36 36) u100 100),Z1744,Z1744⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z6999 u28 28) u52 52),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u22 (R u20 Z877 20) 22),(R Z5441 u96 96),(R u22 (R u20 Z877 20) 22),(R u22 (R u20 Z877 20) 22)⟩,⟨(R u71 Z2012 71),Z5798,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2864,(R Z7409 u52 52),Z2864,Z2864⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4498 u36 36) u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1172 71),(R Z5538 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2235,(R Z6495 u28 28),Z2235,Z2235⟩,⟨(R (R Z3119 u122 122) u128 128),Z7704,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4840 u36 36) u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1459,(R Z5634 u96 96),Z1459,Z1459⟩,⟨(R Z2448 u127 127),Z6887,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3471⟩,⟨⟨Z665,(R (R (R Z4999 u36 36) u78 78) u100 100),Z665,Z665⟩,⟨(R Z1790 u36 36),(R (R Z5705 u36 36) u100 100),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2651,Z7055,Z2651,Z2651⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4071 u78 78) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z968 u84 84),Z5458,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2064,Z5818,Z2064,Z2064⟩,⟨Z2923,(R Z7499 u52 52),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z330 71),Z4608,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5565 u93 93) u127 127),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u44 Z2261 44),Z6719,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3318,(R Z7780 u52 52),Z3318,Z3318⟩⟩,⟨⟨Z529,Z4887,Z529,Z529⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5657 u36 36) u100 100),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6906,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3533⟩,⟨⟨(R u7 Z725 7),(R Z5015 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1897,Z5728,Z1897,Z1897⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7118 u28 28),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4367 u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1075 u93 93),Z5497,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2115 121),Z5855,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2955 121),(R Z7578 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z362 71),Z4723,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u90 Z1328 90),(R (R (R Z5591 u36 36) u96 96) u100 100),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6761,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3372⟩,⟨⟨(R u44 Z559 44),(R (R Z4965 u78 78) u127 127),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u65 Z1689 65),(R (R Z5673 u36 36) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),Z6962,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3616⟩,⟨⟨Z772,(R Z5036 u78 78),Z772,Z772⟩,⟨Z1933,Z5750,Z1933,Z1933⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7200 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5421 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1981 7),Z5777,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,(R Z7341 u52 52),Z2836,Z2836⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4464 u96 96),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5524 u36 36) u93 93) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2189,Z6065,Z2189,Z2189⟩,⟨(R u57 Z3034 57),(R (R Z7650 u28 28) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4820 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,(R (R Z5616 u96 96) u127 127),Z1385,Z1385⟩,⟨Z2422,(R Z6837 u52 52),Z2422,Z2422⟩,Z3430⟩,⟨⟨Z625,(R (R Z4987 u78 78) u96 96),Z625,Z625⟩,⟨Z1758,(R (R Z5693 u36 36) u100 100),Z1758,Z1758⟩,⟨(R Z2634 u52 52),(R Z7007 u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3991,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R Z5445 u36 36) u100 100),Z917,Z917⟩,⟨(R u71 Z2019 71),Z5803,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2875 u127 127),Z7418,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4508 u36 36) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5543 u93 93),Z1182,Z1182⟩,⟨(R Z2239 u108 108),Z6589,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7732 u52 52),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u90 Z486 90),(R (R Z4844 u36 36) u100 100),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R Z1471 u30 30),(R Z5639 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2452 u127 127),(R Z6891 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3503⟩,⟨⟨(R Z676 u30 30),(R Z5003 u78 78),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1808,Z5710,Z1808,Z1808⟩,⟨Z2659,Z7068,Z2659,Z2659⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4080 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z976 20),Z5466,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2076,Z5824,Z2076,Z2076⟩,⟨(R (R Z2928 u118 118) u128 128),(R Z7512 u28 28),(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨Z334,Z4628,Z334,Z334⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5575 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2295,Z6732,Z2295,Z2295⟩,⟨Z3323,(R Z7821 u52 52),Z3323,Z3323⟩⟩,⟨⟨Z541,Z4894,Z541,Z541⟩,⟨(R (R Z1604 u96 96) u127 127),(R (R Z5661 u36 36) u100 100),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u57 Z2509 57),Z6920,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3575⟩,⟨⟨(R u71 Z740 71),(R Z5019 u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1903,Z5733,Z1903,Z1903⟩,⟨Z2719,(R (R Z7135 u28 28) u52 52),Z2719,Z2719⟩,Z3787⟩⟩,⟨⟨⟨Z141,(R Z4407 u93 93),Z141,Z141⟩,⟨(R u22 Z1082 22),Z5504,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u121 Z2123 121),(R Z5862 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2962 121),(R Z7589 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4732 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1358,(R (R (R Z5595 u36 36) u96 96) u100 100),Z1358,Z1358⟩,⟨(R u62 Z2354 62),Z6779,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3380⟩,⟨⟨Z574,(R (R Z4969 u78 78) u93 93),Z574,Z574⟩,⟨(R u65 Z1698 65),(R (R Z5677 u36 36) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2581 u52 52),Z6973,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3620⟩,⟨⟨Z779,(R Z5040 u78 78),Z779,Z779⟩,⟨Z1942,Z5757,Z1942,Z1942⟩,⟨(R u62 Z2777 62),Z7227,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3876,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R Z5429 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1990 7),Z5784,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2848,(R (R Z7360 u28 28) u52 52),Z2848,Z2848⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4474 u36 36) u100 100),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u7 Z1149 7),(R (R (R Z5528 u36 36) u93 93) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2207,Z6273,Z2207,Z2207⟩,⟨(R u121 Z3058 121),Z7655,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z440,(R (R (R Z4826 u36 36) u96 96) u100 100),Z440,Z440⟩,⟨Z1391,(R Z5623 u96 96),Z1391,Z1391⟩,⟨Z2427,Z6853,Z2427,Z2427⟩,Z3446⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R (R (R Z4991 u36 36) u78 78) u100 100),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R Z1762 u100 100),(R (R (R Z5697 u36 36) u100 100) u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2642,Z7037,Z2642,Z2642⟩,Z3691⟩⟩,⟨⟨⟨Z35,(R (R Z4004 u36 36) u100 100),Z35,Z35⟩,⟨Z943,(R (R Z5449 u36 36) u100 100),Z943,Z943⟩,⟨Z2030,Z5807,Z2030,Z2030⟩,⟨Z2882,Z7435,Z2882,Z2882⟩⟩,⟨⟨(R u71 Z321 71),Z4524,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1191,(R Z5549 u93 93),Z1191,Z1191⟩,⟨(R u44 Z2245 44),Z6677,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u62 Z3181 62),(R Z7743 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z514,(R (R (R Z4848 u36 36) u100 100) u127 127),Z514,Z514⟩,⟨Z1557,(R Z5647 u96 96),Z1557,Z1557⟩,⟨(R u44 Z2459 44),Z6895,(R u44 Z2459 44),(R u44 Z2459 44)⟩,Z3515⟩,⟨⟨(R u7 Z710 7),(R Z5007 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1816 u100 100),Z5714,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2663,(R Z7072 u28 28),Z2663,Z2663⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4116 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5472 u127 127),Z1023,Z1023⟩,⟨Z2080,(R Z5834 u127 127),Z2080,Z2080⟩,⟨(R u57 Z2938 57),(R (R Z7529 u28 28) u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4671 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1277 121),(R Z5582 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2318,Z6739,Z2318,Z2318⟩,Z3335⟩,⟨⟨Z546,(R (R (R Z4954 u36 36) u78 78) u100 100),Z546,Z546⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5665 u36 36) u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z6933,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3593⟩,⟨⟨(R u71 Z748 71),(R Z5027 u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1920,Z5739,Z1920,Z1920⟩,⟨Z2743,Z7158,Z2743,Z2743⟩,Z3803⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4416 u93 93),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u22 Z1095 22),(R (R (R (R Z5509 u36 36) u93 93) u96 96) u100 100),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2131,Z5869,Z2131,Z2131⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7594 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4749 u78 78),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),(R Z5599 u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 Z2362 62),Z6784,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3386⟩,⟨⟨Z583,(R (R Z4973 u78 78) u93 93),Z583,Z583⟩,⟨(R u65 Z1704 65),(R (R Z5681 u36 36) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2589,Z6983,Z2589,Z2589⟩,Z3637⟩,⟨⟨Z791,(R Z5045 u78 78),Z791,Z791⟩,⟨Z1949,Z5764,Z1949,Z1949⟩,⟨(R u62 Z2786 62),(R (R Z7255 u28 28) u52 52),(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z5052 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1963,Z5769,Z1963,Z1963⟩,⟨Z2825,Z7293,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4424 u36 36) u96 96) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R u22 Z1102 22) u30 30),(R (R Z5516 u93 93) u96 96),(R (R u22 Z1102 22) u30 30),(R (R u22 Z1102 22) u30 30)⟩,⟨Z2161,Z6029,Z2161,Z2161⟩,⟨(R u57 Z3021 57),Z7604,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4802,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1373,(R Z5606 u96 96),Z1373,Z1373⟩,⟨Z2401,(R Z6804 u52 52),Z2401,Z2401⟩,Z3415⟩,⟨⟨(R Z596 u108 108),(R (R (R (R Z4979 u36 36) u78 78) u96 96) u100 100),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R Z1736 u36 36),(R (R (R Z5686 u36 36) u100 100) u127 127),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6993 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z859,(R Z5434 u96 96),Z859,Z859⟩,⟨(R u7 Z1997 7),Z5794,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2855,Z7398,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4490 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1167 71),(R Z5534 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2232,(R Z6409 u28 28),Z2232,Z2232⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7696 u28 28),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4837 u96 96) u127 127),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨Z1430,(R Z5630 u96 96),Z1430,Z1430⟩,⟨Z2434,Z6884,Z2434,Z2434⟩,Z3456⟩,⟨⟨Z656,(R (R (R Z4996 u36 36) u78 78) u100 100),Z656,Z656⟩,⟨(R Z1787 u36 36),(R (R Z5702 u36 36) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2647,Z7048,Z2647,Z2647⟩,Z3725⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4064 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z964 u84 84),Z5454,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2055 u36 36),(R Z5813 u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2910,Z7456,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z327 71),Z4557,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R Z5559 u93 93),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u44 Z2254 44),Z6715,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R Z3233 u64 64),(R (R Z7757 u28 28) u52 52),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z523,Z4868,Z523,Z523⟩,⟨Z1569,(R (R Z5654 u36 36) u100 100),Z1569,Z1569⟩,⟨Z2489,Z6901,Z2489,Z2489⟩,Z3528⟩,⟨⟨(R u7 Z720 7),(R Z5012 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1893,(R Z5724 u127 127),Z1893,Z1893⟩,⟨Z2697,(R Z7097 u28 28),Z2697,Z2697⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4347,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u86 86),Z5488,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u57 Z2095 57),Z5845,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2946 57),(R Z7566 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z343 7),Z4712,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1322 90),(R (R (R Z5588 u36 36) u96 96) u100 100),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2339,Z6753,Z2339,Z2339⟩,Z3353⟩,⟨⟨(R u44 Z553 44),(R Z4960 u78 78),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u1 Z1672 1),(R (R Z5670 u36 36) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),(R Z6957 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3613⟩,⟨⟨Z762,(R Z5033 u78 78),Z762,Z762⟩,⟨Z1925,Z5747,Z1925,Z1925⟩,⟨Z2764,Z7191,Z2764,Z2764⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3862,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z814 1),(R (R Z5056 u78 78) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z5773 u127 127),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2832,Z7298,Z2832,Z2832⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4456 u96 96),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2186 u108 108) u122 122),Z6051,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z3031 57),(R Z7633 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4814 u36 36) u93 93) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R Z5613 u96 96),Z1379,Z1379⟩,⟨Z2408,Z6818,Z2408,Z2408⟩,Z3425⟩,⟨⟨Z609,(R (R Z4984 u78 78) u96 96),Z609,Z609⟩,⟨Z1746,(R (R Z5690 u36 36) u100 100),Z1746,Z1746⟩,⟨Z2613,(R Z7000 u28 28),Z2613,Z2613⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z899 90),(R (R Z5442 u96 96) u127 127),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u71 Z2013 71),Z5800,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2872 u127 127),Z7412,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4500 u36 36) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),(R Z5539 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2236 u108 108),Z6497,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7707,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u90 Z480 90),(R (R Z4841 u36 36) u100 100),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1461,(R Z5636 u96 96),Z1461,Z1461⟩,⟨Z2449,Z6888,Z2449,Z2449⟩,Z3472⟩,⟨⟨Z667,(R (R (R Z5000 u36 36) u78 78) u100 100),Z667,Z667⟩,⟨Z1791,(R (R (R Z5706 u36 36) u100 100) u127 127),Z1791,Z1791⟩,⟨Z2655,Z7056,Z2655,Z2655⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4072 u78 78) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z969,Z5462,Z969,Z969⟩,⟨Z2070,Z5821,Z2070,Z2070⟩,⟨(R (R Z2925 u118 118) u128 128),(R Z7502 u28 28),(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4619 u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R Z5566 u93 93),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u44 (R Z2264 u36 36) 44),Z6720,(R u44 (R Z2264 u36 36) 44),(R u44 (R Z2264 u36 36) 44)⟩,⟨Z3319,Z7788,Z3319,Z3319⟩⟩,⟨⟨Z535,(R Z4888 u127 127),Z535,Z535⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R Z5658 u36 36) u100 100),(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,⟨(R (R Z2505 u108 108) u128 128),Z6912,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3534⟩,⟨⟨(R u71 Z733 71),(R Z5016 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1898,Z5729,Z1898,Z1898⟩,⟨(R (R Z2716 u84 84) u100 100),Z7119,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4372 u93 93) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u22 Z1077 22),(R Z5498 u127 127),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u121 Z2117 121),Z5857,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2956 121),Z7582,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4726 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R (R Z5592 u36 36) u96 96) u100 100),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6762 u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3373⟩,⟨⟨(R u44 Z561 44),(R (R (R Z4966 u78 78) u93 93) u96 96),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u65 Z1692 65),(R (R Z5674 u36 36) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),Z6965,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3617⟩,⟨⟨Z773,(R Z5037 u78 78),Z773,Z773⟩,⟨Z1937,(R Z5752 u127 127),Z1937,Z1937⟩,⟨(R (R Z2770 u118 118) u125 125),Z7203,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z5422 u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u7 Z1984 7),(R Z5778 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2838,(R Z7343 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z247,(R (R Z4469 u36 36) u100 100),Z247,Z247⟩,⟨(R u7 Z1145 7),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u44 Z2194 44),Z6067,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u121 Z3046 121),(R Z7651 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4821 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1388,(R Z5619 u96 96),Z1388,Z1388⟩,⟨Z2423,(R Z6839 u28 28),Z2423,Z2423⟩,Z3441⟩,⟨⟨Z638,(R (R Z4988 u78 78) u96 96),Z638,Z638⟩,⟨(R Z1759 u100 100),(R (R Z5694 u36 36) u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2635 u52 52),Z7017,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3679⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3992,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u20 Z922 20),(R (R Z5446 u36 36) u100 100),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u71 Z2021 71),Z5804,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2876 u127 127),(R Z7421 u52 52),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4510 u36 36) u100 100) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u22 (R u20 Z1183 20) 22),(R Z5544 u93 93),(R u22 (R u20 Z1183 20) 22),(R u22 (R u20 Z1183 20) 22)⟩,⟨(R Z2240 u108 108),(R Z6593 u52 52),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7733 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4845 u36 36) u100 100),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1472 u30 30),(R Z5641 u96 96),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2453 u127 127),Z6892,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3505⟩,⟨⟨(R Z677 u30 30),(R Z5004 u78 78),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R Z1813 u100 100),Z5711,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2660,Z7069,Z2660,Z2660⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4092 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z982 20),Z5467,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z2077 u100 100),Z5826,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7513,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4644,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R Z5576 u93 93) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2299,Z6733,Z2299,Z2299⟩,⟨Z3326,(R Z7842 u52 52),Z3326,Z3326⟩⟩,⟨⟨Z543,(R Z4903 u127 127),Z543,Z543⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5662 u36 36) u100 100) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u57 Z2512 57),(R Z6922 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3579⟩,⟨⟨(R u71 Z742 71),(R (R Z5020 u78 78) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1905,Z5734,Z1905,Z1905⟩,⟨Z2735,Z7137,Z2735,Z2735⟩,Z3789⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4408 u93 93),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u22 Z1083 22),(R Z5505 u127 127),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u121 Z2125 121),Z5864,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2963 121),(R Z7590 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4737 u78 78) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1362 u28 28),(R (R (R Z5596 u36 36) u96 96) u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u62 Z2356 62),Z6780,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3382⟩,⟨⟨Z577,(R (R Z4970 u78 78) u93 93),Z577,Z577⟩,⟨(R u65 Z1700 65),(R (R Z5678 u36 36) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2582 u52 52),Z6976,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3632⟩,⟨⟨Z780,(R (R Z5041 u78 78) u127 127),Z780,Z780⟩,⟨Z1943,Z5759,Z1943,Z1943⟩,⟨(R u62 Z2780 62),(R Z7246 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3877,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z5430 u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1992 7),(R Z5785 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2850,Z7367,Z2850,Z2850⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4478 u36 36) u100 100),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1158 71),(R (R (R Z5529 u36 36) u93 93) u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2215,Z6305,Z2215,Z2215⟩,⟨(R u121 Z3059 121),(R Z7676 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z453,(R Z4827 u96 96),Z453,Z453⟩,⟨Z1392,(R (R Z5624 u96 96) u127 127),Z1392,Z1392⟩,⟨Z2428,Z6855,Z2428,Z2428⟩,Z3447⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R (R (R Z4992 u36 36) u78 78) u100 100),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1763,(R (R Z5698 u36 36) u100 100),Z1763,Z1763⟩,⟨Z2643,Z7038,Z2643,Z2643⟩,Z3692⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4027,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z954,(R (R Z5450 u36 36) u100 100),Z954,Z954⟩,⟨Z2044,Z5809,Z2044,Z2044⟩,⟨Z2888,(R Z7442 u52 52),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z322 71),Z4532,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u22 (R u20 Z1193 20) 22),(R (R Z5550 u93 93) u127 127),(R u22 (R u20 Z1193 20) 22),(R u22 (R u20 Z1193 20) 22)⟩,⟨(R u44 Z2246 44),Z6685,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u62 Z3191 62),(R Z7745 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z515,Z4853,Z515,Z515⟩,⟨Z1558,(R Z5648 u96 96),Z1558,Z1558⟩,⟨(R u44 Z2461 44),Z6896,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3519⟩,⟨⟨(R u7 Z713 7),(R Z5008 u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1817,Z5715,Z1817,Z1817⟩,⟨Z2664,Z7073,Z2664,Z2664⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4120 u78 78) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1032 22),Z5475,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z2081 u100 100),Z5835,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2939 57),(R Z7530 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4687,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5583 u93 93) u127 127),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2320,(R Z6746 u52 52),Z2320,Z2320⟩,Z3339⟩,⟨⟨Z547,(R Z4955 u78 78),Z547,Z547⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5666 u36 36) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),Z6934,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3594⟩,⟨⟨(R u71 Z749 71),(R (R Z5028 u78 78) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1921,Z5741,Z1921,Z1921⟩,⟨Z2744,Z7173,Z2744,Z2744⟩,Z3805⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4419 u93 93) u127 127),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R u22 Z1097 22) u30 30),(R (R Z5510 u93 93) u96 96),(R (R u22 Z1097 22) u30 30),(R (R u22 Z1097 22) u30 30)⟩,⟨Z2136,(R Z5870 u127 127),Z2136,Z2136⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7595 u28 28) u52 52),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z386,(R (R Z4750 u78 78) u127 127),Z386,Z386⟩,⟨(R Z1366 u28 28),(R Z5600 u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 Z2364 62),(R Z6791 u52 52),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3388⟩,⟨⟨Z589,(R (R Z4975 u78 78) u93 93),Z589,Z589⟩,⟨Z1712,(R (R Z5682 u36 36) u100 100),Z1712,Z1712⟩,⟨Z2590,Z6985,Z2590,Z2590⟩,Z3641⟩,⟨⟨Z802,(R (R Z5046 u78 78) u127 127),Z802,Z802⟩,⟨Z1950,Z5765,Z1950,Z1950⟩,⟨(R u62 (R u22 Z2787 22) 62),Z7262,(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z809 u96 96),(R (R Z5053 u78 78) u127 127),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1971 u110 110) u118 118),Z5770,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2826,Z7294,Z2826,Z2826⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4428 u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R (R Z5517 u93 93) u96 96),Z1129,Z1129⟩,⟨Z2171,Z6031,Z2171,Z2171⟩,⟨(R u57 Z3022 57),(R Z7616 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4811,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R (R Z5607 u96 96) u127 127),Z1375,Z1375⟩,⟨Z2402,Z6807,Z2402,Z2402⟩,Z3417⟩,⟨⟨(R Z597 u108 108),(R (R Z4980 u78 78) u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1737,(R (R Z5687 u36 36) u100 100),Z1737,Z1737⟩,⟨(R Z2610 u122 122),(R Z6995 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3882,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z864,(R Z5437 u96 96),Z864,Z864⟩,⟨(R u71 Z2007 71),(R Z5795 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2858,Z7400,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4494 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1169 71),(R Z5535 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2233,(R Z6411 u28 28),Z2233,Z2233⟩,⟨Z3106,Z7697,Z3106,Z3106⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4838 u36 36) u100 100),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u90 Z1436 90),(R Z5632 u96 96),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2438,Z6885,Z2438,Z2438⟩,Z3469⟩,⟨⟨Z657,(R (R (R Z4997 u36 36) u78 78) u100 100),Z657,Z657⟩,⟨(R Z1788 u36 36),(R (R Z5703 u36 36) u100 100),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2648,(R Z7051 u52 52),Z2648,Z2648⟩,Z3727⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4067 u78 78) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z966 u84 84),Z5456,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2056 u36 36),Z5814,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2911,Z7458,Z2911,Z2911⟩⟩,⟨⟨(R u71 Z328 71),(R Z4587 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R Z5560 u93 93),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u44 Z2255 44),Z6716,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R Z3234 u64 64),(R (R Z7766 u28 28) u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z525,Z4869,Z525,Z525⟩,⟨Z1571,(R (R Z5655 u36 36) u100 100),Z1571,Z1571⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6903,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3530⟩,⟨⟨(R u7 Z722 7),(R Z5013 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1894,Z5726,Z1894,Z1894⟩,⟨Z2703,Z7098,Z2703,Z2703⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4358,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5493 u127 127),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u57 Z2097 57),Z5850,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z2947 57),(R Z7568 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z344 7),Z4716,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R (R Z5589 u36 36) u96 96) u100 100),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z6754 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3355⟩,⟨⟨(R u44 Z555 44),(R Z4963 u78 78),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u1 Z1674 1),(R (R (R Z5671 u36 36) u100 100) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),Z6960,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3614⟩,⟨⟨Z770,(R Z5034 u78 78),Z770,Z770⟩,⟨Z1928,Z5748,Z1928,Z1928⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7192 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3864,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1976 u110 110) u118 118),Z5775,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2833,(R Z7310 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4459 u96 96),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2187 u110 110) u122 122),Z6057,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3032 57),Z7634,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4815 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R Z5614 u96 96),Z1381,Z1381⟩,⟨Z2413,(R Z6819 u28 28),Z2413,Z2413⟩,Z3427⟩,⟨⟨Z620,(R (R Z4985 u78 78) u96 96),Z620,Z620⟩,⟨Z1755,(R (R Z5691 u36 36) u100 100),Z1755,Z1755⟩,⟨Z2630,Z7001,Z2630,Z2630⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3898 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z910 90),(R (R Z5443 u36 36) u100 100),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u71 Z2016 71),(R Z5801 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2873 u127 127),(R Z7413 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4502 u36 36) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R Z5540 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2237 u108 108),(R Z6533 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7717,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z481,(R (R Z4842 u36 36) u100 100),Z481,Z481⟩,⟨(R Z1469 u30 30),(R (R Z5637 u96 96) u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2450 u127 127),Z6889,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3498⟩,⟨⟨Z670,(R (R (R (R Z5001 u36 36) u78 78) u100 100) u127 127),Z670,Z670⟩,⟨Z1802,(R (R (R Z5707 u36 36) u100 100) u127 127),Z1802,Z1802⟩,⟨Z2656,(R Z7058 u28 28),Z2656,Z2656⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4074 u36 36) u78 78) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z971 20),(R Z5463 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2071,(R Z5822 u127 127),Z2071,Z2071⟩,⟨(R (R Z2926 u118 118) u128 128),Z7503,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4620 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R Z5568 u93 93),Z1235,Z1235⟩,⟨(R u44 (R Z2266 u36 36) 44),(R Z6729 u52 52),(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,⟨Z3320,Z7798,Z3320,Z3320⟩⟩,⟨⟨Z538,Z4892,Z538,Z538⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R Z5659 u36 36) u100 100),(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6918,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3572⟩,⟨⟨(R u71 Z736 71),(R Z5017 u78 78),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1900,Z5730,Z1900,Z1900⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7126 u52 52),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3784⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4376 u36 36) u93 93) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u22 Z1079 22),Z5501,(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u121 Z2119 121),Z5858,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2957 121),(R Z7586 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4727 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5593 u36 36) u96 96) u100 100),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2347 u125 125),Z6764,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3375⟩,⟨⟨(R u44 Z564 44),(R (R (R (R Z4967 u36 36) u78 78) u93 93) u100 100),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u65 Z1694 65),(R (R Z5675 u36 36) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2560,(R Z6969 u52 52),Z2560,Z2560⟩,Z3618⟩,⟨⟨Z774,(R Z5038 u78 78),Z774,Z774⟩,⟨Z1939,Z5753,Z1939,Z1939⟩,⟨(R Z2771 u125 125),Z7204,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R Z5425 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1986 7),Z5781,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2839,Z7344,Z2839,Z2839⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4471 u36 36) u100 100),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u7 Z1146 7),(R (R (R Z5526 u36 36) u93 93) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u44 Z2196 44),Z6097,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u121 Z3047 121),Z7652,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4824 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1389,(R Z5621 u96 96),Z1389,Z1389⟩,⟨Z2425,(R (R Z6846 u28 28) u52 52),Z2425,Z2425⟩,Z3443⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z4989 u78 78) u96 96),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R Z1760 u100 100),(R (R Z5695 u36 36) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2638 u52 52),(R Z7025 u52 52),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3996 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u20 Z924 20),(R (R Z5447 u36 36) u100 100),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u71 Z2022 71),Z5805,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2877 u127 127),Z7425,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4511 u36 36) u100 100) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u22 Z1184 22),(R Z5547 u93 93),(R u22 Z1184 22),(R u22 Z1184 22)⟩,⟨Z2241,Z6633,Z2241,Z2241⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7739 u28 28) u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z493,(R (R Z4846 u36 36) u100 100),Z493,Z493⟩,⟨Z1553,(R (R Z5642 u96 96) u127 127),Z1553,Z1553⟩,⟨Z2454,Z6893,Z2454,Z2454⟩,Z3510⟩,⟨⟨Z705,(R Z5005 u78 78),Z705,Z705⟩,⟨(R Z1814 u100 100),Z5712,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2661,Z7070,Z2661,Z2661⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4100 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z5470,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R Z2078 u100 100),Z5830,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u57 Z2933 57),(R Z7520 u52 52),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4647 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5579 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2310,Z6737,Z2310,Z2310⟩,Z3328⟩,⟨⟨Z544,(R (R Z4952 u78 78) u93 93),Z544,Z544⟩,⟨Z1614,(R (R Z5663 u36 36) u100 100),Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z6923,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3589⟩,⟨⟨(R u71 Z745 71),(R Z5021 u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1914,Z5736,Z1914,Z1914⟩,⟨Z2740,Z7142,Z2740,Z2740⟩,Z3792⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4411 u93 93),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u22 Z1086 22),Z5506,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u121 Z2126 121),Z5866,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7591 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4739 u36 36) u78 78) u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1363 u28 28),(R (R (R (R Z5597 u36 36) u96 96) u100 100) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u62 Z2358 62),Z6782,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3384⟩,⟨⟨Z578,(R (R Z4971 u78 78) u93 93),Z578,Z578⟩,⟨(R u65 Z1701 65),(R (R (R Z5679 u36 36) u100 100) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2585,(R Z6980 u52 52),Z2585,Z2585⟩,Z3633⟩,⟨⟨Z782,(R Z5043 u78 78),Z782,Z782⟩,⟨Z1945,(R Z5760 u127 127),Z1945,Z1945⟩,⟨(R u62 (R u22 Z2781 22) 62),Z7247,(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3878,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5431 u36 36) u96 96) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1993 7),Z5786,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2851,(R Z7368 u52 52),Z2851,Z2851⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4485 u36 36) u100 100),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1161 71),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2226,Z6313,Z2226,Z2226⟩,⟨(R u121 Z3060 121),(R Z7688 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4832 u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1393,(R Z5625 u96 96),Z1393,Z1393⟩,⟨Z2429,Z6864,Z2429,Z2429⟩,Z3449⟩,⟨⟨(R Z651 u93 93),(R (R (R Z4993 u36 36) u78 78) u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R Z1764 u100 100),(R (R Z5699 u36 36) u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2644,Z7042,Z2644,Z2644⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4039,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z956,(R (R Z5451 u36 36) u100 100),Z956,Z956⟩,⟨(R Z2052 u36 36),(R Z5810 u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z7444 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4540,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u22 (R u20 Z1195 20) 22),(R Z5553 u93 93),(R u22 (R u20 Z1195 20) 22),(R u22 (R u20 Z1195 20) 22)⟩,⟨(R u44 Z2248 44),Z6705,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7747 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z517,Z4857,Z517,Z517⟩,⟨Z1560,(R Z5650 u96 96),Z1560,Z1560⟩,⟨Z2463,Z6898,Z2463,Z2463⟩,Z3522⟩,⟨⟨(R u7 Z714 7),(R Z5009 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1871,(R Z5716 u127 127),Z1871,Z1871⟩,⟨Z2665,(R Z7080 u52 52),Z2665,Z2665⟩,Z3757⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4322 u36 36) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,Z5479,Z1049,Z1049⟩,⟨(R Z2082 u100 100),(R Z5837 u127 127),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2940 57),Z7531,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4691 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1316 90),(R Z5584 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2332,Z6749,Z2332,Z2332⟩,Z3341⟩,⟨⟨Z548,(R Z4956 u78 78),Z548,Z548⟩,⟨Z1659,(R (R Z5667 u36 36) u100 100),Z1659,Z1659⟩,⟨(R u121 Z2538 121),(R Z6936 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3595⟩,⟨⟨(R u71 Z751 71),(R Z5029 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1922,(R Z5742 u127 127),Z1922,Z1922⟩,⟨Z2757,Z7174,Z2757,Z2757⟩,Z3806⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R (R (R Z4421 u36 36) u96 96) u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R (R u22 Z1098 22) u30 30),(R (R Z5511 u93 93) u96 96),(R (R u22 Z1098 22) u30 30),(R (R u22 Z1098 22) u30 30)⟩,⟨Z2141,(R Z5871 u127 127),Z2141,Z2141⟩,⟨Z3018,(R Z7596 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z387,(R Z4799 u93 93),Z387,Z387⟩,⟨Z1369,(R Z5602 u96 96),Z1369,Z1369⟩,⟨(R u62 Z2365 62),Z6794,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3390⟩,⟨⟨Z593,(R (R Z4976 u78 78) u93 93),Z593,Z593⟩,⟨Z1729,(R (R Z5683 u36 36) u100 100),Z1729,Z1729⟩,⟨Z2596,(R Z6990 u52 52),Z2596,Z2596⟩,Z3642⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R Z5049 u78 78),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1951,Z5766,Z1951,Z1951⟩,⟨(R u62 Z2789 62),Z7273,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3860,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z5054 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1973 u118 118),Z5771,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2827,Z7295,Z2827,Z2827⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4437 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5519 u93 93) u96 96),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z6041,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3029 57),(R Z7621 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4812 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R Z5610 u96 96),Z1376,Z1376⟩,⟨Z2404,(R Z6808 u28 28),Z2404,Z2404⟩,Z3422⟩,⟨⟨(R Z598 u108 108),(R (R Z4981 u78 78) u96 96),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1743,(R (R Z5688 u36 36) u100 100),Z1743,Z1743⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6996 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u20 Z868 20),(R Z5439 u96 96),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u71 Z2010 71),Z5796,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2863,Z7402,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4495 u36 36) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),(R Z5536 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2234,(R Z6493 u28 28),Z2234,Z2234⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R Z7703 u52 52),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z470,(R (R Z4839 u36 36) u100 100),Z470,Z470⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5633 u96 96),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨Z2440,Z6886,Z2440,Z2440⟩,Z3470⟩,⟨⟨Z663,(R (R (R Z4998 u36 36) u78 78) u100 100),Z663,Z663⟩,⟨(R Z1789 u36 36),(R (R (R Z5704 u36 36) u100 100) u127 127),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2649,Z7054,Z2649,Z2649⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4068 u78 78) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z967 u84 84),Z5457,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2058,(R Z5816 u127 127),Z2058,Z2058⟩,⟨Z2914,(R Z7491 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z329 71),(R Z4588 u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z5564 u93 93),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u44 Z2258 44),Z6717,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R Z3235 u64 64),(R (R Z7768 u28 28) u52 52),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z526,Z4876,Z526,Z526⟩,⟨Z1574,(R (R Z5656 u36 36) u100 100),Z1574,Z1574⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6905,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3531⟩,⟨⟨(R u7 Z723 7),(R Z5014 u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1895,Z5727,Z1895,Z1895⟩,⟨(R Z2714 u84 84),(R Z7105 u52 52),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3778⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4359,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u86 86) u93 93),Z5495,(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u121 Z2112 121),(R Z5852 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2948 57),Z7569,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4719 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R (R Z5590 u36 36) u96 96) u100 100),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6755,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3359⟩,⟨⟨Z557,(R Z4964 u78 78),Z557,Z557⟩,⟨(R u1 Z1675 1),(R (R Z5672 u36 36) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),(R Z6961 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3615⟩,⟨⟨Z771,(R (R Z5035 u78 78) u127 127),Z771,Z771⟩,⟨Z1931,(R Z5749 u127 127),Z1931,Z1931⟩,⟨(R (R Z2767 u118 118) u125 125),Z7193,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R Z5420 u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1977,Z5776,Z1977,Z1977⟩,⟨Z2834,(R Z7322 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4463 u96 96),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5523 u36 36) u93 93) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),Z6059,(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3033 57),(R Z7641 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4816 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z5615 u96 96),Z1384,Z1384⟩,⟨Z2417,(R Z6829 u28 28),Z2417,Z2417⟩,Z3428⟩,⟨⟨Z621,(R (R Z4986 u78 78) u96 96),Z621,Z621⟩,⟨Z1757,(R (R (R Z5692 u36 36) u100 100) u127 127),Z1757,Z1757⟩,⟨Z2632,Z7006,Z2632,Z2632⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3976 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z5444 u36 36) u100 100),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u71 Z2018 71),Z5802,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2874,Z7414,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4506 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1177,(R (R Z5541 u93 93) u127 127),Z1177,Z1177⟩,⟨(R Z2238 u108 108),Z6581,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z7725 u52 52),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z4843 u36 36) u100 100),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨(R Z1470 u30 30),(R Z5638 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2451 u127 127),Z6890,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3501⟩,⟨⟨(R Z675 u30 30),(R Z5002 u78 78),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1805,Z5709,Z1805,Z1805⟩,⟨Z2658,Z7059,Z2658,Z2658⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4076 u36 36) u78 78) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z973 20),Z5465,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2072,Z5823,Z2072,Z2072⟩,⟨(R Z2927 u118 118),(R Z7510 u52 52),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z333 71),Z4624,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1248 57),(R Z5573 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6731,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3322,Z7818,Z3322,Z3322⟩⟩,⟨⟨Z540,(R Z4893 u127 127),Z540,Z540⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R Z5660 u36 36) u100 100),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,⟨Z2507,Z6919,Z2507,Z2507⟩,Z3574⟩,⟨⟨(R u71 Z739 71),(R Z5018 u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1902,Z5732,Z1902,Z1902⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7128 u28 28),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3786⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4399 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u22 Z1080 22),(R Z5502 u127 127),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u121 Z2121 121),Z5860,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2961 121),(R Z7588 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4731 u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1341,(R (R (R Z5594 u36 36) u96 96) u100 100),Z1341,Z1341⟩,⟨(R u62 Z2351 62),(R Z6769 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3376⟩,⟨⟨Z573,(R (R Z4968 u78 78) u93 93),Z573,Z573⟩,⟨(R u65 Z1695 65),(R (R Z5676 u36 36) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2579,(R Z6972 u28 28),Z2579,Z2579⟩,Z3619⟩,⟨⟨Z777,(R Z5039 u78 78),Z777,Z777⟩,⟨Z1940,Z5755,Z1940,Z1940⟩,⟨(R u62 Z2774 62),(R Z7217 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R Z5427 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1987 7),Z5783,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2843,(R Z7356 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z269,(R (R Z4473 u36 36) u100 100),Z269,Z269⟩,⟨(R u7 Z1148 7),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2198 44),Z6213,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u121 Z3048 121),Z7654,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z436,(R (R Z4825 u93 93) u127 127),Z436,Z436⟩,⟨Z1390,(R Z5622 u96 96),Z1390,Z1390⟩,⟨Z2426,(R Z6847 u28 28),Z2426,Z2426⟩,Z3445⟩,⟨⟨(R Z647 u78 78),(R (R (R Z4990 u78 78) u96 96) u127 127),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1761 u100 100),(R (R Z5696 u36 36) u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2640,Z7028,Z2640,Z2640⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4002 u36 36) u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u20 Z926 20),(R (R Z5448 u36 36) u100 100),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2023 71),(R Z5806 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2878,(R Z7434 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4512 u36 36) u100 100) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u20 Z1187 20),(R Z5548 u93 93),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R u44 Z2243 44),Z6653,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7742 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z503,(R (R Z4847 u36 36) u100 100),Z503,Z503⟩,⟨Z1554,(R Z5645 u96 96),Z1554,Z1554⟩,⟨Z2458,Z6894,Z2458,Z2458⟩,Z3512⟩,⟨⟨(R u7 Z707 7),(R Z5006 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1815 u100 100),Z5713,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2662,Z7071,Z2662,Z2662⟩,Z3753⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4115 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),Z5471,(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R Z2079 u100 100),Z5833,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u57 Z2937 57),(R Z7522 u28 28),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4667,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1276 121),(R Z5581 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2316,(R Z6738 u28 28),Z2316,Z2316⟩,Z3333⟩,⟨⟨Z545,(R (R Z4953 u78 78) u96 96),Z545,Z545⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5664 u36 36) u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z6932,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3591⟩,⟨⟨(R u71 Z746 71),(R Z5023 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1919,Z5738,Z1919,Z1919⟩,⟨Z2741,(R Z7143 u52 52),Z2741,Z2741⟩,Z3801⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4415 u93 93),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u22 Z1088 22),(R Z5508 u127 127),(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u121 Z2128 121),(R Z5868 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7592 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4741 u78 78),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1364 u28 28),(R Z5598 u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 Z2360 62),(R Z6783 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3385⟩,⟨⟨Z580,(R (R Z4972 u78 78) u93 93),Z580,Z580⟩,⟨(R u65 Z1703 65),(R (R Z5680 u36 36) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2586 u52 52),(R Z6982 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3635⟩,⟨⟨Z783,(R Z5044 u78 78),Z783,Z783⟩,⟨Z1948,Z5761,Z1948,Z1948⟩,⟨(R u62 Z2783 62),(R Z7248 u28 28),(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3879,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),(R Z5432 u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1995 7),(R Z5787 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2852,Z7378,Z2852,Z2852⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4487 u36 36) u100 100),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5531 u36 36) u93 93) u100 100) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2228,Z6329,Z2228,Z2228⟩,⟨(R Z3069 u127 127),(R Z7691 u28 28),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z462,(R Z4834 u96 96),Z462,Z462⟩,⟨(R u90 Z1423 90),(R Z5626 u96 96),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2431,Z6875,Z2431,Z2431⟩,Z3451⟩,⟨⟨Z653,(R (R (R Z4994 u36 36) u78 78) u100 100),Z653,Z653⟩,⟨Z1765,(R (R Z5700 u36 36) u100 100),Z1765,Z1765⟩,⟨Z2645,(R Z7043 u28 28),Z2645,Z2645⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4047 u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R (R Z5452 u36 36) u100 100),Z958,Z958⟩,⟨(R Z2053 u36 36),Z5811,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z7451 u28 28) u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4548,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u22 Z1197 22),(R Z5555 u93 93),(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨(R u44 Z2249 44),Z6713,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3231,(R (R Z7752 u28 28) u52 52),Z3231,Z3231⟩⟩,⟨⟨Z518,(R Z4858 u127 127),Z518,Z518⟩,⟨Z1562,(R (R Z5652 u96 96) u127 127),Z1562,Z1562⟩,⟨(R u44 Z2472 44),(R Z6899 u52 52),(R u44 Z2472 44),(R u44 Z2472 44)⟩,Z3524⟩,⟨⟨(R u7 Z716 7),(R Z5010 u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1873,Z5719,Z1873,Z1873⟩,⟨Z2693,Z7086,Z2693,Z2693⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4339,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1062,(R Z5480 u127 127),Z1062,Z1062⟩,⟨Z2083,Z5838,Z2083,Z2083⟩,⟨(R u57 Z2941 57),Z7536,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4698,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1317 90),(R (R Z5586 u93 93) u127 127),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2334,Z6750,Z2334,Z2334⟩,Z3351⟩,⟨⟨(R u44 Z550 44),(R Z4958 u78 78),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u1 Z1663 1),(R (R Z5668 u36 36) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6937,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3596⟩,⟨⟨Z758,(R Z5030 u78 78),Z758,Z758⟩,⟨Z1923,Z5745,Z1923,Z1923⟩,⟨Z2758,Z7179,Z2758,Z2758⟩,Z3808⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R (R (R Z4422 u36 36) u96 96) u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R u22 Z1100 22) u30 30),(R (R Z5512 u93 93) u96 96),(R (R u22 Z1100 22) u30 30),(R (R u22 Z1100 22) u30 30)⟩,⟨(R u44 Z2149 44),(R Z5872 u127 127),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u57 Z3019 57),Z7597,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4800 u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,(R Z5603 u96 96),Z1370,Z1370⟩,⟨(R u62 Z2367 62),Z6795,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3412⟩,⟨⟨(R Z594 u108 108),(R (R Z4977 u78 78) u93 93),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1734 u36 36),(R (R Z5684 u36 36) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2602,Z6991,Z2602,Z2602⟩,Z3644⟩,⟨⟨(R Z806 u78 78),(R (R Z5050 u78 78) u127 127),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1954,(R Z5767 u127 127),Z1954,Z1954⟩,⟨(R u62 (R u22 Z2790 22) 62),Z7275,(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩,Z3841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32023 ok32023)
