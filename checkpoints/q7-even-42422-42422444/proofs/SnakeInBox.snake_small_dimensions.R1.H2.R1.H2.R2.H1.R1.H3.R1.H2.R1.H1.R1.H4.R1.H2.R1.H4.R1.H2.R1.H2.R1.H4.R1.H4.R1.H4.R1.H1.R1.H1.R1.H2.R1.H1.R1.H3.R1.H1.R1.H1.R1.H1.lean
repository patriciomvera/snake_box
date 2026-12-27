import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s26176 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7822194192156302082076) (lf 155653) (lf 155653)) (node (lf 129204227498147) (lf 8855355995265201438784) (lf 129204227498147) (lf 129204227498147)) (node (lf 990904631520952460) (lf 1130507970409906202) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9224444023324234498218) (lf 1071957877524906022) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1140957193) (lf 8412697168098940895260) (lf 1140957193) (lf 1140957193)) (node (lf 1466515) (lf 131954818023496) (lf 1466515) (lf 1466515)) (node (lf 9076798002144061571222) (lf 1130531061630828592) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1007715)) (node (node (lf 14563942551) (lf 9150548925446248644652) (lf 14563942551) (lf 14563942551)) (node (lf 1153027620231119008) (lf 9150566962934502342742) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 14832803997) (lf 7453250292487068925960) (lf 14832803997) (lf 14832803997)) (lf 17249018049)) (node (node (lf 10805829783) (lf 126456722931776) (lf 10805829783) (lf 10805829783)) (node (lf 127008023044291) (lf 138001058430984) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273252903) (lf 7453232285785140805654) (lf 57731273252903) (lf 57731273252903)) (lf 3227975))) (node (node (node (lf 2483101701) (lf 119857237147676) (lf 2483101701) (lf 2483101701)) (node (lf 130304007577741) (lf 8486511185782886891584) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 1130512368859136032) (lf 16040714439) (lf 16040714439)) (node (lf 15906726093) (lf 8560172052492199690288) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812127763) (lf 9150666010240467468316) (lf 1812127763) (lf 1812127763)) (node (lf 11437512780695877238806) (lf 8265123241897275113548) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14564384981) (lf 1130534361105285182) (lf 14564384981) (lf 14564384981)) (lf 991349)) (node (node (lf 972878685320429716) (lf 128654404042796) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 15235375299) (lf 131955757547606) (lf 15235375299) (lf 15235375299)) (node (lf 1008928926708973726) (lf 8781559980984648679432) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3227913)) (node (node (lf 123705863954589) (lf 136353133035596) (lf 123705863954589) (lf 123705863954589)) (node (lf 57730333745161) (lf 747674512212148236) (lf 57730333745161) (lf 57730333745161)) (node (lf 8781695141208057757862) (lf 7453250302382673575962) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359063))) (node (node (node (lf 109960827576452) (lf 7527172387765978988572) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702699) (lf 136352327729216) (lf 11879702699) (lf 11879702699)) (node (lf 14698569875) (lf 138004279394340) (lf 14698569875) (lf 14698569875)) (node (lf 13503521126143398363182) (lf 1071975470918910040) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1220755) (lf 136350985551916) (lf 1220755) (lf 1220755)) (node (lf 16711688377) (lf 9150666036628746534988) (lf 16711688377) (lf 16711688377)) (node (lf 52232909905947) (lf 16846143582) (lf 52232909905947) (lf 52232909905947)) (lf 13872496543863466164312)) (node (node (lf 1286173) (lf 105565330604086) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 9150666047623862812768) (lf 125908377182403) (lf 125908377182403)) (node (lf 9445746397716005191840) (lf 7453205258689818394636) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3293463)) (node (node (lf 15235080355) (lf 123159932829786) (lf 15235080355) (lf 15235080355)) (node (lf 8560262138234951729288) (lf 1130496974890811412) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66527500738633) (lf 909828290536620064) (lf 66527500738633) (lf 66527500738633)) (lf 3391851))) (node (node (node (lf 918828891648401540) (lf 8043735265026314502172) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 106114751783085) (lf 8634040106774604464200) (lf 106114751783085) (lf 106114751783085)) (node (lf 990909030104334484) (lf 138001058709546) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1657386792527921200) (lf 127556905664586) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1252030385236402194) (lf 109962706092076) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 105015575691422) (lf 8855446078252865290324) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241869901) (lf 7453160220494521352200) (lf 6241869901) (lf 6241869901)) (lf 2056411)) (node (node (lf 720662262378037388) (lf 9150593966940080570422) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412670172896167501956) (lf 131957099724906) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15772442819) (lf 720657306655916052) (lf 15772442819) (lf 15772442819)) (lf 3260715)) (node (node (lf 3288653861) (lf 1917034) (lf 3288653861) (lf 3288653861)) (node (lf 129206375243971) (lf 138001058545686) (lf 129206375243971) (lf 129206375243971)) (node (lf 1117024664621465828) (lf 909831583300042788) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3473785)))) (node (node (node (node (lf 548899) (lf 8412490002516081475612) (lf 548899) (lf 548899)) (node (lf 128654538793122) (lf 8486457142587358347328) (lf 128654538793122) (lf 128654538793122)) (node (lf 1062970472097415308) (lf 909811795379175450) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 7584194667) (lf 8191264187117543702566) (lf 7584194667) (lf 7584194667))) (node (node (lf 3288473609) (lf 8412724189696705167388) (lf 3288473609) (lf 3288473609)) (node (lf 12349489300) (lf 8265096220299510841420) (lf 12349489300) (lf 12349489300)) (node (lf 1777753) (lf 138002266783818) (lf 1777753) (lf 1777753)) (lf 111830139851395718072385586)) (node (node (lf 10805747849) (lf 8486511174787770613804) (lf 10805747849) (lf 10805747849)) (node (lf 4765294659) (lf 8634085150467459645526) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034775) (lf 909828288926007304) (lf 53332690034775) (lf 53332690034775)) (lf 1157561459784024256)) (node (node (lf 12819095707) (lf 1572928) (lf 12819095707) (lf 12819095707)) (node (lf 1035945575462789314) (lf 1130514566271811592) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 108203214755541699262988326) (lf 12349259798) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3457353))) (node (node (node (lf 4630814725) (lf 128653330300956) (lf 4630814725) (lf 4630814725)) (node (lf 129753983303820) (lf 8486529200181396406336) (lf 129753983303820) (lf 129753983303820)) (node (lf 5839167571) (lf 1130525562998865952) (lf 5839167571) (lf 5839167571)) (node (lf 16175177901) (lf 909831590682116158) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013707411) (lf 7084369473998944649260) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 8634085144969901506636) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762043081) (lf 1130534361507938372) (lf 136903762043081) (lf 136903762043081)) (lf 8121147479)) (node (node (lf 50029725442067) (lf 109963377180726) (lf 50029725442067) (lf 50029725442067)) (node (lf 55530505150531) (lf 8634112174264247173210) (lf 55530505150531) (lf 55530505150531)) (node (lf 1843297) (lf 666609713080860684) (lf 1843297) (lf 1843297)) (lf 3293453)) (node (node (lf 12953329821) (lf 123159530176596) (lf 12953329821) (lf 12953329821)) (node (lf 119310502125765) (lf 1130500272888872972) (lf 119310502125765) (lf 119310502125765)) (node (lf 1908841) (lf 12349292570) (lf 1908841) (lf 1908841)) (lf 3408225))) (node (node (node (lf 9887652997286160605188) (lf 8265042150715703230492) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 11745452199) (lf 8265060189303468556360) (lf 11745452199) (lf 11745452199)) (node (lf 51133264076869) (lf 138001058676774) (lf 51133264076869) (lf 51133264076869)) (node (lf 132507192058063) (lf 111063425695806) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 14295408787) (lf 7822284272944942678060) (lf 14295408787) (lf 14295408787)) (node (lf 4094009373) (lf 8412679184486756958292) (lf 4094009373) (lf 4094009373)) (node (lf 122610379350219) (lf 1130531064717836382) (lf 122610379350219) (lf 122610379350219)) (lf 141303956300009)) (node (node (lf 51129505521691) (lf 112162400469046) (lf 51129505521691) (lf 51129505521691)) (node (lf 125908377215173) (lf 9150621013826612281444) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859683) (lf 828753600296828940) (lf 1859683) (lf 1859683)) (lf 3277083)) (node (node (lf 6778363941) (lf 136354072559706) (lf 6778363941) (lf 6778363941)) (node (lf 50032947060803) (lf 1130511268542185492) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121098345) (lf 8560172043696106668064) (lf 8121098345) (lf 8121098345)) (lf 3342703))) (node (node (node (lf 385041) (lf 8634031075386093895708) (lf 385041) (lf 385041)) (node (lf 132504104607917) (lf 123158724870216) (lf 132504104607917) (lf 132504104607917)) (node (lf 52232775720983) (lf 1130514568553513002) (lf 52232775720983) (lf 52232775720983)) (lf 141303419363505)) (node (node (lf 10256777044239291965458) (lf 8412634126500250615852) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 35738356162593) (lf 8855464092651374805076) (lf 35738356162593) (lf 35738356162593)) (node (lf 6510321693) (lf 720650709586149384) (lf 6510321693) (lf 6510321693)) (lf 892989)) (node (node (lf 990879889489035404) (lf 8855473083357955145782) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 56630151012419) (lf 2056309) (lf 56630151012419) (lf 56630151012419)) (node (lf 107598678076773038304280612) (lf 7453232284685629177876) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3359031)) (node (node (lf 7046832167) (lf 7527172407557188288576) (lf 7046832167) (lf 7046832167)) (node (lf 129207314768067) (lf 1130514567211335702) (lf 129207314768067) (lf 129207314768067)) (node (lf 1117024664621449416) (lf 15972810788) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3219847)))) (node (node (node (node (lf 1597573) (lf 100066027552796) (lf 1597573) (lf 1597573)) (node (lf 59926672416811) (lf 8265105220901695832128) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731147) (lf 1130534358689366042) (lf 7449731147) (lf 7449731147)) (node (lf 7584194661) (lf 12349423658) (lf 7584194661) (lf 7584194661))) (node (node (lf 11879456909) (lf 9150593952646429409308) (lf 11879456909) (lf 11879456909)) (node (lf 34638307680295) (lf 8855392030659290234956) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348809) (lf 138003608961118) (lf 53332287348809) (lf 53332287348809)) (lf 2023603)) (node (node (lf 14563844233) (lf 123156845821996) (lf 14563844233) (lf 14563844233)) (node (lf 13356277955) (lf 8634103164865969160278) (lf 13356277955) (lf 13356277955)) (node (lf 123710025195727) (lf 1071957875511640072) (lf 123710025195727) (lf 123710025195727)) (lf 3227907)) (node (node (lf 14966841503) (lf 131954818023496) (lf 14966841503) (lf 14966841503)) (node (lf 57729259987013) (lf 1130484879725854732) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407277777063) (lf 828750302701420570) (lf 131407277777063) (lf 131407277777063)) (lf 3391821))) (node (node (node (lf 10000375941) (lf 7527136358968959959068) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 8855473088855513284672) (lf 4228259887) (lf 4228259887)) (node (lf 6107619411) (lf 138000520839204) (lf 6107619411) (lf 6107619411)) (node (lf 8855504637150434525356) (lf 13289062470) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 14161207443) (lf 112161729380396) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 8634103159368411021388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 1130531063107223622) (lf 15101272277) (lf 15101272277)) (lf 7986667575)) (node (node (lf 1270064574955216914) (lf 126456051843126) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 55531042054213) (lf 136354072559706) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517664) (lf 7453160222693544607756) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3260687)) (node (node (lf 15100813457) (lf 131955623329876) (lf 15100813457) (lf 15100813457)) (node (lf 128106595147913) (lf 1130514566540247052) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129454243913) (lf 792721498568949792) (lf 62129454243913) (lf 62129454243913)) (lf 3375461))) (node (node (node (lf 95118293082253) (lf 7896125283639350624284) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452263) (lf 8043735289215570313288) (lf 16040452263) (lf 16040452263)) (node (lf 102762974708232082422267924) (lf 909818392046288934) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1080995317913796814) (lf 118760409858116) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1220741) (lf 8486367059599694495788) (lf 1220741) (lf 1220741)) (node (lf 1432179870104141854) (lf 9150548947436481200212) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 9224371956933029675210) (lf 5682227753418909384712) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1153058410315186360)) (node (node (lf 85837127663781805736230924) (lf 8486466144289054965814) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 117111747289221) (lf 9150666049822886068324) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024067) (lf 12349177868) (lf 6913024067) (lf 6913024067)) (lf 3211553)) (node (node (lf 6912663591) (lf 131956428636256) (lf 6912663591) (lf 6912663591)) (node (lf 12175256455500821782594) (lf 1130525562193559572) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 136904835916005) (lf 972868784883023908) (lf 136904835916005) (lf 136904835916005)) (lf 3539313))) (node (node (node (lf 1302673) (lf 8043744272225569259548) (lf 1302673) (lf 1302673)) (node (lf 1080969475564880044) (lf 9150611991234194735176) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 103367511405016791359471638) (lf 1130531061228175402) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 9445818464107210014896)) (node (node (lf 14429905047) (lf 112161729380396) (lf 14429905047) (lf 14429905047)) (node (lf 1441187618913386528) (lf 126458065109076) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15101305051) (lf 87970057289736) (lf 15101305051) (lf 15101305051)) (lf 2056429)) (node (node (lf 4228128799) (lf 131953610063926) (lf 4228128799) (lf 4228128799)) (node (lf 12027736550504854511682) (lf 1130484879457419272) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 130307766132933) (lf 7453340371076686266388) (lf 130307766132933) (lf 130307766132933)) (lf 3277119)) (node (node (lf 7046832137) (lf 8855337980866691924032) (lf 7046832137) (lf 7046832137)) (node (lf 1053962173263995074) (lf 1130531059885998102) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61030076801067) (lf 828759099599880230) (lf 61030076801067) (lf 61030076801067)) (lf 3441021)))) (node (node (node (node (lf 106663500726404) (lf 109961632350236) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055082509) (lf 8265123235300205346880) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198023) (lf 1130500274231050272) (lf 13893198023) (lf 13893198023)) (node (lf 7315693613) (lf 909828291610361904) (lf 7315693613) (lf 7315693613))) (node (node (lf 1204243) (lf 8855473069064303984668) (lf 1204243) (lf 1204243)) (node (lf 65425170161703) (lf 8265105227498765598796) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769429) (lf 1130514569895690302) (lf 66526963769429) (lf 66526963769429)) (lf 1859795)) (node (node (lf 14564139169) (lf 8855473077860397006892) (lf 14564139169) (lf 14564139169)) (node (lf 13624729795) (lf 9150621006130030886998) (lf 13624729795) (lf 13624729795)) (node (lf 122610245099727) (lf 7453376393276635529224) (lf 122610245099727) (lf 122610245099727)) (lf 3482023)) (node (node (lf 10625612834976808796176) (lf 123158993305676) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729259986953) (lf 720652914447876108) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143297191) (lf 909811792090529818) (lf 131407143297191) (lf 131407143297191)) (lf 3391829))) (node (node (node (lf 1122313) (lf 8486367050803601473564) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 9150639008433912496192) (lf 7449468971) (lf 7449468971)) (node (lf 14295916739) (lf 138001997414436) (lf 14295916739) (lf 14295916739)) (node (lf 62129856929839) (lf 14497022040) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 8855473095452583051340) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 1130525565817438282) (lf 16711885001) (lf 16711885001)) (lf 16577781943)) (node (node (lf 86871888846994) (lf 1490998) (lf 86871888846994) (lf 86871888846994)) (node (lf 117111478853827) (lf 8855473106447699329120) (lf 117111478853827) (lf 117111478853827)) (node (lf 123710025179297) (lf 7453178237092054122508) (lf 123710025179297) (lf 123710025179297)) (lf 3162391)) (node (node (lf 2886000675) (lf 125358687682646) (lf 2886000675) (lf 2886000675)) (node (lf 128107668906121) (lf 1130485979774369812) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047274569) (lf 7453232291282698944544) (lf 7047274569) (lf 7047274569)) (lf 3506533))) (node (node (node (lf 112711552835717) (lf 8855355975473992138780) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703085) (lf 9150539933640156676168) (lf 7583703085) (lf 7583703085)) (node (lf 121510330671253) (lf 1130522264866586662) (lf 121510330671253) (lf 121510330671253)) (node (lf 1076488969238724782) (lf 127556637229126) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 117108525670533) (lf 105564659515436) (lf 117108525670533) (lf 117108525670533)) (node (lf 864796144030826654) (lf 119860995244116) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9224371956382669815962) (lf 5682263782215928414216) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2056315)) (node (node (lf 121506572230797) (lf 8486484158687564480566) (lf 121506572230797) (lf 121506572230797)) (node (lf 7822338331541218279556) (lf 9150666050922397696102) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789603) (lf 693635708891643924) (lf 15369789603) (lf 15369789603)) (lf 3309863)) (node (node (lf 126455515504802) (lf 128658296356966) (lf 126455515504802) (lf 126455515504802)) (node (lf 113813212455107) (lf 137998775910422) (lf 113813212455107) (lf 113813212455107)) (node (lf 136904835915977) (lf 111063023042596) (lf 136904835915977) (lf 136904835915977)) (lf 3375481))) (node (node (node (lf 1695903) (lf 8855401011470265925660) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 8855491107652069310536) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 1130514568956166192) (lf 135804250415303) (lf 135804250415303)) (lf 1153054011597586608)) (node (node (lf 12416376981) (lf 8855392013067104190508) (lf 12416376981) (lf 12416376981)) (node (lf 106115288670369) (lf 9150666041026793046100) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101305045) (lf 828753600028393480) (lf 15101305045) (lf 15101305045)) (lf 1941725)) (node (node (lf 6375596059) (lf 117660629778496) (lf 6375596059) (lf 6375596059)) (node (lf 118211393167559) (lf 137997836386312) (lf 118211393167559) (lf 118211393167559)) (node (lf 129757741859012) (lf 7453205264187376533526) (lf 129757741859012) (lf 129757741859012)) (lf 3522881)) (node (node (lf 10994736874783114616866) (lf 8043699256020504772672) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 12249124504285601103884) (lf 1130494776270176282) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 109412288167125515646877738) (lf 909828290939273254) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 7895981168451274506268) (lf 286725) (lf 286725)) (node (lf 95669055742114) (lf 112163071557696) (lf 95669055742114) (lf 95669055742114)) (node (lf 1062962225558880396) (lf 1130511268944838682) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9224444023324234301610) (lf 7453340380972290916390) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2214731789) (lf 8486484144393913319452) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 136352864600136) (lf 12282388643) (lf 12282388643)) (node (lf 9076770979996205891734) (lf 1130534360165761072) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1007699)) (node (node (lf 12416376969) (lf 117659287601196) (lf 12416376969) (lf 12416376969)) (node (lf 1153027620231053472) (lf 119861129461846) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14832738461) (lf 8781415865796572561416) (lf 14832738461) (lf 14832738461)) (lf 17248952545)) (node (node (lf 12819112095) (lf 128655746220096) (lf 12819112095) (lf 12819112095)) (node (lf 127008023109831) (lf 1130507969201946632) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808136231) (lf 7453250300183650320406) (lf 61029808136231) (lf 61029808136231)) (lf 3260743))) (node (node (node (lf 1409392645) (lf 123155772080156) (lf 1409392645) (lf 1409392645)) (node (lf 96768634470540) (lf 8855446067257749012544) (lf 96768634470540) (lf 96768634470540)) (node (lf 16040845519) (lf 1130514567882424352) (lf 16040845519) (lf 16040845519)) (node (lf 15906726061) (lf 111062486171696) (lf 15906726061) (lf 15906726061))) (node (node (lf 5570256915) (lf 131951865233436) (lf 5570256915) (lf 5570256915)) (node (lf 105015777091763) (lf 8855419052257054507084) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622509769) (lf 1130514570298343492) (lf 123709622509769) (lf 123709622509769)) (lf 958565)) (node (node (lf 972878684649324680) (lf 9150666019036560490540) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 8338874188302428700867) (lf 136353804124246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1008928926708908190) (lf 118756383326216) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3178765)) (node (node (lf 12953329823) (lf 1671244) (lf 12953329823) (lf 12953329823)) (node (lf 12101532535098123534404) (lf 1130494775330652172) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9076843046387410583718) (lf 7010555466210603302938) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359067))) (node (node (node (lf 1155085) (lf 7822320292945868685340) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 7822338331533634011208) (lf 11879702695) (lf 11879702695)) (node (lf 8043744303020015894674) (lf 138004682096676) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132507192090855) (lf 1071978769453793374) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 14295408787) (lf 1409068) (lf 14295408787) (lf 14295408787)) (node (lf 2039993) (lf 131955086458956) (lf 2039993) (lf 2039993)) (node (lf 52232909840411) (lf 16846225512) (lf 52232909840411) (lf 52232909840411)) (lf 1693419988264583272)) (node (node (lf 18143888236565) (lf 109963377180726) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747322053) (lf 131956428636256) (lf 117111747322053) (lf 117111747322053)) (node (lf 1153045214564941984) (lf 101164465291276) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162395)) (node (node (lf 12013887651) (lf 125358956118106) (lf 12013887651) (lf 12013887651)) (node (lf 1044953874296258696) (lf 1130500273425743892) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8121032805) (lf 12349341728) (lf 8121032805) (lf 8121032805)) (lf 3244399))) (node (node (node (lf 918828892453732493) (lf 8265096193911231774748) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030849709) (lf 9150548940839411433544) (lf 132503030849709) (lf 132503030849709)) (node (lf 990910679573102740) (lf 1130507971483648042) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 132507192107185) (lf 130855440597066) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1252047977422446610) (lf 7822338316140471222316) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 1581121) (lf 9150593983432754987092) (lf 1581121) (lf 1581121)) (node (lf 6241869853) (lf 5903651732698609958920) (lf 6241869853) (lf 6241869853)) (lf 1007725)) (node (node (lf 990879889489084564) (lf 123157516910646) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1630279) (lf 136355146301546) (lf 1630279) (lf 1630279)) (node (lf 15772442787) (lf 6125039689778361270292) (lf 15772442787) (lf 15772442787)) (lf 3309867)) (node (node (lf 2617548809) (lf 136355548954736) (lf 2617548809) (lf 2617548809)) (node (lf 129207314784459) (lf 1130507970141470742) (lf 129207314784459) (lf 129207314784459)) (node (lf 1080992019110461640) (lf 1044942872669356068) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506553)))) (node (node (node (node (lf 1161964990027153412) (lf 8486276978811053899804) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1417261) (lf 8855392024062220468288) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 1130514567479771162) (lf 1695823) (lf 1695823)) (node (lf 7315742821) (lf 8560262118987189125158) (lf 7315742821) (lf 7315742821))) (node (node (lf 3288604689) (lf 8486511165991677591580) (lf 3288604689) (lf 3288604689)) (node (lf 1458324) (lf 8412670172889455689804) (lf 1458324) (lf 1458324)) (node (lf 53332287348821) (lf 1507445) (lf 53332287348821) (lf 53332287348821)) (lf 2056439)) (node (node (lf 12416458901) (lf 8634085127377715462188) (lf 12416458901) (lf 12416458901)) (node (lf 5570601027) (lf 8855446079352376918102) (lf 5570601027) (lf 5570601027)) (node (lf 53332690034767) (lf 12349145096) (lf 53332690034767) (lf 53332690034767)) (lf 3187075)) (node (node (lf 14966579355) (lf 112163608428616) (lf 14966579355) (lf 14966579355)) (node (lf 1035945575865450695) (lf 16845438984) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 128108608643271) (lf 111060741341206) (lf 128108608643271) (lf 128108608643271)) (lf 3195211))) (node (node (node (lf 9463472261) (lf 131951865233436) (lf 9463472261) (lf 9463472261)) (node (lf 129754184654988) (lf 8634103152771341254720) (lf 129754184654988) (lf 129754184654988)) (node (lf 6107603027) (lf 1130534359092019232) (lf 6107603027) (lf 6107603027)) (node (lf 15906676941) (lf 12752191550) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161191059) (lf 8264961094718503436332) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 8855446073854818779212) (lf 105015642841239) (lf 105015642841239)) (node (lf 14564384969) (lf 1130514570432561222) (lf 14564384969) (lf 14564384969)) (lf 8121147447)) (node (node (lf 1270031589472165906) (lf 112162400469046) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 55531042021443) (lf 8855491117547673960538) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332690018337) (lf 6124985642184786214924) (lf 53332690018337) (lf 53332690018337)) (lf 3162383)) (node (node (lf 15100813469) (lf 125358553464916) (lf 15100813469) (lf 15100813469)) (node (lf 128106595147973) (lf 1130507969470382092) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755045) (lf 7453340374375221149722) (lf 66527500755045) (lf 66527500755045)) (lf 3440993))) (node (node (node (lf 9887797112474236461060) (lf 9150485866255372320796) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 12819226795) (lf 8633995070778330677320) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 1130507971215212582) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192058031) (lf 8560199081786545356862) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537312389) (lf 8043645201829859950636) (lf 10537312389) (lf 10537312389)) (node (lf 1564735) (lf 8486466160781729382484) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 1130534363252768862) (lf 122610245066955) (lf 122610245066955)) (lf 141303956185305)) (node (node (lf 15944730714125) (lf 8486457137089800208438) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853765) (lf 126459138850916) (lf 117111478853765) (lf 117111478853765)) (node (lf 6913040483) (lf 7453232280287582666764) (lf 6913040483) (lf 6913040483)) (lf 3293467)) (node (node (lf 6778298373) (lf 1785946) (lf 6778298373) (lf 6778298373)) (node (lf 58829979623499) (lf 1130512368053829652) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584161865) (lf 111061412429856) (lf 7584161865) (lf 7584161865)) (lf 3408241))) (node (node (node (lf 647185) (lf 8855392004271011168284) (lf 647185) (lf 647185)) (node (lf 132503030833297) (lf 8486529204579442917448) (lf 132503030833297) (lf 132503030833297)) (node (lf 48934106488855) (lf 16845717546) (lf 48934106488855) (lf 48934106488855)) (lf 132507057856689)) (node (node (lf 14429642899) (lf 8633995055385167888428) (lf 14429642899) (lf 14429642899)) (node (lf 35738221944865) (lf 125358553464916) (lf 35738221944865) (lf 35738221944865)) (node (lf 6241820749) (lf 6125039683181291503624) (lf 6241820749) (lf 6241820749)) (lf 761917)) (node (node (lf 1302559) (lf 9150620988537844842550) (lf 1302559) (lf 1302559)) (node (lf 12027664488512367419458) (lf 138004682154094) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 107598678058756990325784612) (lf 7969759133148945661972) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3522871)) (node (node (lf 7046750217) (lf 7822320312737077985344) (lf 7046750217) (lf 7046750217)) (node (lf 981897982156300482) (lf 16845553686) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1925227) (lf 1044953867785797668) (lf 1925227) (lf 1925227)) (lf 3375485)))) (node (node (node (node (lf 1335443) (lf 8486322014807327686684) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 8486466149786613104704) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 137999446999072) (lf 6375989319) (lf 6375989319)) (node (lf 7584194637) (lf 999900283755282474) (lf 7584194637) (lf 7584194637))) (node (node (lf 10805715081) (lf 123155772080156) (lf 10805715081) (lf 10805715081)) (node (lf 34638307680279) (lf 9150539935839179931724) (lf 34638307680279) (lf 34638307680279)) (node (lf 66526963769431) (lf 138004682702958) (lf 66526963769431) (lf 66526963769431)) (lf 2056419)) (node (node (lf 14564139157) (lf 8634103141776224976940) (lf 14564139157) (lf 14564139157)) (node (lf 13624713411) (lf 8855464093750886432854) (lf 13624713411) (lf 13624713411)) (node (lf 123710025195679) (lf 7453340364479616499720) (lf 123710025195679) (lf 123710025195679)) (lf 3252619)) (node (node (lf 8191210140627843104918) (lf 1638472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 40136939708425) (lf 1130485979237498892) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805324288199) (lf 7453205266386399789082) (lf 135805324288199) (lf 135805324288199)) (lf 3457357))) (node (node (node (lf 13221601413) (lf 7822284264148849655836) (lf 13221601413) (lf 13221601413)) (node (lf 7449485359) (lf 9150620994035402981440) (lf 7449485359) (lf 7449485359)) (node (lf 5839151123) (lf 16845832228) (lf 5839151123) (lf 5839151123)) (node (lf 1957999) (lf 1044943977549987910) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 116559775957036) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 8855464088253328293964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564368585) (lf 1130534361642156102) (lf 14564368585) (lf 14564368585)) (lf 16712130791)) (node (node (lf 87421711769747) (lf 128655075131446) (lf 87421711769747) (lf 87421711769747)) (node (lf 55531042086981) (lf 8634103170363527299168) (lf 55531042086981) (lf 55531042086981)) (node (lf 1585320401323098144) (lf 693631310845132812) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3293455)) (node (node (lf 15101075617) (lf 136353669906516) (lf 15101075617) (lf 15101075617)) (node (lf 128107668906181) (lf 16845471756) (lf 128107668906181) (lf 128107668906181)) (node (lf 7584161895) (lf 909815090625413152) (lf 7584161895) (lf 7584161895)) (lf 3391845))) (node (node (node (lf 112711552868493) (lf 8043699236229295472668) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 8265096218100487585864) (lf 16040583343) (lf 16040583343)) (node (lf 102762974726246480931749908) (lf 909818392448942118) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1080995317913796782) (lf 127556503011396) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 14295408773) (lf 8633941012189639344172) (lf 14295408773) (lf 14295408773)) (node (lf 11732417495893667069982) (lf 117661971955796) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9224371956933029675162) (lf 5903588682303826657288) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153058410315055288)) (node (node (lf 88521223397525) (lf 8855401025763917086774) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840311429) (lf 131956697071716) (lf 125907840311429) (lf 125907840311429)) (node (lf 15504023779) (lf 7453340366678639755276) (lf 15504023779) (lf 15504023779)) (lf 3244321)) (node (node (lf 10847144912193109418018) (lf 136354475212896) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 12175328513094859710530) (lf 1130534358286712852) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 128108608659657) (lf 101166881308708) (lf 128108608659657) (lf 128108608659657)) (lf 3359091))) (node (node (node (lf 1433745) (lf 8265105201110486532124) (lf 1433745) (lf 1433745)) (node (lf 1080961229026328720) (lf 125357748158536) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 119311441748167) (lf 1130534359763107882) (lf 119311441748167) (lf 119311441748167)) (lf 1085498367919587504)) (node (node (lf 963870386419851410) (lf 7896161321232462676012) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115691389105) (lf 8855491114249139077204) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832853205) (lf 101164196855816) (lf 14832853205) (lf 14832853205)) (lf 2056413)) (node (node (lf 6375612447) (lf 136351656640566) (lf 6375612447) (lf 6375612447)) (node (lf 113812943986883) (lf 1130485978969063432) (lf 113812943986883) (lf 113812943986883)) (node (lf 1062977070778040516) (lf 111060607123476) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3350935)) (node (node (lf 1400875) (lf 9150485886046581620800) (lf 1400875) (lf 1400875)) (node (lf 1053962173398212802) (lf 1130534358420930582) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 61030076604459) (lf 7453277330577507614758) (lf 61030076604459) (lf 61030076604459)) (lf 3473789)))) (node (node (node (node (lf 1089541) (lf 112160655638556) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 8412697187890150195264) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966972619) (lf 138001058627616) (lf 14966972619) (lf 14966972619)) (node (lf 7315497005) (lf 972878686393663536) (lf 7315497005) (lf 7315497005))) (node (node (lf 1543675923) (lf 126454307012636) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161687) (lf 8412679180088710447180) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526426865737) (lf 16845881406) (lf 66526426865737) (lf 66526426865737)) (lf 1859763)) (node (node (lf 14564139145) (lf 126455380754476) (lf 14564139145) (lf 14564139145)) (node (lf 14161600707) (lf 126458199326806) (lf 14161600707) (lf 14161600707)) (node (lf 122610245099679) (lf 108860778528776) (lf 122610245099679) (lf 122610245099679)) (lf 3514795)) (node (node (lf 10625756950164884652048) (lf 125358016593996) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745221) (lf 1130491476795719692) (lf 57730333745221) (lf 57730333745221)) (node (lf 135805189808295) (lf 828753601236353050) (lf 135805189808295) (lf 135805189808295)) (lf 3424597))) (node (node (node (lf 4899086345) (lf 8855301932278463594524) (lf 4899086345) (lf 4899086345)) (node (lf 4228243495) (lf 128655746220096) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 138002265882660) (lf 14295916691) (lf 14295916691)) (node (lf 61030076833871) (lf 15570763880) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1243008891726479364) (lf 126455380754476) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953526455) (lf 8855491109851092566092) (lf 12953526455) (lf 12953526455)) (node (lf 9150593986187843240136) (lf 1130531063375659082) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 16577650871)) (node (node (lf 119857371906203) (lf 7896071254737473241142) (lf 119857371906203) (lf 119857371906203)) (node (lf 125907571876035) (lf 9150621011627589025888) (lf 125907571876035) (lf 125907571876035)) (node (lf 141302345441441) (lf 720652908609404940) (lf 141302345441441) (lf 141302345441441)) (lf 3211543)) (node (node (lf 6644129827) (lf 131955757547606) (lf 6644129827) (lf 6644129827)) (node (lf 1044953874296258756) (lf 1130488178797658132) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 66528037642341) (lf 8560036935707285307424) (lf 66528037642341) (lf 66528037642341)) (lf 3539301))) (node (node (node (lf 112711552966797) (lf 9150503880653881835548) (lf 112711552966797) (lf 112711552966797)) (node (lf 62126769446957) (lf 116561655005256) (lf 62126769446957) (lf 62126769446957)) (node (lf 990910679573217476) (lf 1130525563401519142) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1974385) (lf 8191327255104513048646) (lf 1974385) (lf 1974385))) (node (node (lf 14295474325) (lf 7527172396562072010796) (lf 14295474325) (lf 14295474325)) (node (lf 105565935550638) (lf 8412724220483030745172) (lf 105565935550638) (lf 105565935550638)) (node (lf 1810525) (lf 5903624711100845686792) (lf 1810525) (lf 1810525)) (lf 1007723)) (node (node (lf 88521223348365) (lf 119858981978166) (lf 88521223348365) (lf 88521223348365)) (node (lf 8412634141899923931268) (lf 131956831289446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772475619) (lf 6125012668180596998164) (lf 15772475619) (lf 15772475619)) (lf 3162411)) (node (node (lf 126456052375714) (lf 136354877866086) (lf 126456052375714) (lf 126456052375714)) (node (lf 120410416455883) (lf 1130494776001740822) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803301) (lf 1507364) (lf 136905372803301) (lf 136905372803301)) (lf 3408249))) (node (node (node (lf 1695919) (lf 9150548916650155622428) (lf 1695919) (lf 1695919)) (node (lf 3691405331) (lf 9150639012831959007304) (lf 3691405331) (lf 3691405331)) (node (lf 122609976533143) (lf 16845766704) (lf 122609976533143) (lf 122609976533143)) (lf 1007735)) (node (node (lf 14563860629) (lf 116559775957036) (lf 14563860629) (lf 14563860629)) (node (lf 141300197630113) (lf 131955623329876) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101305037) (lf 7453232278088559411208) (lf 15101305037) (lf 15101305037)) (lf 140754267504860)) (node (node (lf 4228112407) (lf 119859653066816) (lf 4228112407) (lf 4228112407)) (node (lf 127007486189767) (lf 1130494775062216712) (lf 127007486189767) (lf 127007486189767)) (node (lf 129757943210180) (lf 8560009908611962896406) (lf 129757943210180) (lf 129757943210180)) (lf 3547567)) (node (node (lf 1342130966160048171) (lf 8265060184905422045248) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 112713566560397) (lf 1130496975293464602) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411765419) (lf 12349390886) (lf 131407411765419) (lf 131407411765419)) (lf 94568469331996))))) (node (node (node (node (node (lf 286739) (lf 8043555121041219354652) (lf 286739) (lf 286739)) (node (lf 128654538801323) (lf 8265096213702441074752) (lf 128654538801323) (lf 128654538801323)) (node (lf 1062970472097464460) (lf 1130512368456482842) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9224435015574619766954) (lf 8560172046994641551398) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 3288473613) (lf 8855419025868775440412) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 7896161338824648720460) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 138001461477438) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 811091)) (node (node (lf 14563860617) (lf 8634058105779951190060) (lf 14563860617) (lf 14563860617)) (node (lf 1153027619828400288) (lf 8412724221582542372950) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 8265136760400524181660) (lf 828759097586614280) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 17248952513)) (node (node (lf 14966595743) (lf 131954281152576) (lf 14966595743) (lf 14966595743)) (node (lf 963883583378350274) (lf 909801899371872264) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 108203214782563847118798918) (lf 7453277321781414592534) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342663))) (node (node (node (lf 2483134469) (lf 125354795368476) (lf 2483134469) (lf 2483134469)) (node (lf 129754184655018) (lf 9150593972437638709312) (lf 129754184655018) (lf 129754184655018)) (node (lf 1071978770998051014) (lf 16845635616) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175177957) (lf 127555160834096) (lf 16175177957) (lf 16175177957))) (node (node (lf 10134659219) (lf 136349911810076) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 119860458373196) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930391) (lf 16845930564) (lf 136904298930391) (lf 136904298930391)) (lf 958549)) (node (node (lf 972878685320429704) (lf 131952938975276) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 1613893) (lf 123159932829786) (lf 1613893) (lf 1613893)) (node (lf 1008928926440472734) (lf 127552476479496) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195149)) (node (node (lf 15100813471) (lf 117661971955796) (lf 15100813471) (lf 15100813471)) (node (lf 99135754527523827993837576) (lf 1130496974353940492) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 9076870068535266164902) (lf 7453277323980437848090) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391835))) (node (node (node (lf 24740152582149) (lf 7896107269240841109532) (lf 24740152582149) (lf 24740152582149)) (node (lf 12819243183) (lf 7896125307828606435400) (lf 12819243183) (lf 12819243183)) (node (lf 51132995625029) (lf 1130496976098770982) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507192090831) (lf 1071984267011932264) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10537312403) (lf 7379562415175108132908) (lf 10537312403) (lf 10537312403)) (node (lf 4362575917) (lf 136353133035596) (lf 4362575917) (lf 4362575917)) (node (lf 104576584825608357357961290) (lf 16846274670) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1693419988264583256)) (node (node (lf 18143888236557) (lf 8486421108292781178934) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840344261) (lf 136354475212896) (lf 125907840344261) (lf 125907840344261)) (node (lf 1153045214564909216) (lf 909804095509135372) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3195163)) (node (node (lf 15235113123) (lf 128657491050586) (lf 15235113123) (lf 15235113123)) (node (lf 1044953874296242312) (lf 138001058529300) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7047258185) (lf 7453340377673756033056) (lf 7047258185) (lf 7047258185)) (lf 3285391))) (node (node (node (lf 918828892453707908) (lf 8412670146501176623132) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 132504104607919) (lf 8634085142770878251080) (lf 132504104607919) (lf 132504104607919)) (node (lf 1761367) (lf 1130511270018580522) (lf 1761367) (lf 1761367)) (node (lf 141303419363561) (lf 127557845188696) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1252047979033059346) (lf 7896125292435443646508) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 35738356260913) (lf 123159530176596) (lf 35738356260913) (lf 35738356260913)) (node (lf 6510321749) (lf 828747002958528520) (lf 6510321749) (lf 6510321749)) (lf 1007709)) (node (node (lf 990879889489084556) (lf 8855464076158700388406) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 56630151028807) (lf 136355548954736) (lf 56630151028807) (lf 56630151028807)) (node (lf 1876069) (lf 828750302298767380) (lf 1876069) (lf 1876069)) (lf 3326251)) (node (node (lf 7046750245) (lf 1966192) (lf 7046750245) (lf 7046750245)) (node (lf 120410416439491) (lf 1130511268676403222) (lf 120410416439491) (lf 120410416439491)) (node (lf 1117020816129425608) (lf 13288128548) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3539321)))) (node (node (node (node (lf 1204357) (lf 9150359765465805717532) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 9150539929242110165056) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 16845586458) (lf 5302214727) (lf 5302214727)) (node (lf 7315742797) (lf 7453277332776530870314) (lf 7315742797) (lf 7315742797))) (node (node (lf 9731940489) (lf 8634085118581622439964) (lf 9731940489) (lf 9731940489)) (node (lf 1507476) (lf 8486457149184428113996) (lf 1507476) (lf 1507476)) (node (lf 48934106603593) (lf 2056376) (lf 48934106603593) (lf 48934106603593)) (lf 2023651)) (node (node (lf 14563942549) (lf 8855446056262632734764) (lf 14563942549) (lf 14563942549)) (node (lf 5033746499) (lf 9150593984532266614870) (lf 5033746499) (lf 5033746499)) (node (lf 52232909938767) (lf 972878683709308936) (lf 52232909938767) (lf 52232909938767)) (lf 3195139)) (node (node (lf 12819095703) (lf 116561655005256) (lf 12819095703) (lf 12819095703)) (node (lf 1035945575865442498) (lf 1130525561388253192) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 135805726957799) (lf 720660605190799386) (lf 135805726957799) (lf 135805726957799)) (lf 3260747))) (node (node (node (lf 10000343173) (lf 136349911810076) (lf 10000343173) (lf 10000343173)) (node (lf 3288719403) (lf 8855464081656258527296) (lf 3288719403) (lf 3288719403)) (node (lf 5704933443) (lf 137999849668644) (lf 5704933443) (lf 5704933443)) (node (lf 15906676909) (lf 13154844740) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403111059) (lf 100067101294636) (lf 10403111059) (lf 10403111059)) (node (lf 105015642742935) (lf 9150593979034708475980) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711885015) (lf 16845946950) (lf 16711885015) (lf 16711885015)) (lf 7986798679)) (node (node (lf 10404368998033204142098) (lf 116560447045686) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 46734412161093) (lf 128657491050586) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332555800609) (lf 828743704692031500) (lf 53332555800609) (lf 53332555800609)) (lf 3211535)) (node (node (lf 123705863938193) (lf 126458065109076) (lf 123705863938193) (lf 123705863938193)) (node (lf 110514274869385) (lf 1130511268005314572) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047274597) (lf 111061009776666) (lf 7047274597) (lf 7047274597)) (lf 3490145))) (node (node (node (lf 9887797121270329483268) (lf 109961632350236) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 16040452267) (lf 112163608428616) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632900) (lf 1130511269750145062) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 131407411994831) (lf 8781695118660283990078) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1286293) (lf 8265006130714777223212) (lf 1286293) (lf 1286293)) (node (lf 35738356211743) (lf 8634040113371674230868) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245066907) (lf 1130534363923857512) (lf 122610245066907) (lf 122610245066907)) (lf 141303956185273)) (node (node (lf 18143888187405) (lf 8855392018564662329398) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571875973) (lf 8855491123045232099428) (lf 125907571875973) (lf 125907571875973)) (node (lf 7181475939) (lf 7453250294686092181516) (lf 7181475939) (lf 7181475939)) (lf 3490077)) (node (node (lf 3691307043) (lf 125359358771296) (lf 3691307043) (lf 3691307043)) (node (lf 58829979639883) (lf 1130514567077117972) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121032777) (lf 101166210138148) (lf 8121032777) (lf 8121032777)) (lf 3457393))) (node (node (node (lf 647215) (lf 9150539909450900865052) (lf 647215) (lf 647215)) (node (lf 132504104607889) (lf 8634103157169387765832) (lf 132504104607889) (lf 132504104607889)) (node (lf 47834326425623) (lf 1130522265135022122) (lf 47834326425623) (lf 47834326425623)) (lf 141303419314353)) (node (node (lf 12282224791) (lf 8855355984270085161004) (lf 12282224791) (lf 12282224791)) (node (lf 1441187619047702576) (lf 8855473099850629562452) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6241820701) (lf 6493974564656153624584) (lf 6241820701) (lf 6241820701)) (lf 14020074998952721350716)) (node (node (lf 2214846491) (lf 126456051843126) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106405347394) (lf 630578722877046792) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 107598678076773038304034852) (lf 7453277320681902964756) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3211583)) (node (node (lf 3288637449) (lf 8265042170506912530496) (lf 3288637449) (lf 3288637449)) (node (lf 1053955576194228418) (lf 1130522263792844822) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 61030211084331) (lf 828755801064947750) (lf 61030211084331) (lf 61030211084331)) (lf 3391869)))) (node (node (node (node (lf 1597587) (lf 100066027552796) (lf 1597587) (lf 1597587)) (node (lf 33538124898317) (lf 9150548936441364922432) (lf 33538124898317) (lf 33538124898317)) (node (lf 7449731143) (lf 1130494776672829472) (lf 7449731143) (lf 7449731143)) (node (lf 7584194605) (lf 8560145027595900534826) (lf 7584194605) (lf 7584194605))) (node (node (lf 11879456905) (lf 8855464061865049227292) (lf 11879456905) (lf 11879456905)) (node (lf 30239992635415) (lf 116561923440716) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882121) (lf 1130511271360757822) (lf 66526426882121) (lf 66526426882121)) (lf 2056403)) (node (node (lf 12416458889) (lf 8855464070661142249516) (lf 12416458889) (lf 12416458889)) (node (lf 14161584323) (lf 125358687682646) (lf 14161584323) (lf 14161584323)) (node (lf 123710025162959) (lf 107761266884616) (lf 123710025162959) (lf 123710025162959)) (lf 3260675)) (node (node (lf 1318945) (lf 116561923440716) (lf 1318945) (lf 1318945)) (node (lf 57730333745223) (lf 1130488178260787212) (lf 57730333745223) (lf 57730333745223)) (node (lf 128108608413863) (lf 101165404815386) (lf 128108608413863) (lf 128108608413863)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 8043645193033766928412) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 126456722931776) (lf 3154468903) (lf 3154468903)) (node (lf 14430150867) (lf 138001460477988) (lf 14430150867) (lf 14430150867)) (node (lf 62129856929895) (lf 13557497930) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161240211) (lf 117659287601196) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 125358016593996) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 16845979722) (lf 15101272265) (lf 15101272265)) (lf 16712130775)) (node (node (lf 120407194837147) (lf 131953610063926) (lf 120407194837147) (lf 120407194837147)) (node (lf 55531042021381) (lf 8855464099248444571744) (lf 55531042021381) (lf 55531042021381)) (node (lf 123710025212121) (lf 6125012663782550487052) (lf 123710025212121) (lf 123710025212121)) (lf 3178773)) (node (node (lf 1335331) (lf 1736788) (lf 1335331) (lf 1335331)) (node (lf 119310502109321) (lf 1130525561656688652) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500755017) (lf 6494001599448057430048) (lf 66527500755017) (lf 66527500755017)) (lf 3424613))) (node (node (node (lf 95118293049477) (lf 8265060165114212745244) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 8412670170690432434248) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400518164) (lf 1130514568285077542) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1080995317913600174) (lf 111063962566726) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1745045) (lf 8855301941074556616748) (lf 1745045) (lf 1745045)) (node (lf 1432179319744348190) (lf 8265123246295321624660) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 9224371956933029609626) (lf 828739306377019400) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1121531562716496056)) (node (node (lf 88521223397517) (lf 9150548930943806783542) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182341) (lf 136354743648356) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772459235) (lf 111060070252556) (lf 15772459235) (lf 15772459235)) (lf 3277089)) (node (node (lf 127005875298467) (lf 1835104) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175328519692063703115) (lf 1130488178931875862) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 136905372803303) (lf 972874282441244708) (lf 136905372803303) (lf 136905372803303)) (lf 3391859))) (node (node (node (lf 1695889) (lf 8412679153700431380508) (lf 1695889) (lf 1695889)) (node (lf 1080969475564880016) (lf 9150620998433449492552) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610110881991) (lf 1130507971886301232) (lf 122610110881991) (lf 122610110881991)) (lf 1153054011731837104)) (node (node (lf 10805764245) (lf 8265096202707324796972) (lf 10805764245) (lf 10805764245)) (node (lf 106115691389089) (lf 9150639019429028773972) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832853197) (lf 909801896485879816) (lf 14832853197) (lf 14832853197)) (lf 2105581)) (node (node (lf 2080595991) (lf 112163071557696) (lf 2080595991) (lf 2080595991)) (node (lf 118210990497987) (lf 1130488177992351752) (lf 118210990497987) (lf 118210990497987)) (node (lf 129757943210210) (lf 8781623037976501747732) (lf 129757943210210) (lf 129757943210210)) (lf 3440961)) (node (node (lf 58827026571307) (lf 109964048269376) (lf 58827026571307) (lf 58827026571307)) (node (lf 1679437) (lf 1130491477735243802) (lf 1679437) (lf 1679437)) (node (lf 58830516477995) (lf 7969786164642314584102) (lf 58830516477995) (lf 58830516477995)) (lf 3506557)))) (node (node (node (node (lf 872488965) (lf 116558702215196) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307602444) (lf 119859653066816) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16040714443) (lf 1130507970812559392) (lf 16040714443) (lf 16040714443)) (node (lf 16175177963) (lf 1044936280431722544) (lf 16175177963) (lf 16175177963))) (node (node (lf 1812111379) (lf 9150638988642703196188) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 8855401037858544992332) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 1130525565012131902) (lf 66526963769417) (lf 66526963769417)) (lf 1728691)) (node (node (lf 828750302433935496) (lf 8855491092258906521644) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 15235342531) (lf 9150639020528540401750) (lf 15235342531) (lf 15235342531)) (node (lf 1008928926708973774) (lf 111059801817096) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3547567)) (node (node (lf 10625756967207516225552) (lf 126457528238156) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166948361) (lf 76974068629516) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266394310) (lf 7010510430214329516058) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3473749))) (node (node (node (lf 1188989885118226436) (lf 9150449837458353291292) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 7449468967) (lf 9150666030031676768320) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 2056228) (lf 14698602707) (lf 14698602707)) (node (lf 110620845065368920025317422) (lf 15973417070) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10182981046450943836164) (lf 128654404042796) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1515703) (lf 9150639015030982262860) (lf 1515703) (lf 1515703)) (node (lf 1794139) (lf 1130534361910591562) (lf 1794139) (lf 1794139)) (lf 1117028512710705334)) (node (node (lf 119857237680274) (lf 8486367065097252634678) (lf 119857237680274) (lf 119857237680274)) (node (lf 117111747289283) (lf 126458870415456) (lf 117111747289283) (lf 117111747289283)) (node (lf 1153045214564942040) (lf 6125039685380314759180) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3227927)) (node (node (lf 11476983971) (lf 136353804124246) (lf 11476983971) (lf 11476983971)) (node (lf 972888033719779464) (lf 1130491477332590612) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 62129454227529) (lf 7453250305681208459296) (lf 62129454227529) (lf 62129454227529)) (lf 3359079))) (node (node (node (lf 774704907479523460) (lf 112160655638556) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4362477585) (lf 8265105225299742343240) (lf 4362477585) (lf 4362477585)) (node (lf 990910679573217428) (lf 1130534359494672422) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1657386792662171752) (lf 118760812511306) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 14295408773) (lf 8265042159511796252716) (lf 14295408773) (lf 14295408773)) (node (lf 105565935550622) (lf 8486511196778003169364) (lf 105565935550622) (lf 105565935550622)) (node (lf 6510321755) (lf 7453151213295266594824) (lf 6510321755) (lf 6510321755)) (lf 1007707)) (node (node (lf 121506840682637) (lf 8486511180285328752694) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670170696942895236) (lf 136354877866086) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15504007363) (lf 828747003763834900) (lf 15504007363) (lf 15504007363)) (lf 3195179)) (node (node (lf 126456052433063) (lf 1884262) (lf 126456052433063) (lf 126456052433063)) (node (lf 129206509478091) (lf 1130496975025029142) (lf 129206509478091) (lf 129206509478091)) (node (lf 132506789388489) (lf 127555697704996) (lf 132506789388489) (lf 132506789388489)) (lf 3424633))) (node (node (node (lf 113261375897744) (lf 117658213859356) (lf 113261375897744) (lf 113261375897744)) (node (lf 1499315) (lf 128656283091016) (lf 1499315) (lf 1499315)) (node (lf 9076798002144061571270) (lf 1130522265537675312) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 974947)) (node (node (lf 10805764233) (lf 8265105209906579554348) (lf 10805764233) (lf 10805764233)) (node (lf 869299194036617376) (lf 136353669906516) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101304989) (lf 7969741112153366380552) (lf 15101304989) (lf 15101304989)) (lf 17249018097)) (node (node (lf 6375858207) (lf 123158187999296) (lf 6375858207) (lf 6375858207)) (node (lf 127008023060679) (lf 1130496974085505032) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 101165136379926) (lf 1892455) (lf 1892455)) (lf 3457347)) (node (node (lf 1342130966160039970) (lf 8412634137495366893632) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 121509793800333) (lf 1130500273828397082) (lf 121509793800333) (lf 121509793800333)) (node (lf 129207851638955) (lf 972878685722574886) (lf 129207851638955) (lf 129207851638955)) (lf 7379472334386467536924))))) (node (node (node (node (node (lf 548883) (lf 8264916049926136627228) (lf 548883) (lf 548883)) (node (lf 128654404575394) (lf 8412670166292385923136) (lf 128654404575394) (lf 128654404575394)) (node (lf 8707854107422429315212) (lf 909811794976522266) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 111061815083046) (lf 1941613) (lf 1941613))) (node (node (lf 2214731785) (lf 119857237147676) (lf 2214731785) (lf 2214731785)) (node (lf 1507506) (lf 8043735291414593568844) (lf 1507506) (lf 1507506)) (node (lf 9076798001593970114710) (lf 138001998348358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 679987)) (node (node (lf 14564139159) (lf 119858310889516) (lf 14564139159) (lf 14564139159)) (node (lf 1597507) (lf 8486511197877514797142) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 7969786148149640167432) (lf 1826911) (lf 1826911)) (lf 17248821441)) (node (node (lf 10671579287) (lf 136352327729216) (lf 10671579287) (lf 10671579287)) (node (lf 1035941177416278210) (lf 909801899774525448) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 108203214782563847118798886) (lf 909828289865531414) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3424585))) (node (node (node (lf 2483200005) (lf 126454307012636) (lf 2483200005) (lf 2483200005)) (node (lf 1062946280693907596) (lf 123158187999296) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1728595) (lf 1130522264463933472) (lf 1728595) (lf 1728595)) (node (lf 16175177933) (lf 8560262124484747264048) (lf 16175177933) (lf 16175177933))) (node (node (lf 10403094675) (lf 100067101294636) (lf 10403094675) (lf 10403094675)) (node (lf 105015777091735) (lf 8412724216084984234060) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272279) (lf 1130522266879852612) (lf 15101272279) (lf 15101272279)) (lf 8121147495)) (node (node (lf 972878685320413320) (lf 136350985551916) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 46734412128323) (lf 8634103167064992415834) (lf 46734412128323) (lf 46734412128323)) (node (lf 1004422578034032798) (lf 8560262102494514708488) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244301)) (node (node (lf 10805813393) (lf 119860995244116) (lf 10805813393) (lf 10805813393)) (node (lf 12101532535098123517960) (lf 792710508485935116) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 9076870067985174806694) (lf 909828290133966874) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3318163))) (node (node (node (lf 42334217805837) (lf 8043681221830785957916) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040468655) (lf 8043699260418551283784) (lf 16040468655) (lf 16040468655)) (node (lf 46734814781461) (lf 1130500274633703462) (lf 46734814781461) (lf 46734814781461)) (node (lf 132507192090799) (lf 8560172060188781084734) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 117108525670547) (lf 7527136367765052981292) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362575901) (lf 8265105231896812109908) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608357357961242) (lf 1130534362850115672) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 1693419988130267224)) (node (node (lf 33537319477275) (lf 8855355989767643299894) (lf 33537319477275) (lf 33537319477275)) (node (lf 112713432342661) (lf 8855473108646722584676) (lf 112713432342661) (lf 112713432342661)) (node (lf 1153045214430691488) (lf 6494001588452941152268) (lf 1153045214430691488) (lf 1153045214430691488)) (lf 3244315)) (node (node (lf 1017911383730471075) (lf 131956025983066) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 1663051) (lf 1130507970007253012) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 8560145022098342395936) (lf 66528037642313) (lf 66528037642313)) (lf 3309935))) (node (node (node (lf 253969) (lf 8486457122796149047324) (lf 253969) (lf 253969)) (node (lf 106114751766673) (lf 9150593976835685220424) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232775721031) (lf 1130512369530224682) (lf 52232775721031) (lf 52232775721031)) (lf 132507192074417)) (node (node (lf 1252047979033116695) (lf 8265060173910305767468) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 35738356260897) (lf 8634103163766457532500) (lf 35738356260897) (lf 35738356260897)) (node (lf 6510321741) (lf 7453178234893030866952) (lf 6510321741) (lf 6510321741)) (lf 893021)) (node (node (lf 990878240020267148) (lf 8634112154473037873206) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 56630687899719) (lf 138002266234954) (lf 56630687899719) (lf 56630687899719)) (node (lf 107598678076773038304280644) (lf 7453205263087864905748) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3522861)) (node (node (lf 3288653833) (lf 2031736) (lf 3288653833) (lf 3288653833)) (node (lf 129207314800843) (lf 1130512368188047382) (lf 129207314800843) (lf 129207314800843)) (node (lf 1117024664621465800) (lf 13556596772) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3187075)))) (node (node (node (node (lf 1335429) (lf 94568469331996) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 116561118134336) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 1130525562596212762) (lf 6375989323) (lf 6375989323)) (node (lf 7315742765) (lf 909828291207708714) (lf 7315742765) (lf 7315742765))) (node (node (lf 10805715085) (lf 8855446047466539712540) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 8634031101774372962380) (lf 1499191) (lf 1499191)) (node (lf 66526426882133) (lf 138003206307928) (lf 66526426882133) (lf 66526426882133)) (lf 2023635)) (node (node (lf 12416360585) (lf 9150593961442522431532) (lf 12416360585) (lf 12416360585)) (node (lf 97322144410151951708749891) (lf 123159664394326) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 123710025195735) (lf 1044936277747367944) (lf 123710025195735) (lf 123710025195735)) (lf 3219847)) (node (node (lf 14966579351) (lf 126457259802696) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 1130534357481406472) (lf 1646665) (lf 1646665)) (node (lf 131407277777095) (lf 6125039693076896153626) (lf 131407277777095) (lf 131407277777095)) (lf 3293515))) (node (node (node (lf 13221568645) (lf 1277980) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 125357211287616) (lf 3288719399) (lf 3288719399)) (node (lf 5704933395) (lf 138000118136868) (lf 5704933395) (lf 5704933395)) (node (lf 15906480301) (lf 1044942878038360132) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 105564659515436) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 123158993305676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622493385) (lf 1130525565549002822) (lf 123709622493385) (lf 123709622493385)) (lf 7986798647)) (node (node (lf 1270064574955225115) (lf 119858981978166) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 55530505183301) (lf 131956025983066) (lf 55530505183301) (lf 55530505183301)) (node (lf 1585320401457348696) (lf 7453151215494289850380) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3244303)) (node (node (lf 12953329809) (lf 128657088397396) (lf 12953329809) (lf 12953329809)) (node (lf 119310502125705) (lf 1130512367516958732) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642343) (lf 747685501624156192) (lf 66528037642343) (lf 66528037642343)) (lf 3514795))) (node (node (node (lf 9887797121271134814221) (lf 7822338307344378200092) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 12819226791) (lf 7896161336625625464904) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632852) (lf 1130512369261789222) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 131407411994799) (lf 108864805060676) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 14295474325) (lf 8412580083304722071596) (lf 14295474325) (lf 14295474325)) (node (lf 11732417495893667069982) (lf 8855401042256591503444) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245001371) (lf 5460866824533992112136) (lf 122610245001371) (lf 122610245001371)) (lf 136904835801273)) (node (node (lf 33537319477269) (lf 116560447045686) (lf 33537319477269) (lf 33537319477269)) (node (lf 125908377247941) (lf 9150639028225121796196) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 909828289194442764) (lf 7181492323) (lf 7181492323)) (lf 3178785)) (node (node (lf 3691372583) (lf 128657893703776) (lf 3691372583) (lf 3691372583)) (node (lf 58829979607107) (lf 16845537300) (lf 58829979607107) (lf 58829979607107)) (node (lf 132506789404901) (lf 909818389160312868) (lf 132506789404901) (lf 132506789404901)) (lf 3482023))) (node (node (node (lf 1216014783430770704) (lf 116558702215196) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 864788446912544912) (lf 8855464086054305038408) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641372183) (lf 1130525563669954602) (lf 52232641372183) (lf 52232641372183)) (lf 1153054011731837160)) (node (node (lf 14429708439) (lf 9150503889449974857772) (lf 14429708439) (lf 14429708439)) (node (lf 1441187619047702560) (lf 9150621005030519259220) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 6241755165) (lf 7453205256490795139080) (lf 6241755165) (lf 6241755165)) (lf 2105595)) (node (node (lf 2214846487) (lf 128655075131446) (lf 2214846487) (lf 2214846487)) (node (lf 12027736550504854519879) (lf 1130480481410842632) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 128108474425541) (lf 909828289731313684) (lf 128108474425541) (lf 128108474425541)) (lf 3244351)) (node (node (lf 7046733833) (lf 8486403099391829803072) (lf 7046733833) (lf 7046733833)) (node (lf 1053962173398221003) (lf 1130525562327777302) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 59930564976683) (lf 7453250308979743342630) (lf 59930564976683) (lf 59930564976683)) (lf 3416479)))) (node (node (node (node (lf 1597603) (lf 105563585773596) (lf 1597603) (lf 1597603)) (node (lf 59926403964941) (lf 117660629778496) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449862223) (lf 1130496975696117792) (lf 7449862223) (lf 7449862223)) (node (lf 7315693645) (lf 111062083518506) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 125354795368476) (lf 11879587985) (lf 11879587985)) (node (lf 34638307581975) (lf 8043744298613848326220) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 1130512370872401982) (lf 53332287332425) (lf 53332287332425)) (lf 2056371)) (node (node (lf 14563942537) (lf 125355869110316) (lf 14563942537) (lf 14563942537)) (node (lf 15235326147) (lf 8855473100950141190230) (lf 15235326147) (lf 15235326147)) (node (lf 123710025162911) (lf 8560172030501967134728) (lf 123710025162911) (lf 123710025162911)) (lf 3318163)) (node (node (lf 53330676293661) (lf 117661435084876) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933166964745) (lf 720652914045222924) (lf 48933166964745) (lf 48933166964745)) (node (lf 127008828350631) (lf 855768595756777498) (lf 127008828350631) (lf 127008828350631)) (lf 3375445))) (node (node (node (lf 882786900221427845) (lf 8265006121918684200988) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 4228243499) (lf 8855491103254022799424) (lf 4228243499) (lf 4228243499)) (node (lf 14698586323) (lf 138001863180324) (lf 14698586323) (lf 14698586323)) (node (lf 62129856929871) (lf 999910180299456586) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 7748434236364146507923) (lf 119858310889516) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 8634112166567665778764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 1130522267282505802) (lf 16711950553) (lf 16711950553)) (lf 16577781975)) (node (node (lf 120407060603027) (lf 136351656640566) (lf 120407060603027) (lf 120407060603027)) (node (lf 112713432342723) (lf 125359358771296) (lf 112713432342723) (lf 112713432342723)) (node (lf 141302345490649) (lf 828747003226963980) (lf 141302345490649) (lf 141302345490649)) (lf 3195157)) (node (node (lf 2885984291) (lf 123159664394326) (lf 2885984291) (lf 2885984291)) (node (lf 128106595131529) (lf 1130534357749841932) (lf 128106595131529) (lf 128106595131529)) (node (lf 8121032807) (lf 828753601639006240) (lf 8121032807) (lf 8121032807)) (lf 3457381))) (node (node (node (lf 112710479093893) (lf 8412634117704157593628) (lf 112710479093893) (lf 112710479093893)) (node (lf 4362477613) (lf 8634031099575349706824) (lf 4362477613) (lf 4362477613)) (node (lf 117112149942421) (lf 16845684774) (lf 117112149942421) (lf 117112149942421)) (node (lf 1080995317645164718) (lf 118760544075846) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 10537312389) (lf 9150449846254446313516) (lf 10537312389) (lf 10537312389)) (node (lf 106115691372703) (lf 9150566961834990714964) (lf 106115691372703) (lf 106115691372703)) (node (lf 9224362949183415074970) (lf 7453115184498247565320) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1153058409375531192)) (node (node (lf 86322065875085) (lf 117659958689846) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670172896167502018) (lf 8855491124144743727206) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15369789635) (lf 7453160227091591118868) (lf 15369789635) (lf 15369789635)) (lf 3260711)) (node (node (lf 100067236438178) (lf 1867876) (lf 100067236438178) (lf 100067236438178)) (node (lf 12175328519692063694914) (lf 1130491477466808342) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132506789404873) (lf 108863999754276) (lf 132506789404873) (lf 132506789404873)) (lf 3252619))) (node (node (node (lf 1433759) (lf 8486466129995403804700) (lf 1433759) (lf 1433759)) (node (lf 1080969475564863632) (lf 126457259802696) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610110881943) (lf 1130512369932877872) (lf 122610110881943) (lf 122610110881943)) (lf 1153054011731804336)) (node (node (lf 10134659209) (lf 8634031084182186917932) (lf 10134659209) (lf 10134659209)) (node (lf 106115691323553) (lf 128657088397396) (lf 106115691323553) (lf 106115691323553)) (node (lf 14832853149) (lf 972852292208590856) (lf 14832853149) (lf 14832853149)) (lf 2105565)) (node (node (lf 4228112411) (lf 116561118134336) (lf 4228112411) (lf 4228112411)) (node (lf 127007083520195) (lf 1130491476527284232) (lf 127007083520195) (lf 127007083520195)) (node (lf 127558718603460) (lf 7453178242589612261398) (lf 127558718603460) (lf 127558718603460)) (lf 3506497)) (node (node (lf 1342097980676988962) (lf 7822338327135587500096) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 12249124504285601153092) (lf 137999044345882) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 109412288176133265261609034) (lf 891813892429758502) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539325)))) (node (node (node (node (lf 1409359877) (lf 117658213859356) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 8412724209487914467392) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1130511269347491872) (lf 14966972615) (lf 14966972615)) (node (lf 15906726117) (lf 7453340386469849055280) (lf 15906726117) (lf 15906726117))) (node (node (lf 5570207763) (lf 128653330300956) (lf 5570207763) (lf 5570207763)) (node (lf 11437512784544503578646) (lf 9150548943038434689100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 119311441764553) (lf 1130531062570352702) (lf 119311441764553) (lf 119311441764553)) (lf 1126035161941164210)) (node (node (lf 972865490509791368) (lf 9150638997438796218412) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 14161633475) (lf 9150666042126304673878) (lf 14161633475) (lf 14161633475)) (node (lf 8265145767599913156766) (lf 8191264170624869285896) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178761)) (node (node (lf 10805829789) (lf 131955086458956) (lf 10805829789) (lf 10805829789)) (node (lf 57729259970569) (lf 137998104821772) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266394278) (lf 7453232287984164061210) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3490133))) (node (node (node (lf 13490004101) (lf 105563585773596) (lf 13490004101) (lf 13490004101)) (node (lf 7449600047) (lf 131954281152576) (lf 7449600047) (lf 7449600047)) (node (lf 14698569923) (lf 138003608223780) (lf 14698569923) (lf 14698569923)) (node (lf 13503521126143666798638) (lf 1044953873154637912) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 10537312403) (lf 131952938975276) (lf 10537312403) (lf 10537312403)) (node (lf 1581241) (lf 128656551526476) (lf 1581241) (lf 1581241)) (node (lf 52233044189211) (lf 16846094424) (lf 52233044189211) (lf 52233044189211)) (lf 2039929)) (node (node (lf 119857371898002) (lf 9150449851752004452406) (lf 119857371898002) (lf 119857371898002)) (node (lf 125907840311491) (lf 8855491120846208843872) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714764448) (lf 828750301761896460) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3277079)) (node (node (lf 12013854883) (lf 1753174) (lf 12013854883) (lf 12013854883)) (node (lf 1044945627757707400) (lf 1130494775867523092) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584161893) (lf 7453277327278972731424) (lf 7584161893) (lf 7584161893)) (lf 3457383))) (node (node (node (lf 918820095555379332) (lf 7896161312436369653788) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7583834161) (lf 8412679177889687191624) (lf 7583834161) (lf 7583834161)) (node (lf 972894631594852500) (lf 1130500274902138922) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13577312605488510992432) (lf 122059347443786) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1237015) (lf 8633977040986658373676) (lf 1237015) (lf 1237015)) (node (lf 105565935485086) (lf 8634085149367948017748) (lf 105565935485086) (lf 105565935485086)) (node (lf 6241869909) (lf 828744803935240200) (lf 6241869909) (lf 6241869909)) (lf 2056427)) (node (node (lf 121506572181645) (lf 8855446061760190873654) (lf 121506572181645) (lf 121506572181645)) (node (lf 8412670172895966150788) (lf 9150666053121420951658) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 7453178241490100633620) (lf 15504007331) (lf 15504007331)) (lf 3244331)) (node (node (lf 1035927981531652258) (lf 136355146301546) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410282221763) (lf 1130500273559961622) (lf 120410282221763) (lf 120410282221763)) (node (lf 136904835899593) (lf 130854232637476) (lf 136904835899593) (lf 136904835899593)) (lf 3449251))) (node (node (node (lf 1187857) (lf 8265123215508996046876) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 9150666034429723279432) (lf 1466531) (lf 1466531)) (node (lf 8191327264458147414166) (lf 1130525564072607792) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 974931)) (node (node (lf 12416458903) (lf 8412679162496524402732) (lf 12416458903) (lf 12416458903)) (node (lf 1153027620231119024) (lf 8634058128869695373398) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14832804045) (lf 828755799051681800) (lf 14832804045) (lf 14832804045)) (lf 17249018081)) (node (node (lf 10805829787) (lf 125357211287616) (lf 10805829787) (lf 10805829787)) (node (lf 127007486173379) (lf 1130500272620437512) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029942616103) (lf 828753600967917590) (lf 61029942616103) (lf 61029942616103)) (lf 3211591)) (node (node (lf 129204361732267) (lf 8486421113790339317824) (lf 129204361732267) (lf 129204361732267)) (node (lf 1062970472097464516) (lf 138001058578458) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224444023324234498250) (lf 1044936279760633894) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 7527046286976412385308))))))
set_option maxRecDepth 524288 in
private def p26176 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8a47b8c24104113d8e36f8f629edf021c0b7819901c23db677287529ed71f143b04f698de61b843778f678a8e14727b2c7630f4e1ca23bac7dd0ee93d8e0de824904113d861c98c029ebf090c0eb4f5d8d863d6e37687db0fde1fb27acc69705150406243810108f91e36037878d00793d5e006802b02d204f238dc71b0f3d3d5675385309ea70bcc16d4f51857e0a1a3d2c7ef0f491f763ef87dc9e9f1ccc03747998fde1e627a6c0cd05113d2e1f98c989e9308246314f478dde1bc433a4f459e3232627a1cc990822328279fc6df1e7d3d060c482e09e7f081c102801300ee0b7279ec5ab1ce93cee76383049da7061c7694f378dc23cda79cc6e1003a007c5d58bc71e6f029c0ab813c9d8f023c7634f3597f617cc60545218a422dd276aced519193cce37786f10dbe108c33c86549d9707b46164bbb811a3c025cac0711d952e467998bbb1722050c5ca4bbb829a05145dd4f33977a2fd40a58b9a9e63308c0b78be89e273c4c5ea816d17ad3cbe07080a101362eea773c1f900de3b9c3ae475b8fce1d6a76ac2bd1da93cb617182da9e571b8436f8c691d42319a794c0e117b93c9e0f081e716f13c963eb87209e3f022c78f8c149e4706ac2914f2180de3b5c0744f1f811204545bd4f1d8dc21194237852718b53c6e03c82e09e331b8436f8f179d4232b278ac08b01122dda789c16f02ea2fd2788c6df12dd0bd634b868b03060bd415a82e09e1f31542c18caa9e1b1fa43924f0b8dc21b7c5fc8c0b0b063a846024e798d121bb473c87d29e1332b423d8cc09e0f1fa43ae447b883e11ea782c72b0fce1c8a780c02b00b93bfe379802b005a059a77ec411082a32aa77dc41b0a4d3ba6186846f06e111ee370847a900b004c104470f82aa306223dc47b0a4d0f5e37086df0822105463c8ea118ed0f562f9830d09860f5a152cea1195d086676883d5191a3ba43ac824f0de61b8436f82a505ea0b840eb807902d606440c48017036a05941f98efb043230645fe8ba91862317c63f8c79028a130c10988048433086477e870f041a083c5cf4efd8466308c5d88c0b1972022c0a284170e15086637981650dc22e946178bfb182e31a46378219028a130c4024efb831a1d6477f8bdc9df33b5c0374ee58fae1cf276bc73d0fae1cba766c5f317d13b1e0ad8eca920b1f9c39c43d587aa093c34b8efd03ad1e36766871e87ab1bc41278ef9044a3b4437986e10dbe003c00980171dae3b1c038807902d606440c1806100ba0fcc0b183f502820f540c68efa87ab004c76b81b50de2093c77c822504723c04772890517fa31fc63c80a1082e130c2f983d50f1a04b2781c7c50e9124160f6820d0e1e32240878b888e1f08e437086df082217cc48281f90eba1c3c396806f01162fd42618c289dcb30c45fb8c13187e30ec050808b1dc93b1e378824f1df2089437782df05c20a94763830503520172780c6f1049e3be41128eff05c20a941568be09dff004c76b80170dc21b7c03c8191031a0fcc5ef8bd917aa2fa45f7820d0be6130c4824efb9df62f7277ec2a5050d3b1e3778071011e3b1a61bcc3716f20e4c61c4efb982e317c5fd8c6f18d2022c11980a11dcb105c2618ee49df31b7c0de82089def15f41b84ef585c60662779c2f3054a0b6a778c2e31ddf0a3c16d4eed82ea03820aac1551db13bae05084c302593ba6378822a9dcf1fa43964ee5825a1d143878ee38e5a01ba770c183048a0bdc16f478d8e921f143c64edf81163b760cc806f1db73b343a74ed98dc204ea389c07104dd0bd60c182f505bd1c2e050806f0e561cb4397870b0e1e1c4c3a787450e7a066c096850901c53b5e0c482dc9dab0afc16d47378fd21cda768ced1057e324a768c2db057a324a3acc6df1da11c5e38b87588f831fbc3e04ed38dc23b3a768c24b04093b3e056813e9d9b1f9c3954ecb80620172764c6e10dbe104c20787cd99663a8465e47198e321f32763c30505bd0b76370813e85b70b7403b82da9d8b1b7c129865900f20b7a755c49d0b8e3aaa3b5c34309fe116a38ec71d0ed507060df81c10d3d1c6e38d87e29d871a9c2da86c09d8309f41444ebf886a3ae23b4c7f90ed13af629787990fde1ea275dc43509423ae628080cf08b91b1635086c49d6f13d437d4eb58d6a12b438082c10da51e6e3ef879a8f471fe43d14eb3812e09ba3d0c7f90f413ac6136826500f93abe12582029d5b188427a83e307fd3aae3608ea98a5e3a9e3ee87df0f553a96352848d08521132751c00d002a0d62242c31909093a8620c831907e50e566918d25072a346a74fc41f031e11ec28f4e9d870e1adc1c24e9b81c63a663c185938f8a1cfa2c5c3870b16164c34f4e978dda1ed43ef87f09d2b10641c24e9388360fca748c42300f93a3e27d84048daf1c0436b4e8d8d661b52745c4fb08113a2636f89e09d0f02540204e85876e0102741c09705f209d2740c2470cad121620c83ea88ff1214347847e9cff1bbc37985468a432e242618b8c8a3b148403c851c9cfb1a741434e7b8a061bea73cc7f90fd539de0de82029ceb1a8436185691ce71f6c3d9c7ef0f6539c634a8e6f8c5e2c2e27d86fa959f2b3c570848f16152b3e2498499159d39b635086ab0d8939ae4c282c7105523e650582c511f139a621c843b0031399e26e86dd0a1210c426246c18d421b021d1c3670745) (q (ReplayFast.packedGroup 6 0x3c6463c4c2d82d6021c0cc819d0dde18ec14782db032a2fdc182819101ce079c5fe8c7f028614ac5e1811318f92fde31d828f1ea6323231dc1e70c76078c61882f318652efe64d8c2d177e078c64f80e717ee05ac11d8f7b0e7a1f5c3b782ce985b2efc0ca80df01ce064c64f816b00ee2fe46258f7b1f461cf45d187d70ede3b2c6228237059d2efe0ca80df01ce064c64f808702d601dc7cf8bf9189602846248fa317463ea40a08143177e2e541058ecb188a08dc6168113004206dc62c81f70ebe1d743eb87e90e421cf43a8803d01c612440ce4ecb9f063b2c6234fa981ce2fe4043816b1de93e8e0738bf9010e05ac0a28ef581423ce40954c9f85c6327c14782db1dea3e7e14b8c9a9e9301dc36f81b503723d2279cc6e10e8e1d143eb87e90e7a1d44071819b1df31194294851c9deb021c0ca80e702d61bcc5fc80a118923bd40a081630256033c08987470e8a26d462c87d70fd21cf43a880e30916066a77ac0e717f2065437986ef105e050c0cb8bbf13aa044c2a34c9f85c618ec62b4725803a3bd231dc0e705a6079c7d4816b1ef61cfc3e287390fce1c8c3928c9f010e01c403b81e303d609bc13a820b1df218ec11e8c430cce310277cc0770dbe06d40018209174a3bd60a280488c771cc40b5806f0eae01e403b86df03a615f432c8c430c76278264fc16b1ef61cfc3e2876100e201dc0dc823504de2fc610581f68e4b021c0b5807100ee16647bd873f0f8a1cc43ab876103ce078c0f58c311f0609bc13a820b185e31040dc82350cce07e403781d30c76310a2ccc0e705a7078c5fb40e79dee01e403b86df1f46327c07381f59ec631aa073c72517e20b4c0c4816b01ce000479c80e1046e3be2073c7251f462fc4169818902d601e403b86e10dbe039c09e8013002a02641f980e10e7e1f14398878300de08dc11c81d9193232842be85991dd2325a073c17f007207d47d6818903ea3c940a08fa317e205ac03787311dea1f140738771041e0b5463a4f25846e08b463a41f59f4606240b581f50e4a3bd4037823719353bd65f882d302fe0624769816b0dc21a5c345872f0e621f5c3e2873d01c2026c77a8f9f12b60af41594ef597363cdc5de472582fe3e720fac1411ec63a240bf816b0086020407381f5042601bc39587e70e9e3bd2073c0811f462fc4169818902d601e40248f250e4e1c941c787d70fd21cf439680e700de119423782370472325c650859907153e8e0c58cc09f2b01e403b86df081a10446578ccb1993166432c4bf197e2062c1478fa318b630fc7b18c6f1d1201e403b86e10dbe07bc0eb8cc9002e3ec41f98ccb0be632e25f8cbf11def3e8c62b4bf180f201dc36f8bf1193f105c2098ec90cb216646564bf19ec606245f887810fae1cbc77b8faf18c63e5411c8ca103de3ec464f4faf9dee2fc43c087d70e5e3d8c0bf816b1f5e305c04381ef18e23ec40378fb9847e31ca7d7cbf10f021f5c397817f02d608dc7ce806e9def2fc43c087d70e5e05fc0c4816b1f5e30d46098237010e01ba5f8c2d317e23bdc61bc07900721b8436f8c3b1d420fcc61c8307062611bc61b836a9f5f3d8c6174ef797e23eba0efc07900ee1b8436f8c991d420fcc64b8017060e11bc77b81de9f5f0a3c169818b1da601e403b86e10d161b7c34a81d703ba005c1f981ef197616546558f99890e32c623789be97e33d8c14782d31d1201dc5f885f3185e07bc0ee8c710afa16547748c6697e30a3c169807703ba15f47748bf11966310c2ca81ef19992fc62cc8fb1187207bc65842d39f463a240bf818b03123b4c0b58bdb17ae2f8c5f78f63010e3e645ee823700de1cbc3eb878105a60a3c7db8be90be62fcc7d88bf11f5e07c45ef4fb780f201dc37086df1d420fcc5f38017060e0c4c0ef8be50afa3ed61c9836c9f6715f40ec42d39da6062c5f78f9903122f8c7d18bdb1ec62f7411b817f17ae021c0b5806f0e621f143b88fb317be0ba41694fb39da62f64769818b17de3e640c48be31f462f6c7b18bdd046e05fc5eb808702d601bc39887c50ee23a2403c807100ee1b8437886df03de2fc47d88bf30be60b4c5f482e307de0fcc13780150452016c09e4fb180f201dc36f85910cb13ebe7698fa317b63d8c5ee8e8900f201dc37086df1ebe07745ec801703de0fcc5f88be90b2217cc5f94fad810e3c5460c4fab83ce3ea60f18c309f4f105c7644fa58dc2256a7d1c1e318793e866118ea118413e7e3aa873f02d61b8407080e70132142409e814103353e760438c249db701bc76d819c9f370b8c105826e9f331b8436f840f08262fa47508be69f2f103c0374f95831205fc60e8087031632740b5806f1e8b103c2098f449f2731d414b8bde9deb05ac03880770de208a46098ef504dd3e4611a81b90dbe1cc43ab806f03a615f431d86591d92332a7a0c2451e813e3e0508175052e04ac7bd8f8d9dca1d1a7c5c7a70ec53e263338652854f0a9c7a94f87848e19627c2c3f318f11e163b987849f071b7c10f82049f03199c32a4f059e0a01ba7bfc2470cdd3cbe3708f2f01c2026409e4f7d812209ba792c081009200f479287269ef7028407044c789ba10c428484c69eef025c7bb4f798312091416f4f7782fe0b740098ed30d2e1a2c77082b90486076403e82750c93192437786f10cdd3dd6162825705e13dce37886df0456) (ReplayFast.packedGroup 6 0xb9474c8c8102d601bc39687e90eba1cbc3eb8c130252050439e86e1183e063c28e84651f763ef40718bd69f7b050c0718bb89f7707347b1816b01c63ee65ee8b9317b22e545f8c1b717e1304e0a28c17182606dc10981f6983f039c1658193183e050c5e7869701f20a1a7dbc07900e21b8436f83ef00be2ec42618bb49f6b07347b182e51d3232040ef816b00e201dc01a8031174a0c245d64c1f839a3d8c1728e991902077c0b5807900e201dc37086df1856305c61483091f46307c7d9c31307e53ec60e68f63190205ac1728e9900de1cc43e287710e5e1f5c3c081df00e201dc1b6857d03ba09bc14782e3059d0c2603787310f8a1dc439787d70f021cb43f4875d07260c241b6857d03b207740da828f03ee3e6c1674fad85c609ba7c2cbef17a22ed4050814b02553d860e68f6301ce3cd67448f3518213d1607381cd1ec62fec0b5818f1dea2f72764c4c3110d3a6611b8fb899931cbc3eb8781060e005c1c98fb306d932061728c41882a3312172c1cd1f620b946614bfd830a3302209c46507af028407142e583de30f212ccbf7193a060c61441df839a039c0b5807900ee1b7c0ef8bfd04b231d40c6819104322f7c63f86591f622f0c050857d190231dc1cc841308de038c74c836e84b307340ef807900ee1bbc37886df05ca0f5c12c8c8285cb07347b181df18be01e403b86e10dbe0b9463b8ea118f22f0c6418c338be627825e1c6df1991002611b8007001204c41e781fc85cb07347b181df18be08dc0b5806f0e621f143b880e703be2ff40e68f6302d601e403b86f105ca30646198c7f031e2f7c77a8141028605145e18ba9044a2e52619cf6318be08dc37086df13960b54261828f18f20fcc31dc01703ad0b961b1868b0d2a06040c28bdf090e32c463f41df839a01e403b86ef0de21b7c0ef8259988219520efc25901ce07347b186e10dbe08642cc81df04b218ec17282a588220a92172c1cd1ec608642cc816b00de1cc43e2877105ca0b4231dc1ed18850b960e68f630432166412c80e702d601e437086df05ca30446158181030a2fcc66580a11d9201bc396872f0fd21f5c3a287810262130c65e8ea107e632cc183831308de0dac1c98ca885cb039c0e6825904323d8c2cc8f4505ca05ac03c86e10dbe3a2463585ed0be617c4152806f0e5e1f5c3c0863b17ea30cc60581811d420fcc5ea8c05060e0c4c2378f6106d50a9637086df1f0a105c152463b8dc2272c12c81cd02d61a2c36c86df0d2a01bc396872f0e621fa43eb87c50e8a1e043b882d5051e3eb47db8181030a3ed4050812b09c639e426084310c7632e27dbcf630de2304c112820d11853ed60e68fb717d139e614d82931cf13eb603c86e10d261bc436f86a316ce275c1f783f31f530cfc2bc42a5882a06141524fa19d4232e27a2cf630dc21b7c0efcbf7183a30046508c63193a06045f180a11f42077a108c2111cf1077e0b58f4500de1cbc3eb87810dc21b7c64c81df1d420a3c64b8f8188de3c827a5c1cd1ec6318c03c86e10dbe00840db800b03f20c1c2f98f4a84b33e040e680790dbe01dc32a82190dde06541818fad04b23d8c3788fa9044a327a7d6c1cd00f21b7c03b8f810caa08643778195060628fc1748fa983da30d27c0c6ef0de23e0433a4efd9dfa32cc2068cbc9f3f32740c78be29f03073437786f118813b2e395806e993f0ba44574c419f6219e22cccf250462318a0e6c1cd18ad0a46640858f18ed07360f381e303d6073463d8f81188107360e6818d052212fe25f823d047e312a25fcc5d04763282148ccc51f3e0a447658c5a854b0a9465c42919f5207340c0818d02d61b8437784170b320c0c1488c9f00de1cbc3eb8781097e3eac60a8c4b18aa3eb46234faf85d228727d6c2e90986287264fc0e70e490a462cc80e705221c965fc81e717f9166607387250b322fe2392c1cd03021c9464f8c148e4b105c7d4816b00de1cbc3eb8781052212fc39587e70e4607340c080e700ee1b7c7d68faf098631a41028f8304161c945d84faf839a060463580e700ee1bcc3708f8302ca221c0a281e3173d3eb637986e118aa31142618f8302ca2e8c0a28886897f01e403b86e10dbe0f1c1f98017060e0c4c1048c65188a3eb47954291882e3ea40b5806f0e621f143b881cd0302063437086930d161b7c1488ea10b4e12fa7d6c5831f6912fe0e68181031a105c0b5806f0e621f143b8829113ba3c6414cc58318ad0a460b586e10dbe3e8c1488fa119310a4637086d90dbe0b444e582d513c20b9c26184c1097e17c42f68c5516ce0a641488e789f471b8436f8fa29f5307340c08f9c9f473e8461141cd839a2faa7d0c4c30be62cb27c0c07900ee1b7c7c04f9f839a063c5f54f858dc21b7c20884151f412fde0c28191183907365fb81cd19351f5606d846085eb1fbc3ea8688839b073406f807705ea30925fbcbf701be1a5c34582cb057230b2765c1e3187d327e0f18c129867303c0c28bf4985b0a5c49c4bf7839a037c07386e10d161b7c34a8bf9182a061462d8bbf098631547508f99189d2efe37089ca8c773a8424389be839b2efc64f8c570322021c073816b00f21b8436f863b17ee30b43a987550fae1f14388873d0e6230cc0f381cf039a2ff463f80a100de002c20783071f0930ce043816b0002038c0f381cf18fe01bc237840f1863))) (q (q (ReplayFast.packedGroup 6 0x7340b5807900ee1b8436f806f0e5a1fa43a2875d0bde3a845e185f50256001405081fd1d9a2fca2fac1cd1ec63d1460b45ef97ce0f4e050812a80db077c0c783d308da01b4152c2a5185501b60e68f63000e17bc0368129028205ac03c8143028a33142088f1917d22f345d88cab172a30ec1058021036e07dc3af87d70e221c8439e800b007a038c183838f08ca0e122f7cf2b082231ca1e9c1df032207347b1846d07a63a645e343d383be063c2368141000e05ac03886e10dbe01bc396872f0fd21f5c3a2875d0f161cf4385878d1d4217bc6158bf7184600242f983d303f60fd4023820b00c62e6a2f7c12909c605040c78191000e07347b1816b0db2051c0a181450f9a038c7bd84310bde3a242f685f10be632645b38e788bdf1b645b58ca10f063a242fa85ef1cf11f367dc8bb88f1b05046108143028a2f2c5d78b9517e230e2385c1cd1ec605ac037872f0fae1cf4003807718ce2f747bd8c2f051e07bc0ee859518e1077e00380e7039a3d8c0b582e515fe1e340c981df1da208e4037872b0e5e1f9c3eb874f0e7a1f343858bef175a30a2385c7cd039a3d8c00382e501ce1e340c981df1da208e457f816b0dc21b7c2618b691d42308c3858be896d3001c0b58c210e162f9a3e6c0e7039a3d8c0038aff02d60b943c6819303be3b4411c806f0e5a1fa43ae86e10dbe05045b487cd195d2da60a080e7039a3d8c0038aff02d60b943c6819303be3b4411c806f0e5e1f5c39e87810e5a1fa43ae86e10dbe130c5b48ea118462fa40a18145179a2ec45ca820b17912da6094816b0de61bbc5f380e30a12150c4ea41df83be073407381931de6001c03c80771786321a3c6c1cd000e2bfc7b182e502d60634184823700de1e3439687e90e8a1d74095800503ee082c0b5806f0e621f143b881df00e201dc7d682d095ff01e403b86e10dbe0f547d38caf1f2a3e823c6c141039a3d8c00382e5031a0c2411b816b0dc21b7c037872d0e621fa43e2875d0ee211b43c68caf19961f366148ea10286051465c8bd1176a17cc5ca820b03f51e3618482370dc21b7c261878305a21e346108ea11f451e3637986ef0286065c4ea8541020e03ec5e247838dc21b7c3e6446d800e073403c807707ab2f0c65643098dc21b7c64b8c9d1d42130c64c42e59e56130c637400781ce07347b1816b05ca32040038c1117f611b411c806e800f1b844e583d5000e05ac184878303222fdc77a8be28f072bfc1ea8c8105ca039c0e68f6302d6064c768878d00de08e43c180a117b91e361848aff17250c2657f83d519020b94094830903221e0c3c64aff87aa001c1728363039a3d8c370868b0dbe1a540ca8183030a09646318ca116d22f8c243846f193217cc2618afe978f318c11c8ca08f0707347b180e702d601e437086df03263b4411c8bdd18de11bc26180e318d21cfc1f987c5060e0c4c3c1836b072631925c9c72f0fae1cf439587e70e9e0f540ef81cd01ce05ac0c98ef318362e4c5d6c1991de23dea5c9c3d51902073403c80770dc21b7c5f784c317d20fcc664831317c90f560038c8105ca07347b1816b01be06347cf8c63194208e4037872d0fd21e2c5b483d519312da60e68f63190205ac00382e51942318c11c806f00f201dc37086df07e633241898c94960711bc581478d861206340ef81cd1de632040b5806f0e5e1f5c39e8be101c611bc64843098282001c64082e5039a3d8c0b58c631942307411c8143028a01bc5e38bab0e5a2e543f48c3504161c343ae8f4a800f320417281cd1ec605ac74c806f0e5a1fa43a2875d08da001c0c08185177e0c240958b69000a027405081f71772082c7638bd904262e4a184c141039a3d8c640816b05ca3a64037846d000e06140c0872f0fae1e0439687e90eba1d145b483090f1a2eb461b820b03ee2f240db8bd8986f01e403886f30dc21bc436f805d00c6004401983f307fd2eb634a868b06c6121c7c28cb117251e3634a868b06c6121c021814b1f0a32c45dc430980ee01c40b581cd1ec6077c64082e51d3201bc2368007030206145b483090e5e1f5c3c0872d0fd21d7403c86f30dc21bc436f878d1f6a3ee47db8bc904162e545d68fb308092f260fb81fb036e310c61f85f3186d1e360e682e51ec632040b58e9900de11b4003801d0f1a0e5c0868cbe8f1b07347b18c8102d60b9474c878c96d31a543458363090e2f746588c6e88db320417281cd01ce01e403b86e10dbe3d841f98cc90626300a003c1cd1ec631ac23681cd1ec632040b582e51d3201bc39687e90eba1d140958007000a02840fb820b1f620e5c65f8beb01f602745e7446d81ce07347b18c8102d60b9474c806f0e5a1fa43ae874503be01c403b814108da2da45c88c13061204c4002809d03ee2f241058c1f80660172609cc1702862f025b4c46d028207347b18c8102d60b9474c806f0e5a1fa43ae874500e22da40988c13000a3ed40fb820b00ba2eca5b4c1f5039911b637986ef183e150c0c7846d184a138c09481cd1ec632040b582e51d3201bc39787d70e7a050c7de8bb908622da2236c6ef0de6307c2a1818f039a3d8c1728e99190205ac037872d0fd21d7439787d71826138c09481410e7a3ee47dd846d184a2da60e68f63190205ac1728e9900de1cbc3eb873d0db2051c7bd8e89198a31ac5b485ed0be239e260fc1cd1ec6) (ReplayFast.packedGroup 6 0xf5c31d436b872e0e4c65340218dc200ec00382a50836149c23286df07e60c4c1838021046e05dc037872f0fae1e041b58f188be31b8436f83f306260fbc378824300fa0244745436b8be20daa152c2a519691f0e1288bc2854b0a941e68e8888270ba44c143d78d261a2c36f82470caa19641198afe854b008411b81770076001c370806f0e5e1f5c39e82a507ae17d4655847b083e104c5f443d7854a008411b817700de1cbc3eb873d00760c241eb87c30dbe094432c8bc5173f164479943d78dc2001c184852708ca0f5c5cf4bc584860f523e1c6e10076001c184852708ca008411b817700de1cbc3eb873d0a0e1f0c3c18bb99e122faa5cfccb308f62fca3c1c1770f050c2620f842319650a9601082a50bea32d2152c03b0dde1bc436f8309173e0a9465e8423176309445d7c6550cb2164433c42a5854a09446624b9f8c760c261848243196a0a96010823702ee01bc39787d70f021cb43f4875d0e8a00ec00482a486130d8c01d86930d161b7c1848cbd08462dae12386550cb22bfe33385a28613008411b817700de1cbc3eb87810e5a1fa43ae874500760024152824719890a9600386e10dbe04a4293846506e215f432c8cc48253108c662402182ee00ec010812918d60c246208f1882531b84003841b0a4e119436f83f306260c1c00b8ea1059631ac7b18309041212fc120806f0e5e1f5c3c08aff054a04a462742a586d60dc41c98583189900861528021082232d2010c1f5054a08fc0bb8c6b004218ea3e1c0070dc2313c23d841f17b6104e20985268253078c61c402180de00ec00386df04820f241028209041606d40948233004232aa119c6f30dc21bbc20f85270f86148a010c72d0fd21c3439587e70e4630e45d78021046504a6037872d0fd21c3439587e70e462dac01081e318aa2e8c186812896d71cb43f4870d0e561f9c3918c3b173e0c3400e812982520122152c03b198a07d4003842316d61e2c1528bb9176231140f38c5e977332b42068cb48f1708c411d8c46854b001c5b5817700de1cbc3eb8781054a1e2c37084230a4e11940bb847b176231143c18bdc97631bbc37886df049a195432c858f0cf10a9637080070846149c23286df196a0c341b8857d054a19625b5c6e10846149c29186f30d261a2c37786df048e195432c86670b461f0e23a8547012e01f23c1c0a1052e3c8201dc03b198119062d3846d8b0627621e4c2411f050b960fe8005025508ce3c18049079204a6094800a807708cc23683d305ca00ec32087338432326a320c46d04660f4c172803b06df326c7798c8c807705e401d824316d600ec12182371f4e01bc39887c50ee22ec201dc23703e61b7c3708ea11f4e1ccc0438089198a31ec6568c2500760dbc3c087d70ede1f0c16882e30c8100ee0408bb3010e309436f86e11d4200e42be81d9002e00ec1f8899307f60ef408c8c8c86df01fc7d386930d1627742ce803b13260dbc2eb850904ea06cc4ea4733846e07cc7d3806f0e621f143b8873317630b4437786f10cea31ec12f89e48e673e9c03787330f4e1f1c39887c50ee2331416a82d1051e0b8c5d886418de2190432d8275012208a41384bb18afa07725d6c07504e92d9e0438089193631ec3e6cee118491e2e62781e718ed0b96236868b0dbe1b841e98ea10d26169c6628b9513b90ab61898091081108ce36f86e107a63a84003868b0d2a1e2c1198f6305ca318c12782e1055a3e645ee42338f1631ac119824b0482312c0f38c74846731ac236878b16d20f4c00387cd16ce12fc119823d05be311c1798c4896cf1b8436f8209002e0fc41fa820504161a2c75086930b4e3e9c0bc806f0e561f9c391878317663e0c5b34b9598ae2e4e2c18cac96d33b44650478b83ea1e2c635824116d12dae0448c7a96d311b434586df0dc20f4c75086930b4e2bfc5b3c6ef0de21b7c33a89e113ba18d44f24aff98ba079c641478b8f9a07d43c547cd811202046358c7b1f062eca3c5c46d059612fc34586df0dc20f4c75086930b4e3e9c0bc86ef0de201bc39587e70e46331463582050412082c00b83f107ea27844ee863513ca19d47c18bb30f070074026470b8c6a226a236c46d19811b660448081175111b62368251048e18ee7d58c568be30e4c652446d800e1bcc37086ef0de21b7c1e9841d07de0fcc32a8659062601f423684088bdb083c64f446d812219e42c88ef687a7130c65a43098dbe093410480170dc210741f942a5849a31aa073c24d0411001e0738c0d000e2efa036c46501c5001e0368f19196a001c2618bfc839b332c2378bf280db1a5400381850d1606041b1848717d632c466040079f3a0734073807900ee1b8436f800700da30147508bc31ec1077e5f380a1026101b65df8007039a3d8c0b5807900ee1b8436f806d0302060c0c283090e160b9457f806f0e5a1cc43f487c50e8a1dc423681df1d420a942f783d30db2138c2fa8cb916ce130474482d105aa17b42f882c71cf117d636f8c328bdf2fbc2618be8854b332c261878283bf1b8436f8caf098632ac16a83f3051e18ea036c007039a05ac03c80770dc21b7c0ef8191031e01b438585f50bde3a845e187211dea0a92390cbf308222fa22f7c18f000e05ac6108be70bde028479c470b8e1608dc11c8c9717863282385cf6318c6319c5e18e988beb01b40ef818f000e)) (q (ReplayFast.packedGroup 6 0x2ec45d583ef07e60ab45d74081973e008400386e10dbe2bfc0408ea107e6301400a813e81032bfc14c84bf173e3a2400386e10d2e1a2c1698ed31db204fc5d882b90282005404c80a704822f14293846517ca02042f98c5519562fa45e681b908ea0a5c00f8cb701ca1ce439f87e70f8a1cd43ab80bd03a6112c2be857f19460e1c1d58cba81033b4c6348bdd02f602025f2c6e1000e149c5f98bd318e63174659817b052e007c0dc847517ca331c39c873f0fce1f1439a8757017a074c225857d03d632a41c383ab19992f161208ed3004205f45e2808117ef31545f8cc2d17d102063708007027e02647698e89082217cc6228bdd052e038439f87c50e6201bc0438081182e05545d24bc5804205f43708007027e02647698ccb17ca3e9c39f87c50e622f140374aff973e1b840038aff0a4e148c1b1868b0d2a0b4c7698b03894e120a169c02105a62fe257fc299097e2e7c01080070dc21b7c0be8b03078e0fcc00a830706260b746018c111e160e4c20a836d0f021f5c3978aff00dd2c0e34582990d260d8c2d384bf173e3a2400386970d2a3bf45fe8ed317620ae4243824116062fdc2f98f0f19722fc45f44bf78dc2001c09f80991da600840be8bf3039a317414b8f21178b021c0408bc497631bcc3708bb09757008479a4b9f8532008474486e10dbe04a40be8bf71ec63a646058b9f18d617cc5d54c0b97fa3b4c3708007027e004c04c812908163d7c1478aff19823e045f54bfd804230325fbc021025205f403d8299000e1b8436f84bf17ee3034769813f002602641048f1715fe2f62094c07b00423a2400386e10dbe04a420d8c0d196a04fc2f98013041231aa5fbc68b05321a4c1b185a700421a546628c0d18ae33042c18ed317d6121c5f8c46f16352c0e345869306c6169c5e18b0297b3102c7448bd900de1cbc3eb873d17ca17cc62a8bc917d12f965f98bc918b92f662058c4517ba0a5c0378ed71e512f460bd8bf317d22f2e2f98bdc97930a5c0704bc5985605545db4bc398e6160c6224b03988a2f74402c29712d90a6664d82470042001c37986e117860a6401086e10d161a542118421100a30345b38ed316062faa402c021084605f4210840b15fe091c00386e1100a301411b8ed3027e01bc5f380990e5e1f5c39e80e1178a0a5c6274b03890e2c0a5e3c23b18890a6664d8aff048e008400386f30dc20a645e1cc0d17633b6409f80a7176201f257fc021000e021c0408c251766055460642998042108c0be842108162bfc11b80070dc201bc39787d70e7a0a645e28c0d16ce3b4c09f8bc317d52f1601080070dc23014769813f17ce004c04c80e1051e3d7a5e1c0990f990a6657f82370042108c0be840b00de1cb43f4870d084210745e18c57053232d25e1c0211d12001c3708c05189e32ac09f81b9079e0264053800b003e2f2a57fc1f515fd2ec6048809702d12bfe12380070dbe2bfc32a829118d52bfe57f8247004210742118421178620145d8817d04760a6257fc08115fd0a662058247004201bc39787d70f0230345b382991da63ba45f548058042001c37086df180a20146334bc38042001c37086df17f220146224bb18042001c37086df181631a4402c805027d05f60bd817d17de3b4c6074b2998962da437086930d161b7c2d38c970b062ca23e8c7d10ef61de41784bab995a3a8465a4ba398fe11bc5ef4b9f998a10846564b67884633023e6c46f01c505e60bb8179193911de14b895a804300845df42998dbe15f42c086530cce330a148c6df040a0866135807c807731141e48ba280732eac1e48c62804300845b3803b0dbe00e41488299178e093c10c8b9f0cb10a6614c86e10076001c01c85230a4e00845e186f30dde2ec465642918c760a44370803b000e00e423b4291852218cc14c80210dc21b7c64b87cd1d423d0a148c2990dc200ec00380390a46149c0108b69178a0a445e3c02119352f1637986ef0c822f0c5d8c4750a8d1f3625f87cc88ef148c29386f30d2e1a2c37782451dc20b7c170854705e611dc15a47cd853200ec37080070072149c2328021192e11ec5f180a102ea1cce0378ed701c50a4637786f10dbe094c32a86590cf216a42c7829106df079c62742998072008414c836f0e660dc637786f10dbe2ec21b7c63b053300841b783630072008401d864116d210541b882990f021f5c397806f02da2f0c3e68c1c97873b8464d429985320c1c1868cb507af1b8436f83f286e308f462b4299882a1b84003852708ca0a641b84039804200ec2118c9b007231ec10c836b83ce315a01cc00700f6008464d82df05e63232010c03b000e008403f8089010231ec57f803906d62ebc78c83d696d70a5c4c7c5f312650f5e1b582cb0a0e1a5c34586df196a3c245dc8c5705720a5c1eb89330be317cc662436b883e32b201cc03b0042021c0408bb3011231ec57f807f000e00e437086930d161b7c1b185f10a462ebc3208b6b198a169c1f78c2518ae0fec29c858306d60ef44c74baf848601f22f8c03b083617c25b5c3630c820a9665a8cc50be60a9257fcbb3079231aa320c6930d161b7c5b545f180420204044803b0dbe04a465a8c7b17660f246198c6a854b0d8c349868b0dbe190462b4021854a3c6401086e10076001c152841b0a461bbc37886df082a331457f82510be22eba57fc41b000e) (ReplayFast.packedGroup 6 0x3d9a184c6f30de2037c1ff8033039a0eb47434233896a151a0bec6f30de210140be80de808b1a5c34580e9057200e400d8079000e1bcc378869503262efc290804501be0ffc1d68311022e12041c240df8dc21b7c499892f00770f2c4954039803605ac03c86411dfa12fc01d8c9918962da464b8f49061a160c06f8be3014208cc2f98039186a0094005870d0fd21cb43bf806f1dd2020c12c42338d16312c03c864116d2325c2c186930b4e1b7c4ec4129821e058a06fcc4b00f219045b48c970b061a2c34985a70de61b8406f81811f3e30742618b290be6318c01c83c9028a0594441403b996a006c03c86410d161a4c2d3869701d20ae409480430792331411987cd0bea00ea119c6df131e0daa0bcc0070db22df2094c68b0d26169c6628c570de21bcc202871f172604a2074c01b031e00f65df84c31981006e64d803d00361b7c1208209001e0f2434b868b01d2073404a817900fa0ae411982a5196a1bbc378866f0de61014158cbeb198a04140948f110c6a25c2152c095001e0a461d88040846702541bd804082f3006c36f8241041203a4009800f0d2e1a2c04a810300fa0ac40798379008103a601e801b0d2e1a2c07482b9196a1bc437983c9080a1a2c34985a7198a05e40bec71f18ad05e65ca81298dc21b7c4ac896707962512074c1cd0206323201ecc0d003603a4210803d193503a636f82410522195201ec6df00360904104803d039a03a465a803d0d161a5c15c8beb1982130c7d28105852e315a074c0130d2e1a2c34a810305620414079404d9e0a013200dc6930d161b7c00d80e91e6a05dc0ba81791932312c6318b6917c611ec2f985a708da325a074c129180205ec0be80e917a904a60bb817502f22f8c074c47b0079006e15282331e6a31ac2cc8c9b0d2e1a2c15c8bf70d2e1a2c15c812906c61b6404a87570035011626185ef052e316a00dc6e10dbe24bc49983cd09861ccc2f983cf0142317466583090372149c232878301d21cfc39e87c50fae1c543b08747001607dc095801b008a082c0a0805d176d166663582331e6a1a2c15280070d2a16645c18c9916d217cc59484c3193a321408d811509063da22ccc68b04661a4c2d38697054a0ae42cc8c5517d232f478788048b3331ac1198f350d2e1a2c15282b907a61c3c370868b0d2a16623e6c6df052e2f9c5f9873308d91c3e37086df0e1e271449785f30e3e3172387c6d90e1e1d5e38f85f518b91c7e14b8bea8e1f01d434586930b4e1bcc37886df126624c42f983cb18ba32cc4958581080a0ffc666802b1d091b6600386df16f62dcc5b58b8e88ef0ffc1d6804086d71a4c3458c670b4e2f0c4b64233981a091c152836b084208cc12384770c77025403e436b86d6190223bc6970d160ae400386e116f62dcc5c1852108ed0dbe210807c854b0dbc1528f348897040c64442a586de31ac225850701be0a945dc444b996a0f4e16985f519950dbe606836b0c8211ec1b78007171a040c648436f87a62efa1b5ccb516ce0b4e2618bbe820b041423e41cd800e2e2a094c129046e08d46254129978e318a072cc890103130c64840079daa001a01ec4230c8100867bc8f4105e60ad200fc42306e1001e64d808100421b8436f801f1d4200f47b182ad000e05f420d870f1da63032003c6df0dc23a8465686df0dc2001c0728bfd027e1b6400a809907e6102c20d806f0e5e1f5c39e8beb0f9a3302072ced317f900f604086df0dc2007c75083c7007a0dbc618403d803e1b7c3708ea1000e1a5c345869517fa3b4c09f82b9002a0fcc20d8beb18ae3304243829708de255a00fce8901ca07347b18bab1da62f4465a80e5039a3d8c5d586e1000e04fc0538099002a004c04086d91da63a2431d8e990252007c14c806e803f3a247b187330e561cbc3f387d70e3e1cf416985f318ce2f04794801f051e00f4071838f08ca075c03d838485a71cbc3eb873d0e561f9c38f8bd31966007c01e80e303e20e3c2328ccd0b2a0e220e6c1290042001c37082d31da63b640e6817b02e205f45f38bd7083e3c8a0e6c081025207342258c30839b039425f808105a6073414cc411198907363708007027e026436c8ed300de1cbc3eb873d06d62f7c5e48c46825303940408e8905323d8c5d58ed30db22f445d58e9906c63bf40e68cb50dc2001c09f80991da63a64744873300de1cbc3eb873d025201b603685268e4b0ba40cc41cd97561b84003813f01323b4c1b18efd1d121c94037872f0fae1cf439987570be6073407147578f9a31ba399cbcb17e51c965f48cb908de1cca31dcc7918be17cc641429986c6020401082991da618ec0be81290e1d18ee04080e5097e0a643708007027e0264009868b1da61b641b186950e4a166407284bf01020a6476986d90dc2001c09f801301321c941b18efd00de1cbc3eb873d0c76039404084bf05323b4c3708007027e026436c83631dfa079c7c98bdf17463c82392c6df00f608245ec429980421c92072c29901020dc4072470f8042001c370868b0d2a05ec0b8817d17ae149c29185398a72120a36cc007010e022438786d88c772f6c78e80e28b33149c58185228897079c62a4299810201ec370800717fa04fc00980e503b2164414c42ad9e4a166462f4299998607c463d40e58c76020664d8299000e1bcc37086f10dbe2e7c0408f630486)))) (q (q (ReplayFast.packedGroup 6 0x89c10788d882a7326c65a800900362efc74483cd02a6043c08d878b035205ec0ef872f0fae1cf40fa818b056205040da809b179d0ac60bd86e1027a3cbc04c829701c631642348c5a83eb1b8476c813f028202640da41df80de31ec0458c24836b05ec395872f0fce1f5c3a7873d01c20a5c6238c151e3e1c920d4ced317ae2f7c0b8808b05d201bc39587e70e9e06740cc8bed0a5605045f7818b1db1054e003837a809b026c070401b8036090c0048ed3000e1b8434b868b009a05fc04b813f002600347af81d905660be47bb827506f22e2a026cc8d0012006c15e8f5f00260b740c5868b1da61a5474481cd02361204087816b00f21bcc3778543009a308c5f48cb7197204162958469161d01367b1804d1da6090c5f58cc107aa2f3c082846f01363a6a082c6df0cb215f423b859907aa3ba466040398dbe3dc200dc00900363b4c34b868b0572001c01c817f1db2054c0aa8e891da61a5c0828288807700ec5df403d807a2f820bec0071701041608a8bbf000e1bcc3788b7b17122dcc14b83cb080a252200dc01b193503960728bbe803f31842f98c928037002476981cd003e12fc74486f30dc21b7c0828f3f07920904104820b002604f40b4810f00363222082c01f020a3a220bcc02d0de61b847ab4105996a01362f88c6a803f091c0048ed30d2e1a2c15c81cd1d121bcc37086f10dbe007c1e48209080a004c09e8169021e01345df40e587962f8401e8948803f091c0048ed30d2e1a2c15c81cd012a3a2437986ef0de2007c180826f177e08a479b802b024201041da83ff009b2fac01e803b196900f614b8c48803f073434b810f0515006e2f68bbf079a0f2c5f0817b003600040268bb2803701bc39787d70e7a04140704009981a006c642801b08da002200dc01f007a002400d81cd022a03f40bc82510d2e1a2c1598bbf03ba164479980e481bf0ebc2ce403d801200f400f80df022a05e664985f51911037e0038b890bea2e3a01ec009000e0dac00d803d08ee002404b82430d2e1a2c2cc801f039a05e401580fd022a037c15983f51ebe07740da817d04ea2efc324807d030a02020bec68b0d2a002408b8483022a08dc0bb86e1036606a428e8f01041607dc3b187a70e961e3c04081df061a0f420bcc6f30de2101408a803d012e090c7b186970d161bc4114827301be003c7af81d905661924074c18100f9037e349803d0de215d423b80970de61a5c345869501fa0104159811702123d7c22e83bb002e0d7a01ec2430dbe16447c4401f803600240038f6316fa0454630400999361bbc01e83030612006c01e86ef0606007c7b1800918d6037c0bc86f30dc21a5c34586f10dbe03a402081f502fa107c1d6854707fe14742918e9f06fa01dc0ee82b3044a043c0308163172233142f9882881d31bcc37086ef00e201d407441f59ec61bbc1818c6b02f21bcc370868b0d2a01040be85470a3a120c08185f5192505f637084b5095614720bccc6b05a631fc61482e9079d037e37986e10de21b7c016802b1dfe00bc5c88407104220a41e5881a8013006c128803d0dde0c0c00f81771ec60ab437986f10dbe0dc403a842302fa31ac01580df0e5a1cbc3f487d70e8a1d743c0800902f2194c33c8041076e0ffc158417988ee15f40bc838f008105e62cc836d1959007e7b1800716fe05e400f83b0807b32d401e801b03ea17d4662444b86fa120a01ecc9b196a006c121803d084611dc0e68095089609bc0fa847b184a08dc10584770b32025412186df0cb215f42d883d5187a00ac18681b7008207dc1c787650f0a0db223dc237041616640bb806f0e5a1fa43ae81f7036e30f2225c01b08ee166436f8243007a108c32a86590afa073437782e3060209a40fa847b089617b661285b181062eca225c0950de6112a2ccc40d195911ee6128237012a05dc037872b0e5a1cbc39887e70fd21f5c3e2874f0e8a1d743c0877100120b3c1478f5f001e01045d7838f03320db43c6403d807a32d223bc4210f8511b600381151705112e0948f008827093432c43d3822a0732184c30918f10f3e37086df12f6260c26185f31995006e00d8c7b18ae078461e43b1800e1b7c5c78b7d16ee17cc209436b86d62e221bdcb7f000e3c9c5bd43798bae01021b5c11519110c2661182e913110ac61128060854b1cc4037417d8de61bc4113816502fa0a9415884c3185217b45da42b18dc225ec45b82e9041e2e6a152c6e118322ea463f81451d9105f63708c5f174a305c637814505d2130c41a4179800e1b845bf8b770a423eba074c5230a4e129c2a340df98f63094660808b1f2d006e606801b1935011601580710de61bc41b5403997060454642401b8d2e1a2c00d8c5500720ae45f840398036001c2258b888037006c03b86df01be082437983c90d2e1a2c07482b9008a00e434986ef0de2073420282a50cde167c15840df80361a5c34580e90572011401c817900e21b7c0be802b052231ac61986930d16167c37786f10cde1bcc62e8bf3199a0a5c49880df126a0ffc2d883ad125103a600d818f0302011401c807100ee1bbc37886df039a03a41048103054a0c04337827481d30f4c6354045996a1a5c34580e90572006c01c804502fa0c2462b436b88ee017a184c18500ee01e436f865900e2001c37986e10dde0c2414b8b7317c200ac020811b06fa) (q (ReplayFast.packedGroup 6 0x2046b34089846233ec6cf8db9011205dc17481a91ad203e46fc41b5846206e404e80210286079c67741a9828601140cc419d810a00e40ce80ff03ce34220cec03901fe37e2094c7071615021601c808502063862042c039010a04a40818e0e82f318bc112412981fa04a20b2c165028a050c69741659a82052c6b3415583fa1d8c3d387290042000402441298252054e0818da6825306e4118812900420274098c10301ee35ba094c10301ee03966e081431add00860bb8021025502160818df8808b1d543a887c50fd21d843a282e4807300e40228e4880df04547144045808a36946f98e0d1b0a08ec0dc8120808b011403781291b42360c6a6808501ca36f4174814502ee01b47b68198825308c40dc81291aee34c40bb8085041e07f43b187a70e521d2c6c381151af205140248001025504a6094829702f606e411881fd0eba1fa43b682cf03c20ba46d94129813206e4118812183fa1d7c082c7d70e7a01b2037c2311bde367c6c08d4b02ee028410781fb0ec61e9c3a5812b028a052c6dc81091ad10116022806f1c2d039608a8e0e80df01bc6bb809901ca022c6c940e5852e05ec0dc82310132364c17481050fae03946d34105811a1d4c3af819903f205041058f0081cb1cf402680df821e357a04cc1151b4d01be0dc823102ee07f43af875d0fae1fa439e87510eda01bc0458099052e097416740999b0e04546bc406f82ee01b46c381151af20ba40cc8143021e355a036c177052e3dea022cd9f1b0205dc6f7823101be1d7c3ae87d70fd21cf43b68f7b003e04540408db8807339240228df31bde33ec6cf8d81046202240bb80a101320a6c14980e5026204ac25e84e300da36e4174814700723824037875f0eba1f5c3f4873d0ea2038c77c819c80df08c406f40398142314462984c1007207f40fd81bb042101b625e80890462037c3af875d0fae1fa439e872d020a01bc704840b030a01b2082c089046200e63af875d0fae1fa439e872d0072038a072c2310e921f143b080df83fa06dc6e7409982ee08c47bd873f0e7a1f143eb87610ede07ec12b82ce808b011414b8d8503ce3382040c2e905a1013e04e8d56808b011467381e71b49011611d8177008a00f47064045837207f43ae87e90eda0b5201ec1e71a0100e6286806e804307f47b58748803f37e414b8d868037002434b868b00363b4c010401b8012006c7a98bff00362efc004824505c206447a980808037007c345869700360ad434b80f70511007e0be801b851e002477082450de61b7c17982a705be3c4c0c8801b003e00e41e4875902ca082c01e810f1722227a01cc009048a0bcc16f8071054e3b8437986970d261bc434a81cd007200ac020810f038e058c05b801900be0cdc1ff40398012091417982df00e209bc3788228803f006c004824505e60b7c0c88ee1054e3c4c16586f3003e0f243ac803902ca082c007803d03be043c7978b910e721cf43f387d70e461d1c0228bf51dd60962022c20b181a02840968fb70796020c027403d800e2dd45bb852116f22dbc0508025028a020c024812d0e4600ee3f38742803f002412282f305be3b8415381cd0036064403c801f0be63b44320803d0076309201ec009048a0bcc16f8ee10de604a4022403b80f23c4c37981650b62043c797873f0f8a3e4462b401f8de61b843778bfb182e31bc261811b021e15046368163182614ac43f401b80120a9c5f54009820a32240048105190900260048ed3020a006c0bf86970d160acc744803b1ec61b8409f801303ae094400f403b80121a5c3458ed3020a0acc744801b02fe055437986f1007a101401d401b8012006c082817d0d2e1a2c76982b31d12054c64280e501323d8c15640998012006c082817d02a605e434b868b1da60acc74486f30dc21bc45df83cd01ca3d8c06f82dd027a01dc038818b044a01840b481110352026460d40df82f23b4c349868b0026029c0eb81db024201cc12880410772037a0a9c00902f2041476986f30de206d4038804103be3cdc0a9812083bf1bcc3788404836b00240bc81051da61bcc37086f11db204fc0538169024202340208153876a0ffa082c3d319361bbc00d830300123b4c00386f30d161a540828b8918f2308c5f4810f01160ba408d8cb702a6062c65c8541090211a42958a1082a732dc7698be9179a026c6118f311db205040cc87530fae1cf4071846508d23da465c41058036054c7b182ad0dde0c0c00481b5021e046c0d4817b03ea01dc0c581df01322ef46138c29013611a415840998d163b4c34a84810dde1bcc2a0817b020a022c174809883bf103c7ca40998dc2026409e81411db9041663e810518fd0266009809903ae0a3c0ef80e083eb002400d86ef06063d8c15681b5035205ec37986e11db204fc0b48099011a089c0fa82990563077c0714299984e11942348f691851089e205807d04a20a620fac0091db2050400d8f63055a06a40bd81f501160ba476e41f5803631ea0efc73f0f8a1cc40ef41a980363d8c15680091da606a4206872108ee2f9a0daced3000e2dfc78a8b7316ee05ec17481b516e2026c0fa818b171a103c037872b0e5e1f9c3eb874f0e7a06740718509177d07d60038ed316e61b8476c814103321d4c3aa87d70f8a1cf439880e300de1194205840f0a4e2e320dac00716fa2dfc3788f3716de) (ReplayFast.packedGroup 6 0x2e08a82f7048a08d40dc810904de082c0fc8f8b0e52130c6b740038016007c00182a71a9d000e0c68245046a06e4081807d081637040b680031e9e0a940a08f8b057206647cd81f8803f38d4122823503720bcc087826f041607e426a8dca801703f400281151b0d00160c182f7048a08d40dc82d9051e08c439d826f1e0e082c0fc4003977601f4105840b1dcd000601c8001012a3472000ce07000236ac673806f003e34e404c8d9302e23024603823503720a5c0028d5f00460534026809b0e761d042c9800b1e1a1cdc7838717054a000c02580bd03a6085410b84eb064e10b42a8836904b20a6a00fc06f0132364c6cc8297008a050400f8027809a009c04d80ba808b08d40dc8bbb041607e43af8ee5008a01be0a98d76808b0a5c026801f9abe00160878da68003381c11a81b9003e01bc11b809d02622e145c38d1319de00840aa8005008a07f400080a3042a085c391819b0ec23c1c02584e71e063b8c156847b025d04c611a80df1bc206e422a8f8f026102760218235037205140b28cef1b8a07f43af8ee500da03dc6bc406f837202040378d1308aa3e3c157406f80de06e422a8f8f0139020602182350372052c1108d13010207f43af8ee500da03d4670422180de08d40dc81fd0ebe3b94036809d81fa04246ab401f9c0e08d40dc8039003e088411b809d1a2633bc7c7804503fa33840cd87611e0e14a47818ee3025e102c25e850b1a3e063c74f807d1a32091c20a8d20813b381c72481b900423e3c04e81308443007c70381b90442344c0108f8f013a0abe67080f519b9088600f8e07037208846a980211f1e027469880f71a5d088600f8e07022a0abc0ad80e99c5206e4010809d1add007e703801f0442347200fc01f0282381c11a81b9055e344c0bb81fd0ebe3c1c7728ee300da102c0748ce0855f381c11a81b9055e354c0fe875f1dca01b407e8d30855f08d40dc8bbb041607e43af8ee501fa0454714806d1b0d007e0a08e07046a06e400f82211a2633bc0a181fd19ba1d7c772806d19c203e468442219aaa050411a81b91776082c0fc875f1dca088211bc17702da3712110ce491b9601b40a181318262362a00fc039048e00e47248d1d1aaa08dc07e811504420abc00f851e846f34745dd8d54800b08dc01d875b0a4200140fe452182ee04aa28fc1a9126508b60c8822c89a7195c32a855b03e9134624f84350ed51306322807c88df0294079446d9e1a1d42117c31706b908b61298e90841f15540fa4039807238d2106c0f71b0d00e601c8e2281bf084c23740bb898202ea01cc22d0072381c269820d0a3e08bc6d08d390372037c045814d004611b2106c1e71c2e0834268820f19ae338401180f919b9083e0878d730046083a268c20d037208bc2958cd7041f040c698420d837208bc290820d0116335c107814509a207e2106c10f011606541178165041a35cc0118d44841b083423780271a5d14860dc822f0a56335c08785208a57022c0a2846c8a4306e40458195045e05946aa846d841e11b228fc1e719cd08b61168e2289b301cc03882de89a31d7c26c8ee5051e08c2116ce07045a134226bc01706b513064828734845b388c70b8dad045a00ac04680391c0e134c0dc81950116043c08184c109ab05b426a44c589ae1312096c0e31f1a04b226cc16d09b114367a782cb859618fa26cc76105723cb40cc44c183f2082c26044d58ebe1d847838ee51e060ae4771816d1ae6050c04e819b025a12f428584d509af064472f44d58a52102c6c58e5f01c6119428f44c189820172269ce0703c236cc26981e11bb1134e08a84d183c2079c67a44c788420c441c344c59cc216042bf8e5506de398a261c023029601221b7c25306dd1306030850302c512fe3d1840e8007012400181f888f71e8c285840e88ef0c441ae446f804a06dc236c0491eca07e218bc317062a1a7a22ac14b056d0c2618482b288a710ac19683b488a31b3c2f342b7813a0082157c2af0d220ada0aac23702a9008611b8020872b16a41ca404d82de0132227c6db0bf1113636d85f6881f1b7426243d58d4615aa1e9c6a508a10f463528454879f1a9422943cd8d4a113a1e4c6a10d850ee635086c6876b1a9422643b18d4615b21d7c6a30acd0eb63518568871f1f7c3c3437b8fbe1ed2158c7ef05610de63f7879084771f5c11d43718fce3b2a1b6c77b0ef10dae3bd8766861f1ebc3d6430d8f5e1e7a184c7af0f290c0e3d7874c84b31f3c12c42f98f9e1efa172c7cf0f250b563e7878885a71f3c3db42938ff20a4a168c7f90f790b3e3b987c885971e9c3e342b98f8a1d5215ac7f70dd90ace3fa86ec85631fb437642ad8fd61bb214dc7f30dd90a663f886ec85271f4c34442598efa0c3a005c715001508ee388800a8463028477642278dba131a108c6df0c0107ee37084d283eb1b7c30241df8dc213520ddc6e109ad06d637084d083531b7c301419d8dbe17fa042c6e109b1006e1e3801a807b0c6474a4007800e2e2201cc039007a380c70f808503ce344a042c1031c51020666e814b19ad00f601c803d1b4a37cc7068177047606e40fe87630f4e1d2c70c80ff1b7e020407c8d6c810302740a1812a807b0214040803d1bdd02262b080188103021401c819d011236b40dc823102ee06d40fe875d0fd21db40d480f9010237020d4c1770462))) (q (q (ReplayFast.packedGroup 6 0x14cc18787768edb390c71b85f31c25096e12d82c505e11dae727839f1cb11d9e28083588ecb14940da47638d3211823b0c6650df51d7638d83b88097021c025475b8d521b122d0c1970a65012e050804a872f0e5c2d0401b8c521bea003c01b000d16c626f85b08eaf078c6ed47559cae0e8472c404b828a012a1c8c3911a291d4e2a6860b07591c9e2f485e70aa615e22d2c54b075d16861cc8e6486e3169434685a0839f13fc11b40e1872638b2025c01d00961c9c3918ee506e2073c07047518e363a923a7c3e303391d3626785228e9718bc02d84088e9314043ea47478e8e336c667814519b11d1e3a38cd30296338a3a3c14d028633421d8c61907611d1613483048e8718b437d473f88520ed239ec1e103c6341a39dc2971b8d1ce627b86fa8e6f079c0f18dd28e6b18b4399c303050d1cc62a985a28bfb17ec2fe859c8e5f02cc05481628e5b21d424988888e5710841c3472987f607e618983ea804b009411c81b7042608ec3af81f8899b133409f46778382075a190c3210d3d19ce33986f50ced055e0ab842c817713d41ed80ba825b05d4050814302591c9604680408e431f6c3d983ae8e2b185c38a471f86621c762a683ae8e2f0af47604715865e17041d747118c22139424b85bd06620b7a14dc2c90535101e1f184068d87154c361429b8c36011c14d82e507f1032614080c905151c3e19d834d00311c3625882ee8ddf00cc03246ed8d661b6638086d08d9f0c9422f46c78d42127427481308d87174c2b946498c9215d21d8c1c907611296252856c8d7706cc182468983660c02324c69b050d190618683b48c7f13ac098463d8c4a1bea302c3cb1ccd180e28184048c03190c33845ff8c4a17e62a985748bef35946ae81451a5917d66b081451a5104c609882988bdf1a842f745f18a9a0eb22f7cf5b0bdb17241e4440f8796103a2d8c42b0799166614d82d3075d164e34d828a853f1aac14f86c50e3a1f922c0c43d037515fe38d83cc8adb1ad4369420d841a0a6217dc2fb076915ae3d982b10d020eb20e1c1c3038a1a7a022c311008915a6068828c8acf060c03e4185812e061403e45519ce60f222a2c6ab0d811506350853f9cda0b147ad452b8e321f82290cd6b0be635d228fc24504dd142e12781d689ab02cc09f43618aba1ae434f40ad830e02b4079427788320d82138c27700e609c2262c50300b605a2261c24505c112f640e82c712ed11ee2a583ac88db10a424583cc88d71c0437d446989f21bea22ac43d03f510b60538138881710dc3b543a9886e116a1b4c61d0df50d8618c838686af0d5c0088360864f0a6c38c8660863b00cc1fd831306b1054e2ed815286071a6c2bc42fb861a0aca179c4dd0a610bbe279843708b901fe1f1807e85bf1e643d983af0d0a0ed216cc3251d590b3e21b8460857317742b942b7857e0a32157c0f10d76121a153c349054b10d422f42918692118a12cc7030a8d08de21a845c84630d3c2bc422d8e061bea110c5550339086627a83e30369085e18182b2842b1ea4297420f8ab20062106c79b079907f612582de83a71c1437d41b981b211820d6c5590aae00620d0c499076a0c94204419b886e06d20ccc263043105c63ba82ee82db06b40d0807c82cb036c14541558226058a0a9c5550ae904ee7ad86c082631f74362412f8a9a113a090c4f50375041618883a9070903de0cc846d009103a6019805e81cb0fbc1f983131d15037e2ad819c817b13f40b440bb8a3210f40da40a3830e02b409c409d8c5e101a04dc4b50133151437b853e811302cc09c4081812a00bc742407f887a13c428781b480db187c107406b827204ec05a81b480d3064429240678ac6022201cc4bd0a4d008628086fa800b0c7418d869e8003385c6d68001000a00e401080871dc2372a027c31706b100860008005010e372c00080690042381a013c2fb0df500860dc8e4903fa1d7c772806d1b1603fc71a40059b5a000470380390042001468e810f1c69001603f8027000a335c041806719dd001602780051a9e020c6e04005809e03f403f80051b0d013e08a8dcb01063552013c07f009e337403380a31a1201fc0338cef05e60a9c6708cf51dde009a033cd0901fe0014670404f9c6a00ac12281b900d6019c034807f05e6040c13782750236082c32d81f90ebe1d9477282cf1b16397402780a101c611a431e8e5f045a398a027cd8b1cba0284071846908d613141488e548043013c0108e07000201a404c80811a1102660878e291f1e0832027ce070002008404c8d0900d202e4027809d028203dc05d409980d2043c040c0f90179013e11080df1a11008670381b9000201a4040809901d2040c72481b91f1e013c01040999a260adc66e40818372020404c81fd0ebe3b94036809b0146040c07240818282020406f80bb01fa342205dc1b9017602f206fc0ff022a02f60dc8d130242338205dcd4f1776082c0fc875f1c5204146c340a399ba050c677409b9af2050c6ab40999ae2050c6e2406f84fa0a1a000c0011c2d01361398705060101161d58386803f063403e40019c0e00040f18de6801719b437d40038c4207d2000ce07007200046d6800300e2025412282df05e63422001cd1d0006002c0dc8235003e011406f8dd8808b05146e0401f80860914179810f04de059410581f91f161ca402480231ae5) (ReplayFast.packedGroup 6 0x2f861998331149112fe25f87b08ef7035c02b877a97bf0cc454a44a989521b52489c9130c12183c30589148f771b6c74b871c86d70dac3dd47d18fa21982595c6dd0db62caa5eec54f0d5e18d42c3c1d10b0d2f6e1b9832297b3036c0b44b77802e110a508c49716ed27664ec8a1097af00141c64bd586661ee25e9c2510ced2f4603a85248f5b172412f87ac979f03341454bcd8c4a15d25e5c41b07dd2f263cc83cd01720a2a5e3c9f5058a23825e2c0d705152f0e19684971d7a1dda55dcabb0066059a32fc25f0cbd2f061a6857682ab04640aa4bbf89d62aaa5dec6db16c52eee1968ea49773154c55042b98c4a0ae2495c92b0ebf09440eb423b836e08ec3af81f6976f154c2bb4aa186fa24aa3fac6a90fe9299e5508a66976b10ac1e582e5892e0cb41da83f705ca1e7256ac62512652b1e75486c491ef2b1c30d860d11ed2b1e547860f11c52aee0b18167011e0182554c00f002e0d62533ca6709ce13745434a679512138456a4a5d8db62aea473ca5d0c1a183c4734a5d9552186c485494b8d561a9c4a5475d95ca127452d43d38eba0f4a52cca5914090bb612b82ec94b312744f547c387b60ffa3aaca5d0f861d5452c47eb89ca1faa52ecac714ba299a563cac715c612545294a5d891e126c52e4b0d870a0dc2533ca67091a2c3252ccad1092229625d9c6ab0d4e25b2098c6a102612ec606d8501175f11845d5c69d05152ea62308ba58d3215e25d1c1a702d2023408f493b8d561aa449d4b9f80f601d41394b9b8d563aaa490c92116d7183455fc60f11e12486490861b157d247648e860f0c122492475c8eb0c1a183c30488ec923f247c307860912452cb628080cf0966118a361c62b0d852aee36e8b2c94f312e47464a6d8dba2daa48fcb5f0c2a247a48ecb610c2a2482475c8eb1576186c48e48eb8c26185447545c794f216ec2e38a6c94f32d342e08a7892272e6c30a8611122525be355896e97372d3430c891c972b18643904b9380622e46048805c954b2e4426e84e715492e4655784e116492e3e5c789fb09c228625c7c4dd09ce27e209dc6a102752e361928550971739cc3604b8989e610dc22d82ef062600d41ad4b878d6e1a7a467c60b119d2e16259845c97032e0427384e910ad2e0e5c189fb09de20da5c1c4e709d220c25c0caa709de22225bfcb7f155e13bc4494b7f89ce13a442e4ad995b2138454a4b7d8c1a182c5454b7b96f61374271886296f72b5427488608aa3182c2a8871c96f318641584b7786621ee638e86418c821ee2580c42916012dc62768b7096eb075c2d34b7392620fba5b8c4df09ca21fa5b7c4df09d62a925b5c42b05f52da619982de96cf072473a4aa189be13ac2728aa0919f183c467453d89f614f22dac2550c6619ca2c2c3670b6a12542c286c496530b443ec45858fc20be42c24b038a961a9c79e420f8af615d41a9820e95ff3dfc33c4ab19f0e19e217dc6a505f52a4e24d8e6c94f71adc1be847c8e3f170438f4a638bae19ba497c6a7125d0c8618f8320949f123c24c8b0493b3182c4ec493180f601d44984a119422186430b88ea9423244c30d8ab093b3183c30688e8938b109c1e7493184de24c24c7c5790aea17741ac49839306263c42784e710c5263e27484ef1511260e27584e509da21524b3c86d09de2a4a4acc60b13f924d6306860b10ad24ce2a985cf0ae924c620e8674925f16ac1e4492b8d6e1672494c31908320fb2482c95b1cda2cc2439c48f10e522de74b83ac913f39a422d845d0626031c00c48838b7616f453d485389fe0d440dc47bf8d521efa0d0c49903420ee23a5c3450e9504be305812e906b0c943a54805833e01f20d0c5030fb61e640d047f98d6e11f23f9c6db0a9e1a9c17a87f28fef07142ba46c3868a1b0a3fac48f02611fce3ed83c8842f0ac43ed83b882a3085c0a84755892612745274395872a1d523f8cb3116ba2a0c59183670a12396a3f7c2df0fb51fb638185428fd712641e847a78f4e04923f4c5331d4e0ee23f3c3311d491f7e35486c10eeb097c3ba47d7868a15e23eac497091629823e9c3530af11f3e0bf807c8f9b090413a47c98fb61b023e3c49115991f160cb8a3c8f87125c24c848b14c51efe2498130853713bc14d47218b561c82238c6a908e10e461cc83908e3f182c38f440789ea101a3dec6270cf11d360c5874c8e97140c3a547458e0a1d12236c4e508d9054e31281528443187c11040b5831602d2252c6ff09491ede06687168e4b00ac3924475849239da082c41f08ea041223dc5ad0392186423d47b5848607723d7c5550c3e15d23d6c6610a560ee23d3c46f024d1e7e21181910a451e4e26f87928f2b1e543cf86130c222ac23cfc795169a185c55d47958c1218343058ab288e3123c21484708f2713b427588528f2313e422e4397812e02621cac39707291d566928397872e1d52266c5cb0b9229c205ac0b509991e3e3ff8809066620023c6c43703f51e2e0c5842c8f131a7c18b87878abe00622c7c58f0e551d3620d874c8f0b1bf43c1c2c30da11e06310856107c206723bfc4fd0ca71c0c00d46518ca201ec329477d8c2e0eba390c6a70a961c841e4477b8a0605a23bcc4ff08c11dde26f842b07691dce3ed84df08561dca3bac7db0fc21e6438c8ea50dce197a07bc08301ed1dce3cc83b48ee3110c34f476f85e2)) (q (ReplayFast.packedGroup 6 0x29b21fdc5570ae9001e3128933000d0e8e162898887131ae40ae869e800f00cc0038625074500862db8a76800f008410580330e4a18941c480910cda018413783fb0486001c73d43898c4a14fc18e838909fa1c0c09986748a7f00cc3d5442586220a0a1c4c98900661eac010831d084a01b41c489e708de1edc350820b1242278449c89d50db61d8429f442580661eac18e856f0042082c21286c984fe2f3a212c625040e108411040b1816233cc39b8dcc85f72ef45918b630852183c17d442183ea191c10143a38aea1a6c2ab855905160e3e0628018804300844614389867e0abe5e7828384fe0a0400c415d85060572099c66502661bea142c6a10fe5076621e8c0a81630e3c058419f980e08420aec285003104ce7628008804300cc010831d06261dca005c00b0ae903b62738532804300cc02d802100a218943ae822504c603b42808341019e3aec0ae86fb0cda15d434c8559045a0e2400c813303b21092099c01900fa067c099816283b3147409b81ba82bb00247708f7902c503b6312875d044a098c1d1803300b600843928359002e155c0ec85750b5219b4003822d0df605640ae815f09ee136c019805b06b20c541888051064a1c943648507084a01f4157811f01da1082364c32508de1b223aec0330eba1eae1a08773819e1d9e064828b04fe00623aec3a30066016c192862506b2005c2ab8315041215d412585a9001208b402d875d1816141c3db846f13aa1d847548bf513cd1d8627284e715291d763db842194ce11bc21087db17ea24145b18a8315fa2b145a284138c1a2ed21d1c03300b6008431285550442084418e83130402032400c438f83da078467c41fd954a27540fe87ab0a6507f63ee838f07722a0c59183a316b902ae06d828c808b04d40cf8162804318940228021044a199c33485750d26155c3b386fa804318941268413041201e420e80170fee07f400483590cca0082022c6250dbe1554022857509ee1d82022c6230156155402286cd8bba15d2322cd0f1c3a079c6ff40458156054c36f86230156155402285010df619942ba40458c4615540228574845b13f4116453b82d2059c0cf813e808b02ac3228643180e07fc2aa86230dbe199433386fb0d9a0114115446f8a76063e237875c808b13f42d480510e4a057c0ae8579064a011403e811f031e03bc3aa84210fb62c6c3f88b448d9b188c05586670d9a08aa3a8ca83065a2bf2397c9f514060cb45074193833e064a366c6df0c4602ac33286fb09fa122426d85a90c8a190c60381ff0aaa014402a815d02b215e44c78325008a0c5403e82af0a0e1b22157c4bb01de064c15782da8d931b241dc8a8316622bf45628bc316891b263ed87e30f320c3c36487770a5e2b92364c52f1649180e066828c855f0abc25d45fb8bf627cc5068497144917ee52c849b093227b229dca8315fa125c5a2446f8936126453444218f32272c3bb89b4818f290451a89f5141e28743b98ec28157301c2fd820103fe155431186df0af215d40b680ab0ba2177c32b80750846108413a822b00aa11bc75185010876031c37d86cb08b911be2ef872500f2006418a83410a76057c0ad86fb0d9a1b24365847d0fbe11bc092453b85860a32058cdf10e6e3412055c7510c46301c0ff85fb0aaa15d40b685790dbe02ac29d85d307560ecc32b842301620294054847f0d7902c660381ff0c4615542ba86df0af217ec0b680ab0a761d4431185550aea174c2bc86df0c0603ac05780b10d7a1a7a29dc5e71d461634280843b018e1bec34f845d0e1214ec39747df806a1f7c1ac475181560314142828a8c07188c36f83b3076e048c08f8e83035608ac384815d0df505b602d86028157033460382010c4615542bc8575015619340b687510dbe163402a80190fbf09f418b4775932626fc75289b482db07fc31186df045609d4038809702da058427b813e8ea3188c2aa8575180e07fc10085790156174c32685a90bf618cc36f805b00a20c94145869d0fbe1c2437d84db09ee14040ac815d00fa1d4428387751326279c4ea8b9b13c91dd64a1894f12b625245e189628ea30b6c0c980ef0ea21d543ba47df89fa06ac0b187df031601f23efc1ab1816026424484b1094e20143bac7df1326279c4df89b513ca1dd454947df92e6250c4a789570fbe25c2402cad90ea3250452089f5142e283c3558751079102ae38785e6815302a4055869e82db1bec0b4816d0e11069e0d3880483e307c46f881eb1a090276281809c981b04fc0b04c0b89ee06d2603c5550c4615d431182250cce301a604c44103f52c6e1e486a90d4e2c6a603c229044a0144123827483e307a40f88cf88c7f1a84247863e980b016c1144b6f862615e256ccb6f15b1300e381836b89fa0daa600c1ab01350f6674780e507b23a4a5ffc6b70b3d2ff6056811e8e2b153438a4bfb8d5625c2227c1f3078e113a5fcc311071111362a6844c97ef06ac04c4bf597661b025f9c6b90b3d096625a825886d706ac2a3421d86d608722dec3310b7a1ee25f8c0750a4d2b46215843115a12fbe280845c97db28bc162891697d7183c48b4be989262b223dfc6a10f7d1e1e35b869f0abb15743c34be7891e2c3a5f1c6ab17c50cf619e846097c715343058be291e7124c24c88f297cb0c9423145f18c1617c25f1c5c316cd17c63608e730be1) (ReplayFast.packedGroup 6 0x17b25d4c42317090abe2ad82ae96b32fc45ac8ba897ff18ac2bd4bf58c86037a5f8c14d17512f160a681431a692f0e27f846297770cbc3be4bb58d4a13b41584bad9a56356c0a28d62975334fc0a18d3696b3052c6c84b51968e2d42295c52b0cc12d1e2db85c30b922d1a5a8cb5916a216cc5a44b598b5a16fc5ac4b9b8b8a2d425c2c2530ca9070e0e1820296f7070c7574b798d7e17a21adc00d06b52dce0c5813886b700541ad4b718dfe151a124c5530ba215d20dec1bd0492075a1c6c41906320e325b7c247175a3a02228c3b308a114be20b852e95af187c56b4b458b561622598c3e30241077612881dc81e303c40924b1b81aa0a32179c50905e51c6e38d875a89531ad425442a185060064060828882f70354259845e81c70a74150817b01c52c3634e869109012c0627f840895ff156c2cf440d87d206d215dc2bb00dd07de3708eb682ff05fc09c4175881a05d47718f0703ed08160e081da838b081410181c503392b5e2aa82108f1b13cc3c64ad189ce14ba562c501019e2e1255ec4b305dd0e4e1c98e52956312747aa8ec28a5714ac1e44aa584f20a4a4c7c4290aff15fc36046718c521c14134867081cb0fbc31380e48413070c10442af8c3a0aba04ec05b01391136305844c92672dc45bd49278c5e1f4a38ec60b0e3908c63158230880f1884203413389e204ca300c4f70c01100e3168a58875313cc1d4440188061be420047f78d462de22b5c6a30ad51fc627082988f5713ac5dd4761806a0d62349c0f305020a22298c4b10f2105c60b883c887f7091c0c24309832e13a429841fd956219ba0e6c1cd16be184c55e41cd8c12183456040cb845608a41308208818f01dc03c8654811b084423a85a68017023403040078c4a001c063822b04d6032c34983530082189411585030016098c11487f70cda073473d40cb800e031c34980cb05f61eaa065c007018e1a4c1928625045624cc27b850109fa0fec2d486670ade0c241b0822104ee263c3b081f9051a01e420d80cb01fe065449387f103f91efe27387be94b315642ba47f78fee0822498c17f027d249e08c80ff08fd1eae31282290d261eac2ba87f70aaa0d823d5c625045615bc33683091ee61bea3bac55906111a4e3128229045615e413185590aaa082226ccdeb1a4e078c7054361845208ac131820883b309f41b040c789b2031c2448c0308de031a0b0c647082619d2099c50f08a9031e56a8625018e1c0c53b800702663a2c747833f12620f5c73d41338eea1894063870302c229dc11686e116e6189411686930aea1c0c09981d90ce91c36067870c8eeb031c31286df0459031e26c80c68ea31b6c4f045cf8dba272a26cc62502c2036c5d482fb86aa1eaa172c34108721182157c6430421076633684d900121bea063c6250b9e24cc53b8a41124e095c5418b4502c2001c5ae85b9018e1894204833f06a60aba063cafd09ca1a944938a41058a2a0c31280c7158a1d44370861b05ca1bec1e38a59177a0bec158877503b1296600582210cca38923bac50704290fee1fd8aa48613189452c42e589ca0b941fb868306111d863128579006a263a2e7c5cf0c4a1d763ae85748b9f173c0b080070c4a101453b85a90772058400388c30ec2065406681688ec31f8c1878ad715a11d363b08ae509d62aba2e7c5cf04ee16a41dc87db0f3205840038625179e1a6c13f82810af22a4c1a98313064a0d6401a8bc5051a059c0b4869d0d221d3408c847d0ee9263e3128b6f131d1dd64da89d509ca1dd256bc7e506da3dd2299c4e50a652b4651387610a652a962ba857b0d362f141ac4a6d86e22ffc01e4601826e3022120c241040914fe5ff8b0c88a701ec55244138482091c108400b8aaa1b7c312800a842f090410141618a0213f4237816114ee13f4281850109ee136c37b821708261804063421782c229dc27e85030a0213dc26d8ad10825058637b862502c2085c31286f70a06058433c85a909b613dc280845282c3058453b85030a0213dc26d86f70c4a3acc57f85a90b9e114e3db8452842f173c33c40c7818e1d4429f416182c2140453b80070c4a24cc53682170a0213f423742178dee13f428186790b5213dc52e850109b6085a300c6250b9e1802389c0770e2505860038a7715ae09bc038816095af001c03b8161819a058210bc0c71242104c35082170a3f0b14461416189ee058426a828a89b3136428f40cb801a032c606453f924e2b1457e853f16612b462aa86250af215d4333822104220c4c12083eb154b01d41374a938626006253bc2bf0c050fc61f8855716dd29b628184f70c4a1554536857906263a8c4c783eb01ae29da536ca6d0441104e57e8413168929de03c8c0c94db18942aa842114b3003c00b898e82bf09a41154007800e1c140af86250a02036c7ac86fa82bf001c52c815f056d1d463a88ac488272d8c5418ac508262cc2229cbb30d821f6c3cc845294b3189438286fb0d2615e418e8ed50011114e4da89cb1326114c4d149f387ae00224f6c31f07d5067e2aa819e85db0b141764973865a0fe24a4cd0d1c36079c6fe490580e22fc2402c41f070d1fce6938e2703ce382a3f8c48908fe1d523efc6a1042d1dce2aa85788e5f0f7c1ff40c78e5e031a003c0070ebb1a6c5e740078c4a001c2bc473795a22c0456b41fb826a07ea29fc2c50c36))))) (q (q (q (ReplayFast.packedGroup 6 0x34a21fc441087d13260d584fd02c510fe21f8018863f1324267816283b30c7c0ec485b8c5e3a2a3e1c84f10b621443c987c2963f0afc17e40e987fa03a257ccacf16822c7c2458af898f7188c2b18201042131e62ef84a898ef1a847ae40b7888202da4b3c1890111120621e84808b17259c27684eb10b514461f384f10a22077a026c07700e206340c0804d0e2502ce05984f502420a0a19bc3370b1531d638184fb0cf210140488c1e87af18b42ee857b08061c3a10ec2c50c32095c0e4821c85bb062c20d82dd002a0f5a2cfc6910d36167a60fc405183e0ffa639c201038d315662a85a6980f301c34c8230989712cc61a43f787960fda3ddc6a30f75308624c85b095e7174c2fc441d95e6183454843eb883a0faa5fac60d133d2f560ff81a896d3193c06f48198d4e206241bcc2109da139441b4a8f932a12644cc4a37951e18245484a118a1e14f244fcb610c162d4a3e2ca2d0c1628da3c5cb410f8a2282151c2a305b505fe34886970d3a0822057c0af165104f63c5817f013104e609c81ba816702cc09e40d38d56255a061c0c301a60062225c61716d10f7e35b844a82430f7c090440f89c2103a3fec6a70ff91cc625987308d9b18bc0fb449f8c4a1b3219ec4ff06790a9e24f82a682bf18a40af419b89e6066a0adc15b18951fd630e8bf4830f061c76747c38d4a1fd2210c61d08410d8631483608b7b182c2de47b98c162f52397c4e51421161630587b882df1aa42c2404b82de012a2cbc501113d162e27a872e82c318740b0423389f608ca022c4f7008914fe27a87c28833106413b803d08e6165c2c5853e8fd313ec315834507fd14f6381853c85831c0416042a989ce0ccc24c82a8846f035411b429189660a42175c2eb0fd11fbe3f783b88e47065c3914c718b8a1ac41b3854b03a21622637c70504da18942ee867898db1a9c2d5861902751d6e7aa875a98d710dc562473181a60d2c22f46558c2619722cec5530e621674128865498d309e417a420d8d4a0832633c4b11d712da62758b6898cb152c2c34c63858e0a62630c70309f6150a53cc5d914f12d765ae8b650c6a2d8a469c60b0c32234a32bc1f5033a093432b43fb87f619e25eec5b317b9130e122827300e2130a160c2c10da70a1c34886d298bf152c61f47738c3e1dca2b6c4ad0ad907be0f181ef1c09317613e869e8cc719a433186fa98b710dc1f182df08c107762c881dc98b30d145ff47fb8ff60b1440b4c578592230209cc139027a062c0da4c55800a0e121f9c40909ea0fcc2004c538bba1eba628c2990d020eba627c515013131360d68c329897023c018c03100bd312613c828a988f170c53944598df21164181c3030515311638183688e530a0c4f9869e889712ac225451383ea08a420e872883f7144c0fd474f8c421d3a103c0170406081c12687809617126409d43ad875a2c2c67681e31b692c2e0f681e119d50eb66d88ce903ce36ba10ec21d0759191e3138703161517f630e8bf5055e12142fe43698dbe0da2260c6470981263e35885c3091e263a621c283051531062c98576987f0ccc3be477986a21de261ec6811ce92f062a985d31781298e310864314c61bdc2044c3b857a01ba61cc37d0e6120861638820986f13b44234b998dea0bfa590c50916412e5e0c5813e82a32e5c5cc81508ecf10d46034237894208da22cc34106aa11643b340c5850203141454c3586862f0a619c62d0af130c62478429066613ac1da4c1d858a1fda5acc0dd05152b8e60e84ed09d22b8a0b6c62f02d9159e1298566968b1bdc0b4463b80662a4a2cdc41d048e18ea1d5c3110755165e2cb859b0d3d2ca60c680f28cab108c32a458f80e601d432b45398a72121a1d5c3ab0b1d2bfe02881689483186430b88f093eb287c24c8a06903324bc59487fc8bef2d642fb47fd8a962d123b7ca0f144e126452041fb89ee07ea39dc50307fd1c8e16384e90edd07ae3218afe83cb07946ee8dff03c6343a0f2c72303d6079467947239b9a07bc67c4645834a02620f8c1f10c8905166bd873b1b7504ae4fa82c71031012616282c70ff900ee0508087003a051401d804904163eb47b7403b81421c8c01d812a985f003c00b835c970f10d45c3425989fa06ac12c463f8d5218fa616c429091e0f32234c70308d130ae27c84af0521073e25080d5039d298e3138a6298531a4434d859c8ed716a41cc876a8beb17d46ac414b9a7636340a58d60984f052c69e4c25887a0212107c62b041d1d8e34882868ae718ac2b9434f89fe0d3c3b1823098471b6c30684ef05612dce5b9882309ca20725b9c4e909da26a2090c015087e04845b981b498432814274883297172e2c38e471f8b821c7a60ec86d09ca224260dc4e909ca21924d3c9a709c6137c40e49a7904213b44d34b25910e13a45924c198452305e048805e982b1b6c304813098270ccc38e47bb8c161eea0b8c6ab02e10fee1fd866e98231c9408f45878d5e161a127c24f0ced0b7e090878b03690aa616f87c883831a7c2d381c10551135e00784d68553093c15481d680cb00c40324c0f84fe0a1a606c62d0bf130263168574980f13fc1a7845a87f7108c1fd49ed887a27b2015cde5082a37a2005c02b0015300e4f98313001112fe26f842b0a9a0ccc3be83cb097d1c7e38f849b17152fc601a845a881f10c420745ed8d56) (q (ReplayFast.packedGroup 6 0x2b7656e84e910cd1f0e37286eb0f26324c3e14a9199422a4244cc5b7113125a661d896896a7183454e49659876170c4b249538b86254a5a0c5c316a52bb62e18aec8b432cd42d0889495db2cd42498b1295c32bb443584e915c12bb627284ed111d284e2db8b4115d9254e574848f16251aa635486ab12a525a62db896890ef284c163887692570df4201855312561cc2052c127014a0492548ca9109de21aa5e2c0d505152eb634e86910cee167a2d5c5ab13b92a8e4e1850913712a2e569849917cd0f5e1eb80bf150303041454a4f804230ec5a584ab0b520df41e1c5a305160f0c14348bb93020b1445d4a29975a2f146138d8e910b287c2728a068f1b2a8c3c643bf95160efc56e43bb949e2fa21c6c6a711090ae654085b713b902fe34d827f05021c3c15c40b78d361a340d680bf1e9a0e341e283bb020602dc750438d8956046c1c6478d8f1a2192413c5c31451202e45d82c9104d115622a880b058a20e222ac2c7059223420dac2c91185028e21e8455036a028c494847e994b259c0c4842d05110ce61a58339050532064da84eb134530e602683010322121a61bc9630932253a60dc26b05150e8e1d188c2831b06440c6847e957b2af443784eb10b92af627684ef15292a8e27684eb10ad2a0656a8a4a94570b1c51545279902149a515c2c5101d234e06a8abc919f234c4678a2a9497170c4eb495181a20a0a46fc01100b90ea625983a88e631adc61c43df983630dc56d40eb8b5210d41be873107be168c075878680432a0401048db832e3dd2442c6a90d56254242cc4e5026113e627c82368ed71dac46d860d11bd1dae307861b149513863b5885909c222123b5c4ef09c62a8a1c8c76b0722346a1cccd0b073238c2623c9cd09ce266a540cc470b9a17245404985930a0b1445f4ca3818e0b82650c4ed09d6216264fc4ed09ca224a64ec4f10271311e56a8c469593125424d8ac88f7b1c0c3de4b078e0a2c1c17f4bd78b52168c5dfc38105052c1e18081a31d612ade0868113060128de19f8572946316dc576441d946e184c20e473b8b9216dc51845f98b6e17e45ab860d15710efe2478b06871b0efc1c68bd70e76100403a805c8bf318243098ab68a8f151c57084e71521151e2728bbe8a871b6c5b041058bf21be437a8bb70f5e151c0828542993718b411549198b6e246264cc5c90b6e2ce424c8aec992f16a42bb8c411597155c5654b5b8b6e2d6a64ac5c90b6e2bb42728b388b3b17245674105820a1672229c499091e2a620fec45303f9320e1a48b2c95a72b942498ad290e7239c24c88f68a7f21cc43145258a7e1492565c55901851d9e2508766804317340104809858a0b1c4044a8b892612645654a298b6e28a23fdc7fb19060b24457478d89de2a2a20dc78d083613ca5a5c5c30b6e2d2a523c5c30b9a291a0d4c1c5035113ce21b84f3014f04e405381ba992713844304bd180e22f42648c2c7103d323637084370d3d32267348388990f0b1c61143c3821e0f0a5f4cbe915b5321616288b898eb189c63a4a5594be123c52a4c83858e1fea623c5cd188d2fc661187f110c119be38186270cdd11765f8845c98ab3acc2a3475b89ba1d6a0dcc5c318a90576280869d02ba0d2c0dc4c8189e2151a05bc137016d31562e48b52986f306c2768888909717245744847858e2ed2420c84b1082211a602c32517611206287848097e71c0c27d854694db0fa40ce4a518e1239ea497c1bd14d91aee38386ba908724bc5288842812302444214a5189da138c528464f8c9a193c03e41df89fa06ac05e81630e4a061c08f40df83be037a0a8c04702a129ae2748c768eb7124c3ad4a478b6e29aa425c4e309de291a420c4e11081211606a87168f93335467f821319e51df634c869d18a90246425848f1089018e0488062843b011c10e475b8a121d6a0efc03d0b4d01ae03581de8c830334262446b8c5e11aa154c4eb06660aa433e867f0c821df2225c44b0f912dde60f805d00223a4a046c55b011924be26f8c368f9f18bc60247cd8fb624ba377c6ab18ed16162148584887f004c5bb440d8dde1dca1eec43f081a00621edc4a105dd0e3e31081f684d7035c1c7416780b629c4131826b0a0613140b387cf02da0f741ed8361002624c204bc0970f9907560ea8bf28d0712e4160457f8cf61a0c2bf46498c5a1922344c2bf0e0e1a22094c62b025131fe37b830498fb1a447a84c2983c637ea011c02301ed2f4e31381d297372e6c1454bab885216f22d2c5ad0b492e6e34e8790859f13cc1674b5f8c461bea3f8c6dd0fe12d3e5d58530969312cc0b2ceb90d3a0592538c05b0c5e08aa154c61705511c6e247871b09da29c22c1cdd70b06377a53ac74f0d320862538c48f0e7d07b60f68cfc8b7316e45a485c514e916e62dc85ad14e10e4e69283931cb1168e34d86910d2e1a742d18bd3185129fe0ce81f5049a070a125c24b02fd23f603d82e0914f035415b4811914e0b2440846378c6e1972231c50108c518d631a865c91eb393472585f31c2923ce52c81da910723cc47e848f11e917d601680408b8f129c322414b829617d20a6c5c7169e220c5af414b829605340a18d3294df067406545bf897613363aa8e3e882f105c2e184cd0b9a29ba20bc417173629fa20bc5bf0999104620b84111cbd2d062478b1688830b442c440d38d52) (ReplayFast.packedGroup 6 0x318411682db05ba002231bc88f140d06fe315872717fd022e37480210d821f8c18787e10e3205043df86370cba198431c8533011606fa457c60f115d2266062828b0d3609fc3878c32911f27dc38a89ea82ef016c0bb452f93e227a4076865515a219840b9852f0c723b7a438c8710fe208c442848898bba3162435c60d0ddd194e37084f10ca51d2e3a580068a2f0a0c14341bf89ca14cc56381731db903ae2e9851701d606fc5e747bf941626143df47cf812e1f3a42cc5d3125520ee36087db0f661c74192854d0c161f0442c809d11a91f7e5118e6b0fbe20ea434c9b10896267a42ec8850f352166505844b1401213e307884690970d0414148338a9e0744418c3670b1120ae0bf822490531aac73686db0fb2182c414844b088a1e2437748298d5617c40e488b2904b0724464844b118d1f7e27487de9037183c30488d48fff1c2436647c58c12318a3e1c60f0c1a231a3dfc6db004223544e8860f0f1d1ee63288e408f3700845f68c768f130b14458475d88961c7c4f445b98c1616e2142c4290d560a12398ce6d0fb61e6435586db182a1bbc39f8b528b8f18b43ae45b98a9a2e2c2a0c325013911c62a088b4869f139c3774295858e0b1440042858a9e0a141b38589052a11c2118c23115960d3a064c0c9189a30cc34d8b5883d31a740f442a989320aa22afca470b710aae33d8788841f0aac10742fb85f62ec228bc5d30e6107562af81d4867b145c2e3412189ea0482155c557146d02be15580ae834310e419e417789ca068201dc1770075106618c84188a27144c10847938d463142175c6eb05d51e3e2728b0a8f131b8c61e478789ea316a16fc4f505bd1d663ac8b7a833f188c0cf472f89d61ee2227c60b0e5d02763e7844f013914fe29f84990926217a3bcc8bd059220a23afcc9112f11cee4bb82c511651bce2a68429154a2f222c2c6f30b0a24ec22588c9059220ca2c2c5650dd60b1416388030f1e161440046f38de620c416488c68de70b1416387fe8de31aa422584bc8d531aa44ba46c58b6e2e2a354c2c7103510b642782c713ed106e42e844b10dd0fb627983ed00f210b420d463f8042297453387de86bf0c5c01a835e88af1a7c18b84570ec117e64eb85c98c32230a2dbc331065e2652222c6a10a9a154422282928b431b8421e87868af72b7c274886889bb20bc27189ca87bf10943c342b9964a1374271889283d309fc06187790505033e4da8bb5105d008652580cf004216a415f8648816f07a470d4021819e02dc15c80210b6e0b2453b8898804330ec0108a4b17820f7c7a880cf949602dc15c80210b4218b42d48c0d0e7615ec163834d019e22622dbc5c91231168605b82b90b9226122a1c86b058e282a270c825058e25fa251c82b059222fa229c9fd058e215a201c88f058e288a1e1c889058e287a1bec82509d2273205bc5c9016d0946251894c820b13ac22940eb8e621d7c5dc40cf880603143878c4c816f0ae4067896518760ae405b80cf004225a40758c830f86257c361894709ce150a075c0b70f260942067c10501d602dc15c80210f8a1b6c44f884b0d560df40678ebb18961aa43df86f086fb212c56e88591555041607586ab004230ec2fc8b49020a2f041ef8bce820b02dc15c87890db6325464c813081d71aac05b82b900421a84082837d0b4203544698c4b165613843ca82b10fb630ec3628aed046e1bcc075437d9696041605b879304a21a842fc87890db60ae444c80b70f3613a415887db0d56326436240d780860fe205bc0b709f202dc15c8021187616a435f80d7020a2d441be85a3179d041615c80b7187600840828b5a81af0f0c15c8b5a816f02dc15c8b40816f30ec15c8bfb004212d42d485f912a603340d584fd02ca058c05e80d7015a2e8c05b86c3181a018205bc1ab004212d415c85a914f628c43c486db0c7e16dc1a285730fd218ac2628e7f016d254e15c86a10bf21e4c1e18a13113228c43c486c509da1b6c7ad4543857217e42a18131057230ec5fd40d7869a035c62045b78b6e2ae23cdc5b716711e4e0108349192d1e2615c85b716ad17e615c80210b521e2462c85f88f131b0c60688ea8de3170c55946a98b862c4a1e1c5c91876008415c8251078604142d48c0d0d862fec2a18a9111d61aa4098410597820f7c2d486b7050e0a2c08581048d5326ec24789b08787172415c83c30f2613b455540a5824a029459443c3857209440108543187616a4354837d096a0f0a354cc3b05722fec354895302611aa615c889e87bf16a454342518b92008457086c30b5230345e082b911d60f7c61d86a10d521adc5dc873117ae09440eb801314b22edc37883250f120a2c213843d01722cac14c879b079e26c2354cc3b05721aa4567802115c21b0c2d48c0d11d60f7c2a1813095c317242d0c3df0572259435587c50db62b742d0813095bb212c24c8aab8b862ba2425c5c316691f1615c85c3169916860108c3b0b5216841be84ab0785168615c89650b862cd442583df159e2c4c73687db0fc61e64187846d0172168415b87c4950f168c1bb82829133172444c4a7b8b6e2c5a4a6c43d0a1e29ea119c707036608ca44ac41d09322cfc3068aaa8f87257c24c894c8f27170c44a45af8f261f0c27784e3150d0f7e15c8021130616bc57086c30b760f7a2d7cae10b5e2b7427284ed1115))) (q (q (ReplayFast.packedGroup 6 0x16c067860b18ee0b1c29f81598d42035432e40cf8d421cb41638c230f21016e00d84890d5600841e487db0f66033402d854d0aa20c942318ad3187e2a3a02dc81916920eea00dc01b0dce1bac02d81a10d5600841e487db0db6033a00dc01b00b6008436d87fb050a1bba063c02111ee0a5463b401b80b606844c480c70036075c355802107921f6c3cc87dd136a1b6c350811513761f1440f401b8d5600841e487db018e016c00d81a10fc20be43cc865b02b2098a063c05b0342031c0ebc9b509da20ba0acc653134d031e02d81a103ad01de13d815480b701dc0c9801b0356033427e816300ee0b7426289890042068448980c700b6275a063c6ab07921f643ed86db0d4211c463b873b0de62fb203bc9890042006c0d580cd09fa058c05680bd03421b6c35f8159099e001c392811f00ee23ac64086ab07921f6c3cc847118ee1cec3c487ab178d01de00380c50516015429b85c7188606b4348827f189a13542f3831100ee031c5ba41598d5606840ac89b4843f182c42b41598042275c22589a280370684010801b043e05643fd82e796e61aac36d8c77050b183c46141598d560f243f082f90fb61e645b98159182a098e1318115137d098e4d889a507ae2b544c68833135908ee5f18800843f2dcc0ebc02113ae1aac1e487d90fb61b6c350860b0dde12f4379875e808b0b1c437401b803601140c9c62b179e1a6c140827f0af20cfc1a9801880b71aac1e487d90db62f3c13c844517c622ca022c04513ae00840d086ab07921f6436d8bcf04f211144da4045804226240d0801b008a1aac36d805b18ee05fe30589d680b71aac01083c90fb21f6c36d86a10dd21cec5f686f308e1011606686ab07921f6c3e084c50b72016c0228c9b02ce1f3a022c62f1356273445a89b88037068436d86ab0042006c022898302fe1fec22f417f93061aac01083c90fb21e843f082f90fb61e6436d815918ee30543068997132a267c1eb8ad513160a144ce4159897a1d7c08ac5930e7d01160d080210db6011408a8b6b028b1d34377411587460116066801b03421aac4c480210d7e2264316828b0d3615e41928007008a05143738114828b1b6c355802118ee1cc420e404587921f6c3cc86e90dd60114175899113763a944d8404593521cfc4db401b8342262436d86ab0042006c4ec8029130620242c28c768053276436d86ab004200a4623879a8053033414582791051006e00d81a11312008401489830db6011416388968053068400d89830d56262401086db0c1631dc163841a803706844c48021003600a436d8c47008b21ac4cd4029819a1aac01083c90fb61f043ec86db0c162e2c63b863f008a0a2c13c8445005204563d6854680530c941f285b71319006e355802107921f6c3d288d5003627344cd89b913862a8c207401b91aa26240d086ab00421b144c988d300361d94434401b8d5600841e487db0f82082c2f88b8b0052033414582790a9a1a8436d82f5061606840a28155078e09fc34d869d0c060c94314836100aa0a0c00d81590a3a0b6c08a822504c60c8c1bb8373033219640c981070a42111c4da4155889a04bc11c823a828b10cc21789a4822b1bdc31480e7043e19d200dc0cd13120084145827f06c20154141862905021a6c34b869d0c06006c16d814502aa058c08a817f044a19b47af84d882ff1aac5c5832507921f6c3e081f3037a04bc26c83c70bae0c8c1b1871d13b9051631480ad126204fc03b807902fe075c1f782250cda19a40a282e711e923564c481a10d56275c066804500420f243ed87c117161b14192899305160f94434876511a726a422589988ecb1ba417543e584fe1a6c348869d09ee18a41b0805505061d94112819907ca2f6a3b2c6e103e60824097807b078e1d920d0c1a1118f03545a74809804227644048c76916312c40b2437d80162ff20d0c1a104621aac01081a105f60b9406a80c90db60df422fcb6b18ed0df60d082fb16fd0b9606a82e486a32fac1a841a18342117a1a8c6db06fa1bba0d0c0d5034213fc1a88bae88bf22c406a89890042117c35580210db618145c08c7710af183455a46058db61aac3058b8b0dde0c9426d8bae88bf0b1c06a86ab07921f6c3d2845f11a612cc45e887510ae0f0c3028880917b1a8432e445f858e1aac22f88969163008428080d50d562ebc192855113ad21fe35f885f092a0242249c0210db62af4377429189120bbc3f8829109251fc635583c90fba1f6c36d86a10c1a308c3f886ef09ce21fa249c493093a125454c4493948a124c524483183562fca2a7ca8d14862a14458854f106122d6214817691630744546488f95922952175c2eb0a55206640c8b05093a297a40cc49514e51e46553849315351a5639a828706760d341414593985a0c9405c8593186511a606a87910d2a11a23f4c54d0db60bd413c828686a30d4462147bf864a3132181c32501720c0a172c7fb01931164064828b05ca0d54141445f8d821f6c3d98551064a2ebc27f812b0e2a1aa21a4c7fb18ed0a461a4829108be1be45d2471d83a2206232ecc490cb91b3e36d82b11846256232ec54d0db61ecc17a871d084e1b3a31cc33f050514de37084fd000e18b414586fb00aa310c2e387270d3a14dc1898c0a899f033427e81ab02c605a425a8899023e002c3f4809b099e062c77d42dd8c4e) (ReplayFast.packedGroup 6 0x8c4c2403f803a39b43ed83790db61aac010803f0092016c4c18091027618344d1409180b6260c16388230d520b1c01087651cd6016c3ba83d70dd2032440e4049807e006c36d86ab004201240458983043e04ea045c0d50c0a0f6c3f88ab4809300fc00d801d1cda1f6c3558021058e012437884e080931bac37483790042128406a83db054a22f4192845307ee220201fc01b003a39b43ed87990d56008435f8ebb019a00fc04888990516299c34d8c33064a001c024863f182a2fd2024c6e900921ddc4e382eb1381012637489b105d626a201fc02100363aec01f804901161aac55a86db0042182c5c5878f064a00dc5f0408b8db62df40a240498db61aac30680450dde139c4698ada807f006c355803f13ad011636d860d09d61bba00ec6db0d56008400e87c3008a2e0c3fd813a808b00743e1801b0db61aac0108ebb0d821f6c022813b009227dc2738a04808b0084355801d00363aec3e180450d821f8417c87db06f21afc375873b12ea008c4c28bdd117603ac5e3808b065a23341fc821b0a55008e0038625095603ac2ee88bb03a223cc705401d803a2e0c36d86ab0042008c09d860d1405008e00e80450d56008436087db0fc60c3c3f087190f320de400d820b0dd202b435480c701ae1ba45c1897d0256008c076832d029e0f4206bc05b141d031e02d87750dd22e0c06380c986c204ac0218972818f016c25e40ad8d561b043f082f90db60f5c42c898117ba1f7a00ec01b008a1aac01086bf02823aec066828b11321a6c13f86c118661f6c3f087e3064a0b5438c830f01221e64056860d171e0de436d86a1003a0ac2056c9f70eee27e200ecb8f04160084374801d0eee27e450c802301ae0d82048c0cd05161a5c44c862d09ee1bec0038708803b1bac3748a0513ee27ac56880ed074e0fe40b9801d01ed012635082b10f1e13ac4fd4023804614ba022c01b0db61aac0108049119e011450f89fd09ce2fb409d40458d5600840488b830ff60112048c6ab00423aec41285f080931aac010804917060114024801b004228bc35586c10fb61bc425081588093006c36d86ab00423aec0248091110a27f4306813a8123006c75d86ab00421b045c587db064a1ecc01b875d0c6d0126355801b007e28ba01bc4ab019a180c5e780370d3a1a4434d8049188500fe01086c10fb61ecc3748ebb019a15341d783250c062f3c34e86910d361b144c984ab0092310c01bc055007e00da024c375090611f419180ff063e2f2a011c0ed15a20cb41fc817300461faa022c6db0d421b0409d87db0d9e24d200dc01b008a01242448c07050901264c4801b008a0124355802107921f6c36d8091015a031c08280c9091e072c43a884f11fd072e36d860b0aa2112463b40c99312006c02280911369031e0108989003601140248091015a122435583c90fb21b6c0d58bf31226031c1628c77179e09e44da844513ad031e47d848f120502b6056860b04f502b604e86ab07921f6c36d80ad18ee26d424788470892154443a40ad858e21bc247887c813b06ac3204091809203542448b9a80931224355802107921f941b687e105f21b6c02480c9180e220c162860f0dde3dd42968be71351012602483bb015a1aac02483bb0a9a182c2a8832507921f6c3e086db013a14fc4238ad28093122435580d5186a2f0c5c68818808b006c2448989008a024406380cf0092072c307860d11ee123c47241cb9312006c0228489018e033c04880490926041616382c5052a123c40140498912008406a82ef18560124082860f0c1a1dac24a88e480930b1c1628049092a200a082c6ab07921f743ed86db0d421bbc420849510e2308c2718a96818f011400d898900421b6c063888310e60b14377810515a5031e048801b0912008406a816505ca0a42048c04500361224355898900420f243ed86db0d42276404888c7019e072c14a80c70f1a08ec6118be311c5072e3d986db108e0962067c1ab09fa033405e837d02c5024604883bb015b2f8c441409189121aac01083c90fb61a8406a80910cba033a048c48902c9011600d86ab131200841e487db0db61a8402281cb0526123c04882c71846211c3048a9c8123006c149849b091e262402284890d5600841e487e105f2032405681cb00b618b435f8879012218245798bdd10ee124a149c9890036011424486ab00420f243f082f9019202b40e5805b0c5a107424982c70a8621fc5798bdd10cd02b60d580cd099202f444c80ad1821072e355802107921f8417c80c900b612243ed86bf0d420f5c56a81a10396123c24d8091190e29120e5c6ab07921f8417c87db0d4221fc643854e8193016c31686bf0eaa0f5c5798acf17ba0efa02dc0d50191011600d84890d56262401083c90fb61ecc0e5879500b60a4c16e8493058e011412cc48f04b2214216ec0d517350a4e02d801b11620a164da848f137d09ee575848f1629072e105801b0912262401086bf0c52016c32981a108d2072c131c6e70b5d072e35583c90fb61b6c35081cb091e207c1638c23108e182c54d4259982621d20e5c6ab07921f6c3e087d90db61a845be8c77058e10b442f886510c215342a88e75039610c41e5832900ee0a4a0d0c653019a09640ef405b8036122435580210342136c02d8b811306154406a8be48343006c24486ab131200841e487db0db6)) (q (ReplayFast.packedGroup 6 0x12600e8193007f008c00486ab006e00841e487db0db6244c01f8049003a006c022c1cf136900fe00e801b0a06033401f801b006e1aac010800900463aec48986db136a147c3c789d480470024355802107921f6c3cc801d00361afc0118767008a022c05c80d1018206b41078c4d064a0cfc1a28283050e179c085811301f21adc0518c4f09020b6c4da89a7138a1ca2051cb73031e032425e8c1513610116011801d019a022a011c01d0036002401b80210046011435583c9039e26d43ed86db0093211c41740458c12227a011c01d0d56008402440098042007400d80090ece008c05187fb008a0b9a056c6db0c1e2dcc37740a3803a064c00440238036007400487670d5600841e487db0f321afc3a5802307ae022c06880c1189a0cfc14182870226042c5f9818f16e60322011c7671369002600e801b0db61aac0108009004601143fd81cf16e631dc30583508047002405180cd003600740118503006e002435580210db602b40638bed0f1e2732063c6270d560f243ec87db0f821ecc36d86a10a9a15443a98325066a0cac145827907fe111417a83c7183a10bc0aa40ad80363aec4da40a38c162faa022c6270089002600e801b0d7e0024010801b003a00dc05186ab039e2dcc06b817f0d560f243ed81cf16e61b6c37780c709c2154438f83250159035e01086db097a035c63b40c78d560f243ed86db108e1bbc2708821104610ac24c80c681af182c57540a38d56012605189d6806f007400d81cf006e012406b881b0ff603aa06bc0210d56006c00e81cf006e012406b88370ff61b6c4578c76809301240c9801c809300dc00d801d039e01243fd88cf01d71b6c355802118ee283c276881681af13ec253862717e61c0c508853d05b606c437d851507b2237c4f94049803a006c28180cd009200fe0d58163007e0cf426a8bce809300dc00d801d039e1b6c355804917c62362024c8cf10b900de00d801d039e1aac01086bf006e012404580b901a2030410781ad189a0c9419f8283050e0d14085811301ae313c5f985e705b60f2435b85a10fb61ca43cc8427141e0f4c1e7849b1085035e35586bf106e17ec36087db0f320324507408b8c5e0a2c045869b1f51032605c80d101821efc1e8408b8516310c34d892680ef16c418187768093006c00e8049004228bc35583c90fb61f043d981cf0c5e283c27d820b0db61a842a6808b0e3e15443a98993064a0cd419583ff067a0f1c064807705e9032602c862f08562874099833702ae310a004c4a70c5e2fcc3818a110a7a191c0d281b11ce20b6c28a83fb0d160024601819900fa3a847a385390c9603f41de85e48093008400d801d039e01245078a2f0d561afc01b81cf106e1c243668a1d08561dbc06340498042006c00e80370091031e35086c1018e1f6a024c021009228bc35583c90fb6073c35f86a10aa21c7c192876f0db6073c41b860b056202b4063842b12f5031e2a686db18d22f22056c7c10c5e13d43668121025612ac20483ff00b20f1c6218283025e0a1c0f9810f02f219b41e24049839e283a01bc193019a059c35586bf013a3aec10580ad018e182402487ff006d01261e487db0f820122063ca23145a126441d40ad940e028e41a855081171544192885a809315342a08550806f18bc50f80371435011625384fb17e6284429e81b116ee0f6201bc42b02ed008e2538830803b006c00e8037008a008c02488eb0db61aac0108348808b129c0d584fd019a002e05e81630016047c0c3803f894e143c5fb4023803a006c27c8037094e00fc01187fb15b2008436d89210ddd00fe38184a706d500de355898900420f243ed801b007e007425386bf006e008c27c87dd0d42024404580451345022e0458a9481230b1c417408b8c1a2fc2024c4f9157900fe00e801b09f21aac01083c90fb61ecc4da89a31826275a01bc62d094e06ac06280cd0342171c5e780bd1132179c0ef869d0d2e015439383df0a1e1fe2014c07100bd008e278850f0145007600d86db0042007401480230ff600dc43989830ddd00de0108037093a239c37784db046d00de01080d5046e136c37789d9054e1daa011c029003a006c0108ebb006e008c4d48045151d008e0118a8e806f1cec24c8c8512f900a600e801b0db600840148037007e260c377860b0c12183444a8049154e2a241eb849b14910126306849d0932290c1eb8b7c807f008424480d500b608dc1ed82a509b61fc419287bb156900de014801d00361aac0108037058e0f243ed87e10f660be401f804910c6215424d8c1310920f0c1eb885908062f744454049893212f201fc0210912035402d82a5064a154427040378d7e1aac01b85fb07921f6c3f087b305f200fc24c89fb182627d41eb885908062f74510403f8d5612f401bc48901aa0a94192805b0aa228ba014c0cd00363aec00e80291132063a014c6ab00420f243ed87b3003600dc014899918262732014c02107921f6c3d98ebb15b62a2438a802914a500de00d8ebb003a063c00e84990d56006c75d8aeb005300842a88325006d008e36d860d069d007600d86db0d56008401f801d0ff6008c4c189210275008e01080d5046e1164045401d807e007400d86db00423aec0148023028a008400e803f00363aec0148023157e1b6c30680450dde139c4d440238d561afc16288b90eca) (ReplayFast.packedGroup 6 0x14a427882e1028e05ac072802b0eae0092015cdb71c0235246f68411047200aa024cec100bd00960128cf11a223354208802b81063b6a012c235047a340a000c2bf004e1c142ea85db05760a1c14682c10d3a1a5c348828104fe03440868ab701f6081400c8745060a092c4b3826d0cce0174027804914fa0c1c070835706260fd400080691b8600ac66f8cff1a2233546728cf301420092015c1e31afa3654015804b1a8501a66e68db71c0235246bf8cf91bda37dc6cd8087042606dc11c81748093013c02488e100d21d5c3e440699b9a35241098dec809f051c1c5404981c20c4c08f40418bea0a32013c2bf005a01cc03482bf004e013c0528049020a0aec7a882b700821a6c13f80d101ae039c04a814d084a15da06bc0690ef20aec15b80b90b5217a405188eb0ea2035c44e8b1d15ea10a409740d792de04ea052c2bf0e0e1aec34481b3022a091416b827300ea149c1cb405f8d26048a027c06905c61afc07b4027857e01cc03482c10576045401385e9029a16fa013cf5104fe1a4434b869d057e1cd4316804f00be009c0b94073857e0aec7a882b704fe0344052842500e602562d181db03c901ce7a882b701a20aec05284250d221a5c04a84bb0bce1c1c03940a5857e029415b810d0576025425d8707018d029615b8f510d3601a461980a501ae29f2052c2b7021a3d4413f8691057e0aec36c80a481af16a42f482bf021a1c04182825500d212dc02480b909122d8406b86111666181c07e40d781f2273a04ac48900d2035a039c2bf01822adc08e855d02a9013e065803307fa03a460b804f00e620aa034c06900df0afc0164069812a0afc146828704fe01bc03480210d7e04a607380a5814a04267af81e481cf06cc08684cc814b0afc35d8b1f0976029204ac2bf012a01a435f81b30eaa0a340868e3881470afc14680d1050e09fc0ac4095857e0a1c14680d100de01a45bc80950d761a5c383869b0252039c0634095857e01bc35f84bb014a0bf418086f502e50106052815705f900b6037828d005a0424020807300e202541708b1e80bf0a3406880a31936089402f8073041105ce14680d1050e09fc03787a702ae01c4051805f019505660df833f0541055e092804d0f4d04761298ca2815f0a24057811c829f0bdc063414587220e4a099c035051904ae3188b910801038671880e11a15047e71e8e350be63842034c069023e04ac541811f0266051457e4133857e1c1c35d811f029e055c64781330252154c2c58afd114a2c8c14680b901a2039c0b9415795fa05640a2c48d164504ae034811f150601a40a78489023e055c0ac8553114a122408f82bf0d761c1c36d828d01720344088817d0252162c57e86a501ce05cc54f812b1201039e60b82bf0e6a18b40a28aa901ce08a20b9c4290c121b6c62b820c82b32bf445284ed02b216f45aa415988522c8a0abc2bf16ba19442e585e71c89053e08f8b64828b0afc39a862d0146099c3a18359062603a45548a6e823f0afc38384b70da501a615f8069097602163aa8e3880d30b0415d82bf00d2021437685d10b52224c426886f10fa225c214844e810b194403482bf11461c2c71e40698e020afc0a78145023e0afc37685d10d6612246528069028e2e1415b80c101a204440be855d02aa00f42ca877d010a24cc5a18a69161e2cdc5d58ae4823f0afc380814f028e2e1403482bf194a1bb42d486b30e021b6c15b80c101a20434088830502fa0954122855d02aa00f41c2831b010a08243b681570c12047a0abcb21165d055673e81c082930afc0a4414f956e0a320a2c2bf028a052663e86d8828b0afc32885e3028a1c0415f8305018e0a3439a862d0146099c06880310ade0d64554831314dd051e03d8f1a80d3064447e8068828b0434146411f823e370a0a0cba90381047e6458da9028e052419340f79476047c07b413396ba1ee2097c8a715ea13b45de820c823f1a0c5b140f7947603dc08f8b6282570cb414d411f89120b02082c10514c2295c2458a64822b0afc0d980a50d11041608287d5091a2c22082c7c715bd03de5b180d7914e3ad438082bf01ee1bb436b86d90d220a240868111156e0c141228b6114fa035c324827300ea0e2c07fc3991c75035e2e58701057e03dc36b86d90d220a24086830504aa02e425b80490d16035a07bc2c114fa03dc2d482bf051a12dc38082bf01720434088830502fa09545b0804901af035c4e780fd9d6a1c0407c86110f2a2b9c58881f708da2c9c3cc85090429035e75a82bf0c0e1be407c8b0915be2ccc19887e701ae1e7423582d30762242a07cc6610f961e6407c846d15ed03e65668711162103de15d82bf051a1c0415f810d060a17443da811101d7376c6148d0a81af0d5c71640c7860a130c18040ad929e13b440a4009801224e2051c08b0e6a0a1c0688638809315ec27284ed111900fe1e487db0fba1ecc3c94037855631da011c7b30f320ebc34283ce803b1264299401b891e0452004c9e10d56008436d801b003a00dc1e487db0fca0db4011803f0ece012405184a7136a002430488471456203c377825b09be065404c850f110d002600d80370012008c01f801d0ece01244da86ab00420f243ed86db1146247442340a38092006c00e803f0ece008c00486ab006e00841e487db0db61fec05688b3117e1824423878f100d)))) (q (q (q (ReplayFast.packedGroup 6 0x3e616882ac81ef19f403440038a92000a078c4230cad03be5a386a10dde0a6463b837b0cfa1a9c4a583af06662512030c03300c103ae321855b154103a64ee88c309ba31b2073c00916a9023e55a861b122d01ce03988d700e6023a072c62706862c02012c555038e0092070c3c90fb631dc3fb86111249035e41789b5137e1c6c4f340a584ee131c0ce40a1814a2302026c277009a005c050406f93ae17e40eb806e819700244f340af86aa212a054c3530c710016002801880c314ec0308071027d0296162898681471b8439c40298ac2081c01440a18ac20122047c2c71019023636e895a810b3064112406f93ce2774037856b0f9900b64f3849b1369000e3108003005a0672041c7730c3e2a4c53f407385920b1441e406f93ae16ac4f3403b8506081c01d40698d4622da026c3870e5609dc03d81a880931874210819c80771a6c014828280572bec24c8b4280530f84001401f803e1854309861111d1007e00f89150c362aca00fc6170c3223b2000c06f14ee0afc0008697050d000601481b3003e00a415f8001094e03c200fc029057e1aec01481b3005609b413280290e0e0afc0008301094e0494627801e805700a438382bf051a0a1c01d8e6f00560c140ad822b0c460122015c02900760afc1438001094a098401580e10e6a129c050818d00d900ee15f80290d760afc0148707029e00ae3448029857e05f40008eb5057600a415f803b00561c14313804d00e60c1417f8183010609dc034836f0ce901a60478400809b0afc146802b04d22e4c026803b04ee00a415f828701421002026c2bf051a00ac15f8269007600a45c9800107020e0c35b826904ca189c143869d0142070c15783f2805700ec01482bf0056020c14685e704ee0afc143869b014215cc068899300d201340868c7e81070afc041828c80570afc146802b010700ec0008381057e2544143403b80520afc00080830e0a189c0fb803b060a0bfc06b86270e0a1e7c33a403b8052020c382862703ee0afc1348001051a0a1c34e8691015e00ec1808c390119020e04182bf050e1a743488205010902360a38522810b179c0f24083857e020c14380010d6e1a7404280af051902162d1869b0e0a0c14180866702a9020e01482bf050e168c05185e8809b0ffc20086f50c5e18840958f3a80530aec0008eb5005100ee0528486805300a401d804d0057179c15f802a80770afc14680e5114e0afc000828700762edc04687608077000415f828701a22efc0148001057e013435b80e5050e1a7404180d1182e09fc2a980a90b4e02bc04285711526039c13380cb0c9e03bc243818b0322169c1238da91b12342c7158d511bf6370c14b803a81cf091c5cf821709a50216068828704fe1a7435b855301521ccc39a86f5010a0c02072c029009a038615f85e9005700ac1434029857e0a3402680290bce0afc143869d0d2208140f84029809a0afc068828704fe0a84143827f0d361a7406880c100021adc1c0808d0bd202bc17e81c1010a094c64d802905c102be08680f50905021635b8759004a2ea404280a581f611f2046c3810b45013615d8705057e000402680af0602023420f828d01ea04345868286811b01340468705057e02bc18088a70002035c28c80a481af035c144869d0d22040206bc0f5021a11fa057c04d00f20234132806c812b1adc2ae85a6809b0afc583804d011a0994136826900fa229c38282bf000206440c48095184a141431e81d313260d5c335806908f211cc04181e4812b27b418c80951d3a1d62026c08d04ca09b403e88a70e0a0afc0008b07032206240268c25014b141431e81d313260d5c3358144809b0afc000870504d20994136807d13da1d8c02640a18266109204ac929055e09da026c04d18720614243408d85761c1415f8305114e0bfc0c182e104a619d43128357057e1c14182828d021a264c71c8d0b073a38b2041c2430ced013e027874680d3020c03483a107363452043c6df0ab62e1a042c6b70282121a041c0691ca60e7469240738c4e19e41d58674802b00541ae400194ee0002036c2bb05c101a67288d23073e3992000c8a70001017e32187f5125e0aba02ec6430119013e0a581e31451012e0de81dd15ad01265cc830502b6092c11140258ee62a4c036400180de012438282bf00020aec0128f51060a00ae13f810880030afc00080490e0a0da430e8f51056e1a6c140827f01a20a8401581af0366068c260819d0f020fa4282402b8e0a18743a283050cce085c01540498576000415f8f51056e09fc02580490f5e105c09440498002012c2f48f5104fe0adc06882810ee62a4c11085e70b220122025c2c10e023d4413f82bb056e2adc2858049857e03aa016c24d040500ae0338210804f009c39e8cf703ce3752013cdf503da3742000c2bf005a000415f802705760a1c13f802b004b06bc15f828704fe009406882bb05421a6c5e686910f0a1a5c34e80e70abe168c1bf8b07049e159c2cf402b8e0a04241824025857e1c1414486910f0a00940d181b309760122012c2bf015e0c02000c2bf005a0afc013870500020aec143869d0d2e1a4401286bb05fe1d5425d824f1291009615f82bb0002009408a8084804b0afc146828705761a5c013866b03a60344136826900ba090413f8f5f04ca199c000870505c612ec0868ab70a6a) (ReplayFast.packedGroup 6 0xa1c145805d0ee60ee43ed8799006a021419f82bd0f5e1554145804b18e604ca01ac773006a18b41188115018500b6014802d18661a6c2ab8559009304cc145402d805200b4019c001057e1a52016c029187600243d785550092174c02d86bf005a00cc0148c0900921afc004804b010604bc045c02900b601741dc87db0f32021655e80c91369020e36f80c1006a3024639813315260c5c2c68220806700a402d8c090092174c0278032805b00b44c9404f811e26d2019c05d00520a3438b8c090012012c045828b0092174c02d862d010600bc0198c9b0452025c209827500e20224027882e81072af41dc87e3061e1f8438c87db0f320a0413f86910d3a0c942128a930b4e26d431987770e7e0ed433f89cb193a26fc0418507027611f2041c08316862b4456140838caa29347558aae809300a4604862d0d7e04c42f3812b069a0cec15e8c43010a04cc100800880531afc01487b7019a180c15f828b00121b2404d869d0d2e1a4414087730f5e187c02b870f000e020c53f85e70066028427b80490c9a07e2050c6fb02d206ac3844007893e001a04dc69b0aae156460d4029987600a203dca0f11f621bc46d8ae480531afc002862b005200041a282bf0e65011e24d87768053017435f8005046200243b98325068a011c0148941102a22b44a7894309360ee43ed87e50f320db43bb8f7512b6065c03f89628053017435f8005046200243b98345064a011c014810d0aaa1b7c2f586ab07921f6c3f087d90fca1e6417c876906da26d4417807b011f126c4c9407b846226d423284ed076a0f4421386850d0e027c34f86b70262196c039829d03a228d4176891a80e727744c981d10b0e1624071823f06ca0b2c3a040478d7e035a002c005008e01cc5278081011e275c03d8036810306d4417407b914e2af201bc93911861aac0e4803680e701cc26d8237157901ce04787fb13ae262449c882f1346230c2e1821d0d561a0463b406385063d4202ec5a90f5e0082023c00500ba011c0008f51056e0afc255869d0d2209fc14080bf02661c3c1ba873309061bd407a80c6808f2af4004840d0ee61ebc02585a90ff6262449c882f1346230c12b861b008e1bbc5ce8ba1174e078c0408b6c80bb001406a8459046d009630e805c800b279c012800500c5017e2d4805f082d001601280050d3a229c06a87fb0a6201cc4c980d3011e2dfc2e683c918ee1f6c34087b313ae2eec4d140738d3a0492012c005050209fc34d802500e6000415f811d0e1e02fc3b9857911d6028437a81b3018d01ce002802500121dcc037c32501ad009608088a7001100165408004803f2bc400f8aea800b279c5e2828b017200147a880d1001215740128abd00dd009636f87730c3e1ebc579804b1552115c0128a930b1a2da40e2406f93ae26d449c898f137d019632182af0fea06f4242837080c7275c4da806f01ad012656b8221040601ec0fc40059ea20a2c35e800500e601243fd806280933d4406586bd000a0a2c03986e10aaa1dcc34f8457050e314c3b987af0766187c2aa810b00ca04f404d8511009101ce37080dd191a019c082406f8666268a031c9d71186072403740498996195a002cf510009007e23d88fa800b018c14586bd178a0014068801f0012039c4ec80731365007e36f80670091001614586bd0bc22d4413880f90dbe0d7c06880670d3e10fc0ed8005050e007c3fd85cf0226043c13187f30782279c077888e80c73d4414586bd01aa03f400480f9130e18943ba83f103b6018c41640fd8dbe03f2039c737021201ca024c69f088610fc1908048827f080428940fd8c3e155407e41318c5604c42ba413b820e121a06fc55b01bd04ce06080d1003104c63eb85e6825f1b0c086833f037d04ae34a85e70c9104765e085d3150d01a60e48068821324dc08e89a1066615344ed89bd139207442d685a50e5e12fc3d88467088103e600481cd0b162ef44d986a500e624dc08489db13c603e45ee4129981e076a092c33902f5047608e89550d5a25aa08ec6af0d622c62050c983071a0adc05c80a0820302bc3b940a19516008436087e10e320284251880b0c6a1de2050c02101421b6c2bf89ae814331dc2ce813080e700244ef40658ff602e4032800915c626cc5de891f0d4a0acc156830d05a20474050813a80cb042c3fd80b90ee61ebc2f3804b068a01944c18129020201cc0958125107904a63d785e7009609c45458128824b09c412f8133105a049409785b31632122c577412f84e204ba099c271026620b209dc009127e28cc51e8bdd147102860048bbd123e02840cb89d282672d9412f8723024904ae13887af025616a4025812f141a28542458a24825f2be4080825f024a065c3e84125921e258459d8125155904ae3d7804b02531dcc22883b7004d018e460825713b624dc4e489a113be07441e580471be6018c6a5412583a2011c6a3411f89ea2f4a080c10111de184c49140618a76018455d405785161884281869d0d221a6c140803b14fe015c1f1853a821304244c340fd81fa15e208ec86d10f611b4448410d8c561a6c3e9828280e701cc4508ac1021a248a082c3ed064213ca050c0a1020a2d9208ac201010904363c5815082130b1c4164105856a0db412d88c08203186c30a8ac081870d0406140fd862e1dc2047ca41011d03ee0338a6d0031)) (q (ReplayFast.packedGroup 6 0x21a00ec5d7175a0122009c02b00d62ecc1e4802b00121b7c0028647003e004c01689d50fc60c3c002882f032e272c3ad89bf09a200744da402d80562622009c01f0d7e00ac0028bb307921f8417c87db0f3215942f28993002624e44ee80050056002436f864713aa1f941b687e105f220bc0cb82f10b6a013a009ca35128228746388047008a285a007c6bf000a00ac0048621001e004c321855b0042175c33984131efa298c072806e802700ac3fd803f17660f243f2836d0fc20be43ed87b3003e196c01580090bd60ae4009804d005a244448d880f03a2013c0cb87fd02e20bc420a82cd047e0974286404d946a11ec46c403f8056001403c8008801f007c0158009000a00fc15781bd001e1fec03482b907921f6c461802d8c3207242b54013811a1fdc456400f855e1fd42ad86430c421b7c27d870302c219d41018eb304de00b4007801304fe1fb420c8095120900fe00f8bb307921f6c3d987990fc20be401f80530fca0db402c804d012e246a026c7990056001403188e1120e011c638804d00f5018e3d9847a80b32ecc1e487db0f661e643f082f9010a014e5d9802b000a01f4029808b011d014e46588c511a2011c63888c9009b073c481403f8aca1afc2f2801f000a00ac00486210cde1ef463a87fb132601342e787130b360e5424480e8803f00ac004800507c61fd45d983c90fb61e6402c806300e63ab4192801f00a626d45458c9f0e7e26fa00fc00500560024756832500e62ecc1e487db0f6615943fd801f193e172401f40598056002400283e30fea0164029899317660f243f082f900da26fc63889dc80db264c4ab896d0a9600ac004800507c618840b7863300da067202cc02b001200141f187f517660f243ed87b300b2026c045c47b08a90166045802b001200141f185650d7e1fd42f28c7517660f243f082f9013e2384488891b0056002400280910dce203c02781970c660164558409f8056236204dc3e30aca1afc3fa85e518ea0f243f2836d0fb61ecc30c808f0122025e44d88db1679024616c8720811f18640e4847b055627bc41c86c71441022e0158009000a0f8c2b286bf0fea179463a8bb307921f6c3d9807d010b22b45d983c90fca0db43ed87b308f63dd4409819712b901f649e847b115101ce20584af00e5014e1f184f50c4210f405d85810432062c202805300fa13045ea40778a9605ba031c703071d01662838a748057170c0028001005619fc35580d309a202b44a78233186e0ee43ed879900c60f32015c8a7000a0f243ed802b00b21a8c15f87e9139610ac4da405982423d444a882b68057229c4f08005005601dc1e487db00b21e644ea89cb136a3084031c0b9056d016600080590242018a040c61113c900ae03b802b00d319f433d86ab115a258c40a88110c3213a4034402b914e020403b802b010602143728036810b31dc64f886f14d62b92041c6e30dce0382015c077000a00ac49983c90fb6173c3fb88c280f313ec622400389fe10dc1f1878702720c940098003075d01de00282330001016602c8347080d01ce1f18621086e13441a1819b1662062c292406d87c61a6434d82df051501ae0488988808f0cc40234005800a01aa02ec333079d001661d800480b7156c1c4400580b60244002405b9346016c277882e80b7185c2e1803f064a0ccc19789390dde264c4da83a90b9d00160028988807f1a8401f867d0cf61662017c02f059d008e05c8022809f16b4632402b8dc2047a010c5d701d500160028007005616a45a580210372190c338402b94ee229c02e806b00b62dfc15d82b7017226d44d18617009e0ccc0158c3700461f6c2f6406b800e275a02ec00502be0afc15b815b0e89016e000868900b612d4122806d0322191202dc2bf0d75014615580f718ed001615d8004809f0aa422586ab12c5012e199832f14b5001635f82b7019a001201ac501001a036429d403387c61d3c27a8657084601e40354031937e264c1b389dc805b1c0c2098c548053049c091818101e5006e1f1874f0b1e307a003c0290066006c3db80290036026c61986bf000e03142e382fb0c5a2f3c00486c90d3a1a5c38785e70062122435f846f09fa033405081df03f600b2018c6bf003600a404d8007179e171c0628c330d921c3c2f3812f0012067c34e832505f618b402e83b90fb61e644da80771396028c38481fb005a326c04b8b45017232041e8402d80a20154013c64f01f5006e014802d00621a6c05f8c33015e013c054808b005200c434b802d017e1a6c6048c33015e09f40008009004e1d0c26d828d0096006a013c62d0cca19b4110831d0455006e0168029006202fc0008ad504fa2ecc02e86c10fb61e64316869b1866002405280af064a1a5c34e8691040a26d401a801b07a201dc1da8685013e016c4df848308fa146c08185190332009a02dc6bf000209f45d986c10fb21da43f082f9001217ac16d869104f21a7432d81070232046c25d84870a3614640448199075a016c0398143025a0a7c40a40739b2e368c0f08d9c80b720bc4ea8073032e2502025c029005a194c01ac02d15aa00c413e8bb300ba1b043ed879900521a6c61980af0c5a26d403b89ca806300a4016828b00620a1c02d8029005a0a2c0188c53006a013c02540318002057c63788890061012e143804b00b70af4004404b8052) (ReplayFast.packedGroup 6 0x1e2005c565004e13f425a81ab019a002c0354011803200445cb8c00807f17b43ed828f00060014013806d13461e643d981b9007e26d40118c3100ba317c14089bf017227746008251172e132201fc4af02c900de27a89ca804f1afc4c9800113ae000c2e080050086009c2f4801d006e0d5c01f8e2f0356033405e8dc90e4a345c6f18bcf04fe0a8c72382e903de3d7c710403f807e264a021c9d7000a000c021870d1326275c0008a0f093601142e0801d0896280a022c6ab1281010e4c989d70b8200044e58037141e126c023830d0fc615144a0403793ae000c06d89d7000a000c27e84b118ce06ac0b180b5013100d619889928067044408b87250bed00be27e8034805700ac2ed81488057176c37e802f0c4a00ac030815303f900be2ed86250dfa19e2015c6fd0056015c604802b8bb6014a013cc3b0012187436f8c3b045a000a010c5690a2d006e01686f50491005e1618b1a802b0b0c02540138dfe12dc03240118c4604dc0338135002e009c00d400f808a0b02002c00300120074010802b0a02001430b800f00a21d2419289930b822754273849d00220ee2007c0050c2e007c00980030056008400a88cd1156237435585c1065e0f2439087e112121c64007890d04be198200ac005003e000c0158021002a3aec06940158006238427386170a021704197849d079200463ed87e306f20c3c1fc80ed008606545ec4005803e007447880211326000c004801d0056004c0288501006a188c35f8021000a004402a80d9006600bc22e8015045605a40d3811907ce066c01b88050e1219b407f400580061afc010802b003a1594002800900a21d2426b835b0c462a4c033819d0c66265c03b899d006f00ac0018501001200d400986bf006d014621d8437087201cc0198018806f003c3844021800600ac00e8009006e0084001402b8b8600744d189b505522752012cc3b0039007e00f806f004a277400f800f003e15940dc802b064a01443ed87b3076101461dc83c909123afc3db80d280572ec400f4025803e30145ca402181b612cc012401f80b2082c1d18021041630ec001800900fa01fc03d8643055e06f45e78691003e167a010cc3b009218642b286bf00120204010802b00fa156c02f80508057004c35f82c50bf6002402486190416159400e807d0ab6264c02f802b0fde1cea040c01300f6007403f82c5144e004c50185bb0552283a03fc5bb00921864028c1c900a10086004802100fb004c0248619003a01f40e485c300a101f630c82c500fa0724581407d8aca288450489ff104e0aa203dc0130092186410585c30392007402882c511f2288c1548a0080f330ec00140059d7600144f34073802e188c2b1820104220fac0fa405d987e1a1402e406f908a000a01ec03d05e5008e30b84eb0666008c14540158c46005202ec4eb00b901b6147801c80d71edc0674069896e2dc2032c2c30da5018e3db801c80c317442ff405b8586180a02cc2bb0025015e346878280a7001c4f3404d83c6160a025c1291bf501264ea84e5136900ee256804c805b1acc025400f801e1edc00440258a020bbc5f7846308760182004c0130011003e007802d00761ae42ad802502ba32340294025804a156c35c86df18b9009635c8643086e10d402c80248077156c32187f5055e18743a783e10092016423a803b0bae015a01dc853007501662ad86df18f60162024c7f507c2156c321874f0dbe01240ea805980663222007c00f055e190c0de859f179d003e2b2801d001d015e347843501bd003e2ad87f50c860abc0de85d700ae187428080db06d202ac75d811901be2d14347800f08c1015e2808b89090a169c347845d08b6135c2cb40538bae17f435c8064809f16b42a58588809b1ad436a401583fe08a2006c00d0029012e2e886d0803f175c012401b8c460fa400f801a80931ae4157847503d5011625c8000805f0364017403f80962f7a01ec143044d00963fa803d004900ee36f805a806f188c5968c6b158a0d2c34c813f1cd100d636f8b5e8067015401a402d8dbe07643fa402b86620cbc4fb401d800600ac00e85030026002436f816d07c229c43318c7b04d6059a015c0130006002436f80cd00ad0076001802b013a0072015c01d0026002400181ab0ef600ec5e7401f81e2067200ec0130012188436f80030d7e294200dc4f70c020f72009ca770005003e26b835b0c75000e2b2800f0372003c35f802b000a006c00987090d9a01a4001401b805601ac00786a30b9e006c35583c90fb6279430884dd0561006e015806b0b9e006c00786a312e220544ad861104be138c193401b801e00ac4a086ab0039004e01580090026156c00780050e9e01fc31980d307921f8438c898913ca184432f40038056003c1e487db0f660014004806b0106000c4da882f09da00da009c01b0056003c5d9806b0026173c15c808118ed004e01586bf001e006c384800509ea1b34009401b800a00ac0078bb3001201ac00d85cf13ca184426e8c76803b28fc41f8a1d0c22138c2f7401b89f618841f180330d321a6c053828a802700ac035800f1766002400280830026173c26e80e08027188400d854916ce230a007c5c3000a00ac00486df003e003c32380130c861fd4157878118f60f1c0ff801d1326275424e83b90fb61e643d289cb008e399c4da89bf03d2))) (q (q (ReplayFast.packedGroup 4 0xc0668e7b0d9600a2004c003003e004c4ea801d136a00242568e388033000c00f857d0046178c37e856d0006007c4eb8013002e26fc35689d5001615f4018854b002201244da803508520ed43ce82d305aa0be41ea801903c6013a011c00313ae007c0088017007626d401880351c662fe4717401f8006007c2ec89dd0096074449c401f800612a44df801313aa007c00b84b9136a122c71f401f8006008c53c89dc8027004c0014001800226d441789bf13aa00242d885090f321ea41848988800b007c001805b0082000c00b8005095a009c00184a513a90016001809300ea01c40128bd100720014034402580060094049801701322754013c9b5001238e2012c07102220a240448033105d008e2d689d6803f0b0c001401d802e000a00cc3a5132500462e28992801712444c94009892e264a003c1bb1395001627889ca8007279c00389d7187600140088025001600240288002802300142b28019004e2b140014005800a00944d140059876000c0058009000a1b7c3bf8565002224b401f89b0802330ec001800b001200142b280270b8600441e486ab12710046066802f03562d1402a84fd02c62bfc36f877f0fb6008c13f82810021002e00c8043003e00740054043808614a461d8004808701e44888063001701e400580198f6e) (ReplayFast.packedGroup 2 0x2dc71f4007800600b437a8af28003000c00b89d7003e26d401a8e2d0006275c00f8011136a00d400489bf0026275400580490e7e1e7416983b1118615a43cc87a90f2e1e8c00c89dd0d6600140be8c2f001a0d5c23b835d045e2a4c31783150b46007441780b3000200dc00340018016004c01e8000803b)) (q (ReplayFast.packedGroup 1 0x2774003827116de008439a801506220132003c005025202c2002c003002e26d4000802b00262754002869518f2177c00384b904e226fc094848b1bf6) (ReplayFast.packedGroup 0 0x60b0c001800f1876000c000801b0006001468580010056))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26176 : (runProg 6 (evenMask 217) (s26176,get4 s26176 0) p26176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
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
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [60] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h29 h40 h63 h64 h76 h82 h84 h90 h93 h94 h104 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4417 u29 29) u63 63) u93 93) u127 127)
  have u67 := (R (R (R (R Z4418 u29 29) u63 63) u93 93) u127 127)
  have u5 := (R (R (R (R Z4419 u29 29) u63 63) u93 93) u127 127)
  have u69 := (R (R (R (R Z4420 u29 29) u63 63) u93 93) u127 127)
  have u20 := (R (R (R (R (R Z5114 u29 29) u63 63) u84 84) u93 93) u127 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s26176 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4927,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1056,Z5605,Z1056,Z1056⟩,⟨(R Z1972 u104 104),Z6260,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2767,(R Z7596 u28 28),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z335 7),Z5030,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5706 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2238,Z6528,Z2238,Z2238⟩,(R u57 Z2942 57)⟩,⟨⟨(R u76 Z579 76),Z5283,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R Z1655 u94 94),Z5794,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2393 126),Z6823,(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z736 71),(R (R Z5516 u29 29) u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1805,(R Z5992 u28 28),Z1805,Z1805⟩,⟨Z2623,Z7221,Z2623,Z2623⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4971 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1118,Z5633,Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z6324,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z2806 126),Z7710,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z398 1),Z5054,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1365 u28 28),Z5725,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u76 Z2272 76),Z6600,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u76 Z595 76),(R (R Z5309 u63 63) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1704 65),(R (R Z5815 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2450 u127 127),Z6873,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3353⟩,⟨⟨Z788,(R (R Z5540 u29 29) u93 93),Z788,Z788⟩,⟨Z1838,Z6051,Z1838,Z1838⟩,⟨Z2662,Z7337,Z2662,Z2662⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4991,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1158 71),(R (R Z5652 u63 63) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2128 121),(R Z6396 u82 82),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2850 u63 63),(R Z7765 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z5233 u29 29) u93 93),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u90 Z1433 90),Z5750,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2308,(R (R Z6680 u40 40) u104 104),Z2308,Z2308⟩,(R Z3092 u64 64)⟩,⟨⟨Z652,(R (R Z5442 u63 63) u127 127),Z652,Z652⟩,⟨Z1746,Z5850,Z1746,Z1746⟩,⟨Z2503,Z6940,Z2503,Z2503⟩,Z3428⟩,⟨⟨(R u65 Z853 65),(R (R Z5559 u29 29) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1868,Z6124,Z1868,Z1868⟩,⟨Z2680,(R Z7447 u28 28),Z2680,Z2680⟩,Z3803⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5013,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1210,Z5676,Z1210,Z1210⟩,⟨(R Z2187 u122 122),(R Z6456 u28 28),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z2904 u40 40) u64 64),(R (R Z7835 u40 40) u104 104),(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5257 u63 63) u127 127),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5771,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u62 Z2356 62),Z6758,(R u62 Z2356 62),(R u62 Z2356 62)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R Z699 u94 94),Z5492,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1764,(R (R Z5870 u63 63) u127 127),Z1764,Z1764⟩,⟨(R u121 Z2550 121),(R Z7068 u82 82),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3522⟩,⟨⟨(R u20 Z971 20),(R (R (R (R Z5583 u29 29) u63 63) u93 93) u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1903,(R Z6196 u28 28),Z1903,Z1903⟩,⟨(R Z2714 u84 84),(R Z7533 u82 82),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4931,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1075 u69 69) u93 93),Z5612,(R (R Z1075 u69 69) u93 93),(R (R Z1075 u69 69) u93 93)⟩,⟨(R Z1976 u104 104),Z6271,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u62 Z2774 62),Z7620,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z340 7),Z5036,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z5710,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2242,(R Z6548 u28 28),Z2242,Z2242⟩,(R u57 Z2948 57)⟩,⟨⟨(R u76 Z583 76),Z5293,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u1 Z1663 1),Z5798,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2402,(R Z6842 u28 28),Z2402,Z2402⟩,(R Z3315 u127 127)⟩,⟨⟨(R u71 Z745 71),(R (R (R (R Z5520 u29 29) u63 63) u93 93) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1815 u67 67),Z6008,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2637,(R (R (R Z7252 u28 28) u40 40) u104 104),Z2637,Z2637⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4975 u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5638,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u57 Z2086 57),Z6340,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2813 126),(R Z7735 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z421 65),Z5209,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,Z5734,Z1378,Z1378⟩,⟨Z2276,Z6628,Z2276,Z2276⟩,(R u57 Z3021 57)⟩,⟨⟨Z606,(R (R Z5419 u29 29) u93 93),Z606,Z606⟩,⟨Z1718,Z5828,Z1718,Z1718⟩,⟨Z2454,(R Z6887 u82 82),Z2454,Z2454⟩,Z3378⟩,⟨⟨(R u76 Z796 76),(R (R Z5544 u29 29) u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1846,Z6060,Z1846,Z1846⟩,⟨Z2666,(R (R (R Z7357 u28 28) u40 40) u104 104),Z2666,Z2666⟩,Z3759⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4995,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1167 71),Z5656,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2147,(R Z6412 u28 28),Z2147,Z2147⟩,⟨Z2857,(R (R Z7782 u40 40) u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u90 Z476 90),Z5237,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1520 62),Z5755,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2323,Z6704,Z2323,Z2323⟩,Z3102⟩,⟨⟨Z656,(R (R Z5463 u63 63) u127 127),Z656,Z656⟩,⟨Z1752,Z5855,Z1752,Z1752⟩,⟨Z2507,(R Z6961 u28 28),Z2507,Z2507⟩,Z3446⟩,⟨⟨(R u20 Z877 20),(R (R Z5564 u29 29) u93 93),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1876,Z6140,Z1876,Z1876⟩,⟨(R u20 Z2684 20),Z7466,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3825⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5017,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1223,(R (R Z5692 u63 63) u127 127),Z1223,Z1223⟩,⟨Z2196,Z6472,Z2196,Z2196⟩,Z2913⟩,⟨⟨(R Z519 u3 3),Z5262,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1614,Z5776,Z1614,Z1614⟩,⟨(R u62 Z2364 62),(R Z6779 u82 82),(R u62 Z2364 62),(R u62 Z2364 62)⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z704 u94 94),Z5500,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1777,(R (R Z5934 u40 40) u104 104),Z1777,Z1777⟩,⟨Z2582,Z7101,Z2582,Z2582⟩,Z3572⟩,⟨⟨(R u20 Z977 20),Z5587,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1914,Z6212,Z1914,Z1914⟩,⟨(R Z2718 u84 84),(R (R (R Z7560 u40 40) u82 82) u104 104),(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4952 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1080,Z5618,Z1080,Z1080⟩,⟨(R u7 Z1993 7),Z6292,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 Z2783 62),(R (R (R Z7647 u28 28) u40 40) u104 104),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z363 71),Z5040,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1352,Z5714,Z1352,Z1352⟩,⟨Z2247,(R Z6560 u28 28),Z2247,Z2247⟩,(R u121 Z2957 121)⟩,⟨⟨(R u76 Z587 76),(R (R Z5297 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1689 65),Z5803,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2429,(R Z6847 u28 28),Z2429,Z2429⟩,Z3321⟩,⟨⟨(R u71 Z751 71),(R (R Z5529 u29 29) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1821,Z6032,Z1821,Z1821⟩,⟨Z2646,(R Z7297 u28 28),Z2646,Z2646⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4980,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),Z5644,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2095 57),(R Z6360 u82 82),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2821,(R (R (R Z7749 u28 28) u40 40) u104 104),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5224 u29 29) u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,Z5739,Z1389,Z1389⟩,⟨(R u76 Z2281 76),Z6648,(R u76 Z2281 76),(R u76 Z2281 76)⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R (R Z5426 u29 29) u93 93),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨Z1726,(R (R Z5837 u63 63) u127 127),Z1726,Z1726⟩,⟨(R Z2477 u64 64),Z6911,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3386⟩,⟨⟨(R u76 Z802 76),(R (R Z5548 u29 29) u93 93),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1854,Z6080,Z1854,Z1854⟩,⟨Z2672,(R Z7400 u82 82),Z2672,Z2672⟩,Z3775⟩⟩,⟨⟨⟨Z287,Z5003,Z287,Z287⟩,⟨(R u71 Z1174 71),Z5664,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2160,Z6425,Z2160,Z2160⟩,⟨(R Z2872 u127 127),(R (R Z7808 u40 40) u104 104),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z5242,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R Z1577 u29 29) u63 63),Z5759,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨Z2342,Z6715,Z2342,Z2342⟩,(R Z3119 u122 122)⟩,⟨⟨Z678,Z5476,Z678,Z678⟩,⟨Z1756,Z5860,Z1756,Z1756⟩,⟨(R u57 Z2521 57),(R (R (R Z6996 u28 28) u40 40) u104 104),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3470⟩,⟨⟨(R u20 Z926 20),(R (R Z5569 u29 29) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z1893 u5 5),Z6160,(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨Z2694,(R Z7497 u82 82),Z2694,Z2694⟩,Z3832⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5021,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1230 u84 84),Z5696,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2213,Z6488,Z2213,Z2213⟩,Z2926⟩,⟨⟨(R u76 Z529 76),(R (R Z5267 u63 63) u127 127),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5782 u63 63) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 Z2377 126),(R (R Z6788 u40 40) u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,(R u126 Z3197 126)⟩,⟨⟨(R u7 Z713 7),(R (R Z5507 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1791 u3 3),Z5960,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2598,Z7139,Z2598,Z2598⟩,Z3610⟩,⟨⟨(R u20 Z989 20),Z5595,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1922 u69 69),Z6228,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2732,(R Z7578 u28 28),Z2732,Z2732⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4967 u29 29) u93 93),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1088,Z5625,Z1088,Z1088⟩,⟨(R u71 Z2016 71),Z6308,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2790 62),(R Z7691 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z387,Z5048,Z387,Z387⟩,⟨Z1359,Z5718,Z1359,Z1359⟩,⟨Z2254,Z6580,Z2254,Z2254⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 Z591 76),Z5304,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1698 65),Z5809,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2438,Z6863,Z2438,Z2438⟩,Z3335⟩,⟨⟨(R Z779 u12 12),(R (R Z5535 u29 29) u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1828,Z6043,Z1828,Z1828⟩,⟨Z2658,(R Z7314 u82 82),Z2658,Z2658⟩,Z3708⟩⟩,⟨⟨⟨Z141,Z4986,Z141,Z141⟩,⟨(R u7 Z1145 7),Z5648,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2117 121),(R Z6376 u82 82),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2829,(R (R (R Z7759 u28 28) u40 40) u104 104),Z2829,Z2829⟩⟩,⟨⟨Z440,(R (R Z5228 u29 29) u93 93),Z440,Z440⟩,⟨Z1393,Z5744,Z1393,Z1393⟩,⟨(R u76 Z2288 76),Z6664,(R u76 Z2288 76),(R u76 Z2288 76)⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z646 u69 69) u93 93),(R (R (R (R Z5430 u29 29) u63 63) u93 93) u127 127),(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨Z1740,Z5844,Z1740,Z1740⟩,⟨Z2487,Z6926,Z2487,Z2487⟩,Z3422⟩,⟨⟨(R u1 Z823 1),(R (R Z5553 u29 29) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1864,Z6104,Z1864,Z1864⟩,⟨(R u20 Z2676 20),Z7417,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3782⟩⟩,⟨⟨⟨Z292,Z5009,Z292,Z292⟩,⟨(R u20 Z1195 20),Z5670,(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2180,Z6436,Z2180,Z2180⟩,⟨(R Z2877 u127 127),(R (R Z7825 u40 40) u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z484,(R (R Z5246 u63 63) u127 127),Z484,Z484⟩,⟨(R Z1600 u93 93),(R (R Z5767 u63 63) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2347,Z6732,Z2347,Z2347⟩,Z3124⟩,⟨⟨Z687,Z5483,Z687,Z687⟩,⟨Z1760,Z5866,Z1760,Z1760⟩,⟨(R u121 Z2542 121),(R Z7054 u82 82),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3505⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5577 u29 29) u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1898,(R Z6180 u82 82),Z1898,Z1898⟩,⟨Z2700,(R (R Z7525 u28 28) u82 82),Z2700,Z2700⟩,Z3858⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5026,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,Z5702,Z1235,Z1235⟩,⟨Z2223,Z6512,Z2223,Z2223⟩,(R Z2930 u104 104)⟩,⟨⟨(R u76 Z575 76),Z5274,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1649,Z5786,Z1649,Z1649⟩,⟨(R u126 Z2386 126),(R Z6808 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z720 7),(R (R Z5512 u29 29) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1796,(R Z5976 u82 82),Z1796,Z1796⟩,⟨(R (R Z2611 u82 82) u122 122),Z7196,(R (R Z2611 u82 82) u122 122),(R (R Z2611 u82 82) u122 122)⟩,Z3619⟩,⟨⟨(R Z1046 u5 5),Z5600,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R Z1950 u40 40),Z6244,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2744,(R Z7591 u28 28),Z2744,Z2744⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4928,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1070 u69 69) u93 93),(R (R Z5607 u63 63) u127 127),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R Z1973 u104 104),Z6264,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2769,Z7599,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z336 7),Z5031,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R (R Z5707 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2239,Z6532,Z2239,Z2239⟩,(R u57 Z2943 57)⟩,⟨⟨(R u76 Z580 76),(R (R Z5284 u63 63) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1656 u94 94),(R (R Z5795 u63 63) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2394 126),Z6828,(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z739 71),(R (R Z5517 u29 29) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1808,Z5996,Z1808,Z1808⟩,⟨Z2632,Z7232,Z2632,Z2632⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4972 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5635,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨(R u71 Z2023 71),Z6328,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z2807 126),(R (R Z7718 u40 40) u104 104),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5055 u63 63) u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1368,Z5729,Z1368,Z1368⟩,⟨Z2273,Z6608,Z2273,Z2273⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u76 Z596 76),Z5310,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1706,(R (R Z5816 u63 63) u127 127),Z1706,Z1706⟩,⟨(R Z2451 u127 127),(R (R Z6874 u40 40) u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3372⟩,⟨⟨(R u76 Z790 76),(R (R (R (R Z5541 u29 29) u63 63) u93 93) u127 127),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R Z1839 u40 40),Z6052,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2663,Z7344,Z2663,Z2663⟩,Z3733⟩⟩,⟨⟨⟨Z247,Z4992,Z247,Z247⟩,⟨(R u71 Z1161 71),Z5653,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2131,(R Z6400 u82 82),Z2131,Z2131⟩,⟨Z2852,(R Z7767 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R (R Z5234 u29 29) u63 63) u93 93) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5751 u63 63) u127 127),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2310,(R (R Z6684 u40 40) u104 104),Z2310,Z2310⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z653,(R (R Z5453 u63 63) u127 127),Z653,Z653⟩,⟨Z1749,(R (R Z5851 u63 63) u127 127),Z1749,Z1749⟩,⟨(R Z2504 u104 104),(R (R Z6949 u28 28) u82 82),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3441⟩,⟨⟨(R u65 Z854 65),(R (R Z5560 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1869 u104 104),Z6128,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u20 Z2681 20),(R (R (R Z7448 u28 28) u40 40) u104 104),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3821⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5014,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1212,Z5678,Z1212,Z1212⟩,⟨(R Z2188 u122 122),Z6460,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2908,(R (R Z7836 u40 40) u104 104),Z2908,Z2908⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z5258,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨Z1606,Z5772,Z1606,Z1606⟩,⟨(R u62 Z2358 62),Z6764,(R u62 Z2358 62),(R u62 Z2358 62)⟩,(R u62 Z3181 62)⟩,⟨⟨(R Z701 u94 94),(R (R Z5493 u63 63) u127 127),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1765,(R (R Z5871 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u121 Z2551 121),Z7069,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3524⟩,⟨⟨(R u20 Z973 20),(R (R Z5584 u29 29) u93 93),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1905,Z6200,Z1905,Z1905⟩,⟨(R Z2715 u84 84),(R Z7544 u82 82),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4932,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1076,Z5614,Z1076,Z1076⟩,⟨Z1977,Z6272,Z1977,Z1977⟩,⟨(R u62 Z2777 62),Z7628,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z342 7),Z5037,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),Z5711,(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u82 82) 90) u94 94) u122 122)⟩,⟨Z2243,(R (R (R Z6549 u28 28) u40 40) u104 104),Z2243,Z2243⟩,(R u121 Z2954 121)⟩,⟨⟨(R u76 Z584 76),Z5294,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u1 Z1668 1),Z5799,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2403,(R (R (R Z6843 u28 28) u40 40) u104 104),Z2403,Z2403⟩,Z3318⟩,⟨⟨(R u71 Z746 71),(R (R Z5521 u29 29) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1816 u67 67),(R (R Z6012 u40 40) u104 104),(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2642,(R (R Z7278 u40 40) u104 104),Z2642,Z2642⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4976 u29 29) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5639,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u57 Z2089 57),Z6348,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2815 126),(R (R (R Z7736 u28 28) u40 40) u104 104),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z422 65),Z5215,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,Z5735,Z1379,Z1379⟩,⟨(R u76 Z2277 76),Z6632,(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u57 Z3022 57)⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R (R Z5420 u29 29) u93 93),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨Z1720,Z5832,Z1720,Z1720⟩,⟨Z2461,Z6888,Z2461,Z2461⟩,Z3382⟩,⟨⟨(R u76 Z797 76),(R (R Z5545 u29 29) u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1847,Z6068,Z1847,Z1847⟩,⟨Z2668,Z7364,Z2668,Z2668⟩,Z3760⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5000,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R u71 Z1169 71),Z5659,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,Z6416,Z2151,Z2151⟩,⟨Z2858,Z7785,Z2858,Z2858⟩⟩,⟨⟨(R u76 Z477 76),Z5239,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1553,Z5756,Z1553,Z1553⟩,⟨Z2332,Z6708,Z2332,Z2332⟩,Z3114⟩,⟨⟨Z657,Z5468,Z657,Z657⟩,⟨Z1753,(R (R Z5856 u63 63) u127 127),Z1753,Z1753⟩,⟨(R u57 Z2509 57),Z6965,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3447⟩,⟨⟨(R u20 Z880 20),(R (R (R (R Z5565 u29 29) u63 63) u93 93) u127 127),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨Z1879,Z6144,Z1879,Z1879⟩,⟨(R u20 Z2685 20),(R (R Z7474 u40 40) u104 104),(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z3827⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5018,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1224,Z5693,Z1224,Z1224⟩,⟨Z2198,(R (R Z6476 u40 40) u104 104),Z2198,Z2198⟩,Z2917⟩,⟨⟨(R u76 Z523 76),Z5264,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1620,(R (R Z5778 u63 63) u127 127),Z1620,Z1620⟩,⟨(R u62 Z2365 62),Z6780,(R u62 Z2365 62),(R u62 Z2365 62)⟩,(R u62 Z3193 62)⟩,⟨⟨Z705,Z5501,Z705,Z705⟩,⟨(R Z1787 u3 3),Z5950,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2584,Z7114,Z2584,Z2584⟩,Z3579⟩,⟨⟨(R u20 Z980 20),Z5588,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1919 u69 69),(R (R Z6216 u40 40) u104 104),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2719,(R Z7562 u82 82),Z2719,Z2719⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4961,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,Z5620,Z1082,Z1082⟩,⟨(R u7 Z1995 7),(R Z6296 u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 Z2786 62),(R Z7649 u28 28),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5041 u63 63) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1353,Z5715,Z1353,Z1353⟩,⟨Z2248,(R Z6568 u28 28),Z2248,Z2248⟩,(R u121 Z2958 121)⟩,⟨⟨(R u76 Z588 76),Z5299,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1692 65),Z5804,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2431,Z6850,Z2431,Z2431⟩,Z3322⟩,⟨⟨Z754,(R (R (R (R Z5531 u29 29) u63 63) u93 93) u127 127),Z754,Z754⟩,⟨Z1822,Z6036,Z1822,Z1822⟩,⟨Z2647,Z7301,Z2647,Z2647⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4981,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1139 7),Z5645,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2099 57),(R (R Z6364 u28 28) u82 82),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2825,(R Z7752 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5225 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z5740,Z1390,Z1390⟩,⟨(R u76 Z2283 76),Z6652,(R u76 Z2283 76),(R u76 Z2283 76)⟩,(R u121 Z3046 121)⟩,⟨⟨Z626,(R (R Z5427 u29 29) u93 93),Z626,Z626⟩,⟨Z1729,Z5839,Z1729,Z1729⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6918 u82 82),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3388⟩,⟨⟨(R u76 Z803 76),(R (R Z5549 u29 29) u93 93),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1858,(R (R Z6084 u40 40) u104 104),Z1858,Z1858⟩,⟨(R u20 Z2673 20),(R Z7405 u82 82),(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3776⟩⟩,⟨⟨⟨Z289,Z5004,Z289,Z289⟩,⟨(R u71 Z1175 71),Z5665,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2161,Z6427,Z2161,Z2161⟩,⟨(R Z2873 u127 127),(R (R Z7810 u40 40) u104 104),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u76 Z481 76),Z5243,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1578 u63 63),(R (R Z5760 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2344,Z6716,Z2344,Z2344⟩,(R Z3120 u122 122)⟩,⟨⟨Z679,Z5478,Z679,Z679⟩,⟨Z1757,(R (R Z5861 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u121 Z2535 121),Z7003,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3471⟩,⟨⟨(R Z943 u3 3),(R (R Z5570 u29 29) u93 93),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R Z1894 u5 5),Z6168,(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨Z2695,(R (R Z7512 u28 28) u82 82),Z2695,Z2695⟩,Z3833⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5022,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1231 u84 84),(R (R Z5697 u63 63) u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2217,Z6492,Z2217,Z2217⟩,(R Z2927 u104 104)⟩,⟨⟨(R Z545 u67 67),Z5268,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1637,Z5783,Z1637,Z1637⟩,⟨(R u126 Z2380 126),(R (R Z6796 u28 28) u82 82),(R u126 Z2380 126),(R u126 Z2380 126)⟩,(R u126 Z3198 126)⟩,⟨⟨(R u7 Z714 7),(R (R Z5508 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1792,Z5964,Z1792,Z1792⟩,⟨(R Z2607 u122 122),(R (R Z7158 u40 40) u104 104),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3613⟩,⟨⟨Z1023,Z5596,Z1023,Z1023⟩,⟨(R Z1923 u69 69),Z6232,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2735,Z7582,Z2735,Z2735⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4968 u29 29) u93 93),Z35,Z35⟩,⟨Z1090,Z5626,Z1090,Z1090⟩,⟨(R u71 Z2018 71),(R Z6312 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2792 62),(R Z7693 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5050 u63 63) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1360,Z5719,Z1360,Z1360⟩,⟨Z2256,(R (R Z6584 u40 40) u104 104),Z2256,Z2256⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 Z592 76),(R (R Z5306 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1700 65),(R (R Z5810 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2440,(R (R Z6864 u40 40) u104 104),Z2440,Z2440⟩,Z3337⟩,⟨⟨(R Z780 u12 12),(R (R Z5536 u29 29) u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1832,Z6044,Z1832,Z1832⟩,⟨Z2659,(R Z7322 u28 28),Z2659,Z2659⟩,Z3710⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4988,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1146 7),(R (R Z5649 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R Z6380 u82 82),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2837,(R (R (R Z7761 u28 28) u40 40) u104 104),Z2837,Z2837⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z5230 u29 29) u93 93),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u90 Z1421 90),Z5747,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2289,Z6668,Z2289,Z2289⟩,(R u121 Z3060 121)⟩,⟨⟨(R (R Z649 u69 69) u93 93),Z5434,(R (R Z649 u69 69) u93 93),(R (R Z649 u69 69) u93 93)⟩,⟨Z1741,Z5845,Z1741,Z1741⟩,⟨Z2499,(R Z6932 u82 82),Z2499,Z2499⟩,Z3424⟩,⟨⟨(R u1 Z830 1),(R (R Z5556 u29 29) u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1865 u104 104),Z6108,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2677,Z7421,Z2677,Z2677⟩,Z3783⟩⟩,⟨⟨⟨Z293,Z5010,Z293,Z293⟩,⟨Z1197,(R (R Z5671 u63 63) u127 127),Z1197,Z1197⟩,⟨(R Z2183 u122 122),Z6440,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2878,Z7827,Z2878,Z2878⟩⟩,⟨⟨(R u90 Z485 90),Z5247,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5768,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2348,Z6733,Z2348,Z2348⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z689,(R (R Z5487 u63 63) u127 127),Z689,Z689⟩,⟨Z1761,(R (R Z5867 u63 63) u127 127),Z1761,Z1761⟩,⟨(R u121 Z2544 121),Z7055,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3517⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5579 u29 29) u93 93),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1899,Z6184,Z1899,Z1899⟩,⟨Z2703,(R (R (R (R Z7526 u28 28) u40 40) u82 82) u104 104),Z2703,Z2703⟩,Z3859⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5027,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1251 57),Z5703,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2233,(R (R Z6516 u40 40) u104 104),Z2233,Z2233⟩,(R u57 Z2938 57)⟩,⟨⟨(R u76 Z576 76),(R (R Z5276 u63 63) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1652,(R (R Z5787 u63 63) u127 127),Z1652,Z1652⟩,⟨(R u126 Z2388 126),Z6812,(R u126 Z2388 126),(R u126 Z2388 126)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩,⟨⟨(R u7 Z722 7),(R (R Z5513 u29 29) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1797,Z5980,Z1797,Z1797⟩,⟨(R (R Z2612 u82 82) u122 122),Z7200,(R (R Z2612 u82 82) u122 122),(R (R Z2612 u82 82) u122 122)⟩,Z3620⟩,⟨⟨(R (R Z1047 u5 5) u29 29),Z5601,(R (R Z1047 u5 5) u29 29),(R (R Z1047 u5 5) u29 29)⟩,⟨Z1957,Z6248,Z1957,Z1957⟩,⟨Z2761,(R (R (R Z7592 u28 28) u40 40) u104 104),Z2761,Z2761⟩,(R (R Z4923 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4929,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1073 u69 69) u93 93),Z5610,(R (R Z1073 u69 69) u93 93),(R (R Z1073 u69 69) u93 93)⟩,⟨(R Z1974 u104 104),Z6268,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2770,Z7610,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z337 7),Z5033,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z5708,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2240,(R Z6536 u28 28),Z2240,Z2240⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z581 76),Z5288,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1658 u94 94),Z5796,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2396,(R Z6829 u28 28),Z2396,Z2396⟩,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z740 71),(R (R Z5518 u29 29) u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1813 u67 67),Z6005,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2634,Z7242,Z2634,Z2634⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4973 u29 29) u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5636,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R Z2024 u104 104),(R (R Z6332 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u126 Z2809 126),(R (R Z7725 u40 40) u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5056 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1372,(R (R Z5731 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2274,(R (R Z6612 u40 40) u104 104),Z2274,Z2274⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u76 Z597 76),(R (R Z5311 u63 63) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1712,(R (R Z5822 u63 63) u127 127),Z1712,Z1712⟩,⟨(R Z2452 u127 127),(R (R Z6876 u40 40) u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3373⟩,⟨⟨(R u76 Z791 76),(R (R Z5542 u29 29) u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1842,Z6056,Z1842,Z1842⟩,⟨Z2664,Z7347,Z2664,Z2664⟩,Z3735⟩⟩,⟨⟨⟨Z259,Z4993,Z259,Z259⟩,⟨(R u71 Z1163 71),Z5654,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2141,Z6404,Z2141,Z2141⟩,⟨Z2854,(R Z7768 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R u90 Z472 90),Z5235,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u62 Z1515 62),(R (R Z5752 u63 63) u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2316,(R (R Z6688 u40 40) u104 104),Z2316,Z2316⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨Z654,Z5459,Z654,Z654⟩,⟨Z1750,(R (R Z5852 u63 63) u127 127),Z1750,Z1750⟩,⟨(R Z2505 u104 104),(R Z6953 u82 82),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3443⟩,⟨⟨(R u65 Z856 65),(R (R Z5562 u29 29) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1870 u104 104),(R Z6132 u28 28),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u20 Z2682 20),Z7455,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3823⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5015,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1217,Z5689,Z1217,Z1217⟩,⟨Z2189,Z6464,Z2189,Z2189⟩,⟨Z2909,(R (R Z7844 u40 40) u104 104),Z2909,Z2909⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z5259,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨Z1608,(R (R Z5773 u63 63) u127 127),Z1608,Z1608⟩,⟨(R u62 Z2360 62),(R Z6769 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,(R u62 Z3182 62)⟩,⟨⟨(R Z702 u94 94),Z5496,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1771,(R (R Z5872 u63 63) u127 127),Z1771,Z1771⟩,⟨Z2560,(R Z7072 u28 28),Z2560,Z2560⟩,Z3525⟩,⟨⟨(R u20 Z974 20),(R (R (R (R Z5585 u29 29) u63 63) u93 93) u127 127),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1908,Z6204,Z1908,Z1908⟩,⟨(R Z2716 u84 84),(R (R (R Z7547 u40 40) u82 82) u104 104),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4935,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z5615,Z1077,Z1077⟩,⟨(R u7 Z1990 7),(R (R Z6276 u40 40) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2780 62),Z7637,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 Z361 71),Z5038,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),Z5712,(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u82 82) 90) u94 94) u122 122)⟩,⟨Z2244,(R (R (R Z6552 u28 28) u40 40) u104 104),Z2244,Z2244⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z585 76),Z5295,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1672 1),Z5800,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2412,(R Z6844 u28 28),Z2412,Z2412⟩,Z3319⟩,⟨⟨(R u71 Z748 71),(R (R Z5522 u29 29) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1817 u67 67),Z6020,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2644,(R Z7293 u82 82),Z2644,Z2644⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4977 u29 29) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1132 7),Z5640,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2091 57),(R Z6352 u82 82),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z2816 126),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5221 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1384,Z5736,Z1384,Z1384⟩,⟨(R u76 Z2278 76),(R (R Z6636 u40 40) u104 104),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z621 u5 5),(R (R Z5421 u29 29) u93 93),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1723,(R (R Z5834 u63 63) u127 127),Z1723,Z1723⟩,⟨Z2467,(R Z6891 u28 28),Z2467,Z2467⟩,Z3384⟩,⟨⟨Z799,(R (R Z5546 u29 29) u93 93),Z799,Z799⟩,⟨Z1848,Z6072,Z1848,Z1848⟩,⟨(R u20 Z2670 20),(R (R Z7383 u40 40) u104 104),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3762⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5001 u63 63) u127 127),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u71 Z1171 71),(R (R Z5662 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2157,Z6420,Z2157,Z2157⟩,⟨Z2863,Z7796,Z2863,Z2863⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z5240,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1559,Z5757,Z1559,Z1559⟩,⟨Z2334,Z6712,Z2334,Z2334⟩,Z3115⟩,⟨⟨Z663,Z5470,Z663,Z663⟩,⟨Z1754,Z5857,Z1754,Z1754⟩,⟨(R u57 Z2512 57),Z6976,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3456⟩,⟨⟨(R u20 Z919 20),(R (R Z5566 u29 29) u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1885,Z6148,Z1885,Z1885⟩,⟨(R u20 Z2686 20),(R (R Z7491 u28 28) u82 82),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3829⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5019,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1228,Z5694,Z1228,Z1228⟩,⟨Z2204,Z6480,Z2204,Z2204⟩,Z2922⟩,⟨⟨(R u76 Z525 76),Z5265,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R Z1628 u28 28) u64 64),Z5780,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u62 Z2367 62),Z6782,(R u62 Z2367 62),(R u62 Z2367 62)⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨(R u7 Z707 7),(R (R Z5502 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1788 u3 3),Z5955,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2586,Z7122,Z2586,Z2586⟩,Z3608⟩,⟨⟨(R u20 Z982 20),Z5591,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1920 u69 69),Z6220,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2723,(R Z7568 u28 28),Z2723,Z2723⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4965 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1084,Z5623,Z1084,Z1084⟩,⟨(R u7 Z1996 7),Z6300,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 Z2787 62),Z7658,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z366 71),Z5044,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1355,(R (R Z5716 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2250,Z6572,Z2250,Z2250⟩,(R u121 Z2959 121)⟩,⟨⟨(R u76 Z589 76),Z5300,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1694 65),(R (R Z5806 u63 63) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2432,(R (R Z6858 u40 40) u104 104),Z2432,Z2432⟩,Z3323⟩,⟨⟨Z758,(R (R Z5532 u29 29) u93 93),Z758,Z758⟩,⟨Z1826,Z6040,Z1826,Z1826⟩,⟨Z2649,(R (R Z7310 u28 28) u82 82),Z2649,Z2649⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4983,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2112 121),(R Z6368 u82 82),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2826,(R (R (R Z7754 u28 28) u40 40) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5226 u29 29) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,(R (R Z5742 u63 63) u127 127),Z1391,Z1391⟩,⟨(R u76 Z2286 76),(R (R Z6656 u40 40) u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,(R u121 Z3047 121)⟩,⟨⟨Z629,(R (R Z5428 u29 29) u93 93),Z629,Z629⟩,⟨Z1732,Z5840,Z1732,Z1732⟩,⟨Z2481,Z6919,Z2481,Z2481⟩,Z3412⟩,⟨⟨Z811,(R (R (R (R Z5550 u29 29) u63 63) u93 93) u127 127),Z811,Z811⟩,⟨Z1859,Z6092,Z1859,Z1859⟩,⟨Z2674,Z7412,Z2674,Z2674⟩,Z3778⟩⟩,⟨⟨⟨Z290,Z5005,Z290,Z290⟩,⟨Z1182,Z5666,Z1182,Z1182⟩,⟨Z2162,Z6428,Z2162,Z2162⟩,⟨(R Z2875 u127 127),(R (R Z7818 u40 40) u104 104),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z5244,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R (R Z1579 u29 29) u63 63),Z5761,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨Z2345,(R Z6721 u28 28),Z2345,Z2345⟩,(R Z3121 u122 122)⟩,⟨⟨Z680,Z5479,Z680,Z680⟩,⟨Z1758,(R (R Z5862 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u121 Z2538 121),(R (R Z7022 u40 40) u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3472⟩,⟨⟨Z958,(R (R (R (R Z5571 u29 29) u63 63) u93 93) u127 127),Z958,Z958⟩,⟨(R Z1895 u5 5),Z6172,(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨Z2697,(R Z7518 u82 82),Z2697,Z2697⟩,Z3835⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5023,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1233 u84 84),Z5700,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2220,Z6500,Z2220,Z2220⟩,(R Z2928 u104 104)⟩,⟨⟨(R u76 Z573 76),Z5270,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1638,Z5784,Z1638,Z1638⟩,⟨(R u126 Z2382 126),(R Z6800 u82 82),(R u126 Z2382 126),(R u126 Z2382 126)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z716 7),(R (R Z5510 u29 29) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1793,Z5968,Z1793,Z1793⟩,⟨(R (R Z2608 u82 82) u122 122),Z7169,(R (R Z2608 u82 82) u122 122),(R (R Z2608 u82 82) u122 122)⟩,Z3616⟩,⟨⟨Z1027,(R (R Z5597 u63 63) u127 127),Z1027,Z1027⟩,⟨Z1924,Z6236,Z1924,Z1924⟩,⟨Z2738,Z7584,Z2738,Z2738⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4969 u29 29) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1102,(R (R Z5631 u63 63) u127 127),Z1102,Z1102⟩,⟨(R u71 Z2019 71),Z6316,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z2800 126),(R Z7695 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z392 1),Z5052,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z5722,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z6592,Z2259,Z2259⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z593 76),Z5307,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1701 65),Z5812,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2448 u127 127),(R (R Z6869 u40 40) u104 104),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3339⟩,⟨⟨(R Z783 u12 12),(R (R Z5537 u29 29) u93 93),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1833,(R Z6047 u82 82),Z1833,Z1833⟩,⟨Z2660,Z7323,Z2660,Z2660⟩,Z3712⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z4989,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u7 Z1148 7),Z5650,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),(R (R (R Z6384 u40 40) u82 82) u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2848,(R (R (R Z7762 u28 28) u40 40) u104 104),Z2848,Z2848⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5231 u29 29) u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5748,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2295,Z6672,Z2295,Z2295⟩,(R Z3069 u127 127)⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5438,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1743,(R (R Z5846 u63 63) u127 127),Z1743,Z1743⟩,⟨(R Z2501 u104 104),Z6933,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3425⟩,⟨⟨(R u65 Z849 65),(R (R Z5557 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1866 u104 104),Z6112,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2678,Z7428,Z2678,Z2678⟩,Z3784⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5011 u63 63) u127 127),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u20 Z1199 20),Z5673,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R Z2185 u122 122),Z6448,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z2899 u40 40) u64 64),(R (R Z7833 u40 40) u104 104),(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨(R u90 Z486 90),Z5251,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R (R Z1602 u93 93) u127 127),Z5769,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u62 Z2351 62),Z6742,(R u62 Z2351 62),(R u62 Z2351 62)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z693,Z5489,Z693,Z693⟩,⟨Z1762,(R (R Z5868 u63 63) u127 127),Z1762,Z1762⟩,⟨(R u121 Z2547 121),(R Z7058 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3519⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R (R (R (R Z5580 u29 29) u63 63) u93 93) u127 127),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z1900,Z6188,Z1900,Z1900⟩,⟨Z2704,(R (R Z7529 u28 28) u82 82),Z2704,Z2704⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5028 u63 63) u127 127),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5704 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2236,Z6520,Z2236,Z2236⟩,(R u57 Z2939 57)⟩,⟨⟨(R u76 Z577 76),Z5278,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R Z1653 u94 94),(R (R Z5788 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u126 Z2390 126),Z6814,(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u7 Z725 7),(R (R Z5514 u29 29) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1799,Z5984,Z1799,Z1799⟩,⟨Z2613,(R (R Z7205 u28 28) u82 82),Z2613,Z2613⟩,Z3627⟩,⟨⟨(R (R Z1049 u5 5) u29 29),Z5602,(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,⟨Z1968,Z6252,Z1968,Z1968⟩,⟨Z2764,(R Z7593 u28 28),Z2764,Z2764⟩,Z4925⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4930,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1074 u69 69) u93 93),Z5611,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨Z1975,Z6269,Z1975,Z1975⟩,⟨Z2772,(R (R Z7618 u40 40) u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5035 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),Z5709,(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u82 82) 90) u94 94) u122 122)⟩,⟨Z2241,(R Z6544 u28 28),Z2241,Z2241⟩,(R u57 Z2947 57)⟩,⟨⟨(R u76 Z582 76),(R (R Z5291 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1659,Z5797,Z1659,Z1659⟩,⟨Z2401,Z6835,Z2401,Z2401⟩,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z742 71),(R (R Z5519 u29 29) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1814 u67 67),Z6007,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2635,(R Z7251 u28 28),Z2635,Z2635⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4974 u29 29) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1126 u94 94),(R (R Z5637 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2083,Z6336,Z2083,Z2083⟩,⟨(R u126 Z2812 126),Z7728,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5208 u29 29) u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1373,Z5732,Z1373,Z1373⟩,⟨(R u76 Z2275 76),Z6616,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 Z598 76),(R (R Z5312 u63 63) u127 127),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1717,Z5824,Z1717,Z1717⟩,⟨(R Z2453 u127 127),Z6879,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3375⟩,⟨⟨(R u76 Z795 76),(R (R Z5543 u29 29) u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R Z1844 u40 40),Z6059,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2665,(R Z7356 u28 28),Z2665,Z2665⟩,Z3756⟩⟩,⟨⟨⟨Z267,Z4994,Z267,Z267⟩,⟨(R u71 Z1165 71),Z5655,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2145,Z6408,Z2145,Z2145⟩,⟨Z2855,Z7774,Z2855,Z2855⟩⟩,⟨⟨Z473,Z5236,Z473,Z473⟩,⟨(R u62 Z1516 62),Z5754,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2318,Z6700,Z2318,Z2318⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨Z655,Z5461,Z655,Z655⟩,⟨Z1751,Z5854,Z1751,Z1751⟩,⟨(R Z2506 u104 104),Z6960,(R Z2506 u104 104),(R Z2506 u104 104)⟩,Z3445⟩,⟨⟨(R Z859 u82 82),(R (R Z5563 u29 29) u93 93),(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1871,Z6136,Z1871,Z1871⟩,⟨Z2683,Z7459,Z2683,Z2683⟩,Z3824⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5016,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1222,Z5691,Z1222,Z1222⟩,⟨Z2194,Z6468,Z2194,Z2194⟩,Z2911⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z5261,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1609,Z5775,Z1609,Z1609⟩,⟨(R u62 Z2362 62),Z6773,(R u62 Z2362 62),(R u62 Z2362 62)⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z703 u94 94),Z5499,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1773,Z5930,Z1773,Z1773⟩,⟨Z2581,Z7076,Z2581,Z2581⟩,Z3534⟩,⟨⟨(R u20 Z976 20),(R (R (R (R Z5586 u29 29) u63 63) u93 93) u127 127),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1911,Z6208,Z1911,Z1911⟩,⟨(R Z2717 u84 84),(R (R (R Z7552 u40 40) u82 82) u104 104),(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4936 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R Z5616 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z6284,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2781 62),(R Z7646 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z362 71),Z5039,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1341,Z5713,Z1341,Z1341⟩,⟨Z2245,(R Z6556 u28 28),Z2245,Z2245⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z586 76),Z5296,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1680,(R (R Z5801 u63 63) u127 127),Z1680,Z1680⟩,⟨Z2428,(R Z6846 u28 28),Z2428,Z2428⟩,Z3320⟩,⟨⟨(R u71 Z749 71),(R (R Z5527 u29 29) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,Z6028,Z1818,Z1818⟩,⟨Z2645,Z7294,Z2645,Z2645⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z4978 u29 29) u63 63) u93 93) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2093 57),(R Z6356 u82 82),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z2818 126),(R Z7746 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5222 u29 29) u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,(R (R Z5737 u63 63) u127 127),Z1388,Z1388⟩,⟨Z2279,Z6644,Z2279,Z2279⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R Z623 u5 5) u29 29),(R (R Z5423 u29 29) u93 93),(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,⟨Z1724,(R (R Z5836 u63 63) u127 127),Z1724,Z1724⟩,⟨(R (R Z2475 u40 40) u64 64),Z6895,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3385⟩,⟨⟨(R u76 Z801 76),(R (R Z5547 u29 29) u93 93),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1853,Z6076,Z1853,Z1853⟩,⟨Z2671,(R Z7398 u82 82),Z2671,Z2671⟩,Z3763⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5002,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R u71 Z1172 71),Z5663,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2159,Z6424,Z2159,Z2159⟩,⟨Z2864,(R (R Z7798 u40 40) u104 104),Z2864,Z2864⟩⟩,⟨⟨(R u76 Z479 76),Z5241,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1574 u29 29),Z5758,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2336,Z6713,Z2336,Z2336⟩,Z3117⟩,⟨⟨Z664,(R (R Z5472 u63 63) u127 127),Z664,Z664⟩,⟨Z1755,Z5858,Z1755,Z1755⟩,⟨(R u57 Z2518 57),(R Z6995 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3469⟩,⟨⟨(R u20 Z922 20),(R (R Z5568 u29 29) u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1888,(R (R Z6152 u40 40) u104 104),Z1888,Z1888⟩,⟨Z2693,(R Z7495 u82 82),Z2693,Z2693⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5020 u63 63) u127 127),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R Z1229 u84 84),Z5695,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2207,Z6484,Z2207,Z2207⟩,(R Z2925 u104 104)⟩,⟨⟨(R u76 Z526 76),Z5266,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R Z1629 u28 28) u64 64),Z5781,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u62 Z2368 62),Z6787,(R u62 Z2368 62),(R u62 Z2368 62)⟩,(R u126 Z3195 126)⟩,⟨⟨(R u7 Z710 7),(R (R Z5505 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1790 u3 3),Z5956,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2589,(R Z7131 u28 28),Z2589,Z2589⟩,Z3609⟩,⟨⟨(R u20 Z986 20),Z5593,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R Z1921 u69 69),Z6224,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2729,Z7572,Z2729,Z2729⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4966 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1086,(R (R Z5624 u63 63) u127 127),Z1086,Z1086⟩,⟨(R u7 Z1997 7),Z6304,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 Z2789 62),(R (R Z7673 u40 40) u104 104),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z5046 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1358,Z5717,Z1358,Z1358⟩,⟨Z2253,Z6576,Z2253,Z2253⟩,(R u121 Z2960 121)⟩,⟨⟨(R u76 Z590 76),(R (R Z5302 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1695 65),Z5808,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2434,Z6861,Z2434,Z2434⟩,Z3326⟩,⟨⟨Z774,(R (R Z5533 u29 29) u93 93),Z774,Z774⟩,⟨Z1827,Z6041,Z1827,Z1827⟩,⟨Z2655,(R Z7311 u82 82),Z2655,Z2655⟩,Z3707⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4984,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u7 Z1143 7),Z5647,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2115 121),(R Z6372 u82 82),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2828,(R Z7756 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z436,(R (R Z5227 u29 29) u93 93),Z436,Z436⟩,⟨Z1392,Z5743,Z1392,Z1392⟩,⟨(R u76 Z2287 76),Z6660,(R u76 Z2287 76),(R u76 Z2287 76)⟩,(R u121 Z3058 121)⟩,⟨⟨Z632,(R (R Z5429 u29 29) u93 93),Z632,Z632⟩,⟨Z1739,(R (R Z5842 u63 63) u127 127),Z1739,Z1739⟩,⟨Z2486,(R Z6922 u28 28),Z2486,Z2486⟩,Z3413⟩,⟨⟨(R u1 Z817 1),(R (R Z5552 u29 29) u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1860,Z6100,Z1860,Z1860⟩,⟨(R u20 Z2675 20),(R Z7413 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3780⟩⟩,⟨⟨⟨Z291,Z5006,Z291,Z291⟩,⟨(R u20 Z1193 20),Z5668,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2171,(R (R Z6432 u40 40) u104 104),Z2171,Z2171⟩,⟨(R Z2876 u127 127),(R (R Z7823 u40 40) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u90 Z483 90),Z5245,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1585,Z5766,Z1585,Z1585⟩,⟨Z2346,Z6725,Z2346,Z2346⟩,(R Z3123 u122 122)⟩,⟨⟨Z683,(R (R Z5480 u63 63) u127 127),Z683,Z683⟩,⟨Z1759,Z5863,Z1759,Z1759⟩,⟨(R u121 Z2541 121),Z7047,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3503⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R (R (R (R Z5576 u29 29) u63 63) u93 93) u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R Z1897 u5 5),Z6176,(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2698,(R (R Z7524 u28 28) u82 82),Z2698,Z2698⟩,Z3854⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5024,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1234 u84 84),(R (R Z5701 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2222,Z6508,Z2222,Z2222⟩,(R Z2929 u104 104)⟩,⟨⟨(R u76 Z574 76),Z5273,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1640,(R (R Z5785 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u126 Z2384 126),(R Z6802 u82 82),(R u126 Z2384 126),(R u126 Z2384 126)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z719 7),(R (R Z5511 u29 29) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1794,Z5972,Z1794,Z1794⟩,⟨(R (R Z2610 u82 82) u122 122),Z7182,(R (R Z2610 u82 82) u122 122),(R (R Z2610 u82 82) u122 122)⟩,Z3618⟩,⟨⟨(R (R Z1044 u5 5) u29 29),Z5598,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,⟨(R Z1945 u40 40),(R Z6240 u82 82),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨Z2740,(R Z7590 u28 28),Z2740,Z2740⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4970 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,Z5632,Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z6320,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z2803 126),Z7699,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5053 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1364 u28 28),Z5723,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2270,Z6596,Z2270,Z2270⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u76 Z594 76),Z5308,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1703 65),Z5814,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2449,Z6871,Z2449,Z2449⟩,Z3351⟩,⟨⟨(R u76 Z785 76),(R (R Z5539 u29 29) u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1834,(R Z6048 u82 82),Z1834,Z1834⟩,⟨Z2661,Z7326,Z2661,Z2661⟩,Z3713⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4990 u63 63) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u7 Z1149 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2126 121),(R Z6392 u82 82),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2849 u63 63),(R Z7764 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5232 u29 29) u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R (R Z5749 u63 63) u127 127),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2299,(R (R Z6676 u40 40) u104 104),Z2299,Z2299⟩,Z3071⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z5441,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1744,Z5847,Z1744,Z1744⟩,⟨(R Z2502 u104 104),(R Z6936 u28 28),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3427⟩,⟨⟨(R u65 Z851 65),(R (R (R (R Z5558 u29 29) u63 63) u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1867 u104 104),Z6120,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u20 Z2679 20),Z7438,(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3789⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5012,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u20 Z1200 20),Z5674,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2186 u122 122),Z6452,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2900 u64 64),(R (R Z7834 u40 40) u104 104),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z493,Z5254,Z493,Z493⟩,⟨(R (R Z1603 u93 93) u127 127),Z5770,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u62 Z2354 62),(R Z6754 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨Z696,Z5491,Z696,Z696⟩,⟨Z1763,Z5869,Z1763,Z1763⟩,⟨(R u121 Z2548 121),Z7062,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3521⟩,⟨⟨(R Z969 u67 67),(R (R Z5582 u29 29) u93 93),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1902,Z6192,Z1902,Z1902⟩,⟨Z2706,(R (R Z7530 u28 28) u82 82),Z2706,Z2706⟩,Z3861⟩⟩,⟨⟨⟨Z334,Z5029,Z334,Z334⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5705,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2237,Z6524,Z2237,Z2237⟩,(R u57 Z2940 57)⟩,⟨⟨(R u76 Z578 76),Z5279,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1654 u94 94),Z5792,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2391 126),(R Z6819 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z733 71),(R (R Z5515 u29 29) u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1803,Z5988,Z1803,Z1803⟩,⟨Z2620,(R Z7217 u28 28),Z2620,Z2620⟩,Z3644⟩,⟨⟨Z1053,Z5603,Z1053,Z1053⟩,⟨(R Z1971 u104 104),(R Z6256 u28 28),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2766,(R Z7595 u28 28),Z2766,Z2766⟩,Z4926⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26176 ok26176)
