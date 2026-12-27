import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s38858 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309867) (lf 5682263784414951669772) (lf 90117)) (node (lf 53330676293657) (lf 98964502642699) (lf 8781541996272953114686) (lf 53330676293657)) (node (lf 118211393151171) (lf 85770363125788) (lf 118211393151171) (lf 118211393151171)) (node (lf 1585320401457315920) (lf 1008911876090232886) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1138699) (lf 3539285) (lf 8560181039900245147660) (lf 1138699)) (node (lf 130304007577771) (lf 9329164360) (lf 130304007577771) (lf 130304007577771)) (node (lf 121509793800333) (lf 16107044918) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454243913) (lf 9150666026733141884986) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10134659219) (lf 3359103) (lf 8191237156723686408214) (lf 10134659219)) (node (lf 4094074917) (lf 9150287705672744402968) (lf 4094074917) (lf 4094074917)) (node (lf 12544308436063486623812) (lf 7084360466799689891884) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 13577312605488510992432) (lf 1008922871877861460) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 2214797321) (lf 12482723851) (lf 7969786163542802956324) (lf 2214797321)) (node (lf 69823216705591) (lf 8855355973274968883224) (lf 69823216705591) (lf 69823216705591)) (node (lf 66526426865689) (lf 98963160481844) (lf 66526426865689) (lf 66526426865689)) (node (lf 1007675) (lf 7674521149379438624776) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1138823) (lf 3326265) (lf 7231799293808627335180) (lf 1138823)) (node (lf 12013887651) (lf 9329000502) (lf 8560262135479863541828) (lf 12013887651)) (node (lf 57730333745223) (lf 9150539909450900865052) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859747) (lf 1080976068271767606) (lf 1859747) (lf 1859747))) (node (node (lf 7526974222789667537028) (lf 3473761) (lf 7231817312605183361044) (lf 7526974222789667537028)) (node (lf 7449485359) (lf 1008922874092453972) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 12885770304) (lf 7449731143) (lf 7449731143)) (node (lf 61030076604459) (lf 9150593972437638709312) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 83418980840614172431630340) (lf 864774700399067160) (lf 738675003700281370) (lf 83418980840614172431630340)) (node (lf 7986405399) (lf 10201579544) (lf 7986405399) (lf 7986405399)) (node (lf 52232775721031) (lf 94565113970732) (lf 52232775721031) (lf 52232775721031)) (node (lf 1085497268139327664) (lf 1117015860944126048) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10404224882845061103626) (lf 15436177510) (lf 7674728331454972461094) (lf 10404224882845061103626)) (node (lf 4362592305) (lf 1035911485635477528) (lf 4362592305) (lf 4362592305)) (node (lf 1117015867454570708) (lf 864790092957876276) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3514795) (lf 7674584199774221926408) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 3260741) (lf 747674506507845644) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 1116994970222805003) (lf 8781695123058330501190) (lf 10847144912192639614982)) (node (lf 99135754527527676485861384) (lf 11543314476) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1892455) (lf 1080987063388209206) (lf 1892455) (lf 1892455))) (node (node (lf 1433745) (lf 3162479) (lf 8191246162823429537812) (lf 1433745)) (node (lf 16040583343) (lf 123152416636939) (lf 16040583343) (lf 16040583343)) (node (lf 53331750395977) (lf 13691076684) (lf 53331750395977) (lf 53331750395977)) (node (lf 1941709) (lf 117654858416200) (lf 1941709) (lf 1941709))) (node (node (lf 7822122132367603810436) (lf 810733698323546123) (lf 7674638252865355120666) (lf 7822122132367603810436)) (node (lf 1531963) (lf 837753097467379736) (lf 1531963) (lf 1531963)) (node (lf 122610110881943) (lf 918828887084433452) (lf 122610110881943) (lf 122610110881943)) (node (lf 1728691) (lf 855766400424722454) (lf 1728691) (lf 1728691))) (node (node (lf 10478020865789331144716) (lf 864785695783780396) (lf 8560289140584953397286) (lf 10478020865789331144716)) (node (lf 5570617411) (lf 136349911810076) (lf 5570617411) (lf 5570617411)) (node (lf 1810637) (lf 8265096207105371308084) (lf 1810637) (lf 1810637)) (node (lf 3162391) (lf 7305703361494888349704) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1122439) (lf 3342667) (lf 7231889365801174908940) (lf 1122439)) (node (lf 783720904639398026) (lf 1080969471201902603) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124497688531386380) (lf 117659824472116) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 128108608413863) (lf 864793391492759610) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473609) (lf 3252619) (lf 7305658333195195957270) (lf 3288473609)) (node (lf 1080969475564880044) (lf 1117024658312331376) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1080978823360118928) (lf 126458870415456) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 110621361574202983892762670) (lf 9150539935839179931724) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 7895918115861830975622) (lf 1080949681804935196) (lf 882809985133166624) (lf 7895918115861830975622)) (node (lf 4362575931) (lf 837753102030815256) (lf 4362575931) (lf 4362575931)) (node (lf 1777753) (lf 9150593961442522431532) (lf 1777753) (lf 1777753)) (node (lf 16712130791) (lf 7453115184498247565320) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228112411) (lf 837768496066019380) (lf 8560289142783976652842) (lf 4228112411)) (node (lf 117111747289283) (lf 7822230220953321111580) (lf 117111747289283) (lf 117111747289283)) (node (lf 12913153249393488019486) (lf 9150666023434607001652) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3522845) (lf 7969885227341442498568) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 6272559594774731063308) (lf 155659)) (node (lf 1335331) (lf 105557411676171) (lf 8560226103384309628990) (lf 1335331)) (node (lf 963883583311200390) (lf 864776895194464284) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 123710025212113) (lf 105561572507702) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 614411) (lf 3473751) (lf 8781587004781436207116) (lf 614411)) (node (lf 130304007577765) (lf 1008918476045942860) (lf 130304007577765) (lf 130304007577765)) (node (lf 8707854109071898132620) (lf 12482838586) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1621357445551800392) (lf 1008911876090298432) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 10403111059) (lf 3473791) (lf 8191246163922941165590) (lf 10403111059)) (node (lf 99517816152213) (lf 10200989720) (lf 99517816152213) (lf 99517816152213)) (node (lf 12544308436063486509076) (lf 8264952087519248678956) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 132507192107185) (lf 1080980466318524500) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 84122774184073) (lf 12886040640) (lf 7969930278730879074340) (lf 84122774184073)) (node (lf 96114251527134608588390430) (lf 8265096191712208519192) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 66526426767385) (lf 7084387492795500675124) (lf 66526426767385) (lf 66526426767385)) (node (lf 1933532) (lf 693629111553441800) (lf 1933532) (lf 1933532)))) (node (node (node (lf 1204363) (lf 3506491) (lf 8781325796003048243212) (lf 1204363)) (node (lf 1315075282931302404) (lf 9060728886) (lf 7969903275824812474438) (lf 1315075282931302404)) (node (lf 57729796874309) (lf 8855446047466539712540) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638225061) (lf 1008922871206674486) (lf 15638225061) (lf 15638225061))) (node (node (lf 253969) (lf 3359079) (lf 8781343814799604269076) (lf 253969)) (node (lf 4228243495) (lf 1117009263874179083) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 13690830920) (lf 14966989007) (lf 14966989007)) (node (lf 109412288167125515646877738) (lf 1080969472141819968) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 99516339626131) (lf 1008889885857349639) (lf 891797393312579610) (lf 99516339626131)) (node (lf 8120623157) (lf 7822194189957278826520) (lf 8120623157) (lf 8120623157)) (node (lf 47834326425623) (lf 7084387488397454164012) (lf 47834326425623) (lf 47834326425623)) (node (lf 974947) (lf 1117019159479009382) (lf 974947) (lf 974947))) (node (node (lf 10537361555) (lf 16107233392) (lf 7674737338654227218470) (lf 10537361555)) (node (lf 4362477601) (lf 98966515908636) (lf 4362477601) (lf 4362477601)) (node (lf 1117015867454554264) (lf 1035926877187407924) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3227913) (lf 7231871349203642138632) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 891789696731185164) (lf 11074084997)) (node (lf 1035923583015338118) (lf 105557948629003) (lf 8560262138778398425162) (lf 1035923583015338118)) (node (lf 12175328513094859710474) (lf 123156845821996) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 65427989127239) (lf 131948912394294) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1695883) (lf 3309935) (lf 8781695095570539806740) (lf 1695883)) (node (lf 11215908654132681342992) (lf 1117015860944044043) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 62127843385361) (lf 117661971955796) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856929895) (lf 123152416637000) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7822230220957885309060) (lf 837755296490422283) (lf 8191246166121964421146) (lf 7822230220957885309060)) (node (lf 94905178124558541550665770) (lf 954846689523843096) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 122609976631495) (lf 94565114118188) (lf 122609976631495) (lf 122609976631495)) (node (lf 958517) (lf 127551201411104) (lf 958517) (lf 958517))) (node (node (lf 121506572181645) (lf 954857688331354156) (lf 7305766430581369323562) (lf 121506572181645)) (node (lf 14161584323) (lf 6862963500321660567580) (lf 14161584323) (lf 14161584323)) (node (lf 15101304989) (lf 954862085505450036) (lf 15101304989) (lf 15101304989)) (node (lf 3293463) (lf 7969849198544423469064) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122313) (lf 3457357) (lf 7969759128750899150860) (lf 1122313)) (node (lf 1417261) (lf 117656804573256) (lf 1417261) (lf 1417261)) (node (lf 121510062301387) (lf 131953475846196) (lf 121510062301387) (lf 121510062301387)) (node (lf 135805726941383) (lf 1116994970222919738) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5436219409) (lf 3449251) (lf 7231916392896497319958) (lf 5436219409)) (node (lf 1080969475564863632) (lf 136348771008632) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 5839167571) (lf 15033417824) (lf 5839167571) (lf 5839167571)) (node (lf 131957436235950) (lf 9150593979034708475980) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1253401) (lf 85770362912779) (lf 999903577189629984) (lf 1253401)) (node (lf 4362575925) (lf 963853888912949272) (lf 4362575925) (lf 4362575925)) (node (lf 48934106603545) (lf 1080958476085968940) (lf 48934106603545) (lf 48934106603545)) (node (lf 2039929) (lf 5682263782215928414216) (lf 2039929) (lf 2039929))) (node (node (lf 6375858207) (lf 918833285130780683) (lf 7969849220534656024624) (lf 6375858207)) (node (lf 117111747289221) (lf 9150395794262824747036) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101321431) (lf 102259413696566) (lf 15101321431) (lf 15101321431)) (node (lf 3293473) (lf 7674755336560062316552) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 548883) (lf 3309873) (lf 7305577262904345001996) (lf 548883)) (node (lf 2886000675) (lf 112159514787894) (lf 8781695118660283990078) (lf 2886000675)) (node (lf 8486466157489704943750) (lf 9150449837458353291292) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709958095064) (lf 126450682888246) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 1663115) (lf 3162463) (lf 8781695091172493295628) (lf 1663115)) (node (lf 1062946280693907620) (lf 1117004865827602443) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 5436465227) (lf 136351925076026) (lf 5436465227) (lf 5436465227)) (node (lf 16712016103) (lf 7896161332227578953792) (lf 16712016103) (lf 16712016103))) (node (node (lf 14161240211) (lf 702645106632753163) (lf 7969930271034297679894) (lf 14161240211)) (node (lf 12148048020) (lf 112160387203096) (lf 12148048020) (lf 12148048020)) (node (lf 119311307415701) (lf 9150395803058917769260) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507057856721) (lf 9150593984532266614870) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 84122707067016) (lf 13690830859) (lf 7231979452087373643814) (lf 84122707067016)) (node (lf 864796144299262110) (lf 8265105198911463276568) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 119311441764505) (lf 864790089333997620) (lf 119311441764505) (lf 119311441764505)) (node (lf 14093884496544902398014) (lf 882780298318970888) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1597587) (lf 3309887) (lf 6272586616372495335436) (lf 1597587)) (node (lf 99517413499013) (lf 864793392365174842) (lf 8191291226307494019142) (lf 99517413499013)) (node (lf 57729259970569) (lf 1035913684658733084) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709669) (lf 1117009263874179126) (lf 15906709669) (lf 15906709669))) (node (node (lf 385031) (lf 3309929) (lf 882786895388737556) (lf 385031)) (node (lf 11879702695) (lf 1008923973604081750) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 15435874376) (lf 16040714443) (lf 16040714443)) (node (lf 7315742797) (lf 1117004865827602504) (lf 7315742797) (lf 7315742797))) (node (node (lf 117108525703317) (lf 1080947482513244184) (lf 7010510430214329516058) (lf 117108525703317)) (node (lf 4362510361) (lf 9150359763266782461976) (lf 4362510361) (lf 4362510361)) (node (lf 103367511432038939215151126) (lf 837764097147093036) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 811059) (lf 131949851967594) (lf 811059) (lf 811059))) (node (node (lf 6862900449933387776138) (lf 16643981323) (lf 8781541983078813581350) (lf 6862900449933387776138)) (node (lf 1581246) (lf 10469572636) (lf 1581246) (lf 1581246)) (node (lf 14161633435) (lf 98964502806580) (lf 14161633435) (lf 14161633435)) (node (lf 3244301) (lf 7969741112153366380552) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221601413) (lf 3408201) (lf 1044912086343483404) (lf 13221601413)) (node (lf 1400875) (lf 954868683447631936) (lf 8781623070961850581072) (lf 1400875)) (node (lf 927853687049044106) (lf 136350985551916) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 65427854647335) (lf 131949851967542) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1433759) (lf 3441009) (lf 855766396733489174) (lf 1433759)) (node (lf 106114751783085) (lf 126452897923174) (lf 106114751783085) (lf 106114751783085)) (node (lf 101553901350691461298454544) (lf 131955623329876) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 62129856897071) (lf 126452293746760) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84022336846697872777953286) (lf 85766739034123) (lf 882796790993436704) (lf 84022336846697872777953286)) (node (lf 105015911276715) (lf 83569997692952) (lf 105015911276715) (lf 105015911276715)) (node (lf 135804653068439) (lf 7822338316140471222316) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121147479) (lf 1071953476190060592) (lf 8121147479) (lf 8121147479))) (node (node (lf 990878240020267148) (lf 94567328989228) (lf 8191210146121038413866) (lf 990878240020267148)) (node (lf 15235342531) (lf 8486276978811053899804) (lf 15235342531) (lf 15235342531)) (node (lf 1826911) (lf 8486511179185817124916) (lf 1826911) (lf 1826911)) (node (lf 3244315) (lf 7453367386077380771848) (lf 3244315) (lf 3244315)))) (node (node (node (lf 9740205143286557491204) (lf 3244369) (lf 7305766414088694906892) (lf 9740205143286557491204)) (node (lf 24741897609229) (lf 126453166161992) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886871749) (lf 12885426230) (lf 130305886871749) (lf 130305886871749)) (node (lf 9076870068535266394310) (lf 954865384040333370) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11879456905) (lf 3219847) (lf 7969849206241004863510) (lf 11879456905)) (node (lf 3959873587) (lf 6862891440528599253016) (lf 3959873587) (lf 3959873587)) (node (lf 14295916691) (lf 15436071014) (lf 14295916691) (lf 14295916691)) (node (lf 131407076245678) (lf 112158642618444) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 2214797335) (lf 12080021511) (lf 999907975236206624) (lf 2214797335)) (node (lf 4094074909) (lf 1080947480969412632) (lf 4094074909) (lf 4094074909)) (node (lf 66526426882121) (lf 1116987274044571692) (lf 66526426882121) (lf 66526426882121)) (node (lf 136905775456473) (lf 7969660047360073564168) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12819095703) (lf 98963160465419) (lf 7674728344649111994430) (lf 12819095703)) (node (lf 1630279) (lf 85766739247132) (lf 1630279) (lf 1630279)) (node (lf 14967038159) (lf 1035930175722176566) (lf 14967038159) (lf 14967038159)) (node (lf 3211559) (lf 8560226073697495678984) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3178809) (lf 8191020978444014092300) (lf 1138821)) (node (lf 15235063971) (lf 123154362794038) (lf 8781541999571487998020) (lf 15235063971)) (node (lf 40136939708425) (lf 1116978477548503068) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859683) (lf 8456306742) (lf 1859683) (lf 1859683))) (node (node (lf 95118293082253) (lf 3342687) (lf 8191029990041315360788) (lf 95118293082253)) (node (lf 1433647) (lf 963886877550231636) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 116561118134336) (lf 5302214727) (lf 5302214727)) (node (lf 61030211084387) (lf 954868682575216704) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 46731190542357) (lf 10201686040) (lf 8191327228716233981974) (lf 46731190542357)) (node (lf 4228309031) (lf 126454038577176) (lf 4228309031) (lf 4228309031)) (node (lf 972894631594852500) (lf 94562832269356) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1085498367919587536) (lf 1117010363385987158) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 118757524684936) (lf 15033491552) (lf 8191210143922015158310) (lf 118757524684936)) (node (lf 105565935485086) (lf 8486511163792654336024) (lf 105565935485086) (lf 105565935485086)) (node (lf 136904298930389) (lf 8265006135112823734324) (lf 136904298930389) (lf 136904298930389)) (node (lf 3252619) (lf 999873890375434248) (lf 3252619) (lf 3252619)))) (node (node (node (lf 872488965) (lf 3522881) (lf 7453178237092054122508) (lf 872488965)) (node (lf 810742502000967812) (lf 1008908580441292858) (lf 8560262136579375169606) (lf 810742502000967812)) (node (lf 57730333745161) (lf 98967589650476) (lf 57730333745161) (lf 57730333745161)) (node (lf 129757943185572) (lf 1080981565829988406) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 81605370723245044590002182) (lf 3441003) (lf 972858889278324756) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 1117010364392734806) (lf 12819226795) (lf 12819226795)) (node (lf 8781650092566125297862) (lf 1032264) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315497005) (lf 116555346772040) (lf 7315497005) (lf 7315497005))) (node (node (lf 99516339626117) (lf 83571339624459) (lf 7453250302382673575962) (lf 99516339626117)) (node (lf 1405158271735988248) (lf 7527082313574408159256) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 119311441748167) (lf 8486367059599694495788) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023635) (lf 666609718919331852) (lf 2023635) (lf 2023635))) (node (node (lf 15944730714125) (lf 810742500255236140) (lf 8560226090190170095654) (lf 15944730714125)) (node (lf 4765294659) (lf 123155772080156) (lf 4765294659) (lf 4765294659)) (node (lf 120960373571738) (lf 918833287144243252) (lf 120960373571738) (lf 120960373571738)) (node (lf 3260687) (lf 7231889363602151653384) (lf 3260687) (lf 3260687)))) (node (node (node (lf 73735) (lf 3195211) (lf 8191102043237306908684) (lf 73735)) (node (lf 90068884532267569981440010) (lf 1008911878976176192) (lf 8781695132953935151192) (lf 90068884532267569981440010)) (node (lf 42336231399437) (lf 105565196386356) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608643271) (lf 7896071256936496496698) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1187857) (lf 3359091) (lf 972859988789952534) (lf 1187857)) (node (lf 132504104607917) (lf 136348770959466) (lf 132504104607917) (lf 132504104607917)) (node (lf 132505178579089) (lf 126458199326806) (lf 132505178579089) (lf 132505178579089)) (node (lf 69826438291535) (lf 1117024657037197384) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 84023517546408279781031942) (lf 963856087935844363) (lf 909820588183601184) (lf 84023517546408279781031942)) (node (lf 104466155454618) (lf 7084387477402337886232) (lf 104466155454618) (lf 104466155454618)) (node (lf 9076798002144061571222) (lf 918828890439909420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523800631) (lf 5682227753418909384712) (lf 8523800631) (lf 8523800631))) (node (node (lf 2214846487) (lf 94566456066059) (lf 8781541985277836836906) (lf 2214846487)) (node (lf 46734412161093) (lf 810733698457960476) (lf 46734412161093) (lf 46734412161093)) (node (lf 69825498701903) (lf 9150620987438333214772) (lf 69825498701903) (lf 69825498701903)) (node (lf 3391773) (lf 8560172030501967134728) (lf 3391773) (lf 3391773)))) (node (node (node (lf 684626317392527492) (lf 3391829) (lf 7674728317161321299980) (lf 684626317392527492)) (node (lf 90673421238057828838834188) (lf 136348502523976) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 130306155323589) (lf 14362001462) (lf 130306155323589) (lf 130306155323589)) (node (lf 9076870068535266164902) (lf 1035930177333149754) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3441021) (lf 7305793441184017317910) (lf 1204243)) (node (lf 12550824099) (lf 7895909108658213191704) (lf 12550824099) (lf 12550824099)) (node (lf 1728707) (lf 136355548954736) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 8486466160781729382484) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 5972893719) (lf 1105974) (lf 1044949469739221024) (lf 5972893719)) (node (lf 35738356244511) (lf 7896125281440327368728) (lf 35738356244511) (lf 35738356244511)) (node (lf 66526963769429) (lf 954862082686631988) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905708339416) (lf 6493929528659879837704) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 53328528777241) (lf 1116991672695062580) (lf 8781532989073698357310) (lf 53328528777241)) (node (lf 98531217785703672605851654) (lf 1035913683047727132) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332690018385) (lf 105557948629046) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326247) (lf 8781623031379431981064) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3375405) (lf 666609712812425228) (lf 155653)) (node (lf 87045020344130017658339344) (lf 98965375664180) (lf 7969903271426765963326) (lf 87045020344130017658339344)) (node (lf 127007486173379) (lf 7084387479601361141788) (lf 127007486173379) (lf 127007486173379)) (node (lf 1585320401457315872) (lf 1035933474257109046) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 106507) (lf 3359063) (lf 8781541968785162420236) (lf 106507)) (node (lf 130303739125925) (lf 954875276826345483) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132676) (lf 16643981366) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 66527500755017) (lf 1116994970625966138) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10403094675) (lf 3383707) (lf 8781532967083465801750) (lf 10403094675)) (node (lf 4094074901) (lf 702645113209454616) (lf 4094074901) (lf 4094074901)) (node (lf 12544308436063486623764) (lf 810742495758942252) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 13577312605488510795824) (lf 9150593983432754987092) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 48930482233353) (lf 12483387450) (lf 7969849213937586257956) (lf 48930482233353)) (node (lf 69823216672815) (lf 9150503878454858579992) (lf 69823216672815) (lf 69823216672815)) (node (lf 66526963769417) (lf 1080962874132054068) (lf 66526963769417) (lf 66526963769417)) (node (lf 892989) (lf 7969669054559328321544) (lf 892989) (lf 892989)))) (node (node (node (lf 1204359) (lf 3359035) (lf 7453160222693544607756) (lf 1204359)) (node (lf 15235113123) (lf 131948911968267) (lf 8781623064364780814404) (lf 15235113123)) (node (lf 48933166964745) (lf 954848891365916700) (lf 48933166964745) (lf 48933166964745)) (node (lf 15504007363) (lf 1117004865827602486) (lf 15504007363) (lf 15504007363))) (node (node (lf 7527046280383705464964) (lf 3490145) (lf 7305604288900155785236) (lf 7527046280383705464964)) (node (lf 3154468903) (lf 116555346771979) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 131954281152576) (lf 7449862223) (lf 7449862223)) (node (lf 109412288176133265261609034) (lf 1008911878103760960) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 86321931657363) (lf 83571943997464) (lf 765696601867157530) (lf 86321931657363)) (node (lf 34638307581975) (lf 774702702415675416) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 1080958476085542956) (lf 52232775720983) (lf 52232775720983)) (node (lf 974965) (lf 9150666047623862812768) (lf 974965) (lf 974965))) (node (node (lf 87421711769747) (lf 868363) (lf 7969876236634862157862) (lf 87421711769747)) (node (lf 4362592289) (lf 9150666008041444212760) (lf 4362592289) (lf 4362592289)) (node (lf 1008925627905638552) (lf 918833285130944564) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3383707) (lf 7969732104954111623176) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 765688905285763084) (lf 4630683653)) (node (lf 10847144912193109417990) (lf 102263037575179) (lf 7969930299621600002122) (lf 10847144912193109417990)) (node (lf 1663051) (lf 112161729380396) (lf 1663051) (lf 1663051)) (node (lf 57731273482311) (lf 1117015860944044086) (lf 57731273482311) (lf 57731273482311))) (node (node (lf 1695889) (lf 3244399) (lf 7674755343157132083220) (lf 1695889)) (node (lf 8781505959783715651750) (lf 123154631311456) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 62127843418185) (lf 131955086458956) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941677) (lf 1117010363385823304) (lf 1941677) (lf 1941677))) (node (node (lf 7822230220957885309074) (lf 810733704162213916) (lf 7453340374375221149722) (lf 7822230220957885309074)) (node (lf 33539064422427) (lf 864774695634255896) (lf 33539064422427) (lf 33539064422427)) (node (lf 135804250415303) (lf 954857684640268332) (lf 135804250415303) (lf 135804250415303)) (node (lf 135255098540210) (lf 855766400827375638) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 10478020867438799912972) (lf 94562832187403) (lf 8781650069469870669862) (lf 10478020867438799912972)) (node (lf 6644359235) (lf 10470015004) (lf 6644359235) (lf 6644359235)) (node (lf 1810589) (lf 8486457135990288580660) (lf 1810589) (lf 1810589)) (node (lf 3211543) (lf 7231979435594699227144) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1237127) (lf 3375437) (lf 7305676342096147333132) (lf 1237127)) (node (lf 837765199746654346) (lf 105561572507659) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12249124496039062568972) (lf 123157382692916) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 131407143526599) (lf 918836583665827898) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957257) (lf 3375481) (lf 7969741119849947774998) (lf 5435957257)) (node (lf 1080961229026328720) (lf 131949851967499) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 8855446076609906966672) (lf 15033253984) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192058063) (lf 954875279644983372) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 963853893275631750) (lf 1116978478555529244) (lf 891817184522125344) (lf 963853893275631750)) (node (lf 4094124085) (lf 864774699795087384) (lf 4094124085) (lf 4094124085)) (node (lf 53332287348821) (lf 1035922479409578028) (lf 53332287348821) (lf 53332287348821)) (node (lf 16712130775) (lf 7674476113383164837896) (lf 16712130775) (lf 16712130775))) (node (node (lf 6375596059) (lf 864790088797028363) (lf 8781695107665167712298) (lf 6375596059)) (node (lf 13758931139) (lf 8486313007608072929308) (lf 13758931139) (lf 13758931139)) (node (lf 12913288357932668928030) (lf 1080962875072053300) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3178785) (lf 8191246156226359771144) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3211569) (lf 6493920523659648335884) (lf 286731)) (node (lf 2617548835) (lf 105562444922934) (lf 8191327250706466537534) (lf 2617548835)) (node (lf 1035941177349128326) (lf 7822284264148849655836) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 123710025179345) (lf 116553870278710) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1155211) (lf 3490135) (lf 8191327223218675843084) (lf 1155211)) (node (lf 130304007577741) (lf 112157300195339) (lf 130304007577741) (lf 130304007577741)) (node (lf 8707854107422429315212) (lf 116560715481146) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13282196226605860044872) (lf 1116998268757803072) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 12013723795) (lf 3506559) (lf 8560181045397803286550) (lf 12013723795)) (node (lf 12148162724) (lf 102264782405656) (lf 12148162724) (lf 12148162724)) (node (lf 119311307530389) (lf 8486313016404165951532) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507192074449) (lf 1117009263874359380) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119307280507029) (lf 1105992) (lf 7305676356389798494246) (lf 119307280507029)) (node (lf 96114251522628260181950494) (lf 8486457120597125791768) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 103972048137830297584074776) (lf 837768491569725492) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 69826438225983) (lf 6272586614173472079880) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1335435) (lf 3522875) (lf 693631310576697356) (lf 1335435)) (node (lf 99517413499043) (lf 8456159243) (lf 8191264204709729747014) (lf 99517413499043)) (node (lf 44535120437257) (lf 9150593952646429409308) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906660517) (lf 1035944469373550646) (lf 15906660517) (lf 15906660517))) (node (node (lf 385041) (lf 3424615) (lf 738671705165398036) (lf 385041)) (node (lf 7449468967) (lf 116556688949259) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 14227767368) (lf 16040730831) (lf 16040730831)) (node (lf 109412288176132714901618730) (lf 1116998269160849472) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 117110136283283) (lf 1008889888475185176) (lf 909811792090497050) (lf 117110136283283)) (node (lf 4362526745) (lf 7895981166252251250712) (lf 4362526745) (lf 4362526745)) (node (lf 52232641372183) (lf 837764093523214380) (lf 52232641372183) (lf 52232641372183)) (node (lf 974931) (lf 9150666050922397696102) (lf 974931) (lf 974931))) (node (node (lf 12550643867) (lf 16107044875) (lf 7969885243834116915238) (lf 12550643867)) (node (lf 11806208975238779502624) (lf 10469425180) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 14967087307) (lf 98963160629300) (lf 14967087307) (lf 14967087307)) (node (lf 3260681) (lf 7305658325498614562824) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 909804095509102604) (lf 13221568645)) (node (lf 126455045701766) (lf 918839882200645643) (lf 8560289160376162697290) (lf 126455045701766)) (node (lf 12175328513094792527882) (lf 126455380754476) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 57731273252903) (lf 136347495776310) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1302663) (lf 3342703) (lf 693636808134836246) (lf 1302663)) (node (lf 11216124826914795126800) (lf 1117015862219309152) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 101553310987325458780586000) (lf 123159530176596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 69826572574827) (lf 1117015860944044104) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1237015) (lf 837755301926486044) (lf 7674755346455666966554) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 963853888912801816) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 118211661586583) (lf 1080958476085690412) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 855775196517744678) (lf 2023543) (lf 2023543))) (node (node (lf 86321998758028) (lf 1008900880973791243) (lf 7453340383171314171946) (lf 86321998758028)) (node (lf 15235326147) (lf 7084324429206577840156) (lf 15235326147) (lf 15235326147)) (node (lf 14832804045) (lf 8486466143189543338036) (lf 14832804045) (lf 14832804045)) (node (lf 3326231) (lf 8560145008904202862600) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9739988966106397196292) (lf 3490125) (lf 8560054939110678544396) (lf 9739988966106397196292)) (node (lf 26941055131685) (lf 123154362794056) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323595) (lf 136351522422836) (lf 130306155323595) (lf 130306155323595)) (node (lf 135805726941351) (lf 102263037689914) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9731940489) (lf 3473785) (lf 7305703369191469744150) (lf 9731940489)) (node (lf 1466419) (lf 85772107743256) (lf 1466419) (lf 1466419)) (node (lf 14430150867) (lf 15435907174) (lf 14430150867) (lf 14430150867)) (node (lf 1080995317645164718) (lf 9150621000632472748108) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 18143619768341) (lf 85771236130844) (lf 1071961172301299744) (lf 18143619768341)) (node (lf 4362575917) (lf 1008889885857742872) (lf 4362575917) (lf 4362575917)) (node (lf 53332287348809) (lf 1116987273641803820) (lf 53332287348809) (lf 53332287348809)) (node (lf 8121147497) (lf 666607513789169672) (lf 8121147497) (lf 8121147497))) (node (node (lf 10671579287) (lf 954862082686615563) (lf 8191210149419573297200) (lf 10671579287)) (node (lf 13758931077) (lf 810733703289798684) (lf 13758931077) (lf 13758931077)) (node (lf 15101321423) (lf 954865381221548086) (lf 15101321423) (lf 15101321423)) (node (lf 3195173) (lf 8560199052099731406856) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548899) (lf 3326257) (lf 7453151215494289850380) (lf 548899)) (node (lf 11208532131) (lf 116557292929078) (lf 7674737355146901635140) (lf 11208532131)) (node (lf 44535120453701) (lf 864776898818342940) (lf 44535120453701) (lf 44535120453701)) (node (lf 123709958095056) (lf 7114129462) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1155085) (lf 3244383) (lf 675621310113693716) (lf 1155085)) (node (lf 1062946280693907596) (lf 1117004867103031372) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5436465223) (lf 12483280954) (lf 5436465223) (lf 5436465223)) (node (lf 136905372803303) (lf 8265096213702441074752) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7748434236364146507923) (lf 702645114081869848) (lf 8191291199919214952470) (lf 7748434236364146507923)) (node (lf 4228309043) (lf 116558433779736) (lf 4228309043) (lf 4228309043)) (node (lf 121510330671253) (lf 810742499382820908) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507057856689) (lf 1008923972731666518) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 972861642219094152) (lf 14228185172) (lf 7305766428382346068006) (lf 972861642219094152)) (node (lf 105565935583406) (lf 8486466127796380549144) (lf 105565935583406) (lf 105565935583406)) (node (lf 136904298930391) (lf 7527136372163099492404) (lf 136904298930391) (lf 136904298930391)) (node (lf 14093884496544365527102) (lf 891787497707929608) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597603) (lf 3350935) (lf 7010456379322219577356) (lf 1597603)) (node (lf 12148121765) (lf 918836583665713163) (lf 8560226107782356140102) (lf 12148121765)) (node (lf 57730333810761) (lf 1116978477548781596) (lf 57730333810761) (lf 57730333810761)) (node (lf 15637979301) (lf 116556688949302) (lf 15637979301) (lf 15637979301))) (node (node (lf 385055) (lf 3342697) (lf 891794094777696276) (lf 385055)) (node (lf 12819243183) (lf 1035945571099918422) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 868424) (lf 14966972615) (lf 14966972615)) (node (lf 7315742765) (lf 963886874261880904) (lf 7315742765) (lf 7315742765))) (node (node (lf 99516071190661) (lf 1080947480969019403) (lf 7674593216869081333786) (lf 99516071190661)) (node (lf 8120705077) (lf 774702707247513624) (lf 8120705077) (lf 8120705077)) (node (lf 103367511405016791359471638) (lf 864785691287486508) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 679987) (lf 136347898544234) (lf 679987) (lf 679987))) (node (node (lf 1286173) (lf 16644137080) (lf 8560199068592405823526) (lf 1286173)) (node (lf 12953567408) (lf 112160655638556) (lf 12953567408) (lf 12953567408)) (node (lf 122060556353738) (lf 7822338320538517733428) (lf 122060556353738) (lf 122060556353738)) (node (lf 3162383) (lf 8191102041038283653128) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074183301) (lf 3424585) (lf 7969732107153134878732) (lf 11074183301)) (node (lf 58827831877675) (lf 963875879145439243) (lf 8560289163674697580624) (lf 58827831877675)) (node (lf 1679437) (lf 11543756844) (lf 1679437) (lf 1679437)) (node (lf 108203214782563847118798918) (lf 136347898544182) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1695903) (lf 3457393) (lf 882787994900365334) (lf 1695903)) (node (lf 132503030849709) (lf 131948912394251) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595533) (lf 136353669906516) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574767) (lf 131948912394312) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84023517438318590189256710) (lf 918820090991050763) (lf 891803990382395424) (lf 84023517438318590189256710)) (node (lf 105015911276699) (lf 1080947480969265176) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804116066455) (lf 918828889097732140) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147447) (lf 909831586185822270) (lf 8121147447) (lf 8121147447))) (node (node (lf 120956816359564) (lf 1080958476085461003) (lf 8560172049193664806954) (lf 120956816359564)) (node (lf 15235375299) (lf 8855211860285916020764) (lf 15235375299) (lf 15235375299)) (node (lf 53332690001999) (lf 8855446060660679245876) (lf 53332690001999) (lf 53332690001999)) (node (lf 3277083) (lf 7674728314962298044424) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9740205143287027277830) (lf 3293521) (lf 7453340366678639755276) (lf 9740205143287027277830)) (node (lf 26941055082509) (lf 7114129419) (lf 26941055082509) (lf 26941055082509)) (node (lf 112713566560397) (lf 589878) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870068535266394278) (lf 9150548933142830039098) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14026940553) (lf 3375485) (lf 8191210135125922136086) (lf 14026940553)) (node (lf 12550840499) (lf 702645109585575960) (lf 12550840499) (lf 12550840499)) (node (lf 1761491) (lf 16107044970) (lf 1761491) (lf 1761491)) (node (lf 1974385) (lf 9150666036628746534988) (lf 1974385) (lf 1974385))) (node (node (lf 48930482233367) (lf 12080701492) (lf 1044943972181000224) (lf 48930482233367)) (node (lf 4094009373) (lf 1116976278525247512) (lf 4094009373) (lf 4094009373)) (node (lf 48934106505241) (lf 864790088797044788) (lf 48934106505241) (lf 48934106505241)) (node (lf 136905708339416) (lf 675614713043927048) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14966579351) (lf 98965375500340) (lf 7969876249829001691198) (lf 14966579351)) (node (lf 56630687899719) (lf 954848888547098652) (lf 56630687899719) (lf 56630687899719)) (node (lf 14967038111) (lf 102261695397942) (lf 14967038111) (lf 14967038111)) (node (lf 3227943) (lf 8781587002582412951560) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3227961) (lf 8559955859918876213260) (lf 1204357)) (node (lf 11476983971) (lf 123151745204235) (lf 8560199085085080240196) (lf 11476983971)) (node (lf 48933703852103) (lf 9150503880653881835548) (lf 48933703852103) (lf 48933703852103)) (node (lf 7181492323) (lf 1008918473160097846) (lf 7181492323) (lf 7181492323))) (node (node (lf 95118293049477) (lf 3375457) (lf 6051225691885624573972) (lf 95118293049477)) (node (lf 3288719403) (lf 963886874261880843) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 117660629778496) (lf 6375989323) (lf 6375989323)) (node (lf 59930565173291) (lf 8265105220901695832128) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 46732801155093) (lf 810731505138958360) (lf 8781623039076013375510) (lf 46732801155093)) (node (lf 4228309015) (lf 10201415704) (lf 4228309015) (lf 4228309015)) (node (lf 990909030104334484) (lf 918828887084285996) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1085498367919587504) (lf 9150666042126304673878) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 118757524668552) (lf 15033171979) (lf 8560145025396877279270) (lf 118757524668552)) (node (lf 105015844126878) (lf 8855446045267516456984) (lf 105015844126878) (lf 105015844126878)) (node (lf 123709622493337) (lf 8486367063997741006900) (lf 123709622493337) (lf 123709622493337)) (node (lf 3318163) (lf 1044909887320227848) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3547567) (lf 7969687071156861091852) (lf 1409359877)) (node (lf 56628540203047) (lf 102261695397899) (lf 8781623065464292442182) (lf 56628540203047)) (node (lf 99135754527527676485877828) (lf 11543167020) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 127558517031076) (lf 1117010363385823286) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 1187979) (lf 3457387) (lf 1071938082556870676) (lf 1187979)) (node (lf 16040452267) (lf 117656804900950) (lf 16040452267) (lf 16040452267)) (node (lf 1712209) (lf 117661435084876) (lf 1712209) (lf 1712209)) (node (lf 1974509) (lf 1117009263874179144) (lf 1974509) (lf 1974509))) (node (node (lf 117110136348821) (lf 10469212171) (lf 7674611231267590848538) (lf 117110136348821)) (node (lf 1405189058061565976) (lf 8486313005409049673752) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 119311441748119) (lf 8855301941074556616748) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023603) (lf 76973665943564) (lf 2023603) (lf 2023603))) (node (node (lf 18143888187405) (lf 837764092583575563) (lf 8781587019075087368230) (lf 18143888187405)) (node (lf 5033730115) (lf 126454307012636) (lf 5033730115) (lf 5033730115)) (node (lf 122059885199514) (lf 8855355988668131672116) (lf 122059885199514) (lf 122059885199514)) (node (lf 3293455) (lf 7674611221371986198536) (lf 3293455) (lf 3293455)))) (node (node (node (lf 188423) (lf 3244363) (lf 8560036924712169029644) (lf 188423)) (node (lf 102816082665643) (lf 1035933476472012864) (lf 8781695136252470034526) (lf 102816082665643)) (node (lf 59928551710733) (lf 12080185396) (lf 59928551710733) (lf 59928551710733)) (node (lf 131407277777095) (lf 8265006138411358617658) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1140957193) (lf 3424627) (lf 1044917583901622294) (lf 1140957193)) (node (lf 132503030833297) (lf 8456585227) (lf 132503030833297) (lf 132503030833297)) (node (lf 132506252353681) (lf 131955757547606) (lf 132506252353681) (lf 132506252353681)) (node (lf 110620845065368920025317422) (lf 136347898544200) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118207768879251) (lf 1008892084880637963) (lf 855780690384781344) (lf 118207768879251)) (node (lf 104466155389082) (lf 837753098406936600) (lf 104466155389082) (lf 104466155389082)) (node (lf 9076770979996205891734) (lf 8486457131592242069548) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986798679) (lf 630578716770140168) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228128799) (lf 94567329153068) (lf 7969930282029413957674) (lf 4228128799)) (node (lf 46734143692805) (lf 7084360458003596869660) (lf 46734143692805) (lf 46734143692805)) (node (lf 69825498701855) (lf 1035926878798266420) (lf 69825498701855) (lf 69825498701855)) (node (lf 3440925) (lf 8781532959386884407304) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79174032212100) (lf 3424597) (lf 8560172032700990390284) (lf 79174032212100)) (node (lf 90673421238059478307602444) (lf 136348770959432) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724033677) (lf 15033172022) (lf 114912724033677) (lf 114912724033677)) (node (lf 9076870067985174806694) (lf 1080966172667363386) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1543675923) (lf 3473789) (lf 7453367393773962166294) (lf 1543675923)) (node (lf 12550824083) (lf 8486204919017992585240) (lf 12550824083) (lf 12550824083)) (node (lf 1728659) (lf 16107159664) (lf 1728659) (lf 1728659)) (node (lf 62129722695761) (lf 963886875604074580) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2214797333) (lf 442379) (lf 999917870841004064) (lf 2214797333)) (node (lf 69823350956091) (lf 8265060162915189489688) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332287332377) (lf 963869282075590708) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712007896) (lf 7010438362724686807048) (lf 16712007896) (lf 16712007896))) (node (node (lf 53328528777233) (lf 1116991671687872523) (lf 7674737351848366751806) (lf 53328528777233)) (node (lf 98531217821732469624815622) (lf 85769020948508) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332690018337) (lf 918839882200645686) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162411) (lf 8560289124092278980616) (lf 3162411) (lf 3162411)))))) (node (node (node (node (node (lf 286725) (lf 3457325) (lf 6051198665889813790732) (lf 286725)) (node (lf 87046200935750735069642768) (lf 102258474139659) (lf 7969930293024530235454) (lf 87046200935750735069642768)) (node (lf 127008023044291) (lf 7822257242551085383708) (lf 127008023044291) (lf 127008023044291)) (node (lf 1585320401457250336) (lf 1080969471201902646) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 221195) (lf 3408215) (lf 7969930265536739541004) (lf 221195)) (node (lf 130303739125901) (lf 963882476215304203) (lf 130303739125901) (lf 130303739125901)) (node (lf 8117504253868195217548) (lf 1032246) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528037642313) (lf 954868679756546112) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013707411) (lf 3408255) (lf 7674737329858134196246) (lf 12013707411)) (node (lf 3557072917) (lf 94568200896536) (lf 3557072917) (lf 3557072917)) (node (lf 102762974708232082422267924) (lf 7527082324569524437036) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312604388730732592) (lf 1008922873220038740) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 5972959257) (lf 12886007872) (lf 7674737337554715590692) (lf 5972959257)) (node (lf 96111964126363120197550110) (lf 918817895323631640) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287234073) (lf 1116991671687888948) (lf 53332287234073) (lf 53332287234073)) (node (lf 1711434936395595836) (lf 8191029983444245594120) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 1335431) (lf 3391803) (lf 7674521151578461880332) (lf 1335431)) (node (lf 1351717) (lf 136348502523958) (lf 8781695121958818873412) (lf 1351717)) (node (lf 57729259986953) (lf 9150548916650155622428) (lf 57729259986953) (lf 57729259986953)) (node (lf 15504007331) (lf 112158642372662) (lf 15504007331) (lf 15504007331))) (node (node (lf 7527046286980976582794) (lf 3514795) (lf 7453178241490100633620) (lf 7527046286980976582794)) (node (lf 4228243499) (lf 1080980468130512980) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 136352327729216) (lf 14027448523) (lf 14027448523)) (node (lf 109412288176133265261609002) (lf 1035933475868033088) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 99516071190675) (lf 954846689523597323) (lf 855768595756744730) (lf 99516071190675)) (node (lf 4362526773) (lf 774702703623634968) (lf 4362526773) (lf 4362526773)) (node (lf 48934106488855) (lf 1116987273641377836) (lf 48934106488855) (lf 48934106488855)) (node (lf 958563) (lf 1117015861346893920) (lf 958563) (lf 958563))) (node (node (lf 102815008792731) (lf 1138794) (lf 8191237165519779430438) (lf 102815008792731)) (node (lf 35738356162593) (lf 1116976278928293912) (lf 35738356162593) (lf 35738356162593)) (node (lf 1117012018962530456) (lf 954862082686779444) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3178761) (lf 6272640657369000624136) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 855760899175350284) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 102263910547514) (lf 8191291228506517274698) (lf 88859811120685952352403462)) (node (lf 12175202411205714526218) (lf 116559775957036) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 61029942616135) (lf 123153758814262) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302667) (lf 3260783) (lf 8191327227616722354196) (lf 1302667)) (node (lf 1450033) (lf 1080987063388209163) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 136353133035596) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906480301) (lf 117656200593480) (lf 15906480301) (lf 15906480301))) (node (node (lf 7822230218758660702340) (lf 85770967105564) (lf 7674701303260138422298) (lf 7822230218758660702340)) (node (lf 34638576050203) (lf 83567715991576) (lf 34638576050203) (lf 34638576050203)) (node (lf 119311441649815) (lf 1008900880974020652) (lf 119311441649815) (lf 119311441649815)) (node (lf 991349) (lf 114357061681184) (lf 991349) (lf 991349))) (node (node (lf 86322065875085) (lf 94567328710700) (lf 8781695105466144456742) (lf 86322065875085)) (node (lf 13356277955) (lf 6641602571436743295004) (lf 13356277955) (lf 13356277955)) (node (lf 15101305045) (lf 954862084163272756) (lf 15101305045) (lf 15101305045)) (node (lf 3227927) (lf 7305766411889671651336) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1368199) (lf 3391821) (lf 7453250294686092181516) (lf 1368199)) (node (lf 837764100167843978) (lf 105562445430848) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12249124497688531337228) (lf 126455917625396) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 131407143526567) (lf 102261695512634) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288604689) (lf 3408249) (lf 8191102048734865047574) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 136348502573176) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1080987069898670224) (lf 131956428636256) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 132507192058031) (lf 9150548943038434689100) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 963857191877664902) (lf 1116978477548142603) (lf 936853181466918944) (lf 963857191877664902)) (node (lf 4094124077) (lf 918817891968155672) (lf 4094124077) (lf 4094124077)) (node (lf 48934106603593) (lf 8855473077860397006892) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577781975) (lf 8559919828922833928200) (lf 16577781975) (lf 16577781975))) (node (node (lf 4228112407) (lf 864790093830291508) (lf 7231979457584931782704) (lf 4228112407)) (node (lf 14295802051) (lf 810733701947621404) (lf 14295802051) (lf 14295802051)) (node (lf 105785658228184424395685918) (lf 1116991672091082804) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244321) (lf 8560181037701221892104) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 7010429357724455305228) (lf 548875)) (node (lf 2885984291) (lf 9060286518) (lf 8560262132181328658494) (lf 2885984291)) (node (lf 1035945575395639430) (lf 8265006121918684200988) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123709890961617) (lf 117653516124214) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1269899) (lf 3277145) (lf 8560262104693537964044) (lf 1269899)) (node (lf 130303739076749) (lf 112159515033676) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854109071898083468) (lf 123157785346106) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1621361844068098120) (lf 105561572573248) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 14161207443) (lf 3539327) (lf 7674755344256643710998) (lf 14161207443)) (node (lf 12148162708) (lf 105563317338136) (lf 12148162708) (lf 12148162708)) (node (lf 121510599237829) (lf 810742498040643628) (lf 121510599237829) (lf 121510599237829)) (node (lf 132507192074417) (lf 1117009264277127252) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 119307280507017) (lf 1138760) (lf 8560054953404329705510) (lf 119307280507017)) (node (lf 106115691405487) (lf 9150539907251877609496) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709622509781) (lf 8855274923874838855732) (lf 123709622509781) (lf 123709622509781)) (node (lf 14093884496544902529118) (lf 747672307484590088) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597579) (lf 3244351) (lf 6051225687487578062860) (lf 1597579)) (node (lf 11611185315) (lf 9329164342) (lf 8560199086184591867974) (lf 11611185315)) (node (lf 57730333745221) (lf 1008892086894460956) (lf 57730333745221) (lf 57730333745221)) (node (lf 15235326117) (lf 116555346772022) (lf 15235326117) (lf 15235326117))) (node (node (lf 647185) (lf 3457383) (lf 765693303332274196) (lf 647185)) (node (lf 7449600047) (lf 1008923973335646294) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 14362001480) (lf 13893198023) (lf 13893198023)) (node (lf 1941613) (lf 954875276826345544) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657349) (lf 1008889885857349643) (lf 972862187813208090) (lf 86321931657349)) (node (lf 8120705079) (lf 8486276976612030644248) (lf 8120705079) (lf 8120705079)) (node (lf 65426780905495) (lf 8486340038001930223660) (lf 65426780905495) (lf 65426780905495)) (node (lf 974899) (lf 1117019159881777254) (lf 974899) (lf 974899))) (node (node (lf 12550660251) (lf 16107266160) (lf 8191246172719034187814) (lf 12550660251)) (node (lf 12953567408) (lf 102265050841116) (lf 12953567408) (lf 12953567408)) (node (lf 14832722075) (lf 1080962874132201524) (lf 14832722075) (lf 14832722075)) (node (lf 3293449) (lf 7453232278088559411208) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 936825693675978764) (lf 10000375941)) (node (lf 126455515504774) (lf 918839886428602432) (lf 8191327260602071187536) (lf 126455515504774)) (node (lf 13893214411) (lf 11543593004) (lf 13893214411) (lf 13893214411)) (node (lf 56631493189671) (lf 8456585270) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1433735) (lf 3375473) (lf 7010456384819777716246) (lf 1433735)) (node (lf 91882494649641645491191824) (lf 123153758814219) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 101553901283135817486237712) (lf 126458065109076) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856929871) (lf 123153758814280) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 47832447000599) (lf 864776894657298443) (lf 8781650062872800903194) (lf 47832447000599)) (node (lf 94905178124558541550600218) (lf 1008889885857595416) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804653068487) (lf 1116987273641525292) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523817079) (lf 855775196920397862) (lf 8523817079) (lf 8523817079))) (node (node (lf 120956816408724) (lf 1008900883859898412) (lf 7674701312056231444522) (lf 120956816408724)) (node (lf 13624729795) (lf 774704902646890524) (lf 13624729795) (lf 13624729795)) (node (lf 14832803997) (lf 8855401024664405458996) (lf 14832803997) (lf 14832803997)) (node (lf 3162395) (lf 8781505937789120135176) (lf 3162395) (lf 3162395)))) (node (node (node (lf 79791760533807327459983364) (lf 3178833) (lf 8781415867995595816972) (lf 79791760533807327459983364)) (node (lf 33538393350187) (lf 123151745351691) (lf 33538393350187) (lf 33538393350187)) (node (lf 114912724082829) (lf 12080627764) (lf 114912724082829) (lf 114912724082829)) (node (lf 131407143297191) (lf 8855355991966666555450) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11879456909) (lf 3506553) (lf 7231979443291280621590) (lf 11879456909)) (node (lf 3691421747) (lf 6346382606463792283672) (lf 3691421747) (lf 3691421747)) (node (lf 1745107) (lf 131956831289446) (lf 1745107) (lf 1745107)) (node (lf 131957436039342) (lf 1080976068272013388) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1677910037) (lf 11543085067) (lf 891820483057057824) (lf 1677910037)) (node (lf 4362575901) (lf 1035911484024619032) (lf 4362575901) (lf 4362575901)) (node (lf 66526963769431) (lf 94566456573996) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121032793) (lf 7010429355525432049672) (lf 8121032793) (lf 8121032793))) (node (node (lf 12819095707) (lf 963869285364187188) (lf 8781623053369664536624) (lf 12819095707)) (node (lf 14295801989) (lf 837755296490635292) (lf 14295801989) (lf 14295801989)) (node (lf 123710025162959) (lf 963872580610506806) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309861) (lf 7969930263337716285448) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 7674512144379207122956) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 116557561364534) (lf 7969885260326791331908) (lf 11476967587)) (node (lf 48933166964805) (lf 1008892084880998428) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709958062288) (lf 131948912115766) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 42334217805837) (lf 3277151) (lf 7010438369321756573716) (lf 42334217805837)) (node (lf 1062944631225090188) (lf 112158642372619) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6376005711) (lf 12885491776) (lf 6376005711) (lf 6376005711)) (node (lf 16712081641) (lf 8486457142587358347328) (lf 16712081641) (lf 16712081641))) (node (node (lf 1220629) (lf 10201653272) (lf 8560226081394077073430) (lf 1220629)) (node (lf 3691405351) (lf 117657945423896) (lf 3691405351) (lf 3691405351)) (node (lf 990910679573217476) (lf 837764092583657516) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 132507057660081) (lf 1035945569153761366) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 118757524684948) (lf 14227767307) (lf 7674701309857208188966) (lf 118757524684948)) (node (lf 105565935583390) (lf 9150548914451132366872) (lf 105565935583390) (lf 105565935583390)) (node (lf 123709622509721) (lf 7822284277342989189172) (lf 123709622509721) (lf 123709622509721)) (node (lf 3187075) (lf 936823494652723208) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 7231817308207136849932) (lf 7158066364012550996100)) (node (lf 11611185285) (lf 918836587893719098) (lf 8781587036667273412678) (lf 11611185285)) (node (lf 48933703852041) (lf 9150666010240467468316) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906414757) (lf 1008923970718318646) (lf 15906414757) (lf 15906414757))) (node (node (lf 647199) (lf 3359083) (lf 909808493555613716) (lf 647199)) (node (lf 16040468655) (lf 117654858416139) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 16107044936) (lf 16040714439) (lf 16040714439)) (node (lf 7584194637) (lf 1008922871206674504) (lf 7584194637) (lf 7584194637))) (node (node (lf 117108257235077) (lf 1116976279532273688) (lf 8191102050933888303130) (lf 117108257235077)) (node (lf 8120606745) (lf 810731499434704920) (lf 8120606745) (lf 8120606745)) (node (lf 103367511432038389123694614) (lf 7527136367765052981292) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 111830139851395718072385586) (lf 1117024657439916144) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888236565) (lf 1106046) (lf 7969930279830390702118) (lf 18143888236565)) (node (lf 1581232) (lf 116558702215196) (lf 1581232) (lf 1581232)) (node (lf 122060556353690) (lf 8265060178308352278580) (lf 122060556353690) (lf 122060556353690)) (node (lf 3211535) (lf 8560036922513145774088) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221666949) (lf 3457353) (lf 6272640659568023879692) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 1008911876090232839) (lf 8781650092559614853200) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 12080037940) (lf 44535388921925) (lf 44535388921925)) (node (lf 108203214782563847118798886) (lf 864793387868880954) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1695919) (lf 3482023) (lf 891795194289324054) (lf 1695919)) (node (lf 132504104607919) (lf 131950724382826) (lf 132504104607919) (lf 132504104607919)) (node (lf 132506252353743) (lf 14228111444) (lf 132506252353743) (lf 132506252353743)) (node (lf 69826438324327) (lf 136347495776328) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 84023517546404981246148614) (lf 954848888546885643) (lf 1044926379994693664) (lf 84023517546404981246148614)) (node (lf 105015911211163) (lf 1116976278525100056) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002144061571270) (lf 8855355984270085161004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800679) (lf 972891876573773904) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302559) (lf 1080958477897957420) (lf 7969885246033140170794) (lf 1302559)) (node (lf 8338874188302428700867) (lf 9150359765465805717532) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825498701911) (lf 9150593965840568942644) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326235) (lf 7969876220142187741192) (lf 3326235) (lf 3326235)))) (node (node (node (lf 84122371432581) (lf 3342673) (lf 7969849200743446724620) (lf 84122371432581)) (node (lf 90673421238059478307651620) (lf 9329000520) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130305886871693) (lf 13690830902) (lf 130305886871693) (lf 130305886871693)) (node (lf 8781695141208057757862) (lf 963872583295090746) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 14027202705) (lf 3391869) (lf 8560145016600784257046) (lf 14027202705)) (node (lf 12148170915) (lf 7526974227183351070744) (lf 12148170915) (lf 12148170915)) (node (lf 14430134467) (lf 16643981418) (lf 14430134467) (lf 14430134467)) (node (lf 62129856913489) (lf 1117004866230616140) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1677910025) (lf 12080021515) (lf 1044946171204288544) (lf 1677910025)) (node (lf 1564735) (lf 83571340017688) (lf 1564735) (lf 1564735)) (node (lf 66526426882073) (lf 98960878780468) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712122600) (lf 6124994647185017716744) (lf 16712122600) (lf 16712122600))) (node (node (lf 14966841503) (lf 1080962874132037643) (lf 8191237178713918963774) (lf 14966841503)) (node (lf 56630687883331) (lf 963856087936057372) (lf 56630687883331) (lf 56630687883331)) (node (lf 1008928926440472734) (lf 1080966172666970166) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260711) (lf 8191327221019652587528) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1335429) (lf 3277113) (lf 8781316788803793485836) (lf 1335429)) (node (lf 12013854883) (lf 126452897726518) (lf 7969930296323065118788) (lf 12013854883)) (node (lf 57729796874311) (lf 8486457122796149047324) (lf 57729796874311) (lf 57729796874311)) (node (lf 1892579) (lf 1035940071326974006) (lf 1892579) (lf 1892579))) (node (node (lf 112711552966797) (lf 3408225) (lf 6272586620770541846548) (lf 112711552966797)) (node (lf 3288719399) (lf 963886877818667092) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 123158187999296) (lf 7449731147) (lf 7449731147)) (node (lf 59930564976683) (lf 9150548936441364922432) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 46732801187861) (lf 83571943850008) (lf 8560289131788860375062) (lf 46732801187861)) (node (lf 3691307031) (lf 131951596797976) (lf 3691307031) (lf 3691307031)) (node (lf 990910679573102740) (lf 1008900880973873196) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 1085498367919390896) (lf 1117010363788755030) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1269787) (lf 15436144742) (lf 8781505954281794551846) (lf 1269787)) (node (lf 1581121) (lf 9150593950447406153752) (lf 1581121) (lf 1581121)) (node (lf 136903762026649) (lf 8855301945472603127860) (lf 136903762026649) (lf 136903762026649)) (node (lf 3350935) (lf 1071931485487104008) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2483101701) (lf 3195205) (lf 8781343810401557757964) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 102263910383674) (lf 8560289158177139441734) (lf 10846928735012479320070)) (node (lf 99135754527523827993837576) (lf 102266124582956) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 129757540286628) (lf 117656200593462) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 1187975) (lf 3506539) (lf 7010528441314304147476) (lf 1187975)) (node (lf 12819226791) (lf 117656200593419) (lf 12819226791) (lf 12819226791)) (node (lf 53331750412361) (lf 123158993305676) (lf 53331750412361) (lf 53331750412361)) (node (lf 16175177933) (lf 116556688949320) (lf 16175177933) (lf 16175177933))) (node (node (lf 117110136283269) (lf 10470121500) (lf 8191120065332397817882) (lf 117110136283269)) (node (lf 1405189058732671000) (lf 8855247886883911794712) (lf 1405189058732671000) (lf 1405189058732671000)) (node (lf 122610110881991) (lf 9150449846254446313516) (lf 122610110881991) (lf 122610110881991)) (node (lf 1859795) (lf 76974068596748) (lf 1859795) (lf 1859795))) (node (node (lf 10478020867438799962132) (lf 837764098019508268) (lf 8191327237512327004198) (lf 10478020867438799962132)) (node (lf 6644342851) (lf 10469851164) (lf 6644342851) (lf 6644342851)) (node (lf 1843421) (lf 9150503893848021368884) (lf 1843421) (lf 1843421)) (node (lf 3326223) (lf 8560054936911655288840) (lf 3326223) (lf 3326223)))) (node (node (node (lf 319495) (lf 3260747) (lf 6494019602851450667020) (lf 319495)) (node (lf 102815948431523) (lf 105560230330379) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 112162266251316) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407277777063) (lf 8486367067296275890234) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 2214731789) (lf 3473779) (lf 7010510428015306260502) (lf 2214731789)) (node (lf 132504104607889) (lf 9329164394) (lf 132504104607889) (lf 132504104607889)) (node (lf 1080987069898670284) (lf 136353804124246) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 110621361578709332567638062) (lf 8265096220299510841420) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 118208171548823) (lf 85769020735499) (lf 972874282441244704) (lf 118208171548823)) (node (lf 102816283967642) (lf 8486340027006813945880) (lf 102816283967642) (lf 102816283967642)) (node (lf 9076798002144061472918) (lf 9150539918246993887276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986798647) (lf 7231754255613330292744) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375612447) (lf 98965106638900) (lf 8560226092389193351210) (lf 6375612447)) (node (lf 11953832472922519257092) (lf 810733699665920028) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 69825364418639) (lf 1116991671688314932) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473693) (lf 7453376393276635529224) (lf 3473693) (lf 3473693)))) (node (node (node (lf 83572078723204) (lf 3473749) (lf 7674737324360576057356) (lf 83572078723204)) (node (lf 97318390292645) (lf 9060728904) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510062301325) (lf 15435874358) (lf 121510062301325) (lf 121510062301325)) (node (lf 1908841) (lf 1116994970223198266) (lf 1908841) (lf 1908841))) (node (node (lf 1812127763) (lf 3506557) (lf 7674728322658879438870) (lf 1812127763)) (node (lf 837768498751226002) (lf 702645111867277336) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1744981) (lf 16644030584) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 9150548947436481200212) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1677893641) (lf 1138742) (lf 1071975465952673824) (lf 1677893641)) (node (lf 69823350956087) (lf 8486421091800106762264) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526426865737) (lf 1008905279020384308) (lf 66526426865737) (lf 66526426865737)) (node (lf 1040507) (lf 7231799291609604079624) (lf 1040507) (lf 1040507))) (node (node (lf 53330676293661) (lf 1116991672963498036) (lf 7969885257028256448574) (lf 53330676293661)) (node (lf 98531217821735768226848774) (lf 1080949679992520732) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 53332689952801) (lf 954868679756480566) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195179) (lf 8781695088973470040072) (lf 3195179) (lf 3195179)))))) (node (node (node (node (node (lf 548869) (lf 3522861) (lf 6124985642184786214924) (lf 548869)) (node (lf 87046201075363972919787536) (lf 102263909990454) (lf 8191291221909447508030) (lf 87046201075363972919787536)) (node (lf 127008023109831) (lf 9150422815860589019164) (lf 127008023109831) (lf 127008023109831)) (node (lf 1585320401054597152) (lf 1116998268757737526) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 352267) (lf 3424599) (lf 8560226075896518934540) (lf 352267)) (node (lf 97318390243469) (lf 1008918473160097803) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707800064226900869260) (lf 105565599039546) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1621361844068098150) (lf 963875879145504832) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 14161191059) (lf 3441023) (lf 7969885235038023893014) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 98966247473176) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12544308434414017740820) (lf 7822230229749414133804) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 132507192107217) (lf 9150621005030519259220) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 5972893705) (lf 12885426187) (lf 7969885242734605287460) (lf 5972893705)) (node (lf 96114251527134608856891422) (lf 7896161310237346398232) (lf 96114251527134608856891422) (lf 96114251527134608856891422)) (node (lf 66526963769369) (lf 98964502659124) (lf 66526963769369) (lf 66526963769369)) (node (lf 1941725) (lf 8559964864919107715080) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1597575) (lf 3473723) (lf 8559964867118130970636) (lf 1597575)) (node (lf 10773132750418740527108) (lf 136347495350283) (lf 7674755370644922777670) (lf 10773132750418740527108)) (node (lf 48933703852101) (lf 8486511165991677591580) (lf 48933703852101) (lf 48933703852101)) (node (lf 15638225093) (lf 963886874261880886) (lf 15638225093) (lf 15638225093))) (node (node (lf 7527046286980775231620) (lf 3539297) (lf 7969687075554907602964) (lf 7527046286980775231620)) (node (lf 7449468971) (lf 1117009264881107028) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 12885934144) (lf 14027448519) (lf 14027448519)) (node (lf 109412288176133265261412394) (lf 9150666030031676768320) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 117108257235091) (lf 963853892201398296) (lf 882790193923620890) (lf 117108257235091)) (node (lf 3691421721) (lf 7527046284777389129752) (lf 3691421721) (lf 3691421721)) (node (lf 52232641470535) (lf 94566456148012) (lf 52232641470535) (lf 52232641470535)) (node (lf 958547) (lf 1080990361923174502) (lf 958547) (lf 958547))) (node (node (lf 10671595675) (lf 16107044871) (lf 7453376409769309945894) (lf 10671595675)) (node (lf 4362575905) (lf 94568469331996) (lf 4362575905) (lf 4362575905)) (node (lf 1117015867454570648) (lf 1008905279020531764) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3211529) (lf 7010510420318724866056) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 882782497342226444) (lf 10000343173)) (node (lf 95668720124038) (lf 105562176553024) (lf 8560226109981379395658) (lf 95668720124038)) (node (lf 99740291179273090748661770) (lf 117659287601196) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61029942616103) (lf 126452293746742) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433739) (lf 3285391) (lf 8560262109091584475156) (lf 1433739)) (node (lf 62126769446957) (lf 1117015861950873696) (lf 62126769446957) (lf 62126769446957)) (node (lf 62128917192777) (lf 13691240524) (lf 62128917192777) (lf 62128917192777)) (node (lf 1957999) (lf 1035951066443415624) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957683957892) (lf 85771235541020) (lf 7969849208440028119066) (lf 7822230220957683957892)) (node (lf 32439015923739) (lf 918817891968008216) (lf 32439015923739) (lf 32439015923739)) (node (lf 135804250415255) (lf 1035922479140896812) (lf 135804250415255) (lf 135804250415255)) (node (lf 958549) (lf 122053643190304) (lf 958549) (lf 958549))) (node (node (lf 121506572230797) (lf 918828887084204043) (lf 7969786166841337839658) (lf 121506572230797)) (node (lf 13624713411) (lf 774704901438930972) (lf 13624713411) (lf 13624713411)) (node (lf 15101305037) (lf 9150539922645040398388) (lf 15101305037) (lf 15101305037)) (node (lf 3277079) (lf 7674701293364533772296) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1630343) (lf 3440973) (lf 7674611223571009454092) (lf 1630343)) (node (lf 837765199679471754) (lf 112155286896651) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 114912724082885) (lf 12080463924) (lf 114912724082885) (lf 114912724082885)) (node (lf 127008828350631) (lf 1080966172667084858) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5436088337) (lf 3424633) (lf 8560036930209727168534) (lf 5436088337)) (node (lf 1080969475564880016) (lf 136347898544139) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1080987069898653840) (lf 136354475212896) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 131957436235982) (lf 8855446073854818779212) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 963857191810515078) (lf 1116978478823964700) (lf 972881979022753824) (lf 963857191810515078)) (node (lf 4094124061) (lf 954846689523990552) (lf 4094124061) (lf 4094124061)) (node (lf 66526426882133) (lf 9150620983040286703660) (lf 66526426882133) (lf 66526426882133)) (node (lf 136356019618006) (lf 5534689829625983565832) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 6375596055) (lf 98960878764043) (lf 7453340386469849055280) (lf 6375596055)) (node (lf 14295867589) (lf 8855247889082935050268) (lf 14295867589) (lf 14295867589)) (node (lf 12913288357382309134366) (lf 864793387331960886) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3277089) (lf 8781541966586139164680) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 286739) (lf 3260721) (lf 7231790286609372577804) (lf 286739)) (node (lf 3422855203) (lf 112155286749195) (lf 8781623061066245931070) (lf 3422855203)) (node (lf 1035945575865442438) (lf 8486367050803601473564) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1013431976714764496) (lf 123151745351734) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1400971) (lf 3342681) (lf 8781650055176219508748) (lf 1400971)) (node (lf 792728653582860428) (lf 1080976068271767563) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695823) (lf 131953878499386) (lf 1695823) (lf 1695823)) (node (lf 16175145191) (lf 7822338327135587500096) (lf 16175145191) (lf 16175145191))) (node (node (lf 12013756563) (lf 9060286475) (lf 8560199059796312801302) (lf 12013756563)) (node (lf 99517749035156) (lf 10201137176) (lf 99517749035156) (lf 99517749035156)) (node (lf 121510599237781) (lf 8855247897879028072492) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507191877809) (lf 8855446079352376918102) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 119307280490633) (lf 13691314252) (lf 7231916401692590342182) (lf 119307280490633)) (node (lf 106115691405471) (lf 954846692342661144) (lf 106115691405471) (lf 106115691405471)) (node (lf 136903762043093) (lf 9150422829054728552500) (lf 136903762043093) (lf 136903762043093)) (node (lf 14093884496544902529086) (lf 855758700152094728) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1335443) (lf 3277119) (lf 6125012663782550487052) (lf 1335443)) (node (lf 12148056227) (lf 864793387331960843) (lf 7969930297422576746566) (lf 12148056227)) (node (lf 48933166948361) (lf 9150620974244193681436) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906709701) (lf 1080980466318344246) (lf 15906709701) (lf 15906709701))) (node (node (lf 385035) (lf 3228009) (lf 855765297221861396) (lf 385035)) (node (lf 11879702699) (lf 1008923970718318603) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 15033172040) (lf 14966972619) (lf 14966972619)) (node (lf 7584194667) (lf 112157300195400) (lf 7584194667) (lf 7584194667))) (node (node (lf 99516339658901) (lf 83569997447179) (lf 6494001596149522546714) (lf 99516339658901)) (node (lf 8120623129) (lf 8855211858086892765208) (lf 8120623129) (lf 8120623129)) (node (lf 103367511432038939215151174) (lf 9150422824656682041388) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 811091) (lf 1117024657037197418) (lf 811091) (lf 811091))) (node (node (lf 12550627475) (lf 16644104312) (lf 8560181054193896308774) (lf 12550627475)) (node (lf 12953567408) (lf 105563585773596) (lf 12953567408) (lf 12953567408)) (node (lf 14966939803) (lf 1116991671688036404) (lf 14966939803) (lf 14966939803)) (node (lf 3326217) (lf 7674593206973476683784) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 972854491231813644) (lf 11074117765)) (node (lf 1035923583015338118) (lf 954868679756480523) (lf 8560262142076933308496) (lf 1035923583015338118)) (node (lf 13758980291) (lf 131952938975276) (lf 13758980291) (lf 13758980291)) (node (lf 61029808136231) (lf 1117024657037197366) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695879) (lf 3408241) (lf 747680004065984534) (lf 1695879)) (node (lf 11216124835161333678096) (lf 1080990363735162982) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 101553901350691461298487312) (lf 14227947604) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826572574823) (lf 126450951569480) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 47832447049751) (lf 864776899690758172) (lf 855775192826560544) (lf 47832447049751)) (node (lf 94905178115550791936065562) (lf 1035911484024471576) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 122609976533143) (lf 94566456295468) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121147495) (lf 855780694075883568) (lf 8121147495) (lf 8121147495))) (node (node (lf 120956816408716) (lf 94565113888779) (lf 7969849217236121141290) (lf 120956816408716)) (node (lf 14161600707) (lf 7822194192156302082076) (lf 14161600707) (lf 14161600707)) (node (lf 14832738461) (lf 9150548929844295155764) (lf 14832738461) (lf 14832738461)) (node (lf 3195163) (lf 7305793433487435923464) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9740205138888510980100) (lf 3211601) (lf 7969786150348663422988) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 126452897726536) (lf 26941055131661) (lf 26941055131661)) (node (lf 121509793849541) (lf 12482723894) (lf 121509793849541) (lf 121509793849541)) (node (lf 135805189808295) (lf 9150503897146556252218) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14026940557) (lf 3187075) (lf 7305766419586253045782) (lf 14026940557)) (node (lf 3959857203) (lf 702645108377616408) (lf 3959857203) (lf 3959857203)) (node (lf 14295916739) (lf 136354877866086) (lf 14295916739) (lf 14295916739)) (node (lf 1080995317645164718) (lf 1117004865827848268) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 18143619768329) (lf 11543863340) (lf 936857579513495584) (lf 18143619768329)) (node (lf 4094074925) (lf 83569997840408) (lf 4094074925) (lf 4094074925)) (node (lf 53332287348761) (lf 9150666019036560490540) (lf 53332287348761) (lf 53332287348761)) (node (lf 13872496543863466164312) (lf 7674512142180183867400) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14966579355) (lf 963869282075574283) (lf 7305793463174249873470) (lf 14966579355)) (node (lf 954875284410613892) (lf 864776894657511452) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 123710025162911) (lf 1008908577555300406) (lf 123710025162911) (lf 123710025162911)) (node (lf 3162407) (lf 8191291192222633558024) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1106053) (lf 3522869) (lf 7969660049559096819724) (lf 1106053)) (node (lf 12013838499) (lf 117656804573238) (lf 8560181070686570725444) (lf 12013838499)) (node (lf 57729259987013) (lf 85769021095964) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709823844560) (lf 136347495497782) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 80999653353768227677749252) (lf 3318163) (lf 7674521155976508391444) (lf 80999653353768227677749252)) (node (lf 1062946280693858444) (lf 112159515197516) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449747535) (lf 112163071557696) (lf 7449747535) (lf 7449747535)) (node (lf 136355549880550) (lf 9150539929242110165056) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 29139004497941) (lf 10200743947) (lf 8781587010278994346006) (lf 29139004497941)) (node (lf 3691405335) (lf 123155503644696) (lf 3691405335) (lf 3691405335)) (node (lf 990910679573217428) (lf 864785690750533676) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 132506789224625) (lf 1080981565830152278) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972861642219094152) (lf 14362402902) (lf 7969849215037097885734) (lf 972861642219094152)) (node (lf 864796144299262110) (lf 963853891597418520) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136903762043033) (lf 7896071253637961613364) (lf 136903762043033) (lf 136903762043033)) (node (lf 3227907) (lf 972852292208558088) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3408193) (lf 7305604284502109274124) (lf 1089541)) (node (lf 12148056197) (lf 963872580610506763) (lf 8191327255104513048646) (lf 12148056197)) (node (lf 57729796874249) (lf 1116978477951549468) (lf 57729796874249) (lf 57729796874249)) (node (lf 129757943185604) (lf 117654858416182) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 647215) (lf 3391851) (lf 936830091722489876) (lf 647215)) (node (lf 11745452199) (lf 1080981567373705302) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 16643981384) (lf 16040845519) (lf 16040845519)) (node (lf 7584194605) (lf 1035944469373550664) (lf 7584194605) (lf 7584194605))) (node (node (lf 117110136316053) (lf 83571944439832) (lf 7010528444612839030810) (lf 117110136316053)) (node (lf 8120705049) (lf 810731500642664472) (lf 8120705049) (lf 8120705049)) (node (lf 122610110882003) (lf 7822284272944942678060) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023651) (lf 666609718516678668) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 1032203) (lf 8191291208715307974694) (lf 18143888236557)) (node (lf 1597507) (lf 117658213859356) (lf 1597507) (lf 1597507)) (node (lf 122060556288154) (lf 8486421107193269551156) (lf 122060556288154) (lf 122060556288154)) (node (lf 3244303) (lf 8781397851398063046664) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221798021) (lf 3162443) (lf 7010510422517748121612) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1008911876090232843) (lf 8781695128555888640080) (lf 90068884478223274941366282)) (node (lf 44535388921869) (lf 102266661453876) (lf 44535388921869) (lf 44535388921869)) (node (lf 108203214782563847118569510) (lf 7822284280641524072506) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 7600842271574581133446) (lf 3506545) (lf 936831191234117654) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 136347495776267) (lf 106114751766673) (lf 106114751766673)) (node (lf 132506252353741) (lf 123159664394326) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438324303) (lf 8456585288) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 84023517546408279848181766) (lf 963856091224653852) (lf 855777391849848864) (lf 84023517546408279848181766)) (node (lf 104466155454634) (lf 83571339870232) (lf 104466155454634) (lf 104466155454634)) (node (lf 8191327264458147414166) (lf 9150503889449974857772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8523800663) (lf 5460866824533992112136) (lf 8523800663) (lf 8523800663))) (node (node (lf 2214846491) (lf 1116987273641295883) (lf 8560181056392919564330) (lf 2214846491)) (node (lf 1613893) (lf 774704906270769180) (lf 1613893) (lf 1613893)) (node (lf 53332690001951) (lf 8855473082258443518004) (lf 53332690001951) (lf 53332690001951)) (node (lf 3375389) (lf 8191237149027105013768) (lf 3375389) (lf 3375389)))) (node (node (node (lf 684626317392527492) (lf 3375445) (lf 8781505939988143390732) (lf 684626317392527492)) (node (lf 90673421238059478307651596) (lf 131950724382792) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301381) (lf 14227767350) (lf 121510062301381) (lf 121510062301381)) (node (lf 9076843046387410583718) (lf 1008908579568877626) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 936845489248239752) (lf 3416479) (lf 8781505945485701529622) (lf 936845489248239752)) (node (lf 12148170899) (lf 7822122132363240767512) (lf 12148170899) (lf 12148170899)) (node (lf 14430134419) (lf 1032298) (lf 14430134419) (lf 14430134419)) (node (lf 62129856913457) (lf 8265105231896812109908) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48929945346057) (lf 12080734260) (lf 972891874627551264) (lf 48929945346057)) (node (lf 35738356244535) (lf 7822338305145354944536) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332287332425) (lf 918833285130797108) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712122584) (lf 6272568599774962565128) (lf 16712122584) (lf 16712122584))) (node (node (lf 35736342732825) (lf 1080962875944468532) (lf 8560172060188781084734) (lf 35736342732825)) (node (lf 98530627489893313900199942) (lf 1008892084880850972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843297) (lf 1116994970222805046) (lf 1843297) (lf 1843297)) (node (lf 3309863) (lf 8560262102494514708488) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1597573) (lf 3309881) (lf 675616912067182604) (lf 1597573)) (node (lf 15235080355) (lf 7113981963) (lf 8560226106682844512324) (lf 15235080355)) (node (lf 44535120453641) (lf 954848890023739420) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859779) (lf 112157300195382) (lf 1859779) (lf 1859779))) (node (node (lf 6346382602072256233604) (lf 3440993) (lf 7010456383720266088468) (lf 6346382602072256233604)) (node (lf 4228259887) (lf 1008922873824018516) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 126456722931776) (lf 6375989319) (lf 6375989319)) (node (lf 61030076801067) (lf 963875881829974080) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 46732801122309) (lf 83572212285464) (lf 8781695096670051434518) (lf 46732801122309)) (node (lf 7986405415) (lf 136349643374616) (lf 7986405415) (lf 7986405415)) (node (lf 1761367) (lf 1035922479140749356) (lf 1761367) (lf 1761367)) (node (lf 1085498367650955440) (lf 1080987063388291168) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10404098780955983101962) (lf 15435874315) (lf 7305793449980110340134) (lf 10404098780955983101962)) (node (lf 4362592317) (lf 1008889887871205400) (lf 4362592317) (lf 4362592317)) (node (lf 136904298930329) (lf 9150449850652492824628) (lf 136904298930329) (lf 136904298930329)) (node (lf 3482023) (lf 7305649318299359805448) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630585349) (lf 3227973) (lf 738667307118886924) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1080966172666970123) (lf 8781650087062056714310) (lf 10847144907794593103878)) (node (lf 99135754527527676485877768) (lf 105564659515436) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 129757942939812) (lf 123152416636982) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1302673) (lf 3539307) (lf 7969885233938512265236) (lf 1302673)) (node (lf 16040452263) (lf 1035951068658057312) (lf 16040452263) (lf 16040452263)) (node (lf 62128917192783) (lf 126457528238156) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175177901) (lf 1008923970718318664) (lf 16175177901) (lf 16175177901))) (node (node (lf 6641530511650192507012) (lf 774704907143184412) (lf 8781415875692177211418) (lf 6641530511650192507012)) (node (lf 1405189058732654616) (lf 9150395792063801491480) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 135804653084887) (lf 864785694911365164) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859763) (lf 936825696159399948) (lf 1859763) (lf 1859763))) (node (node (lf 10478020867438799962124) (lf 864785690750451723) (lf 8781623047872106397734) (lf 10478020867438799962124)) (node (lf 5033746499) (lf 131951865233436) (lf 5033746499) (lf 5033746499)) (node (lf 1810645) (lf 918833288486420532) (lf 1810645) (lf 1810645)) (node (lf 3326229) (lf 7010555456314998652936) (lf 3326229) (lf 3326229)))) (node (node (node (lf 581639) (lf 3293515) (lf 7010528436916257636364) (lf 581639)) (node (lf 6862972516324592599178) (lf 105562445267008) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124497688531386436) (lf 116560312827956) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 135805324288199) (lf 9150449853951027707962) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 2214731785) (lf 3506547) (lf 7231871356900223533078) (lf 2214731785)) (node (lf 864788446912544912) (lf 1117024657037197323) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1008921229322190992) (lf 14362329174) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 110621361578709332299202606) (lf 8486457149184428113996) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 711652314142883974) (lf 1080949679992307723) (lf 999895880608120864) (lf 711652314142883974)) (node (lf 855786745484361882) (lf 9150422813661565763608) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076798001593970114710) (lf 8855446056262632734764) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 7305541231908302716936) (lf 7986667575) (lf 7986667575))) (node (node (lf 2080595991) (lf 98965375074356) (lf 8560262121186212380714) (lf 2080595991)) (node (lf 11953868501719538221060) (lf 7527082315773431414812) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 69825364418591) (lf 98964503085108) (lf 69825364418591) (lf 69825364418591)) (node (lf 3490077) (lf 7674737322161552801800) (lf 3490077) (lf 3490077)))) (node (node (node (lf 83572548509830) (lf 3490133) (lf 8191246158425383026700) (lf 83572548509830)) (node (lf 97318390292621) (lf 8456306699) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323533) (lf 868406) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528037642343) (lf 102263037968442) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 3422740499) (lf 3539325) (lf 7969876227838769135638) (lf 3422740499)) (node (lf 1482805) (lf 8855139800492854706200) (lf 1482805) (lf 1482805)) (node (lf 48933972254741) (lf 6862999537914772619308) (lf 48933972254741) (lf 48933972254741)) (node (lf 13577312605488510992464) (lf 963886876946251860) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5972893717) (lf 12483354682) (lf 7969759141945038684196) (lf 5972893717)) (node (lf 69823350956063) (lf 918817893981454360) (lf 69823350956063) (lf 69823350956063)) (node (lf 48933972287513) (lf 1035926877187260468) (lf 48933972287513) (lf 48933972287513)) (node (lf 1007723) (lf 7305586267904576503816) (lf 1007723) (lf 1007723))) (node (node (lf 35736342700049) (lf 98965107228724) (lf 8560181067388035842110) (lf 35736342700049)) (node (lf 98531217821735768159698950) (lf 1116978477548355612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 53332287299617) (lf 963875879145439286) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244331) (lf 5534689831825006821388) (lf 3244331) (lf 3244331)))))))
set_option maxRecDepth 524288 in
private def p38858 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35a41ec8f1107a0f729dec2bf27794fc62fb84d0a7df0c8c3fb53ed8d923b5a9f5c0c305cd4f9e2488059077e4f9a9f4c05927cf107c1fc53e3a7c602e29f2c86d09994f8e3db87a900dd1ef63de80b8a7c31e2c1c553df80b205bc0a953dd8d42112a949c5fd25251e6602c8798a7b71ecc05c53d98a560ea464d53d781721ecc47793d590124f4e1d482cea7a34c9411f53cf82ea1fda9e6c37b18dd4f2e38b82e6a78301649e053c9868a0e129e3c7a910194f1623d84dea787037c039c05900e54f0601e806aa77f05bc06f829d0fed4ef633686f0a777016401f843100d94ee61d282ce87130e8c1c4532f8bfa13423fbc05926ae225c3fb823d001e0014997535780b21eb43e49356a6974d2c121482f918e20ba9dbc71705c54cc605c9331040d4ed613482dea7670acc9c953b18f8a1f42400c89710014ebe15a86f0a75b018c0f9854102c120fe470883e909f20cc42753ab842a08e29d4c7b501714a4e05c84d125261eca9d3c2b50e314df69be8202a74b02fc16f47b18f521ec29d1c0fd02a109561a28254a62f019498b53a1810e0952412c90511ee20929cfc7c50fc94e763488774a73707b415e8396a6db022c076828726d91e6e3cd8874a7330ac412353978f0a239447b88f4a72b0dd41d84077817e032c03b47a18f4221fa98bc2b1262d239e47488e68f771eec05c52b991162294485487991ee21e2411c12f06191fee3fd92b905911e8e3d188228f231d5c2ea8790a72707b41cd539185e20e041a548f391e61e129c7c70b0dd92406481890126094e3616283b4a71712ac06b5389808e01f23f7c0eb0fdd4e1e47787faa70b012403e5383873a0b3a9c0c2110c9e09129bfc8e10fe54df63f287a991c21ea29bdc05b01724d340ac537981d202e29bbc90310454d4e069839a9e2b14ac78a47fd8ffa4d4c1655375a63a0b2a93ec7350f0a49f446c5373a6de1e429b8c745260a4dbe3c2927d120123e647c8784a6db013c04f5361810e0174108936104ae1fc49b5c8f10ff94d2e9a587f2a68f01749b047ef8116011404f479d909e1e6e05c879d0f791e563f787f70f2a1e6c3d2884d268d4da63db80b88f3302e43d987b70f2a1e643d28849268f4d1c0375367877202e41fc87b726cb238442453638fee225c4265361842208fa9afc3bf0a560ffa9aec17526354d6e6798253191d4d66024928aa6af01ac0018150a6ab012494b42cd859a02e29a9c8f1101501de0238076a6a3024425280d6a69f4d3405c5349a69202e23e2c8e10f894d363e2934b91c21eda9a4c7b925620542166c7bb059a20463cd8810a68f001c1fc47c191de1f029a2c05b007a037c0b7931b80d602e498d87a48fa7231c3e9534387ae18f2995d32b0fdd4d060ef8150a67f0ea4164533d91de1fba99dc06100ed1f3e47887ce908b23bc42253398f2a4cde3f18204a66b0394101933381724cc698d87e280f3062403c47c78f8e231c3fa532f82a201ac996c7c1265723bc3d25323811e4c8a994c79b0fed4c9e48288b791ee22da992c7f701721e6c3dd53238572098a990c21104794c7e164931d8172202498dc8ef0f654c6603282bd262f084c12348d38e021e7e3cf88d2a62b03ac03c53138e9a1e3c937d26f0edd4c4600f803304710e56025928a87270e54068839289cf160c263868509cd4c3e2e58514a61b163c3bb530b843a087c3a147a18f4223b2984c1f90c054c1e3a786830edd4c163a692eca6071ab43c453018eb60fcc29752ff81aa17d297ed2f30c0520d695480348f471e8c41a52fb8ec6165c3bb52f98eb21e4297bc12f25eb0bcc18652f390f223dc44e52f189d61644977c5cd0262145a976c77d0f214bae17992e9826e0c32973c5c10f11236e46d8734a5cb1f6c43dc8e910f54b8e34992e18ec21dd23b9c6930ee54b7e29792dd90ee220e4818882a5b70d641ad82f904c120564748814a5b30b7416a80d6a5af1d7c2b7814d0a614b5615c825ea5a70adc13052d18efa1e3437f92cf9202240c46644e78ede180447388e9113d137626e80c309cd4b3631b87870a294b2e3a3856509d21402964c01b00620fba963c35906ba4b16047821505720982961c54f0a92044a960c06101e201da03ec06100f94afe95f8fed083a3f8295fd2b71fe210847ef52bd85964aee3f792b991de202295bc43308363f9295ac06708161d9420452b390964ac646387c6a55f102c32cc6590cbe1d0a956c2f306154aae06480cf00694aa610b82190e854a9e03384ad08114a9638c8721056a431625b80d6a1831cdc39e8558a133431484c852521814a8e3b08778912323bc44852a18202050294fc5c709194a763628788a53712a4272529980c203c403d529780c201ea94ac845252723bc436455d856a1bba2abc55d0e72155a948c4a7251f019c1e2840aa51b129c272528b80c203cc03d528980c2129c205528780c203cc03c5285894e1022941c4f509ee1d041859281846e08bc01a527f8b9e1e2293ec90311e549ee15d8262a4f3086c12f52778f0a201446a88faa4eb1b14939c5c70f1149c6336824ea4df238c936c903120113c627784f1006949ae93586b319e549ae6279269846631a2933c78105e20ddc1b08348849f086c15b824ea4cb4984196926398f615b463c5261993615b464e525f865a32023b7c7450edd497626184c71dd1) (ReplayFast.packedGroup 6 0x4a5aa47c2b505bd523615a870d05c5522e18c9406a9131c543c4428985121e22a43c0db007201aaa42c5cb0f11520e1c780d6a9030acc0fa9414a8ff1af493f50c583ea4312a3ec14102920414185547b8d7a1e22a3cc10102cd51de02b83eea86b07c40319434a8eb1904205547382c200c4204547180364ceaa2ed45d069151be11f801307f151b625b9450a8d70f142045469853a191c37b86daa18b0b048625363a6c60ff2a33c7c704855106a209406a8cb0c749a054638b96145aa30c54f081108162ff8204a8bf129c26f47118e221e22a2ed37711e5516e1e294598a7a1022a2bc3c507dd515621a8072a57b0a7432386f7257a08faa29c52b02b14cde4529336a7cb22949f2545185821bbaa27c25906820e42a26c51f0c821042a25c7a900dd512625a928ea88f0ee41fc544583e2510e080815ea8831fd440e8338a87f0b04a1ec4b501ad1ff614d87fd04ad50ee1608398a8730c74a1bd4070f8e4d02a14c7c1268150661a0839d0721502e3d48072a7d303bc23d80a28ff7021c135820d0ff50f2e0be806a87930f2c1e48742851b0a343c453df80d64cb49a053dda6de1e329edc8f527a3228c30053bf90d623d29dcc04926754e469bf9406a70305bc9a05373a6c60fe29b8c41f236d1fee14d87faa6c301749e8534b80ba4d2a9afc77d26e54abe03392aea68b011c99d479580be1e5299cc1d926894cbe02e933884ab021c12a5313892a4cba97cc29f27714afe04493dca56f0224a0545e78946179a481c05f270123fe24d935e91fb1df49b848fb8cfa4afa47bc1d9285101ee033807a91e3019ca0c48ef83b24f7a474c1d9277d238624993e891bf0a8c9b048db8f024e4246ac77d2625232e3be92f8919310d495b406f80b201ba035c05900d501c602c807080db016403646ab8efe1aaa353c77f0d4d1aa63bf86a88d4b1dfc35246a38efe1a8a11ec05d0479095e0438256833f02140cf41a1810a06821fdc05f07f50fe602f83f8812f020c04b44478112111a1fbc05f07ed0ffe02f83fe87fb017c1fe424180ba0902122c05d048908fe02e823e84870174121415980b605620a9c05b02a5055602d815482af016c0ab415180b60542222c089088911260448448860f1d2418345058e8e1412284c7470a11141e3a385068a071d1c2814259810e0962225c08908951e363be878c86931e041a4434f8f020d3a1a6c78106990d2e3c0834a8a031d1c280478f8efa1e3a3c9c77d0f2501e60318078918f23a446d48ab91d222aa443c8e9110d214e4748852918323dc46f486591ee21923ecc8f70fb100564708014915f2384457481b91c2206a452c8ef27b5215e47788c0907723bc42b4839907620e2415c83b1055205e41d8816900f20ec40347e190761f82451c8a51145222e452888a90ff229443f486b914a21aa3efc8a50fbd22ee46a88ba915b2354456486991aa21a242ac8d510a91e5e4818796916b240c45a48a9920622a2419c833119522ce41988b2913320cc44c488f9066223a43ac83310e9210e4198842912f225c46448b1912e22c240fc897103d1fb644b87ec912b231c44a488d918e223240ec8c710391f9e46387e68fd723c43f5478591fe1e1247ac8fd0f09237e47a878491bb23ec3c2473591be1cd246cc8dd0e691e5e46c8734802b1e5c00a537d81be01649be540780ba501a9a0c0fd00b64d029ccc06527311e463be8790a61b1d8c98652d3811e4b4a96ac08f25a94a160339284a51b03cc94640a78116029a051c08b014549c60329270848f0194123445181221142125c065049509260328248849b01941264267811e099a12fc08f04bd0986047826084c7023c1315279811e49e2132c08f04c9102e033840a82bf018c0af416580c605920b3c06302cd01fe030807e8143022c050409f8116027a052c08b0149058e031816282c3018c0b041b1811a06c2206c0670819103e033840e8813019c20447738ec21dca953c3cd254d093e032824ea86b0b049c547fb8ff6095aa19c6c10f1150c630f83d4a6fb4df4035480591aa201285ac6c50521412e82581b7036a404a825d04b037242d2a17c29f01ca0e9416453a383c2017419193a2a62b01140309314a85b008c018840a8823019c208542b8f8a20b29e7c5f5279313cc2dc4831912e20c2990c0e1279d1fce154805d03c24f243f99320a6f30c743fb5339855207841a2932107161fce3f988e1105921864198860a58301249604079808e01e23e6c8ef0f991ece072808926f217fc99c87b2a85303ec0b58150a84f02340f79414a84b012494c542384d63132a10c4b727e54ef625a93bca4f7023c93d541f80964a1aa0ec2bb0de14ffe02e93fe8f7303ac3dc541b8d024b423dcc045252d02e63dc80b8a6f312449bc541981ea505e25380d6a82b03d4a09c4a901ad5046012801d00f5503e37c84cca81b21143d247b5817221643da539fa73e081aa05c3bf27b9502620f8798a6974d2c05c540785464c82a02c0f52801500e423885991e22162a00c08f055e035a9ffc31904894ff602c80b90f6623bc3d2806f000a4f429fcc2db01ad179e3c585e6a69b01649fc484981724d340a947b781721ecc3db88ef11c21e94424806d000e0fda9fdc0b90f661edc47788e10f4a21241fb93f9800e01ba9fbc58d07dd4fd66768cf30daa33ea9f9c0650562)) (q (ReplayFast.packedGroup 6 0x702856c0910116135c244509d811e4274b1881b7037242b2b18d09d0116023c80481b5208558be3598a8cac4f024404685bf2c4d58b627485690a0558ae40b8880ac4f13b42dc445b88b600a4062815f2c4e059ab14c6950ef1589e97d89b2ac4b23743cf86feac2f1afc14956119176209a469c8d311b9116e22d83750762584284ec08b011e0234818912303764272b08c98308b65894516837b1415539624c94e4ac07544c352545da6de1e3a528c78106ca517222dd61308b527564ea8ad50d6e27424eac6af0d66275222dc97d2c22585c06280c70722580c4c1802902ce0244045808d06ce13cca6085bb0b7e17042e88541065a29445268a6520ea480c22d88fca13f022c0469045a08a427ab09c0c5018e0e6c1d8497792fa0ca44bb5603818a00a4b098166a08b580c85781b9208958961bb96238702299284fd09f2249588640f87acac3f0c44b0ed4250769586e4159303a6061e12b0cc4e50911585e196894eac2b451c8b381b720e9584e048808d27915846045808d2c1f170c0e7560d8f0e073a528ca510af22962b05c08b011a17240e747a18f42140ab04c2c50e05581e06480bb09c95476a8e88f8ac0b5564280509fa13e06ec8195603836a06dc806504f8372413ab00d32d02a157fe15895f4abfb014405155fb8e521cbc29755f98efa1acc36a88c1120a577aa2ec6b304a65172110c22104461d0aafbc08705361eeaafac213049157ce24e83bf0c9e0ffaaf8c64f07f957be07e8848abdb1144af5c5c12af957a6044849b1149579e15481e926d1089e105822682ef05dc0ab55e58bf21792af1c0ed04fe028aaf0c1ed06aa06c2aefc7550f1d577625a840eabb71c5c25384e0abb30abc13e821504bd240648088e2aa4313cca9055d788ae115480755d58e02574e3cf88eaa9b353641fb55d1a02e05dc7ff52b38926107c95983fcab9f1a843fe55cd883e0ff287fc435085643faae5c05302891ec63368248812f1ec404b55c9914623d2ae3c6a10db9571604782b901ad570e07d80fd2001570623f80a30d7e138a424c05b109156fe14d820d04d6095aadec4a10c8a0fe2addc0d50186504412455b98df20b3aadbc1eb0212059aadac53d2b6712cc207556f895a55ba9a7c1d9269e055aad8c1ed06aa546aad7c35525a956b61b9809508ca53cc0e055ab8d4a56a61ba825106ad569e14582e981da028a170c2e901820b82ad2c4e10c25568e1da81f12b430acc1cd5599ab320ed2acfc3a72b215676936878cab37167c3bd556b8b8a55aaaccd4810c2d565e2e4956c980b30141b68e56ab2b4e54ac450e38636438aac9c4e90ac6140aac4c4e92b114bf627485630baa4bf428155918ac6563e2ea87912b1b180cac5c8a3121556262b187910a0621ec48355878b3e56162e48610ab071cec18655818b8a1e22abfc5c50a2955f627985b48293040c0d841438292006c0a1557b8d961e3aabcc233061555de1eb8500aaeb1cf431b557385720e62ab8c4ed0a2955261b09548aadf0f34205556d8d861e22ab5c6170c220ed4a4083b0aad31d1c46e55678a2a1ce43bb55658d761c82ab1c46d09b9558607780a2aabf0f1c1f7555d8d2a1deaaadc73f0c79556643f88f4aaaf1d8c3bb55558d2a18daaa9c5bf09da145aaa8c39f0f1d553e179835caa9b13a443c8500aa5f1abca97554b89da146aaa4c37b0699551e04180872a195516119830eaa870bcc187554184660c42a9fc3e70a3554f6359953b91e622d4353553989d61462a9bd27704f154d646e88bb0d5154ce2758516aa630f9c31e552f8d961a9aa96c5bd0f1154ae2e19520aa531f7c47a552788c21aa4a92c8b510c5548e43c85d5113a1802a90c1ab0b69547e3108034aa3b21ec281551b85720e5aa8cc233255950ce2e09432aa2f1314a8ac6b508c1531631094c4aa2722d4479551189da16ca9fcc2d327f1543e35d8788aa1b0b1c13b550b900a209aa84c11d0381541e16c83b4aa0b1a543ba5397a72e1dbaa81c2f306ad540616c871ca9ff0bbc1a754fd842a0982a7dc0890106131423054f9810a020c1b694f783fa06faa7ac4a909b6035a9c9c2b906aa4e4aa79c8690fb953c602e884d26ca4ca49b4800b047d53be044849d114953b600d8238a9d7022c0e748d98caa22b446c54e980a20282a73c345071553961df8425281b0fe4959d40d00dd23fe02d852b11fe4acc0ac54e3853e0e941c254e1807e0384218806ea9bf0a7c1d287bb10620e12a6ec5c903a5536e01f841907f25366a06806ca9af011405054d589561baaa69c1eb021206c2a68c6c50915533e06180c10dd9533618d8150a997043c17981b0a99303c4a63c04b252d531630f8034a98707941918150a98313cc2de85e90b6552fe0af81670a82066aa5ec1b1022216ca3fec26b041a1ff2a5dc2e301aa13829b1c0f100fd49169b19406a457147c2f25227a456125424f9226a4574914249922aa973198c3348742a96f1b0c14a54b58b9a1e221e8c3d1079e1d0aa59c84f07ed52c6995823ea95f0c8c9d187c7047952b644a85e4a9570f241f754a9894e102aa53c4eb0a29529606c9296a9471cdc3ba54a1896a102aa4fc5cf28654f2e07a93caa93b018c0f880d6a9374cf4a45549983e6057aa4bc31d02a1525618e9406a927006494b544f85460844043805d0f762004a275491808e) (q (ReplayFast.packedGroup 6 0x485c21584312465485e9098437242d5c2601380170b8214341f757078b8212228ecc2ab05464762b72c027002e1714b7257058c6e5c0e39e851aae033e447ca84131f255bfe03380612dfe3f3c7ef84291fc95bfeb6b8fd908263fc2b7ec06300c23df4b7dc4131f015b5e20e96d6adf30c8c47456f78c3a18da282c8790a091e6e3cd84ceadeb094c93356f38d9e194ab78c6cf06fa577ab77c7410e76157ab76c0e1053a229442487a5000601aa91cd239242a10e490b5239885e10c491c56eb883210942119220add3108c20f8425249d5b9e1089360a68f0a8c9a356e58b8e0fbab71c6bf0f115b869bf823eadbf3fa422c8f62abf757ec32956dd804e005c36083eea227107c88956dbadb610d421b9238adb748bc21c9232adb3212c9b292b126d200240a956d7882e3f4ab6ac61d0c715b4e39e87370ab55b4634b861d0c795b3e06680bd0e261b0c17156cd90b21fc233cc2a927dd19d633c87370ce95b262e59532ad83400cb5bc1d91ffd57be01c931aa25357bc89481b9209157be0dd81b5206d54fe3e08150a9b713ac979c5cb2a7d3e2634787652d6d3dae3a6878c9ed30c8c154934e8f3b1e741ff4f5b83be57ba7accf591ed63d5c0db8f689eb33d647ad81b91f113d660dd81b51eb1447635e84509feb4bcc2844a6f80260014a064a1dab2624c608a8190923b5b0448e876929b61dd43b08ff52d9229bc50696c3143a038c49886f32d92019488e91c100e61eb4458868ca23b018c325911d063a25e2b65c6bb0c6d28760328061143a3ecab62c4e926012b46031806115a15b06b6094db923a536c4cc4a1d80c601847c28ffb063a2872b60d6c52d815b2603380612d8e48f421b8fe2ad8b247403087751fea5b14b63c41f083a3feab62c06700c601847f1817522115b06033806500c62834b6087750ec23fd453790e52212192c88e56c1829a29a4b58c7630ee9536e34a898b098e26a292ac4e90a0148c61dc94daa3871d8c8db4a13819e02f450951b780ce018c275855a9feb033c06587630be92866033806300c23fd47c285251fc5247648e8777123a286403180670aae1d844cb898b12f226741f996c2a12713cc2ad4a19819e032caab85f4925705e47b9491d923a28644954ad194d62b440bd8fef82e23d9a568c06314d6018455fcf7302da3daa535c18102fa05d48494a47848a1f1c0ac4a19819e032c2fa853f143124ae523891d019e02f449584df290a296e06780bd09ca1af426f492b80c601844954a47923a05a42d1876314331dd406780bd1426286250ec64b143924c606780cd00ce019432086ef126247048d68645238524c6498923d0c8e48fa498c64b0c9e496a495d11302ea3fba48eca47123a158452d8597125624dc3aa8601113649b43c686cf0d2a24c252dc91d148e032c06785f50d2a190406780cd017a019c03284e50dde46dc918864f24a9291eb58891c94271a54272491d923a165c2ce856125c2291c5098a1c948f4b8406580cf0b2e17d42b080cd00ca018cb618a6b073243cc52d8a470eba0fcc55f4a4794fa0df45234a5b94b60df45684a6b8196033c2cb85f52d8615843ba876114d60ec255fc0cb019e17d40328abb155a2acc300889b24da1e343278645238129ae1ba8a6b157e0fcc55d96c115592afe56896c1157d29ae53e96c114d55b0e033806500c6442418e91acad831d2c490d3d125d924762b0892b126e247449083b106ea5b02490c91d125624dc2b0892106fa5b0646593d1a7a2242ab5fc27d05bd5af62e18788ad771b0c11996b9aab60c2ab59c979122a0c9c4b94a1980c6018450c8f8102e23e5250cc18102ea435a509ca0d1432285cb598a12ad6f019c03296b58c3a19dab59c4e926021804441889aad631a444ce56af803a091ab56c7ab1096107c1fb800700d9538e0ed94e2ad570a749b0537982ea4de2b54c795047d5a9e2e181d2ad4b0ee420a83f6ad47082cb50c2ab047d5a7e265969da89621c2b4dc04b00f920fe41f885aad334aac2054a3d8d4228f2b4bc6612be94b4e10d828125a55a5615e839aad27030c06086f0ad234c2c123568f87420b3a9f0c1e9055a4f8207ec1df01fa0562b46c05b03ce1eeab45c105003a0bd409f5689817a02ec1e3805500695a1e1518244ad0b04342a58166ad0707940ac568189620f4c228567f80c601840c9567d80ca092401580d696472c8c04a8aee8e9f1d3c3b7567b8b92184ab3cc4f30b6655bc2af56778d464c9c3c656758e9a1dbab38c3732ce159ce3c381cf039a0134051555f8c7218dc02b955eace31ae404a966f91ba21a4232566d85ee04ac187566b8b36554ab34c051014d599e1d79665858a1c02b31c08b011e598636182330529597e2ce8776acbb022c04681caacb71d0418554b1a96201bab2cc77d1489595e2c19306acab0c748ce5653823258b2b28c75d0c3649f2b27c7472c9b0bc41c08a50ac97468418e90fcac93130c37f5199812202342e185b6a04b466481284552041466622b845921f943ce879831d2331591e26293daac8b0b8c1da564381920314048808d0e7217d42dd5641ab92180ab1fc5932aad42b62e390acac7b49b43c7562f8d7258bab1dc5d111f958e639f830aa15b1af485649d18d622742b0bc08b011e0b64b0b56378b8a1634a995635a15606dc80256338e8a2942b18c7850fc2) (ReplayFast.packedGroup 6 0x1e3abefc32d1af15f763b285549b372f8c1b68d9a9d9b15e42be8eccafb715e42be8ec8afb31cf439b8554afaf1a143b757d58d9e19fc46a4e9586663a52be9c333181d141e39883070a0e08949a157d197d20db46cf57cf89621bb2be6c3750f1d5f2e0fe81c2af9354a40e156f78d225bdabe3c8b7119e1bfabe2c61b2a695f0ea518636af831a4497057bf8eaa1b3c3c657bd81ea0b9abddcca32f730c9464057b7864a3212bdac2a926f15db62bd976c9baf1b2c36a8dd6af6715b42c18eb2af63140429784130c015ebe01a82fb11f713dc3a148c991f62322bd6c6d511a95eae1928c7eaf5349b4ba957a781d24f92bd2c4b10e395e8e2bc8508af435d0c0cc579fa8020ebaa7fc36329fd5e761f986528d57186c36a86aaaf3717543015799823a564abcbc4090cf55e5636588d4af2754bc36588bb12121e3abc8cbeb06da3682bc7c3eb2f1b08d431e578b8e8a1d1c6e357898d9e577a606c37106d230329a7c05b269d49be325926eaa6b1dfca9a578783fa5722bc2c77d11822394b3a5513aa5e1abca89578397ba0db46c8578190f222dc280872f0d515dfe194977d866a2c22bbdd77b06e20da4605577b97c20db46ca577983fa06f2bbbc21b056e099abbac0c1017e099c01781b0aee70ca4716577186522feabb7c5770af2158c761576d8aee158c5b44d9d9b3a360c1968de0aed71a3c3785769904a1e3ab18c74706e20474b18576785761bb2bb2c74d0ea6361abb1c32d1b0d54ee3bf953aaebb15dc2bc8dae9bbf1df43bf8ddeade735d41968daead3f038cb4f54bf83e652fa1e5c41907955bae3aa96f2ad5b038cb56568f853e5a3aadcc0e92b71579e02e95e6ab5b1ae4ad655e5892a5792959c0e325654cfe072933e91ff079c47f54e7854a539aa57c2a9295d4c8614e9320a7db12ec9f656d7884a5b5a91cd6eb24715d6e0f181a0844f00f411355f1894257c2aedc0f52bb54ede07a93b6a99b0794a6654fb8d6a53ea12ac2a504a94c4e0739312a5f3039497c52b789324ada2f3c1e90bcd240e1538902aeab16fcbaa444589221112b21c7632c855a560f89694aeaf0afc3d8575386fa232ab2cc1f5287554862e1952091ef016c47b407b81e201ea4f8c36313e1470e2c791c293a31ae44e852798f02596223ac2b724f10a1623a8285138f271c05195c1803a007caa3c26101aa1142a2dc64f2d5144e60d585b50e820d724f8c085010e53fa4e3c0c101860984019845090cf219c35d89aa938712cca2d486793e2271c3c380850112021c4e197532a8e219c431926d2eb60dbcbab975d139e06acbb18ac1098a073c1428099013644e489d84af2b815d8e2e887870bd22b6c55a81cf0eae0a2c976975f86ea0ecabadc86710d2270c3a486ad2eb55d66262860090cf270c04489c70f0e1ab404194fb08c22b0425d88670c2d551e361976313865d7c3a486ad139e551c40397590f095d8e4e18a5caebf0da452e575d90d25d7aba9c9f11386271c3569753158253ec431886924da5d74baf8787035654842da874106b20dd455a879115b55d862b18500aebf1ab451d87490f020d8c46e575d93861d2435697572eb72374bacc77d15b55d5e1b8895caea727c43c3861110cf270c4e386ad2ea62a8c53985610112020c26183d908c2219c43d85092596046c55a8595125d5d4e4e185990b362b5c19a892e9387271c35697530d861ab40448083010e2764a9788bd10d6118426189c2aeab06acb9957538efe1d24044808706de54f40448083010e49dc13b86f911ba21a423049c78e921ab404480870d861aec3608a8b151e271c3bf836f2a2654bc54a5751a4ee09daba7c11b2c59559e3c3956693e327c436089e893e3022404186ad13ce1aec4fa84c308c2218c45a89f10d7627d404480872a5e2802ba6c2b104991ede3db8001001a5362ba5c21304955d2618e9686ae7b1cfc33b532b82de19e21e5c3b9007e0c74b9e87a5108a4cf41fc80b7048500ee18e817501f600ec1e58151016602a4121932b00d50f2e01d87c925624ca43d5824301560f2a506c31d14195d1e996806cae8b0bcc1ac574382ca51e40cd574181de0292a17c26b285d5cfe25882bb0dd55aa653796a8ae7b05d40385687841608f2896c2112d0d413e0298146980b30141b08367181540ee1b883731a213dc681d904f22593d9e5358f8302da3dc20bfc5c50a2d05e6535817902fe3d9ab9dc0f50c294fb620f92169d9f3b3c9f68ed09d9f1b3c3658eceadb732dc33f8cb091f75b6c47d56e986ba09f496348c9adb63fc44648ff6adb75ba4b6d5739823a562204bc039012d5cde3e38156ae6b082c154823ca9af03aca6b573389da16d2b98c1ef029118963128034a4df1d34937878cae5f0f14942444587761154222572d86ba0e6ab95c65b29415ca615483192695025e06d809700d55c9e0c080df00d55c9616f86bf05cd1ba60f883988dcf1b9c06a86e8ae470ac412453b1a7620682b90c7eb0fe15c7e028809e955b012c99d4a9f803e102254ccaad153e15b454c4aad8af2159c55656a18c9e5a82b7ec0632dfa106420f90fcae3b172c28d571b90f22274303571984165aaa238c0cf004e11c422855c9ab92181ab8bc60d0f115c560ec80e510915c4e11c863cae234e8440095f6ae1f147c477503b837606d481d570d83ce5c2e2958152a42f)))) (q (q (ReplayFast.packedGroup 6 0x12942588d271bb22f945f5874906e2309c35988dd11763b8c71583291e0d309e3bf8d511ab61ac47084beb8efe341c6828dc32f160dcc7084be59b9212942588dd91e1a0ca47194bdf809e029a3a7cdb31a26141c6848bdf0e9e0f4c22884a509623764bb88c328e9f141c6d98d131a122f7c3a3980308861dfc1e98451094a12c46938dd90e9e306c5ea8c37185e1ac41b78e108e9f12c4252877f0e8e1e2438c85bd0b5a19f41ad83751d5a0dbc35988c111ca1d3cbc295f90af2309a3a7cc31185a15e43a74bdfb00602442218bdf17d62f9435883d308a2035425284b11a4e2f8c36a8ee311762424aef837530164b6a690c73b0ee9344e2e191389a13141c2218d091a260f4c22884a5096237646908eef1ad63ccc35c80950efa37641b8874711ea21ac23183d91da9348625884a506e21d1c6908dab0f121c642de867d2fb65e1435c98129b570ca47264d21865234826b3c4e90a05344e3a384431bbe36e468686b906e6025447a886b08c60f646d54d09b006141c68483d308a212942588dd91a4e0dc43bf87470886344c70e86b111ea237443588bb1ace025423183d9196d359e6b88ee31acd38763bf8d571dea3bac3598e1191ba22ec7714dd98d2a1c62689c4a50962349c1b8877f0e8e110c68986b311ea237443588bb0652376404a846307b238647718e109bb3110c7128ee31c39349e34797830cea4c5c38f4d13896212941b8877f0e8e110c6898d270d62237445d83291dc61c643478d1e9b7f0894bc14d278652346a689c3291a4d342e0ce85b49a131d1c6d9850707a6114468484b1094a1e242d6871906b61a543478375207634446f295f91bb134261e9845109621294682877f0e8e110c684837311ea237443588bb0e3219f43478dbf1dc65e142be8da89a130f4c22884b1094a344c3c485bd0b5a1c64684835b0cfa1a3c2bc83752f5a342a1e9c033003e0f4a6dfc4431b7e025423183d91b613b8e30d86d50d45341635986b11a093b8604a84629dbb03d416f4ddd86e60db468049c7938e06ac0e74db38a0e37746d94ead86522f1a74ac785012a1f840e14e4b812a54da6eec02f0062551a6dac09511ea21ac2314db3ab8236cc01983d387a60f1cb894db388a24aac111821511730fbc31e4507a5ce5af428388b90f1216b41ad835d0e7e37746da8db3073137760698451078e555245cd2e72d7a22e42838db31b333664bf297fd1d2d374625d84609b333654bef8dc69b030c9472148b9aa5a360445c92e72d7a141c6d98c9c9b0354b445c8c630666339a45cd2e70a0e22e4b5e8db3194236046ee83251c953606199832d1b0122e628392e72d7a36cc45c8d99175d36d606080d505a61144149801f014136ce16c953b05220a4c02780a1018203bca80976b0e4136665e08333175122e628392e7117236646524d9b844a18fa6cccc5918130ca463848b98efe1d1c1b681fd1812366c08e8db30d621e143f088171b32070c175809311720c1a6d9c3251c45366e1b6877f1bca36f4358878511e6366493682f905f6366c6c28dd90daa5f82604c3330af207f41b6877f0e8e302435895c909820cb46ba4d998fc220e40fe836d06ba0d5c0ce837529ee0eac04982c5052530261968d769173089414a4507aa5a097497396bd1812141c45c8dc511cf5dcc78548b9aa0e09746da8c0904a25dec2218d990e9222e477097c51e0d22e63a4844311725f1474a48b988863b8c76e8edf0d5622e475688e72cad3666bc58db32f8a370a604c6951b6a603413e863907a65a0422884a50e31141e2838c0919e93036b8d85089813141c633950706663282283d52d04ba4b9cb5e8d991ba2541c6da844304a21ac42838747181230326dacd9b2f0600c413e953b08a1302622182510d62141c604827d2f065f4c3a38db52f89302622186b10a0e54ec60484510062366a6e8d507198a0ca41998dfa9b6f42a485d81b7203936d61b48bae981b304461783692f893026be986b10e8e5f1430d8369181a1aa42bc88b911ce4c1c60445078e8e0dc408e95350e5e141a6cdc61d0d1e18e431b8235078e4aac2284d99aa0e110c973980304a2096c12e952d2aa236dcb5e8db52f225f4413e8d9917b637446cd97838c3a1a3c31c4d9984a23662aa8d2e718b936d612e825b04a24b9cc0196bd08861e242de953b08a20f4c1e38db50c6e36dc34797912fa236646cd8dd117b554ee25297a49ba31d3436a86ab117655426dbc6b10e8e5f14a9d8db70d8e1a3c12386749b335e44be8836d1b3215e46e898171b35374622186ab1172239c98397829b6f1dfc3a388f510fe54d43978dd91ba215e4abb97f89b6b110c6df8dbd1b6a15e4c0a8db7302f1874347955eb02b1aac45c88e7260e368ac09c3291c3d60462528450b01f024c14b580d8e421c6c252941cb01716b43c457c58d625f12c04c5670afa3b02aacd5590a11601e26095c8b00b0d443a156418baa5902c01c3cd095a1142c00c74106b15ffe25886f0affb0c9471857fb8b96119cab857f98e8a1dfca9a88f90c321ca447386370cfa1dbabfbc32919015fd61948c7eafe7034c1cc57f18a2a146c2ce8103027d141e3bf874711f254d440a887b0c32141abf7c2af04cd5fb615c97eb83da0e5abf4c333194d5f9e26b8612afcb0ccc1948dfcafc713d401a555192125542bf0c75906fa) (q (ReplayFast.packedGroup 6 0x621608181ce9d8b1304762587f8132073ac0cc4c32a295ffe27d85b4a9070ad41734eff971e3022762c3d90aee4872604d7ff18d52e3e6049818871b0e34a414569971e15a42bf8565172d2e3e77f8b8f0ae63af22b4cec50ad22dd2c04c4f908a13bf677e987f0afe15a47614b878afa16245c34efbb0123ae42b88efa9d0b3a142b88e90b10711ac3c458818eca19ca77ecefd171a15cc75d587f96e615945ca50fda1fa3df420f90f8b0fb0c9c58f54998ab652642aa587b835616e2c3cc5c90f1161de06080bf073161d639d8776b0e70f14206587185660e62aeac6cb2baa59d2bcec6c92f391e363ab92b90f1938ee3ab87591c7561be9c68700b0db167c3bb586b8b9a145a59bc32f166d18963b287430c47188c312586990ee140ac33c1ab06b161961f0851aa5734ae42984b3d865e2cf2c31c4170a5d5c96b92871eb0c332641968c76afd331b41948c849b435fa46d0585f87320b0415e8674b0bb05ec301585b89ea188c726571185365c42c2cc0e90df20a849ba4f138eb21d7c789563dac7a2332c2bc58f0ef12e7e1938b9eb0ab163ca99558dab1a4bb2c29c115044a0c3ab02c5cd2c09614626295c8b09f04c42ce8516aef75dec1988325161150f6033943cb09b0c9464e584b857e5a426dccdb90c6d60fec1f8eb30ade2d9a5c8cb911d7e15a45b558498ebe14c2c23c0c30be937263bf86b31b9161162c28ebab087034c26f44e381a6138a0b5c16b0c051d3e44e89050e9d60ee43d983ab0830e8c9af583bb076140a5c8c5650afe2e42c1fc56b0b0a2e1ac1ec139046e0c3aa91c5772a464b2ac1dc115061960e63ba877b0ec6168a3a7c7570baa1d3ac1bc5d52f7d074602881d0b06b0f645f0557386ba55cc1ac5833858e1c02c18c8a91199595e65e84c3195d55ae3659656a75f1b2c3ac878c938f271ca4f81ab0b8607340e7804d014603b41da49c7a93e271c2e18789035655acb3980bb01824ebac17c77d0efe3ccac16c5c32a1d60ae2578450b0530f6496549c78356170c4e385b6b04f1dfc46053098ba24c22c12c61d0c75608e22b8702af071aecbc14dbf8d7618fa6dcc0570471343635d8dbe9a0b34146dc8d0cb0431b2c37f581f803a00cc1f7581d8e562f82c0dcccd0d0632aaa7bc3e30c79367ea7b8d9f06d63442782cf052ff9606662a832d18b15d763ac878e9e0b15ec2bf8eca9c873c142c18ebc85f30be41ab4dd59c8615dc70b4dc7865231ea6e0d8191d2530c66188daf1baa15dc6e34c319b825d746184dc19b4e15f46e058198b063a12c0bcc092fff320c1928ca498130ccc604417982f23d9abfecb9d16e615dc5c6556b818a55aab0cc08b012202ec0649618af6701840318198aedf5ffcbb797b32ff9604e3428b1cb01b5e941ab57ffb0266034bff5815839a56dc0ca58139dee3c0c2b88eb4b01b159c2be8ebeb017102433a57ff9d96159478857fd9dfa15ac75d57f9898a131c6d155018a2a540428d57e585e604ec18649df865e277abefcc690d0a316a6e9cda70d0a374a6dcc6b91b715f4e046808f06b55f462c3856d0b062da2bd8d7b10aea162475f57b196d615c45c85207af62481c2ff9168af6317ec2fc9164af5b459c90285fd24155e9617c82fb00695e46046808b03a15dee586832718e15dce07784e4aee30f9caefc3c708a14c263658f6a9de30ca49844d6d85f218843a14d598b3a1dea6aacd550d621acc6ac4d559ada1ae47784d539aa61ac435986af1aa956ae30d86d52b56577a776ceed0d661abc6b7576baed61ac43598d56aed735ac35c8eeeaec71a44951575f8d661abc691571b858a5d7ab89c74d0d9e19fc9685657a72a1e3ab04d60907655816275858f0a2936066c0832906663802ae0c6770ce6567625a8408aad703440fa92daaaab0ca46914f0784a23c1aaa8d2a904714c2619a8b4c8e531b2c35187290f1d308e2c186852f09271e2e18d13138e1b046114eed9e5e1adc6b54d698baa4c226a9cd531dda1ae46b4554791e61d5436785d52b39354e35a86b71aa554ee1938b2caa6f0df43c855358d7e52d2a8fc36f17a9540609885a6a9ef0da41b78d3ca75f0e6496d4d819b023a829d3c04d01da027a9cbc3e909194c9e1ae835922730ae41304da1aec6368285dc4c10c0142a63a293969e0f0dd41ad4eeb8b3655aa771c6bb0c3a1a3c31b45078a0e3ab62df950e9c9b1d943a14e258b7e13b402b80530a350f4e35d83d29c3b0df4afc4dd98d7637626eecee3264e377a5edd6e90c792f166ee8bc506d62f6a708c36906e20dbc5e5474f8f1a1d3c3004ddf8daa1d543c64dc986d623d26e2c3291a3136ce3b18742985f30bcbff45078d76141a6d5c52b2031366e3c3859f0c21356e00e93989aa317543c64507a5ce141a684c33317fd341e30d86d52f3930de31f863907d6547a618c5831b4930be9d38720985b4ebc3904c279146222c43f875709d21754bd84c238b8206ac2da873d0e824b1c31e8473039d307e2cb87630ef12fae34a96b097cb1d8cb1447338e660f5c6cd830697c31d1cb024bcfa5b20ed2473c4d70e311d3e25d86c70e31141e6d98d130a0e1d3c4738c230efa2f843a48c1f179e1acc1b798030886237445d8ee3183a0f4c22884a50962349a473c74f0a0e2f946e283d308a212942588dd911cd2f963a798030a0e110c3bf83d308a2) (ReplayFast.packedGroup 6 0x13b42ea895725de4dc419a877722255d3e0cc813e953315844cc8a990ade4bbc49a49738942082c9b9447192e6643423856ff80c601840c856dd8652285a982c4e90a5d49be327926e94b76484982831d257111c6c8f899908e227e44f6891d0baa27fa50ec31b232511c64cc847114b62b94c8f9113019e032c2fa8aa715722a6403280632dba46f488c96ff120a287443c974f12695bfe3a592ed06462892b6ec47114b6647c2d04a1d80c6018448288791439296ec8f8999123a559c3b8899900ce018453e97f10f12296cb6e96ff242e4fb4b6b99238832487abf8c7370f0e5c2431b5567b246032c03083272f424dc649b85d5124d29f653485d514f93e16033806500c643dc86e864f21dd11c6c8f87391332033c06585f5324a1e1c52d8f852226648c19393710baa249c2ce85b308e2559a9b8c787019e032c2fa8017126e16cc2da8e1108e25fc2889cae50baa2ae27c2c0cf019617d44cc806500c224745728ab914f2649c5128f85063a4dc47d94f8580c601848898f84b24f1754b618a24b24b16fc3c45923942e1754514592180ca018c872c31b06324392c8fc763323626bac8ec11d0a11646e4b9990d865225e2c79c5bf0b651e863d0876eb12314aca6c4ac78c3a019c03298909533147c54c8aa70ac62b1abbcc36d2ef156e615095b8a9cf0784a735321863a4c82c3dc7633219489e2e89226b09f170cc3d4e118b9a613a5e2ce1117895e3e362978eaa631b04a9857ff8b865ffab6cc6c331e539fe3be8e7eaae316fcab856518efe59427b4c05d1ed14d2602d9348a9bf076ca6f553d8efe54f2243c05b2db11216243878709095cd618c9734a6e7193c9b996a0ad5b1fd43d5806b000a08faa6cc16f2d5a107c95888ef0022000ca6c5919810a3d6ac8bc4d708a164560248834b227062cc6b591185ae0b4406b590f80aa4b240a0590d8b261de2c85c233052d642607a83b482ff04dc0bf590780aa0fbac82c2f7061905fe2cd817eb2070dac16383aaafb7166c3084f0183fa180a616cc2d0e313bee77d85e92fb63ae42c18f00b203640479786b51ddd640635786b11de524064809674b1ff0a5c14a82d104cd63f606880d30dd953ae04694eab16f022c048848aa47348e47ea98b71fed63ee39c873b022503ae07580a29d3b187c1f286369d2f3a7474b515da2ba47a41d49166b1f318fc31c861f07dd59de30d9676b1ef17443084b4186f62d02c7ac1f5072d62c625284de9bab62c46ea58f38c4208b431c58f183a6073c08195cab17f62fc75548b98c4222e2c77c4f507a963b614a829705a6099ac4ac32d12f14f6e2ea93daa2ff08dcc4a4e9d9d16159474e4e8783a6073c094917e84eb094c13a4cff86c233fa742ce850ace15f4743580798b6160c63151c798be316c1ec8c5c9cff1e043bf8e7ea3030f94277851a91f71d9447d517f811a00d2837c08d011e0d7245cc6bb117141a635c9806878f02441e35053825e074a139c1f506b109c613991c720de09c48c04273a0a609ac1399068a0a7414c137917eb1d70dec1a558e9a79216dcc73c4a90be9620633a9881254d5ffe0d497feb1cb0abc131580bb102602a9e7d3cf0b6d638e1e98450b1b30354c6c425f855e097ac70c2530691610e05f9842b1bf5a4c38d58ddad26627ac6dc0570c6d4e9606893a49a630d84698548fad26523ac6cc0c305bd36e610a8264842f1cfc10b8db8b1af07ac084815ea9db00bca7643c7878e00d276dcedb31ae6362c69d8d318d96366665857d195d635e2bc8583195522e600e8033117163560a980091149489e24d9226b1a70cd459058d18d42095ac67c06303e20434bf18166b19b146cc65c7410619632635d98789a6709ac699578b8e925e2ac63c2bd0491631616086f0b18712cc20558c18a563d6ac5fce8306ee394ac5ec5610aae5dbac58cc770afa62c2c5dc32d190962e63598cf6b16f105c7f041a7834e16d2c5ac545032162ce6559589195d62c67058e0f0af2385ac4fc721313e1c6ac55ccb719ce13046624e6186ca0dac7305895a5026294c554f05b12a3c126f4c37b1bd15ff664a833318b55f461e298a4992732146498377194d4f36bfe93cd18e15ec6be897b0b15f47a48c1826b239d62b60868742b15704a418656c7a47a5b1c9295639ac7218e2c54c6390e7e187c310830f314f04a401a58a585ea0bdc01a53e980a24fa2c51c1f30331151e2a3853b0e8562862799888b13f12ac26f58458952137ac1fcf870a563f92bfec37d0702321abb6c2bf04915bb602e96ec9e1b08047814f059cbe0e047034f038982181a76dcf052ffa611478141a383460732766d66d061e0bd401a4d819b02318a750cc650d06316a721cedb1d9a390a744c12f062138c61bd83612ed20d326f6c37b06fa37b26eacdd51c6137066e08e8b1d2e15dc7504dc19b8215f42bc8e889db73b6c78685771e4945761d083a322b92d861bb8b60a3d75db4c1f515fa2be0e841d49168a2bf47ac1d1915e8f6f017c3db589d8ece1d0ac4dcca519060cac58f5899866e625e1968b089caf395c1c08dfcb12b0df41bd8df69b43368467e434f86c20d3ac49d77b18aa31641958b06820b041408387429c771d3471d58918d221d8433b588f996e334c2b28cdcb11b1d8477f588badb632d2c44c5c30b655ede63697b7194d621e17782ed1bdd))) (q (ReplayFast.packedGroup 6 0x429a81cc0910116023482590a5225606ec81c50a58122022c046904b214958be3b689b293bf172c1f398b6923f590c4d9491b9366277c48d8329123d277e19a89de93a358bc4e88c42b27726cc4d696438d0a2632743d54f2c250086b138021011600b40148019005605040a285c31d0d4f3e06480c5012202349e756238b8a543a8acc6c524fd40ae048808f011a45641a2912a945b022c047808d20560d148214a0b945a588c5054a2da2420ddc51656358e761cfc338468d80721a34c9d88b30f5d2b663578ad8a42f0254232512186f60df450350ab8cfa109490b49b3ac8626ca84dd635213506e681f9121037242aab21c67d2c861dd2cc8c6c12c312b76522825315b9663e3258fe6b31b03141cc50a3a252428acc5c08b011e1b0c149573d8e765cf2cc4c77b031e560c3ba56438122023439c96430b7a16e2cc3c0bb29253e967d286a11f6d66169b283f8aa9f023c046954eb30713cc2dd4c378d8230dacc0c6c10c6d5c0e2e583e72e0654c2c8fc77f0d6223022f5d91f0b65113622685eb0b655e3636183ed2f1965fe14a997d81da0282469c621045a54c233fc7450cfe234acbdc373118165e63c38718b2ef1ee40c8597584fe1fbacb9c5fd03ba081acb8d2c107694f1e9e382ceb2df0ca46695911b2220ecacb6c7a500d511ee23d94e8b2d70dec47e5969823a2ee2cb3c6e50e354c76074931cb2cb4b54ba6871ab2c7656c33d5961857a4c64cafc247043a0c2acaec53d254d656e15e9690ae635cc42d9427586ca09d28c2c25d06b93e867d084232309656602680a6b2af0bd418559558d8608ccb6a59538d860a5aca8c6c30c71653e2e583e70a2909ce0f78272af3b1a04bce592980b2016c02f8f7ea57364a49e0483f89d21d5c3c885d50ac64ae2075c3bb088e20fc1ee4045808a03aaca6d6370b8a1634ca5c0550a29652692a92df89d24b7aca3c38105e20d22ca2c6cb0d4964ce25b9932ae7f1c34b9f59438d8218faca0c103020e16d2c9fc5cd0a353a9615482429cbb3a9472e83811c0564f615e8246a8b71284a2d593b81b601ba391c2bb04cd1a8e3bf86af0e4622ec35187290e4a4dba391c90911ba1c8c3c75939894e103a893c747118143262cc8778a08f192c32790c8a06b40d40dc81b5208d40d681a81bb224d428e8519010ae274a1485cc01f252d429e80b90a7036e42e29b9d0a1036e42c2851d0b3036e428a53dc4a114f52a068079007202212841058a7b877210549b94a778afa316a538ca7714e229ecb898a8094eb1a8453a5937807a01b2c9ac28d27d164ce16086ecb26305c40c081851f0564be017813eb25b041409f50c788461094863592b8436197412455df88ce577ac94d3c7059143360ed90ccb24f1e2423c948901ea1382c90c0bf01a61382aefc4a52bbd0d2e178834ab23f07bc0d8590d83e605927f7c17b14d63fbac37c3e5006940c6043808520614c76150931d2b71600680590050ff6402217ec03300620bf2bf8c0f107690bf617e83c8a73f07649cf8150a63f021c14d826b263d5f1e14d82ceaf5b082c11f4a1d863a2872bcfc0f300fd5d3e3618636840b039c1025207a40e5eb2b99c61d0d2218e2b6ec21b056e091a03bc10100ee057aa38c16502c602fca3856c3895a0f3420856678c8e5a8cab3c7f911661a22a2ed4f107f2514e006941380264d82a07c6b70d661b6a9f1c4a3092e18029bec4a30dc14dc635f8290a5df04040b152d5857e0932937c1f102c9364e1c6979f2a0535de6c98dfb066635da6c9c32d0652364a8dec4910999141644283d70a0945eec528035024a0c3288cc7410e761562889c375119e599a84cc77d28b9422e45689089faf31947b3c32918f92b96365874d07620dd4abd89090f3e61ba55dd7c70d452ae602b83c6954f32c465986c919692a6635a8cc094f31abc3588cc294b703a4a074a2580b24f8a4b7c08f01160a3c4b74a198cc24a3a4ffc23925ea4b524fcc213048d27b6079806103ea504a4eec08f056e035a4b1c499077e0fda4abc1df02a524de0f39452926b03cc305984490a316fcb99458790f2214201dc0e100dd005ec8d89971332161c00b803b02d224742d3403b802e033c06585f5133200ec49a891d144a2b943ab81150ac20184b618937154e144453c99211242107c2098fd6926f2b94c909588926b161c4cc403badfe00ea493c999123a161e2ea89b4807724d44cc4017819e032c2fa84711332018c0308017032e00ec2c38927126b24d49b8891c924f15bc7b345878eee2ae201dc06300c2065c01d89270b0e3d9a01dc06300c2065c03380650ada3d9c49b9371143248dc8de9119213249bc01d4017802e2aec4ff80cf019617d44cc806312c628644ab97b3126d258eab38998928b06acc0040178046005c4a297b30289255e2b78175223125164cc80cf019617d4033806500c6255c48e89ed0eae25144fc856d246e46f488c852914b627724a2ca19123a13b44cc8063128a422c4b18a9925de446449a816f22f5422e011801703665ecc09f494594321d5c033806500c6018401180170ada48dc8de91190a52296c4a281b32e9d251627685bf0b6a422c9778944a117018c88c8023002e04fc0e2917b211605bc0ec803906664df24f6c91d15725b744f64957933211c401180170baa27b44ab81b3027e597cb6e8ab892af) (q (ReplayFast.packedGroup 6 0x20cc400826d0db6190432790070c664014adf824f201109b61df83b90786004c00680e90926017c79b8f390d62118c4318869116a2374354826d059a0d84b8848af95aa56e4322841d0df2124c4578add87f223f6561884c915f1be415080e915aa0b2c1b58645083a124c02f800d115e0ff442693651162225c43893690d161b7ca0784d106fe176c47e48af801a1be415080e915aa0b2c1b58645083a124c02f8f37115e21c4461936909a21b7ca0785d70eae0dfc9af48af8df2191420e88af0d112b56322841d05421be40748493101a2024409936510ae21d4ade83fd0dbe296c26883b7077e1754229901330564062567c84d0f5a4d34ade4ac391621a2255fc2cf15630ea48014aa583e22a940b2815f0a82006c80b841b084640549438f56954b2a947ab818d202e106c20a9015072a403a552c1f10846107c80b90151543150454ec4a9152f182c2fa44d98926128480a901d218a5a0426c94ce9017084440596a12021202e10882ab26aa4014135823f0c8255bc80986a104ae4dac405933f2005231615684970812102c28f854f0a8a190480c90170f1607a436f95e5112a2312449d01d250a4a2428f854f0a8a190480c90170946224c80682ad0f1607a436f88c5112a17942fd900291274074942854f2032128c2a290172512190428f84a701e6018c0f895c520120a9c54b8661200e084480181dd0bf61784b708892952f40740f880f3094e018cae29009054e4a142a790190946151480b92890c82152c95a901b0042035c15e9007042208fc3fc88330db61a8480995ed300604242339915201e40142169666951b193c1dc84a107fd2a2635c836b2cdd29c604c81d294d71af4b394a6594ca3f5420f921c94cb104c20c8fec94bf28c41b2836b1b11296672e8e7906ee391a526ce5d06fa0dec6f84a458a8614e43a1454d8a9215349854a3d93662d845b149b393662d5a495c92b1f2e05d486c492b830e24aa51ccf05317d28d670083811cb5069e2e181a694630da41b783631a5128b60c0817521a5116651690c308b24052516c45d08aa404a510c0e32d3a277a50ac16f02ad28461d18c9e941712d4bab866d00661042503c1d90a4a055a501c4930bfe106c26849f7803e102a07dc0fb269127ce25188a493cb11544ef86a110de216422349e180aa051a4efc4552379276e12795ff05292756251933893a30a9cae349cd86da5e1a4e4c849090e00441fb49c5a1ca43ca4dec35d03da0d5a4dccafb183a046c5f149b396822d0a4a7c96b129d26261bd837d1bdd25ae4b5820103f22eba4b5cc9d03ee2ee24a7cb17161a07f4575494ba79e035a4a3c10f0361250e1be8de8927f38cc73883771d3124f673a8e3d06ee3a7a48fc7492ce120de5358fef157d1cce20f84131fb118162758e4c838704ec0e1427787ae66020e1c5cd2f210086b1387332cc61cccaa79279123e00844d9874513a2275430289b903860b1413b89c9188627044de893f131223044e688370af207f4bc383ab145a115c815427793aa26cc0108733123e553c93c89d10c0a26e40e182c50e8a09dc526894f012a297cba84277aa9e49e44d9874511e64ddc49e8943012a09da4a1c32d128d24f6aa78a35151a499c5084277aa9e26cc93c874511ba201413b954f065a28841298a068c0b04bcb2e41c393aa247c4e887332a9e26cc048808d0c0a24f44c481c3129616f44a1896a9313024404689bd0b7a276c4a1c5b706f658ea49ec091011a28c42de8a650b6e174450588fc838764ec30289d5123e2744399954f24f226cc3a280c7018a0244046867d1182237447a8905100a21a43ef85bd072e16dc2dc85d10e8224f404a81c315ba23f47b5837b0d8e28f46e8871e8387022c047905f20ba0e940e1493d946a65ac54b41c384f2614c0e14605927a247c4e887332a9e49e44d9874513aa230444e808b011e250c3028a8914b22b0c51c809504a641741d490428c0b1ccc48f993b13aa553c4e889b30cfa18140fe89888c0b49e430249439366272462189c1139a15e40fe8f031389181630284bb2ac918163a288c1113a024404686052b921744cc1894293ab3a1c39949b9aa9e412c4a58365127d247e399891f011a02442e085b70ba2022cb3186c113aa5c1c25d89b88e67022c0148019011a1cccb13960f028d26e604680910b721cf439c93c913661da406480c7005a19f420486ed0ce229c43418685159d250e4a185670af22ac24a1ca9d0ada2a8248fc5c1215a4f3a489c4c50c0d20561b78095023a070a399c08b011a072c4d989130e66250c4f9909d20721a743508a030efe1d143a6881513ca585c4dc837304a623044f089052f9a5f4a40ac74506da4dbc48f473393661ccc045808d03960ca44a347338d76589c4d987450cfa427481c83712c5e26943bf869d065223d447c887f102a285408e95590e66140a4b0c0c9018e1bc248fc74d0f1e0dd41bd97d313c1246e27485670a05244eb13808b011a072c06480c7123e27dc56a8961154a427481c86a1023a1bb46db43918d82277a010c08b011a0e4401081ca8723246c010954f1d0e42944898021018e03141c8909f2242291401080c7018a0e44505909e922726cc01090a5066e244a852ce87129e427452fd54f1462598c52f825313812a3651a82531519412eaa7837306ce598c4de4f719ee2) (ReplayFast.packedGroup 6 0x124c37e829b04d64dd416581dd1026406443a936f1406405a959c20d0cda404432e901b01b200f4212806f0f4a1e9c95987eb201609ac11452b381ea40549598493092e4044336901ca567400c07a901501b2030c05f803d0c82021cb4e9011083e4acc853851f0f561f9c99c80b3054a0a9c806901d0cca19ac9c78fff02de14ac80c96590bea0e742fb8206a71f059c08598aca673016499c938f11495a7607a9015007a198480d8437214e19043d287ad267a22c4b4090070cda198480e901b086e1bd43445681841a0a8c11f567381ea40542488493092a125c8099011203240741e6854f2b394fc60788f57200603d480a80d9018259cc80393f12d0209229f8c0d901e23d5c8019673200e03049f890112d3a09229f8d00301e23d5c0b781d9010e016407a901501b2030c05f841f29b214acc9b851f20321e943d787a9114a21d49f282a7201a4074a3686f327e217d2b4ec0330186102ab40c49109261254809901120321534b61567383b20a8c9bc566782d205bc0af8ffea8330a6c13592b928324e82872c51f0a564392b2ed271049e4044320865d07fa109480d56438a9e4062949c495252558ee24b90148f67019c0fa84b32b8a03643d9900b01e23d5cb6e962fa6f2401a3d9ce4706aa12cc0fa95c505721ecc80b853d081200cc13347b380b60d540b987b303665dd2b0bc4271951572628f82ab2b8e4d64ba49004ab8f1fd4958831d02ad56c6007823eaacf21c443687c531a952c633095bb0815503e03080f101ad501620f8423202a182c80b53ef914a002c11e53e5810e0a949b453d3853a0a8c805940520112a5e2558a96a79f4a9c8095383879a4a128dec05f0922022407391bd0826106c990900f202e4064a64900b269a4dbc45293a90fc6202442c938324f2131c9e9536f83aa07640eb8fff200206342a0810902c146f6073805f09220224030936f20164d348de887126d2076c0ee81d903ae403480c8fff200204249e78a03275b405c0c693aca79f023437986f9203a533c862536f8976110ca6484852bae32a28dec491077e4d941fc864101ce017c044934d26de40640ee85fd114a21b498991bd0de61be406080c30dde40729b7d36512c6147c9b781d9271f075c7ff95b720014dbe9a6805f0112124407388a510120b141df936507f219041d4931d192a0b3c80e936f07594e0eb4d8445201d4dbe379946ca643022420e901b0826403ca64900b269a400c073849300be07744529320a69b0a6414d829d05424024803992b20394c8680185fd03ba104c80794c92016012c07387e324f201f295ec29d0926017c07480c3096e12c480c90130112400c0ee85fd114a4da43f1886d26ca46f4209900f155a49e60b492458752081a8dec4930996258caeb852b0a422ab489ccfff2257063480b5121a01603a415086f9049e0b2c135900884db09b426850f3807a5392872c1671ffd436610990052822312600e8033043e087486c821b044a030c07980f120160a3c10d900904d6405c80a90030bfe00cc204854d0c2a312286cca450812030c94b4daba18a36aa4f6c49f13da4062861d363201542b69f98a80a14f038c03750a581d21bf4268509f84d60b2a5a0c3a12f8d09b620f84a111c24f9c1fe826d2026175c5a09018a13b5abc94b48fd8c8a403c20b88fd2b79356e6ad9296a0bb10749539010a09705c480150438776531c807502ba0724024047902b1eae0e741d4900b056603c48219001010a4d2c9b0831d04163ffc802949d04fa6362821c2b3207240241aa97eaa073021cb73502b80ba40ac7cb8087010a0e7480495b120012a860ea81dd03b240645508ffe9f2f0604b5687e726f2080c7ff81b31f2e0c64806902b010e0214804900102125782815c8a526c21e9400297269f2f090c9a5933d000265b2461c80726b24052403c6f901d20894155864f09423cdc79c8f9728ba40ac4068871118656e416584d10dbe0dac1bf940f0bb61e149af88070eae1d649228278a057193c250936526fe0fe47f7c0132d413e5e7828f5700920aac327841b00fa405c0c690031ffe0ea418e95b92576090a782c0e905563a7e20f945a9d33577c8074e0181ca07747004e7984d6237a73ac4a900c203cc16090c500424e3c80d49ed8932124c8099015012227b2738c467201d396e72d8e011cbb03948014e5b9bde2b52723c5af202537be80181d91ffe153cadb40a98152191c9a387f91066391c3508def2025391e37b8021053a51a424b84a3202a40640fa8e47000a084480482b913da3d5c03787ad10224e0c1cc4e478dee191c14e9567047d0cde19b80729c031bdc3238e01010e0214005900920024af41aa82b904d2098a700c29d00ba4d849ba8209042209a489c900891270f3425680670dee191c36380212b8a40241089347257a1fd499e826b25621e94802980308ce403ca708f57250a4ee444992b50a3e13cc0b48fff322a0c7407c81549be3114c2284def95aa16bc6f4d0191ba307748014db7a02a190414e8d89004201a416293fd0926125c24a9011203a4064033900301ee431480696f91ffe153c9534d898002002ca584c43811212449fe4c1da6423ffa5b1cfff2ba24fba5b0c5af20012d062d78ad5a0020f0e0eb9002859b5b74804426d8772403c00688af20360a8437c80e90926017c3de87bb27ca))))) (q (q (q (ReplayFast.packedGroup 6 0xe24a1792b8804b07540f680252b86054a9a0cf5702de037c0ea8dab0df64d040008003007a4d2480282a1262e402a9a0c16f0df6037c0ea934100d60024b0053419eb601640ea80df0df64f7c98d9001055a07b48064a0b9eae147c06890172056148c2929019202207bc9a08a0b2002400c80d901d01be5a5c37d93df270300f48025357832a01fa180c30125112a7e06980bf153e4a5a84ec0bf01a242729a0c1f303ea3ffc1c49002953b034412342a59eae07541099005007a0a9480681f103da07d48018fff2b86406406f852300d64cb40a942a5a006086c80482a506ea3d5c1098087200a00f402c81d501be01ac98d87ad102250bc8059341153a406480d81f307123ffa9a0c49f277a404295cd01b153a402a879c185200540ae80b818320053dae0ba8ffe9eb706048014dab8942128c24e9011203265748094b438a560ff237dc0bf01a2091cb6e82132012401404382a715ba1beca088f5695bb0c6c8064a9d81a603443868a158cba1baa4eac633201d0e26806831b071240747ab80df03aa2754802803d27be01ac80087a503de1f0480c8a150a3e14ac505901093ab0e2480e8f5701be403456e9011084a2a7403990190f4a07bc3e088c5a7024002449cf57201a0e9414f80df118a401495c826904d6402410d826087133d5c06f89d5200207bc449900d0636403480c878b01be07549ab883107112b761099756953b037c0ea80bf01a21094295849f0f6e5364156829f054a405480e900b20121c3c54bc27d05c527568068f57118a401401e831b27bd23f637b82ce918b052c806931720160eb40c883a506362d0a449c0d301a219f47ab80ab054e0ab41509009201a402c10d81f103da07d48018fff2b8640640b79317200a00f403587a50f820924477970d0a3e4044333946b0c75207ea35900e8fd70164155864726c22294002996c8153019c01080d72b8a0a6415e82b32012401c80580870422231411f80e12d561fe40548833086e51a480a86a11126404a3d3c2ab091e12cc25384ad0dbe406480a9013086e038c62185db09a11bee0fa900313aa4062165d2971ead009610d90090426401401580250df619b41658dab20211bee10d90090426401428f80330056009434490110a56149480c9017218a07d49f88a9701ed1a2625a84108c930a9c80e829b20160b2c9f8452d8a5a190496a464383e2059a296c0ab0a5a402c98b90f3200914b621283bf016e0fe442787af0156008414d94e500e6402401b821b049e19ac33281751ffe5a54c6798048a5303c41588249252e01240259824841f00f421b90a70f5a22c4107901d0dea1914344420f807a10dc85387af10ea1e9442284b1096e404c80c93e712c6149c3248643041e0e9e9899002841f030c01e8437214e1eac3f387a70fd60ac479b8f390de61bec8018385073a0e9c172927d04d2083c114438581c60604cb9433da01e0ee447e40ffa006039c0b88061067a1904327864b203a406c8de9013070a03c4805829d07525a1c07f87f4870b12c404882c1218a035c80c81ed0a56400404294371eb6402414e973f20150cf6105900301ce05c40ec806104821fd495880ff02ae054481583a90a56570c155900b2032023480e80f121890c0654e901500be400c0ec81710926039cb73900706360e8c07f85290f921f14418881f0fca4f9419e8339040e080c80483010bfa086c1c2808501720a7c1c3d39920150e160e087d724da4ddca7f8385070e0ab47b54529a006076402f815702a214ac00495c3203202e404681ef053e0ab4805901d01e2508207fd00301ce124c0b881d91e6e3ce495887e7103a055c0a8934104060ce4295852d0a52004407f95c306e240642d781c120261f6c3f091bd118e1e1480d86430df6107456e56e78636082c154823d2dc31fd49bf92b126d252be0048150953b0c6c801817103b25b84803820b055208f4a5787f520024ac40ab851f0a5640640f78a9cadc303cc18d900307460dd46ad83ad18e15b2618d8ffea5134d5480250b9a1724a22b57d6872009519ea338156ad3b55bc809543f88623c8620583c5201d2316010864b0c8e4044a1f901c81fb39c427040e9a03a1be424b80e90c820a6406a851f118a3ffc02d81e51df6401c15b90092bee225c36d86df0d421e2c80990190a7a03f277dc1e500b60c8c523936926f64dfc0078244948f00240058a46918b10144624e79810e0844b5540fd880a390c80e851f0a9e3ffcc1586410b5e400407e900b0b56405c043829908a639e4c41901481fb0a6415882b3200e4034108832301f939e60ef805b0df203a473c879b0b0a646207ec2450f8e03f273cc6f92f4d390e80e80c1092e1284251849d202a404480c90130a7a405c29e98032d9217a494d87731c861b5c77d8ed51e4215dc7854e5b9ffe079c80c81df200202d4320851f0422405cb4e900d0566402c160901d0eca035406680c70ab610142d790130d4239e480292a9006a043c9578e5b20355a7614c80c103ca0c8c12287f52562055c0bb816926763d5ab2cc641202e0a6402580571eae4014ae880e3086a64dc3d2933d2cb2402415b97ad200d5966802864104a25a0480382b120164ce6147826b18814ace37986f909ca4052165c0870cda404402f865d2036036406180bf018202ec9598f5701e6503c80a90032016) (q (ReplayFast.packedGroup 6 0x530a291c00f202a0a9412a8025200e07549fe82a9201a07c40f685231ffe400403987a50f8251923e6c9d5200919fe2a28ffe854b039c80142558c8209541528f568cc7085413e8260854b400c07f9011004a401c06980bf0816103cab7801f079e147c809933b011205a40ae8fff1ed240340f681f50b75095632080ff202207540698255081655bc1e29013201e022401f8a2484ab009480382a9047640342918663054903fe012900701fe3ffc0f8900d0552003c80a900301ce09547ab841f09265aa4327901d001e405407f8fff2006039c0f59001010a0754012900700ba07c480682a903e6406412a8f57083e4a4c37980d301a20c0632086ee84ab03fc7ff8301031a0952180c00f202a03fc7ff900303e640642fe90170c2a081420d852116d6057475f4205a1e6405a07fc00f202a124c012900703aa400c07380ff0a5640640fa81ef201a4004ae182a9064602149a4816902de09547ab40ff801e405480180e70926081480681ed200203fc0b8991881ff0094803829d20160814806800f202a400c24980e729b23d5c0129007284a401418e80fe840b003c80a90030926039ca6c8f57040a405c05f8300840b400c292800f202a106c2498025200e01740ea8f3901ce17fc0b987cd0f961f144278875111e1f941fb83fd2be2132c501858b040a081c00686b506da4da414e867e8f9b05cc0129007140e282c3e64dbfa84a40124f9c01f2675003e4f9800f1eae02fc1ca93551b7e003c7ab80bf252e007c00d935513e6032c0628c37324127ce8018025200e40ac805829d01ca27ca815c0d3017e034438b82e309ca49d4c9049f3801e3d5c9ac90052006009480389f302e23ffc0f881eb03e64cb4806900120324dfc04292b92bcd27ce01290072746406495c902b010a002480081eb03da3ffc80689f306464eea9d1d3a303e63ffa9d1c1ef200207d48068025200e0c8c9d193bb8f8e4eea95cc49f257240429ddc025200e003c7ab93592d5d40ae0078f5726b24014012900700ba075405c87bb25624ca4996902b1ffd4cb6012900703e2403418c9686a057003c7ab9359200a0094803805d03aa27ccae181ed2dce40324f9c025200e0754a4b400f804a401c4f9900d03e207b42918fff2002003c9589464801f003c80d89f3201a07d480c852303da400c06f932d20224ae48008085004a401c02e81d50f564f04802902b01714ae6251849b203a4ae4809502b804a401c06882a3053a40aa996c9f3201a07b480080852006037c0fa901903e23ffcae18523001e406c012900703aa034424f852b2e1a5bb4c6092b120160a8c3d590092782255c80249f3801e406c012900703aa034c05f82a9265a3ffc0f581f320024064801808501be3d6c4f9900b0e2e0e8c9dd87e3040e17dc27253bb804a401c02e81d52bd2229480984a3093e407480892b9879a5caa4f9cf5b265a3ffc80180df03d6400404281f32032003c80d81d501a602fc1d292b9040e17dc2728025200e0aa402e81d50de61c2c97c901d13e6202295ccf5b265a3ffc80180df03d6400404281f32032009480382a900ba07543f187e7114a5ab424f864125724042996c025200e0aa40ea90032657037c9bc502ba012402c4abc27d276d003e00787eb81be400a0d6c70f09c9003e0078025200e07540d690110c961094a2e82a9201a148c5058663a65a01ca0d6cf5b0359148e0f88f6a835b06b48098089004a401c9959019001e075406980cb018a1fac80e8523202e255c9dd93c100d6403c8028037000a51ac1e292910eca14e432086630e864d84b5597a50546402caec900892af022401290070f4a1ea43e095e7201a07c40f68fff28ca4002291c025200e4cac80c843900e61e943d487c12bce40340f881ed1ffe400429195c312ad06b61e68025200e4cac06980d12ade4a9c95a86412056403c01f843100de1e9499e9347201257b427981ad267f0884133502b88ce600a007c0d3017e02b49959019093e126c8089013079a003c218900f08ce610cc8b84e0801f02b49959019093e404400787a50936404c1e6807300de40ac01b803f201e4a9c23393f730854cae012900703aa07cc0fa8fff265640323e6c3232019003e99e87cd0f8202dc0129007267e19049a3823f04864024104800f277a3ffc191900d03ea400c80c88ef0936147c9e753bd83aa03440f5900104ce4d061a081a0a67f1f040568025200e075499f900d257240640f98fff26574cac801533f83e207b40fa90031ffe570c80c88ef0936147cb619012a573126cb4e509d81a602fc2724a9d8de61392505c1d503e207b40fa8fff2b865c2c80c48fd853609ac99f48c5854223f237dd00f25224042152c1f103da400c4628ffe804b009484e8f5684ab02fc03f4025a006060415280252006037c02c81f3203207ac80081f1201a075405f80d100d61e943d687a9270e204412396dd0412084c8049005285e4f9412a900b0946125413482e3203a1c3c80a42a581a200f40bbc9f9200900967ff82a5203a427437d8fff03aa03447ab8f5b2006037c0129017141605dc95887ab00e601ac21c8423007a406c808969720090a961528a9c871305d47ab42a5817e007494b90031eae3ffc0b78025054a405a012cf5701be05bc9a0901d153a084c10d9005201200f403587a50f5a1f044088025201a) (ReplayFast.packedGroup 6 0x211e1ce82a520060774999838484af0ac417184af04ae404c9f3884710b221bc95b900890df12bc80993e7109e1ebc20f82a504fa1ece802803d00dd17868048209097b0a9cc684257854a003c32084bd1eae107c2f09007056257fc127967d04920b8c8029009096e12bc1048269007a407480982a70d42095ca2587fe8bc31904327901d096e157225ec00f2006661c8de9013095e4fcca079007056a12f2210d003237a404c2578091001e108480580f127e61c3480384bd8c9e4072210d34d0de6400c9b7864109260a9402f8421200a4d549c280c1031a57d41d48fff200e0b3c18e880d10124dfc9f74421a69a1bcc3209003237a404c24982a500be018421085e120125a4c80e864f049e401a210c4af0122124c152805f001e035c21090070c9e407486282bb201a40241d2931e8843003c4ee82bf20124074043826b30b1075607f9011200612a407981d5202e4dbc30584e50842400c38b900b01ca1c2c80e82a109424d6480286f301e6017c030800f097a401c4ee90090bc3021c1359374897b1c5c805870b203a0a849ac900501e612f2210c4a901e6075480b860b09ca03fc808900300c2003c80d802101ae108480e86450bc2402c9f9948105aa19d4508900c8bc3406c21084a901e6075480b860b09ca24d435e82c50e35108603084a901e6003c01080d703aa405c305900326de03fc80882bf0576401c80485f50c964d1c28f85412b8e3ffa0eac0f3095203fc808900300c2003c0ea901b0042108406b85e1201603943d98e75057e0aec80690072012076c1d2864b268e1fd49bf87e7101a081cbe385f715391ece805901b2022407437b83950679178603084a901e6003c80d802101ae40449f982b5200e411c33a8cb083ab03cc25480ff202201840079359200a075480594c9330e403c06b93f30772105415a900712e640720eac39503a912f680183a904160394030800f2d421fd49bf87e7101a23f41679009256657142fb900d03b6081a0eac2c526b2401407984a901fe40448018061001e403c20a81d52026024406b83a9097a407454082bd075a325225ed00307520b148028e7505760eb4804828f1a65095624383f683ab03fc808900f082a4d3480180e5058a4d6480280f30952018400781d513ba4ce480441d5a0221264044805f2006401c540901d1cea40340ed93252e6903fe07f801f078a0f3412a901b0a4603cc94381d5097a0652291c01f00f6402c80180e5079a404c04483c5201e405422c84910a46405c2ff8427099621bc42c84448a474d3480180e52b6a4dbc32d8661203a401c37c805d27ad095607f83cd078a403c12a9015090a11642148ca884ab03cc12a8fff097b153cb89425581fe0f141e681d501e6007c99d8205829606520eac60b126a4a3435e85c1091503fe25990033186102428f853d0a9e405c7ff80ff200e19b4330901d2036008412081d5040a40520eac49703a90906007829905420902102c0f3072a4d54c1241d583b2016c15285ff0dea10ccab384d081ff630c80180ff202a081412a901b0cb6407415581d484ab081407f90150966400c007802103aa0a6414e8241a81e402a0ead8c30c8212cc204851f0a9e3ffc0ec81d5201a0a9481c991920121ecc8004205a00612cc204854f1ffe076428f98c30c8202dc18e946683ab0c8cb9b8ea481ff400c25984090a9e3ffc0ec851f31861904030800f01e6009480e972b1cea406c80680210646035c0ab82bb0f924024994912c804b400c7ff81d92b91003e0ea8025200e003c80a82a5040a400c120901903e607d40f78fff201a4004ae182a90646021407f9349097a095207fc241203207cc7ff85231eae400c07f901101a602fc0b481732676405c00f94588483148c7ab800f202a0a9407f9011004a401c0ea80d3017e1254120816927724cec802801f081619044ea9719218509060079015200617f424a82a5004a401c02e81d504823ffc0f881eb201a4004154808501721f9c1d182068483003c80a84950a463d5c80182a501fe4044012900701a609040f6900d05520c8c5038641081e55bc28f901301124d3a120c025200e148c7ab8a0b053a402ca129005041640040079015200617f424a80ff20220754069831d28ca1f243e5932911320904320840f0a3e1782505d001010a570c0079015092a0a94012900703aa0c749a44523840a003c80a82a501fe4044012900701a610d42158437202e403c80d928f28d6270c320865b0a3e151480c901d1ffe4ae47ad82ab1df6646480681ed200108160079015040a12448098495203203fc808852332ba405a291c025200e003c80a8205092a40640fa900d03e63ffc191900303de570c15285ff02e609561d1939e840b003c80a82a504aa400c2918f57040a40340f88fff02e207d480c85fd03da570c8008025200e0c74a32939f0f920ea4994900b284a40141058240840b003c80a82a504aa148c7ab89d5200603fc8088025200e01740ea80d3017e0aa405c87e7140e3ffc0f990190bfa0e8c1038169040a15144f98408940f0094803800f202a0a9415480ff20223bec28f8a9e93ab003c80a82a501fe4044012900701a6022404280af202640041e681eb03da3ffc8068efb111f147c2044523a006003c80a82a5004a401c29180850002002480081eb03da3ffc806816f2e8e))) (q (ReplayFast.packedGroup 6 0x2a4808434382122b52054c00f0152153c80d86590821067e8018343203a2d0c0cf41fb8a9e4a120cfc1092002075c058900700ba04248008085002a00a4011800f03f6035c06c80b90fa6067c80680f9068f4d041cd434383f6067c806810d0216042401898c50dda1904a5c90110686404c344911d0b561e221a1c0290046003c0fd80d701b2067c80680b1200e0424800801501f212641a1901907862a94a2e434380ba02140f180b90fa60e6c1a0975a83f7042408681fb202212cc25685ba83f734cc80a80b1200e23840fd90090422123c02e81092002021400a80f91e6e3ce442e901d096e12c480c901303c602bc1df80b926d21ef49b087d326ca218432686512eb6258c2258343068e149c34e927c90bb084424781092002005400d96a10c9e1fe481c884f03c6217480c83bf095e404a699c8e103f6402424780c3033e403405890070212400400a8029094e50d42549011203a406432781e320712386084810d054a405425484a50b75203e3f58f5683f7042480083c3091e02c4803805d021240040428015003602e43dd93690fa64ca49b281fb203a203c25684a5202240543278fef10bb123c06183f911c2106c7ab912b2675203e0849001010a005424780b1200e017405c87d303f640749b49365033e403407c802f2026099c1a0975b203212cc808864f077e2a941fc41fb81f200bc25b901910da5d6a0cfc19f0fa604248008375021600bc0fd81e101f20d140d0468988a217042da466f8a9e1a220cfc19f0bc6042480081e10162401c02e8085021a042c00a8031017219bc80c880f0926124480890130a9e52e4b61480f8062042c086819f021240040f08085002a02c4803805d0bc602e40148023001e123c3379019101e1fd41ba802f202a5054801900b074a0b3c37986ef0c824d1c0fd466f893e4044a5c94a08bc7008c014800f01b20a9406b84ab2029067e084900103c20dd408580f9004600a4017800f203a19bc06c82a501ae405425384a9094a404480c90130f16067c42e92b703f72a7c804419f854a40542549019015a1f4c44a819f0bc607ec801466fa03a042480081e10162401c02e8085002a34cc6f987bb01724da4994889526ca19bc28f8ea52022193c1ff801327fd3a9628f810920020784018854f0a8a406480b878b2bca52a480a466f8162401c018866f0c9e10348084e75a022193cb944df38216042425184a1093a4064808901325865b0a699d01d0c8219be084900106ea02c4803810b002a00bc54f9009063219ba5a1c10b021200c425184970942406480a901125864a1254fc35904cd19be0f0837500ba02141288345225a0d7c6f987f526fe20bc9b486d729cd199e333866f0e8521b61a082668fab412c0a84445805e0922165c023005203cca0b4015802a0a64058c02f048d02be20f93211ead005614c8023005200bc007900705560a74151901d2016402400a826127f21bb200ad0070546402414c802f04ce0aac80e84b1202612d480883bf096e4064011821f202a0a8c804829d20160aa480680b1015e03e4018801b00520d04bd2835520025d6c3e887d510c2111480796e9200a082c00a803d29923d5a10fc2ab203a003c25593d2843b21b42a69019043a087c5229017043600cc00e840b203a402406184ad20261a841658a9d8bf210d4a608ec890db00cc20647a78c8e0aac11f87f910ea20cc3d344cd8c8200bc00e800f054a13347ff816702be5a143b2816904424aa49859009200a401c03d8f57153e5a02266c497054a1904019805b15022a7480382b10436198433796912012406c04382a70dea1eec452889710da1b6c3509013095a1144279845320ba133254eca81054a0824015800f05562a7404380892012404c1578215095a4014a078f57200608fc0b78a9fa67a1e949e04a9d8556016c24b82a504124da49bf831d04892a060ec900294f7125c250849d202a4044809809111e114a60f287a900b60a949f290090f4a21140048011114a0aa414f9007201614a47ab824f0c8219b447090108a53086c127865d0a511f2e0f2805b054a00040038003007a054480287cb0f8a57fc427864111c24044336901d092e0ab49b44a1180ba0a9418c940726fe4f94505c1db2005255e1578956940f12d400782b5281e006403d4521a00e082c80896a10ff24dfc994884f140e282c80c85210a5644e2505d0072022082cb5087f525624dfc25082ab02d2017480181d5202a0a945059017031a4dbc7ff9369063a52ba505c2a5200e404410596a10ff221d48018a8114061be4a64900a940f1284155864f02d201748018a8d07fe0ff4807800d0096281c80c81d5202a0a9420d87bb26de405a503d00303ba52949b449d5a00603d403f816903aa40640ee800f00c2661c4b9901d09464a5c00f94c9201e4d6480287170c822754803820b0556281c80888f1094e4a3420482b30bee147c11f900d0fea1e2ca564a0782d2075480c8a7b2d42405c3fc818d109e3ffc2958a8c93ab03d46ad4973856a4e2a49ac7f9267a213c3d283f9000e01c23d9cdd1083e0a94250805f054e021c45287a5126a25cc32790072bfe1eca4b9c087054e12841529408926b017c15287bd109e22943d2841f001e19044708b4307fa001c7ff851f00da22660b4816490df0a9402f94c92006403c0ee841326cd) (q (ReplayFast.packedGroup 6 0x1b480880150c9e128432c810d2016397427b8323033e4032086c65900da404405c900701523ffc0ef80f9055e0acc804900d068a0c8c08689028cb301b480880b9200e193c0548fff0cb20c74222465981523ffc05c9007063a13da328d3e7202513de0369011094202a47ff81df002a021405c90070c9e4d2a222c06d202202a47ff80f9004600a400780d9054a035c80a84a9094a406447f9012817300bc05c84451cba5c8c8054445817213dc0548fff088a0adc15e82b120124034805831b0711111605c844489ef01b4808802f09425db480e40b9805e64f405c4387a0964d2205cc02f017239741c340b9805e0e1c80680b92036197480e838b00da404425083892012044c1a09776822702a47ff808500b6044a1c4c0a91ffe021402d83450227537c80140b9a01a0674036901101523ffc0118029001e19f408982bf0172123c24980d7202a03d4079900320163d5c1a1c16f112502e6054806d033a19f408982bf0bc63ffc0ef808500b6005407c80b925620e2c3ea4113b1f658d4338873d02250446054831d1ffd01b603680a91ffe0444087419f85660ae480590091cba40e2088c343022201b40548fff00b600bc336866127325b74123901d2036402c80482bd0dee397480681e5033e57dc1bb88112f8d0d0e03680a91ffe0e2456e83431eae123c0888031004600a400784f701ae0b04721901d250a58ea27bc0f301fe405424a90188713400c05481711ffd0d0e0548fff02ea0d0c05680b5091e044432080a91ffe005407c803100e6102428f815325625ab4803866d0cc2407480d8dab0ca10d0e018848f01f202d40548fff0f4a1f044478152848b4034ae2900882b302a47ff80230052003c0ac4111806204442054159a90203d480693f30646401a0aac6f30df251b480e411180da02a47ff802f01aa0924087c31d200d01b603684b3203202a47ff848f03ce129c80a82a501f20054256901301124d240b480c300364cec1c4406d803601b480a810f25163d5a087c111201600c420484f70a3e102c0548fff01f2055429e901903ce056495881751cba19040548fff002a5ab480386670cda043c80e9001094664620aac11120163974018840b0c82102427b92b50152005480b85592ba2055495887ab2d5a401c330901b087201ca088c06d202a00c42058409004600a4007811101ea23c44b98e4280db00c42058641081202a47ff8015054a1a7480c853d202e1ec47ab865902aa574421a900b0f924ac41a193290f56401c036800504891ec607f81732005196601884090d3a406429e90170152055495895d1086a1eac32c469d854a00c42058641081213dc28f80a91ffe005407c81e7092a4dec0428a472002401c08786668cb339740394343805e003c08882b10cb105560548fff01f2147c29e95d102a907ee6c4934a822302a47ff80f90062044415882b3055e401c80690090812102c28f86412d0605463e3912c822302a47ff801501f200c40118029001e035c478940f01b240547ab900302de07640a893492562021400087ab200201b40878111086e4abc80d419f810e02a47ff801501f200a4017800f03ca067c80581fb200e0ac41a1940f1eae400c0b7838b2692196653d87b120390e2e05496c88687067c80581fb200e0ac40548fff03ca021c02d8015005e123c25984ad096a1eec80c9013203a225c350878b0dc20b2e320824883f702a47ff81e5010e016c00a832303f6123c25984b50172406480e882f27c107ee0548fff064608440cf900b03ca021c02d801501f200c416587ff105a4da412c838b0dae40745038f57200605bc3fb419f81523ffc0f2805b01f200c40cf900706460d0c165882d03f50d0e24784b3096a57dc80c86592039067e0cf90010222043c017866706861a2606a82488cb320c49f04343833e400408781110cce50b2165c7c526fe0564a26912c833f02a47ff81e501f2067c0d041fba9c6400a0cfc0a91ffe0794043805b002a00c43e887d30f8a02e42478109200e067c20582bf091e00c47218408833f123c0548fff01f200c4017800f049219b480e8497202a0b2c80184092e1e3d5a084c7d126fe0844191823c8153067c054901d057e401c160900d05764024a45819f0152407408490010582403415d9009068a0d0c07c810d821a1fc2054c19f0152402c15982af05624034804900703f61fc432c8641063244b232cc1fb0fe2067c054900b0562401c159900d055e402432c90110632240a32cc19f01aa50b20fdc1092002067c054900b056640341579009068a0d0c07c810d8f9e0682054c1092002067c0549007057a403415b9009068a042c1af82c507420eb464340a99cba0d0c0cf80d5021240040428015006202a480c84a3021a3d5c0fd901128ea397481c900905725ca480641fb9cba193cb8c88c3200904361a1805d02124004042801526d24d943dd9329001e0434808864f2d42004c00283ff2636147c44c410d868604248008085002a067c06a810d021600c400781fb0c9a4abca39901b0a8a194621c90168c9b4ff45128641078700fc79041fb8062056c20440a9806202a424b84a1202a07ec80840a980ba39741a1819f02124004042810d0216005401887bb265202a4806834302124004042819f01aa00c4a308e748153035406082b92012084440596a11eae) (ReplayFast.packedGroup 6 0x404480380af200a082c1c4901d2d424dfc406838ba0060dfe1d495b8815f0a7402f82a5091e00540078807203a12c425b9013203202241df80af06fd0e2614e84b1202612dc80c80af01120a9424792bd1eae00f46e88a24870f40742589013096e406405783bf0112017c152848f002a003c10d900905360dfe6e8936926ca43941fb4347a0161bf472e84b5095a407480982490426086c80295cf20110d16ba684b320160d14208854d04950d16ada9017086a0a9401983b7078a0f3480790130922093cbb69009203a1be44f24343abea4012180d4bf20310b2e72e8015001e1ea4039816902be5742133c3c51cba4294268901b0df25cac80e424389760a7472e80590c82310c6c49013114a36dc24b901b0cb640720aad00f007e10d40aa8a212d3906867ff81e516c50566211842f0df50436948900e804b0094803407180e2406c086870b299d0436805870b0956003c08690170342090c06b808f2012056450a90068487405c030806300ce3d5c0cb95d12022108c4914159a02e068438584ab04862ac40ac424386024d1a0acc29d1cba05620d0ce5d05320b0415d82bf201a402480383190742501c0acd37f267a20343d282c904d640149ac8f57030e01cc2178423201e40441e2972a821b1c2c25584e520163974305901920064ae40ee8159200e017408686410dd60b0415d900d20120c649c893e4832730747ab4159801e044e15f865d2cf904361d48e5d001e017414e8e791f2e40247ab808f0576018406b4071a0361c2c25580f5021a19044ea865d0cb63d5c803901109c213940888071202e182c80c90032572037c0c09231324e403a038c423030e044c8078467202612641df83f9126a213c9a387af201201c44ab9380822700fc1dc800f030e0f2c0388fff0f4a018c422806d01520fe2088c4e10b8e1392086c4ab20361c2c2ae40f9802a003c0b0851f0a9e179c80c40b995861eb2015d3870d8e003c15e96dd20121a8405c90110cc25a5c80295bf20160924015821d11e2405205cc83b256d02c621295bc815b003c03289dd20121eb440887a510ae016401080d727e60afc15e900b203a403472e86f7093a53bc462837f13a101b607a897280533d5c05680b5016e01b4054800f00520ad4a0a40a9802a00ac00c802d01220084809901b0932404432d969880db0194b174029a0063d5c805806d200e00a47ab8023068500a68018f5700da401c247800f004602a42fa80290b5e404c24c90110cda15341244029801e008cae1900100520d041cd40a9a0063d5c0b7814b001e182ca7a9017032651b4336866b0cba4044863852521262da2036c0ad016a02dc9bc4029816a123c2fa851f276223ba011c2bf0582401cb7c900c802b01b480880b92002005424f84991c8e406200ac0b1200e044480c806d202200541528e5d0046405480580d502b20ad4157901d2012193c89696cd022500560548fff150202a47ff80b1200e0c740548fff002a03e4014810d070d00a608890190172400401480b1200e02a47ff805b002a4da49bf81a1203a0aeca039008834301b480880150c9e090a058c0b10222406415b9009057e407404380150562402c72e80a91ffe016c15e900d03ca1ef443081138172400403690110b5e4adc80940298112391a011c0230052003c06c82a501ae12a480a4111805e0444803993d022505461aa977682270444803802f201a0e2c0898e5d20160ac4165844482274034036901101f202a47ff838b126e1f14088900703ce14ac02d801526f64f9480482b7021904460888113201601b480881a1203a193c0a880a91ffe079c295801501f21114523937a82a301b480880a91ffe03e415782b3201240341918151126d0686089900b056a04340d09002821b02e4800802f010e043480441a18226402c15a85e301523ffc0f3806d202214ac00a80f904cd044e0548fff03ce01b4808852b002a03e472e900303424074089826782e22122089c02f010e40240898722834339740548fff03ce01b4808852b002a067e3278108822702e4800806d202202a47ff80f906820d548068323126e50aca71410d835e099a084d4f128a60ffa05cc06d202202a47ff805b002a02140ef80b9200e0e24805819f1cba190408490190a56127c3de884f28260ffa084c113201a00a41c4900b0212008c0078e5d068a067c086901d017202a40ce98fb00da4044018801b068e12642499013202a136433b870b2ece06821a3c113201a0e248058109001e39740548fff03be021402d801501f24ea43e7834682270e2480580b9200e02a47ff832302250e26086901d0172401c0548fff03be0054014800f056a178c1a2940f26f23d5a1a2c10d203a02a47ff81df010a01b4808805b002a123c25884b709561ef48099019202a213c1df852b015e0fda0cfc0a91ffe02e4803831d033d06861cd97a52e59067e80581090172401c036901101523ffc089900d033e27b47ab88e92005067e8058113201a3974086901d01523ffc0ef808500da404400a80f9004600a49bd852b20325a4c86241138212397405c9007005e067c1c4811310da40220cfc06d202202a47ff80230052003c247849301ae40540798f572df2400a084c10d203a02e480380a91ffe077c00a80f905820aec8069009068a04240d0410d8172401c0548fff03be)))) (q (q (ReplayFast.packedGroup 6 0x406425390150bfa00940b98ced19c265e4309417381860094a1294c73049054e07f84ad2026022480184b32032077425390150bfa009480d86f5054a123c06186c7058a0a8438f89a70f36531caeb40ff804a406c010800f01fe401c0a9900b01e24fca0a9c0ff200e43648018153203264f480681db074a061480a849702e50616079807f02d207520b9c02520361bdc16286c7202a1c7c4d589a72639054e012901b0dee0084120900302a664f4806415389461e2c97c86df10ae202207fc02520360084120900301fe40640ee8173201a06148058e5d0dee054c97c418581fe40640b9900d0f16400c0ee84a3004a406c010824100c2003c078940120124d1c81c87f50ff20a9444a8833202a1b7c9be86f30d42139480985f724564e0a0b9c4a3004a406c0109003001e380480582b3281d03fe80180ff03ae37bc80040ff804a406c010824101fe402c72e86f700b6054e02e8025203600840308015101a20249bf94ef047e5a8c8098209200a0f34024803481ff009480d80210482018400780f12802503c80482b3201a0c649a387f110b203c40b980ff265e054a07fd3470fe24dac108900306f6096436b903903fe03fa0b9c7f302a740042d79013093a410c95f410f8a8a058202dce5d157d012e14e8493083a192c852887126ca4dfca374025804a40541529003030a3ffc0ec805b0096402c9a6837f203a043c808865b2e5655bc00f8523202601f480c95e90bfa1f8c93c410fa00606147ff8171004a405480191bd202606147ff810f0a5640640a9808516c1054e0878173161e012c805934d030a3ffc02d900303b2009480a82a5092622943f1810f0a56406428f837f203a46f480984b1001e054a0b9c025202a0a9424981851ffe016c80181d90096402c9a688a50fc614ac80c851f06fe40748de90130962003c209900f2d36054e93c85f70be9043e80181851ffe009480a82a50096402c9a6849303b2121c0a989c92e2a4d3c2098011201e0ffca6386410182093408741538096402c9a681851ffe009480a849320060764152848702e6405c1bf901d237a404c258808700120034804815304aa0ffc15d87c50826190437587e5201e1084b4d90190bfa49e20b9c49303b205cc20d852507ee00344e4437f8096402c9a68025202a0a9480181851ffe076402d84970df20f2c808837f202e05cc50185252acd0dfe8088025202a0e2c057837e87ef05cc20d84108797009480a804b2016400c0c28fff03b205c41d480ff203217f42f187e900f72044adc404ba006661c0129015054a06147ff81d900b603c4025901d092e509494b807f02e2401400f819500f64044a589007063a0aacb70968680f7009480a83f107161482025c025202a400c0078a070a9a40448de9012804b06140799357030a3ffc801817103aa4064012900b00f64044295867d00e2275438b8697203a4d8c2cb8cdf19b21b3c66d4025809619f4038901d030a3ffc80180f302e24a5c00f928529620092025d34d1cba19f4038901d030a3ffc801817103aa406425181d920224a2c295801d0096121c8078a8d0772401c1ff8641049506161e59015030a405c0c6979e830b19f41e5901500e2407427b80f307ee4064251844526b2401428f900300c2003c0c285fb0b16129c03d900b0bc61fa43f18811112223f42f290090f165714806407b894e27544fb807a8b17400c27b83cb202a0fdc80c85fb030a19f4038901d0946111428f90112516012c80796a5082a212c3f3888d0bc6162c805876913aa1c5c34b45e39cba49121fbd00303aa15041fb4445a006077480c936f03aa0fde0c29016879713dc80183cb03ba075c80c90010a9e40448de8e46879713dc00783cb201653240789987088a15341fb901d20321504257854f202e42b46df444589ee400c80991bd20221514222901687ef17441e5900b2992403ccc384d9097613dc007854d203a0fdc2a290170c2a109c65743f7892a17441e5900b2992403c07884d9054a12ec27b851f2022104c1dc83f710964d9444a88710bca134436786d300fe21bc0c6861514d9153625882b5281d13de00a800f02cd111680984bb0796402ca64900f090a575cb0b43cb89b24d3480182a50976005400783cb20220ea42228169031a03fc80c8615092a059c80183a902d2081c3f1934d058a154c2a584f7114a017452a900732b60eb227bc087010a295c804900127260eb2222d003054a12ec00a800f02c215142a79017203218540c28495125a24a499843cb888a403c1e5841b202e0634b4d44d9a00600542fe85ff275a4062222c413079510460ec852504a90f2e80183a9058a0ed464a438b87e20e2c9b284112016111480783cb0c8256ec1bf4445a98e030c1bf43cb8926104ca23438b8716400c8de90130796402c208c0f11ab50f2e3f29003031a3ffc0ec849300be0a94150927926d217f40428b6120310e2e80191bd2026124c9b1807f2d3601f41e5900b0186403c00f9365082621c46f88a5a86ff4044801838b200e201c32790052d464dfc406837e871722bc80d9003237a404c04886f905420184249805f054a003c1c5880d10224d941e5818d1ffe07641d487bb13562f3c4c343cb892601fcb4d807d0182403c00e84130772092432083f88713400c24984b1096e404c80c91bd264217f4852901a815f) (q (ReplayFast.packedGroup 6 0x5a8cb90810e83f74e64b6e85e083ab00947ab97272005043e134820b045103e620f90a680db043c7ff404b80da401c320805b203603e40c2901d0c9e4044ab7804b202a1c5caed9291094e0b8408894d08097016c80d80f9030a407403690070c9e4044320956f202612740448067055600947ab8059002a003c15281d5055e500416f84b304fa4064802803d1ba2012c98d41d5854a016c80d80f9030a407403690070c9e4044320956f2026127404482ab004a3d5c80482110d4203ac80783c5251e1034c6198d9203209a425e8a9d1002405cb46867e81d71a8425d849d007e10ac22c80ea830b1c34a4140f980da401c320805b203603e4386871705aa407480a82ab0c9e40440078a7b004a3d5c02c80b92ade12cc80990190112211a07cc06d200e190402d901b01f25234171901d01aa0abc327900920224a3c807840b2ade0edc8098185202a576c08886c10915061624e80251eae0a942158ecf13c903e6036900705a2190407c90110c9e1b9c80e41738fda1eb207cc05b0c8201b480380f9202a003cab780b9096605cc25a901c82e740648098491011200947ab80590556211a05cc0670172035a07cc641001e01c480e864f2022129c47880b9805a102a036c6412e99016e02d864103aa016c010800f0c8e192c80e9011056a50f202dc05b00ce01940128f57202210948038063141a3ffa02dc05b203a008433e80251eae003c0b980b9200e19d4155806d2802035c804880f0566021c9a3900d0fea4dfc99e88950f4a0614039816901f23ffcae881e5064636ac0fd4185804a3d5c2188439201e405c4e18dab2bce406205cc17300b6407401080251eae003c9f980b920224c5c80287eb0309078e0b4815e81730ac40108015001e23c42019015017200dc26692aa817300947ab82b10042003c4789015086e1bd405c90a682e705cc0ead74d200d06160128f57007a539480984a5041e40520b9c05b203a00947ab800f055601b4a009009101e4d1c99e87a5030a40442508172830b00947ab943f004a3d5c1e1806e80db0aac01080251eae003c06a848f00da05cc80888f1096612b480a901920261bd421b8c430f4e078c0f482112002403480483552bb2082c8024173884a5aa2036c025101d016e01080251eae003c03682b5202a035c2589013096a40449f3884f0f5e10dc152805a82a700947ab803d01ff4c5c802405b804a3d5c00a800f00e6012eb339002804b003c03080252036008407f901d02a61904025805b20160ad40c286e301ad016e0a9864100b64044012901b03aa05cc80a41d58096054c320805b202203fc80e802520360084030800f0926107437e8209057e035c2588389202621c41df99848097054c07f901d0096401c3358665004a406c078900b01e6405402d9011083a124c320800f03aa3ffc26c90a510e24d941fe851f271d07560a9804b200e03cc80a80f120160364320805b2022009480d900303aa0a6c16641d583b21074249805f03aa2114452800d07f1075637e93d48097016c8088025203603cc80a841d092603c480580d902a61904801829d0482012a0a9c05b2022009480d900302a6401c32581d501b203c4079900b202a012c14e8493083a090626c96b728b9075602d9011004a406c0a990070c9603fc80e80212006018400781d50412402c03682b50a9a405406b90130926107425b83bf20320fe494a93128413401c02d80ff203a009480d802100c2003c10480d7095602bc80a4209804a406c02d90110c9603fc80e900305760b04804900d268e4aec97c41d580b64044012901b02a6401c32580ff203a00848018061001e1bcc0c2900b0dfa405425580d7058240341d283ad193d061602d901101fe4074012901b0042400c030800f00da0ad42a682e7202a035c809839d054a124c20e84b7077e40641fc81dd0bfa212c9b287e710e2081c2658169155a575a0a9c0ff25aa407202dc0ff203a054c0c2805b200a07548038c492ed90756012901b01fe4074503900b02a603cc80a86fd20060754439881125f2403472e829d059e0e74c3b405b830a009480d80ff203a281c805815301e6405437e80c12bea401c14e81d510e6204402d41d5830a009480d80ff203a281c805815301e6405437e8e5d096a075420541ffac863ffa0c2c025203603fc80e8a072016054c07990150dfa39740108061002a19043369007053a0614406881326fe21d411f820904164014024803503ab0f141e6900f202610a44ef418581fe4074503900b004a406c3369007053a054c07990150dfa016a0a9c0ff203a281c80584b5004a406c010900300c2003c06b8299057e0aec16090072012403410881530c8208fc9bf880d285e4a220a9d00301fe4074160900d03b60aec8048087140e402c012901b057e401c02e82991cba054c80a86fd25f22034404937f114a501c24884950646404c80c8fff079a19ba07fc025203603fc32086470c8a401c80881d5200a57d4060818483ab009480d80ff0c8a404432390070c8207540608c4904910756012901b01fe190432290110c8e401c0c2d2972b7627da0a9c0f3217103fe0a99015004a406c07f901102e70e548078417072a03cc0129355304a32c20a9c0ff2022009480d88af201603c437a94c7067903fe36380ff004a406c25390150dea054c80590030966) (ReplayFast.packedGroup 6 0x404420f806d200a22bc80d8633201e00fc012806f1ead01ee02d901500560adc80482bf203a03540128f5700f62864330900f2ade03ac809407b80560afc80e804b00b6405437c82c5004a3d5c80d871f086e32d2037c0f90f5a0e8403d406d810e016401e826b041a01bc3d287ad270e2044adf93a100da0b241bc86cd1149016e01582b720120afc80e804b1cba00947ab805b20361bdc05690050ffa01b4350880d20261ea4aef94e1201d02b6025802b057e407402d901b0dee0af480682b7201202b40128f571cba577c80794e10f5a20445a040ad8426012c0128f5700560adc80482bf203a0a6406a80c700ca005480986a1015a53848078057006a0f1480884251965016e01582b720120af480682bf203a012c02d90110cc255bc80986a12e96402472e900507421fea02dc05b0162577c80940b180560adc80482bf203a1a8402d82bd201a012c72e82c50c6660041d2900280b700947ab900f0832016c01582b72012012c162974b2672401202dc02b057e407425082b7009639740128f570c82016c80995df201e00fc1dc84192819016e80e9009058a00947ab86a1196610648078633200a0a3ca11402b80ca003c02d901526a2404c058802b202102c602d901500ca003c25380d7005a008480d8661295100ae02d901500ca003c01590190952277406b9009004201c4105402b80b6405402580251eae00ac2128071203a374415083bf0932022472e80251eae016400a800f26d24d9405890e507fd02c61508e5d004a3d5c02c94ef0f4a1904afa90051eb64f02015c4990112016c80a8065009639740128f570162406c038901d054200ac3cc8a250c8200f41a1402b804a3d5c00a800f03d2079c8068fff0056057c3d2816900e502c61df804b1cba00947ab800f0042035c255901d0c8a1bdc56780b1102222c442788c50d161ebc19b405b80ca012c162800f00b6406c01080d701720d1c80888af070e092205cc0251eae406c21b804b0dfa12ec16280b9202219b438f8cb4817319040128f57086e012c37e88af203a12dc258901920264f9c9b28871074d016e025805b202202e4320865d203a03f40128f57041203e207ec6f9092600947ab841f1cba1e943d7884510ea09b205cc05b2022012c16280251eae003cafa9005007a03e43d68811224209241c3967c80db0a6c84f405b8cc2016c10e824880b7198400784b50171012e805805b203603f402590070cc25d32025c10f202a402c07e80670096003c0369005022640249a387f126d6061410790130122035c15a82b3203a403424b8a10841f01b480281132012402c02593470fe24dac0c2810f202a03f4033805b2036003c2488a11201a0acc06b89a10cb6082e80e86a11349061610882a3010e043c80a900b01fa00947ab805901aa123c25984ad096a4064809901d097a211c9da4113821e405480580fd00ce016c80d80251eae003ca0081fb0c6612b4379900f202600fc2158a2080db043c80a900b01fa019c025800f00da1e9499e96812d46402480e84b5280101b60128f57007a0a9400a800f214e4f0421a816902ea01b480b410fa016003c02d901b01fa129c089810f200d044e15886612cf9043e02d901b0e2e03f4253818500e2407400780672802402415381112bb6114c025821105c60acc3c4900d08d611e4809900f093a1a841dd844710b6217c9bf8801112e44b412c83810dc103f6025805b20364044087811300e21c5c80e84e10222061407e82e308a612840128f57055e40243c4846b08f2404c80786a10832111ca0183f881fb0efc1dc80fd2025061627081112539044e08790110096003c80a81852026044c8049401004a3d5c9f3884f0f5e107c1528ad100e5044e0c29013202200947ab9015083e043c02d901b001e082c803811327e629d480e420b809600947ab93e7109a4ca49a34185a02a0614087800f01224fcc8039011009608a480e820b2ece4022105c493004a3d5c20f82a505465aa20fdc2af152d0616087800f01224fcc80390152022016c80d870d045240720a9c2af2d7d043e808805b2036035408787870416054c0c293cb05ce407480a8229200e1a3c4ed41538096016c0128f57073a054c803900304824054114901d096e07ec80c820f109508a61558228848300947ab900301be123c06a80cf0192016400a800f00e25054252821f203a406480981dd01124da49b290e52be508a60128f57054a3a7a0fdc0251eae01c425886512029054e105878713b6016c80d865d203a082c16c8269004a3d5c0a9901504ae40643d982cc82a71294809815303f5082e02d804b091e035480d80251eae5234171901d0de61c5c80a82a5083e1e5453796a1200e082c802803d01f21e943d7884510ea4f9c2689013095e40642fe900284171a3caff410f80b6012c808901b004a3d5c087901504165234258901327ce213c3d780f9007a0a24802420b891e40440128f570096043c80a82a5083e1e54537901d2d42401c1059013095e40643d9900925a61e22107c7e70709082e2479011009600947ab810f202a107c1528a6f0f2a4074b50900700b6406c22184b904ae1c4c3c4410f80b6012c06a901b004a3d5c0388717094a40741719013021e082601f803d0f99043e13481fb200e043c802895720121a8446f41fb83aa1e949c381fa821f))) (q (ReplayFast.packedGroup 6 0x947ab800b0f4a4f040bb400b908a13dc805851f004a3d5c0059019093e00ac150829b203a5974804402b800a030401186410499008e24f8845000a03640128f5700b20ffc0068dd11149002e0128015297d001e2b685791d2100160039011001600142598de8800b001c808802b200e002c0118fff03ca403400780672b8a402400287a5267a5252011c02309ed00160118005202a001c80880251eae00ec40f4023800a4054003901100ce00947ab804b0056401c72e800f00b64034ae29009004619049a3933d0f4a01b42a29017030e5152036c0251eae00ac8038005202a003c003901100ce016c80695c52012008c3209347267a1e9401d900f00163ffc0ef81e72002406404685490a7a035cb2c8e5a8047016c806800b000a40540039011004a3d5c02580231ffe079c80c853d202e4a3c0aa4023800a405401180072022012c72e80251eae15142a79017203210d42fc956f0596404c43884cb04ce575a02dc00b000e40440f281e903fd002e00290150046001c8088067009600ac803829d004a3d5c72e800f00b64024036900f007e10ac01d8a250f4a0224005933d202608f425695c506324032036c00720220f1402d9009011e001480a80072022019c025800f00da102cae280d70812403415d80e880db00947ab8059009639740159007053a001c80884ad202612cc80c95e91012001480a84b5203a1be4167839d01aa003c0368399201901b6025802b200e0a7472e80251eae01640039011095a404c25990192bd220240029015096a407437c968e80b7001480a8023000e4044025802b200e0a740128f571cba01640078087042240e4afb93690c82200444b87a90076403c1e2956f2942102c809901d01aa1a8437c931d04b21b741ce837b289e403201dc03f0856429a002c023000e4044033804b0056401c14e80251eae397402c800f094e0014038802101ae0aec804808700764da481c87a90c825384086403b800a001c8088067094e003c038802101ae0b0402d4005800e404401d8641327200146f4854f2d8100ee01d9013203a001c80884a7001e019c002805b2b8a4024350802b200e008c025829d268e1fc43fc885910661b6c37984e108a61122002c03b202602240039011094e008c033804b0056401c14e8e5d001e01b481c8005048901b6025802b200e0a7472e803b202602240128f5700b2008c0039011094e19343209291327205648079017007e15147b5931a800b008c025802b200e0a740128f571cba016400a800f26c24d2c00283232636078c7ff405b9416403201dc007202255bc320802b001e001c808806726a2012c162901d00760b0c80683cd0122129c0119007053a397400a92a7256a147c77d8fff0a96088401a8037007640340039011254e008c0258e5d0056401c14e851f1df63ffc2a790190f1607a42a29017004a3d5c02c90f3136e4c6a01dc00720220f34253802300ce00947ab804b0056401c72e800f2b8a4024942956f0c82577c9a38e79201e4cf401f87a5007610bc80b854532ba3ffc0f390188047001c8088023202a01ec054901d093a5a72011c06d2032012c0159007053a39740128f5700b6008c0d0900d000e40440338497092240748098091218902a600780072022019c03d901d093a404c9a88e43254d01ee0369019009600ac803829d1cba00947ab805b0046068480680072022019c05490c480db012c0159007053a39740128f5700b6008c0d0900d000e4044033800f092a128c24d9015203a404c16093508047016c7ff80072022019c02580251eae003c6d5901d00da406424a849b202a404c9a88023200501b66d5901d00b63ffc0039011004a270c29e900f00da00a480a406d804a3d5c01f80b5000e4044025802b200e124421590a720261e9412196c280b70054007815f000e404403380251eae012c01590071cba0054007816902ce15142a7901720321254251849b202a4074809807101524d4421c8073286a0aec3d2900d29364022003c015001e016c05a800680b700ac803805b202a01bc0128f5700960a740368e5d2d52108c80b8aa1200501b600a800f000f01b4003851f02cd01be327806e800f01b4031807b0932127c8098007203101ee02d9015009600ac803829d1cba04240cf806f8c9601c480e400780b6405425480251eae003c9a880070832501473884de800f016c80a804b0056401c14e80251eae3974a2d901d00e20aec3259009268e1fe499e884f0f4a0fec003803a80db012c0159007004a064a02dc3f1009600ac803829d004a3d5c72e800f1e0a02bc20f8493203a016c804808f0576035c0318fff1502243c02c88a526d228949fd87a526fe0014039814d0479016e0159007004a3d5c0258f05203a0fc4057805b201a0b040368a811ffe52740468ad480db00ac8038211010e124c0128f57083e012c14e8e5d00b2005400788a526d24fec3d2937f0a3e01cc11e8169029a01b202dc02b200e08440438493004a3d5c20f804b053a397402c8015001e016c452936927f61e949bf851f00e608f40b4832300db05847ff405b892600947ab841f009600ac803829d1cba005400781e51ffe016c11e87f9267a1e9401d8073000e05a40b0851f2965016e0158319200d00ae0128f57009639740158299057e407415b9009057a403402d901500f6) (q (ReplayFast.packedGroup 6 0xb2c2ba85811d650b2e5b3856716d10b268f58b911d6a2e242b98ef6858753b482742bb8c3a393215bc55b020252620a2c0550a224b240a242a98d2a0a9635d8638853f0c2c39d9504853707b41cc4289b0ea0c2a136c5990ef50116022819084d7094ca7f426789d21d443d0425983560e6a12bc7090f1109562a0990c8493197496a42458eb6220c45495fa8487090c5e583611791090e1b58365180509061b983671a5d08fe03397d0847b1d1caac42299fa6115c7e8421fa04a43ea10ec3d10811086e00e802f028108464dc82110232047459d42119716045c6e1420f8b821232106c27d0092576497a93aa84170384b9383a9278d08261bb83811d1907fe0e7804d0399041e08397e283d317b430a84a70aad078e352961106910756a0e98c506ad068635f9924833f5cc49e44193a98a08cc036418784663b320c2c04d0141060e1e8840c80f708cc3c3807b2ab60c3a0bbc4fb09f24a020b7d8a50e8505866f68dfe82b30ddc93387a3075505567458e17064a36ba0a8c5792151044e23e8710821f1afc535410da98a18ea084c4c50dfd03fe35e927281d704e407540fdb14a0c3a07cc63b0e7e0c3a07bc3e92e3903ae118954281d3171430b40d98d6a60d205cc031003e04fa05bc0b7212e05f47c040b782da05d47b740b587e6195a059ca6508563f82058cf3b1e7a5f22057c6bf0d8a1382056d931125502a6275994e81231644a99407b87ca0fb42898ecc80e70bdc094954480e30dcc35c8db480df0dcc35c8e4a80db1b0c31e405b84a60bc41c083650691012e2e695008077094c8ef402983ea17d2012c231027a0c3a011c0ef013d00564d98a3d06fa0e045ac401388da558400f9810801f037cc48400b88e657f2002c00b1ffe005456e8023200e002c7ff800f000a004c98b90050c920b32009c023200e002c7ff80251eae400c0b7800f016e001406c900b01ee0a8414d8013203a40248088071049e14b4320901324623a6200ac023200e002c7ff80251eae400c0b7800f000a036400a803b201603dc150829b053e004c80e9009201a4044038821b084a01cc01487a52852400201dc023200e003c0058fff000a00ec804864901fd00ee01d900d0046401c0058fff004a3d5c801816f000a036400a821b005240049ef8037007a401413e89fe8077001407a90150046401c0058fff004a3d5c801816f001e02dc05980d9055a1f2c80e806b0f4a14a4a9f4029abc256bc2e18a708047003c00a82a905464034804802320025a9caf0402380163ffc18e800f000a02f410f9015004a3d5c801816f01b251949ef92b1007e00f43d5900f200a01cc31984372035004e007829b20120a8480e829d24e2401a007c013004a01b400280f70052404c801804b2022002c7ff8f57001e401c01187a50f824cf4953956f0a3e1904ad888ee8053002c7ff8025093a126c0144023a006003c803800b1ffe00947ab816f00da001407b80130096404406c806b0046000c80792912e5e190428f96ad256223ba007c00b1ffe00947ab816f00da402c009804b2022001406c80c1001e401410996972eae406c80e8dab00b6405c40684392815003e0058fff004a3d5c0b7806d2016001406c80c1001e4f043d287ad270e20440379009285e00ec806406f8f5a2044036900b0026012c808800501b2093c9388661203a406c37b88c525f20e74c3b900c80db004c05a800b1ffe001406c80251eae03d480a962f009640440128f57092a125c80c901d0cda0d1202dc00501b22ac4462404b80163ffc01284930942127c80a8029a03a00a480c401380163ffc0128f5702ea002c7ff8a81002500ee10694188027004c025900700b6001406c80251eae016401d931a80b7021c042900902a24002025c00b1ffe001406c80251eae400c0ec93788027002c7ff800501b200947ab900d03ca400c0b780130cf2401a009c0251eae004c01dc03d200a084c002802b8182091a009c00b1ffe40340f280251eae016400280d900264d72011c0251eae00fc0ea4013a01a002c7ff80251eae000400481d50f4a1f040ba94cc801700947ab90030302002c27b8013200e5d343b2802a8027003c00a815f09ee00940118013108a0014005900301ea405427b851f01b200947ab8015083e124caf8896307fa407480986410c96406cb9f900905461edc0ee83008057004c4228005001603d480a84f70a3e03040128f572e9a1904b48854b202259ccae640238336151480840138f4a0014005900301ea405427b80d9004a3d5c00990170a8a404420f818100e5004e21a818300e5002e27b80132022151480b900b0016401c14e80251eae001406c802b086a4054011900302b21f9c0c186412d5900ae27b8013202215140128f5720160b2c3f2802389ee004c808854f2032151480b900b004a3d5c801818303ba17ec2f14013a016002c803829d09ee147c01587a5108a4cf4011803b00de08fc00983fa8077009407b8004804700ac3d2900b0016401c14e84f70a3e00947ab841f0846405480b806f0a82008c80c402b804a3d5c805800b200e13dc28f800501b200ac80c8541202e108c879807280570a7424f8dd1000a03640128f5700b204240379015083e00aa005c015001e002c0af402ba7f6000407c400b89ee0014060800b2022152c2a99690801705a400280d90182) (ReplayFast.packedGroup 6 0x24044da48598fd21644425991b0b2a264c4cc8561019a02f4031823305c63e2435d899d0d064c1c47288eb10f2215422087ffa5ce263a3f4c6e107621584c8d884b0196018c03083752b42064497581150b4226d43f4806700ca216433a86c70f1e1ffc48248599316267498397d511ca21e44d480ff1326265cc14898e90af1b04939484f865e25e2013c0cf004e16cc88e8788905f019c03180612dfa43f44179104909b1d343a98a2890970ed43704849883218cc8d048478b2a5eca238c59108e2554a422c6e10196005c956883dab420ec241dc06700c65bba41ad2fb2d6520ce34a950f0eea5b9439b96ca90630fcc3648fe6905f10ac7bf427b812a09ea416c59f2f65207e2cd97b2902716fcaa5480fa42246743259200901b04ec3e4480b8d665942404c37d2b2111c609b8470900f0bccc3348018276632cc9f46e18dc226123ffc8790ff7265c48d89928dc362544d78979019a032c1cc86e1130a033c34a8ac713521bbc4da837d00ca267436796551f091b8606680cb0732019c0328063131625e43fa86e10ff610943feca1d21dd1fee032806300c23e9c18e8f7a8feb019c032806300c21fd418d83191eea109487047f9945a3df43fbc1711f211fd6032806306360c6487346e180ca018c370919a8fe72874877831921c11fc635786c90dfd1fb62b3925483a301540e847eb97a60dc468747e98ea21d4c50b454d8a9a3fc4c919232832f04dc188819707624ba42c8810b0fc60ed23f2c1372a811f8ea1281908fab0b041d747cd8e7e1cec3a08677309658d20cbc13706224bacb3f87cd0176116c9aa81968f9b04dc18892e90e82146402b82f70f9a61ba3e9c2b90bf51f3e9748741026e1f3c2df851a8a9b4fb42a68fe48fa31f4473184c51ccd1f4626084c71cd91f3e09b831100ae4bac4c192e905ee1f341f2897f006901160e681d32b6e01123e6c2f525d11f2e36083e70b965c123e2c3710f891f262e6851c8f8f1ad4b2441b99ada5eba007d2271fd6491c9169175001e443a0dad09b037206ec0da902c80931e2c902402b8092084c01547c5b23a04743244397818a553c1cb46a38d961a8a3e1c32d18751ef692f8cf88f7720f43e145e58ea217923dbc0870106022483247b38b8a14723d8c4f10a35134604284d08f5f31e464d832d19b91ea63648cf68f4f1d0c3d1c4fb09f200d23d0cbab17820cb45d7421fa04a087c811845d22191e6e67c8c51058e32923ccd7bd01aa1b723cac5930c1d1cce82789e10c791ca624094e88e470d9c1b18be883cb1df43c08e8283c360fc7fd41df83c2077c0ec81e52249078639181d703c24342391d0cd21951c460ba816d1ed91bf684a817d1ef51bee2de861286a707b41a989468def0abc33146eba44a474c350921a8cbb197486041e783ba079c86d402b80564a5a370c31d21e9072e09181ca8dbf07c41d893a48dbb03d427246db8a3e5ec4765856f16e50cde3c3861684770cdc11d46d3810e020c831468b81be036c82444898b8e135c390848901da1a2a366d5292ef11a76bd88b951d861614788468b89125c7c241467f8aca4b2c2c3843a8cf3226c30046718d8e156a337c58f015119b6358823c8cd7250c735466785820e5a332c6cb0d5e589232ed8c32da519666848bd88cab13acabf46518b1a17fa326d127113a1d1c1ec84c10aee08f430381bb2cdd0fee1fd975288e311c48db4649ac560c1a220c3d909821104bd18069126117fe2f486108bf71cec3a0933e8bf335f42c18d748217042c32145eb8bd616e22f9c3810f21179e1c088ca8bcb1d4c3a68e3c8bc738ec3af8e528bc3049c09a80348b175f4c96d45818d6e60ca1a1c37106850c8e3aa83228aeb1594613455b8eae35422a6c41d0e651526357994484eb1acc13a43b98b8a0ee20abc0f502ad150636292e68a5b063c9a2452984d2297a291c5cb30c911362de844c80ef062403b452189625d9a289c5bf2a2113de041903089b313acca6447b81de11ea268c49f3181133635f98ec89971abc39444bd8e8a5e1225ac7612f2d12861b89508893b0d84c7542cb85963bf224dc32930f9126635d8d26879f0f141e7851a892b4a9cb978488892313acc79448d80a620d2243c13f02860154ab844738b8e185a059c0b314ca108c20d84151fa502ce0598473085e109c7ef4473a42610d47e740b381664852235c7370e7e060a22cc2bd0499024609b8090889360740a844478f3e0422222c5d51241108636194b488231d8cc2b4403a2b2271a1ffc69529465b2a1fec3d72d950feeac58f0087f3053488843f791e64ddc1a543f18baa0e049af43cbaaca30b406995a087871b3c16643bfae823cea084c6b502110eee3a3951c8773166428b43ab8b9256641d843a78b92185a1d2c61d2a610e2e3c792cf0e050e261b986b711f10e1e96e8532870b0dcc47c437f8b8a5f6a1bcc5c72fcd0d561f38ee2868f0f5c77140b3816648ba1a2c6af2ba90d0e08e81bc867b367419e8e050666393a19ec32506523a9a19bc3371e561b5479743378d961b3c794423b9e5a3cd43648f32835b020c02c80db2bdd055e25581ac8023036c01c806b0f4a1f04422808300b2079c24f970d0a564c6c008815704760ffa191c61b0daa19520d3c5f3034d0c061b9809524ee09ea16fc6b932f50b36b1e86fe85970b2c2b88b868597)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x274635d8789262217044e845eb8b7a17aa40fd31732ce091a037c6bb305a5e0c112881f00dd2996a8397831dc61aec5328a558eca015c30e802114d208bc52a83c9112129a6010867d29da085c279862494cb5e0c112982d0d7601bc01087652f063b8c02b861d103e08bc52fca550f4d21861b38365174d207e1948c67187231b4b278c5680df39fc3a28c7f187631bc5d5825300de4b9c63a438584521d147058d191c1a2fc440f83848ce7188c339438f871e218252dc6e3080e19d252ac0210cfa1f34202886c948f0f8ccc04a3d809e014c0e94a198c3a5ad41e295c093ff28644ff4a2987ce6602512c2ff06de1faa510c61f09de4b3250ec4c52c11286635786b71ac5285e1b7836306e234b44e38bd0942b1df43bf8f309427284c3428c411966094c6444a13a6b6313a424c3b10c22212430b4a11b0262c3a506c6c33215282e30f862107d1281e05f82e294071dfc67b49ff9e4e1acc6b249f793ee1da4c4549f78d0a1a0c67649ed961e087c654427584ea201443e418787d2061a4f2c5bd2ad9277e3a2868318962eecb388cbe93bb1aeca9649db97860db46534007800e3a6c2b38e9293ab07f478149d18d765b2ca3b86388ccf07b433349c98bea638c2894507b056141a4e1cc41176201bc65449b9ad9614343c449a58e7e26924d3c0210cfa269a4dad3852d3618fa4d9cb0f0d062c624d7c115047926ae1f39575329d26a635d92e6934f00d444a83e32d95269610b863893430494419499d872a5094ab24999aa4633624cbc5910151197630f865c91cf1a0c67044d787b21ae45f0448991ce1af426b8c2f0911264e1b8811d0775255e1d186028487090c4ab836706e634a24c7c7190f0e16ca0d3c4f3034d262e0ca8199008e4a2a4c2c70f0769260e2cd80e892ff65a466549798bd6040c2dc4973817e611a4b1c1fd176d24d6aa689048a3b0f5c92a43e9827a24d21f0c5cb07d2145c28a83e10bc10fa62e584ef09e217841f4851c92af0db4121494b81365a9a473c6bd11cd251eca58516928b1e1c38d4943829620fa49bc6b9060124d6095803492631ad4c28492b8baa5632324c4e9023a19242814929992a0cb46394927820e3932491c37302a1247627a8624922b040c0a048078d960422067c1ab05e6201c06781f52ae5243e2e2890e8cab163432a490f8b1a1842481c4d708e50de62e483b50762541cad081f503da59ec1bc81cf03fe558247fc09d0b9e073a335c1372cd50eaeb0583ab2b0908263358df90cd6082472a466b8cd60ddc4a18e1891c3088413246e191c21b846c548fd87a24aba478cdc51a0523bea9a89c691d331cc1978b0e890f13ac3124333b282121a0aac33302a911561938c72843f087c0ba8027804e5b7c22a845d1ec123861b1836f1a551f2609885cd0b36074c30b93e90f910cce1998df90652364246fc13b3195231698a94dc918759ec06b80ef29b922c60f687ff2cf611fcb0648af84360c3a3d8c37106e6340a052c0ed0149005e00b87b08f4f005c3d341b9802e06e2246c0170919178600b85e08757005c1d54187802e061a03dc01700f5043600b810c81fb005c07e4177802e05da0c9c0170325041e00b81068c47005c3114625802e18920b7c01702dd22a600b93509133005c55c4897802e644244ac0172989224e00b894a9123005cbd7488f802e6032446c0171b2521ce00b917a90e3005cc5443c7802e0f1a437c01722fd0e3600b838c90db005cc524861802e2f3a42fc0172f49217600b8c36909f005c775484d802e4fe2425c0172189212600b9480908b005ca13483b802e4b6241ac017254920ce00b9280905f005c94140d7802e035a01ac017006913c600b84f086670cccb79482d865631ca40fc4e90ace60ea3ffd9212cf51fee09781cc8fd3167c30b47a38f460cd41948b448f472cdc6ba46e186ca0d8c68146db86ca638234ec0a72cd2013428d42e5928a613a133c0ed05c908a63be8cb881d71644aa940cf81d602f2066c6db0d39032ec6b9678817b005c689952b04ba1e8a033c6c1253d019600b8139314d018ebeb86852ba61f1a013c2291eb9005e06586e1004e005c956883d1095005e1338017105a5aca030c62f0f11005e133891d0ba2009c3708017061620ec42283b4802f099c41a8016804f099c03180272c7e265a013c063004e099c03098392386265a030c0610466099c37080cd017a1a54b2240638ff6099c41980610dc2033405e82332c890186b59802784ce20b448e85d125f61fa43ff8a17103e2acc03080630eea1ce439b80272e125b2a031c69504cd01865348999019e02f40318ab709ca131c3408061063a20bc319911480c3019c0328061237246a44248fae908f10648d0481f958e099a3ffc267105a1fee49382668fd3099c41692fb0ef6099c48e899900ce01845098633016629f22b6c61b2f3911c67c3818121b511060ba81711f35099e13389af109e2452133c9af0fd219f413389990882265c2b687510ede239443c96ff022a1fec09b801684cf1fa433e89af08825bfc08a97b30ac2207c4cb82671325110642384711326262c4cc89af0fd219f42bc884d0ede239443c88eb10aa018c220884b2d9e1ffa42cc4e907751fa64d787e92f651fd611986c32c711fa64c587e90ac2646c033806512f21fd442c830b2e7a20ec4ce85d10d06) (ReplayFast.packedGroup 6 0x1c617a88ae80df01c403789f680e360b4038826b014e08f42e68745176232a44948c410d7608a433e9639044a0c02135c67d014e01c435d80210d0a23a2038c0a7047a60b4038423d8cfa1fd2038c0710d06029c0378c7d065a0cbc64f8197136501c613586e50d0601bc3a2981b18962eec65f823d19d61b841ec877f0d7201c45f0844309d2530466c46e584d61a0c037981b11ce312c5dd8cbf19d61b8435c87ea8dc3312c1b98bba84d709ac35e80a700de008433e832f13661a16b1c8237045e269c1c7c03110e509ae341806f18f908f6219842d0d0633ac3bf89de83df0f6411e40a780de3a84037876d0d063d9a037c0a700de19f4caa40a78ed207bc053815483df029c03795070eda5f7a037c06f014e24a2037c06f014e1ec40f786e500de029c3e487a283df029c0f7876b0e8a08a437289c70dc223743cf88f324da0e3c037867d04d61a12372c0a700de1b943d8c19711d11b963a280a703de1dac11487b111e649b4372806f071e0ca43d18c671b5a36c4984837e8dcb029c114867d00de07bc13587450f621dac46e879f11e649b41c786858ea60ca46338dd31b5a36c46d186cb2af60dd450e438f814e31ca0f7c06f1dc60fb4010978303de08bc33e86bb1d3a249a0f7c0a70ed205541c781ee8b9b17346a086b11a91173635986b91d5d07be05381ef0f450e163629484814f1a144788a5f11e201bc053868514d20084427426b8c3a28a2053c8f10d0a19f405399550709029e05388f10d0a297a053c67d00de187451488f10d0a1d1413589c70b9a10b421985831abe3c7c77380a71851173613589c7068219f4037861d145223c434287450b9a1f3c50a8ce51422330c6278985177e07e483445cd91e21a1440f88f104d6271c342867d00de187451485cd11e21a1403786e51aa61d1450a88f5114629bc1948d0f1b762f9c6f184c1217659c42ea83d714d63732537cd231ca238845fe84c1217659c42ea83d71c7229ae2c8957084d709ac478868514d332041978a10944b0f9417a83e8903f207c1948b3c903f360c19a8b5284d723c4342881f0cfa01bc30e8a290e8a09ac21685710866160c7878d5f1dce4bc4b388c2884d701bc0cb88f10cfa01bc30e8a290d0a011413545cd9c820ca46e940458b9a4bc4098804484d7207c6a987450dca2304479889d26ee28941358e40944b1d1440f88f326ee0ca46338d0f1b1a016c6f1426b9c92348c6c18e211bea09ac85d819d0ba22142509d0ab2dae3f3c2148fde9393040cab949c3938662641978c709387625c586438faf0601bc35d8ee30cfa19441c789c3042f085c194832f160d270e010898306fe136c387884b075919462e28650924f21b41f4830c91e33ab40374217aefa31520f7c06f032e19f4037861d14525e0c77186bb042e0e3c371977109da16fc2d985b903de272210bd7830d76187433e876509d6085c3a140a78efe59c2037c06f014e19f4caa97df0eda1a14bfb40a7814e32ac053806f0d0a3342053c8f1014e24a2334c37d1971029e47880a718e632cc6208745138e3224178939514a1029e03788f10ed608a43a28a25044a31045d880a710ae32a4180d38d0601029e4788a690cd228945d88745045231046398237045e0894037861d0ed2008433e8caf0af20cbc5878873148e270c65480a709ba284c04a84c505e64bd484289270b412896512866894d301bc65a88f180de1a144788a5fa4be328a478c8f1138e01bc3428c4f190233cc647964f19f523c60378685130a23c2512c67d304a0084185831100aa08fc3e649afb1fa0e6a478c67d00de19a417f8685135e18743a2802111e208941178237142a2efc6278c81065e2c7443983b5148e0b141808cc291e319f403782ff0d0a26bc2be88f0935f1ab493596d4930b2efc1b98c4e91e360941eb92ad0622207c4d746698cd25ff4334806f0ed21a1419e481f8f021dfc73d47eb8efe19323b5c76b1da61acc6a5476b8d5e1adc6a4466980de19a43f5866900de1a143b597de8cd301bc33488f1130a319c6d88dad0d661d3440f49858652384c70a86b3065238643a68e13103f08a43a288c1120a55aa3f6c595075519a603786688fd723c41b797de8f631ec45e6836f17b91db61948c728ed70dbcaaa46e58fd628941b98be68cd31a141c2cc8106525f7a037c67d00de0e14caa8b8e870b01bcc30876d2f062614117806f1dc60f5c3b4982d0d7619f43b587a114ca207c1c287af071e286427487ed0d8e1b94334873b10ee49b452f94fd2a064b1c0f6985e94bf39fc5f08a5514bd29961b9836d187d297ec5c8c5294ab4f343c749d18d6630ea4c2c06f171d0e3e38d9317133901be4c2950719565e0c77180210d76187433e806f14aa2744117881f133a1b8c37294fd071e540a1c2d783045e3b8c02b80210c3a1d9452f406f8cfa1aecbc1806f045e207c4c28ee3305a29942f28a190e761e241c285bd0e8a31046598cb9195a322465786b306ca0fc21c2ce131a321acc1c2499d8e325cbc33a4985aa0e1aec4ce8789130a5e0c771982d0e8a19f45da8cd514aa333c62283730efa332435988c10ae21d3c2de8cca933b26143a28cd518ee333c622964d19152616a8389848c930dc4324498594ca5e0c33e861d0ed23b8c02b89d1045e1aec40f899d0f124b9c2de83ef0b420f1446489850ce9)) (q (ReplayFast.packedGroup 6 0xa6c3b484bd1b4117fe00389c30ed2148c098823d004a3bfa291c2430fca2cdc6b9837117dd0a865688ab084872b3c559423d938e1a120c9c391026e03da0a8c08f011602ec06382e70525001e19680071941029e26286b50212244cbac870527c60a840ee9334802f5c0c1f388d3046a005a003c32d000d0246047808b0529001e3a28193000e30fc05382f114a20e0418040078a46090c0c989c3000e2e3c048877f00de1da43a2954f0bfe2c8c0a887a114be0c0497a92ad047a29943658133024a20cc060962507c6027c25d806682a32c8c3bf87530ed21e8464e8c9914ca05422ffc9c3171e148c0c98007048602443bf875300de1da407f87a1193a326461f8a651309148e0c98b8f000e270c09785230326270c1218b8f305a2c8c00392f701221dfc3a9806f1001064e4e18243171e03f6b31823301fa04cc092819307c62d0a07ec2330d8a0c3c07e873f29ed03f61199663061e03f439f978e8123172c04845e98b2a240a2b3c12f0a4753742ca94c10bd2004c30a42439386001c12185950b7a17fa039c2332cc61b0c2ca8073025e2d84438830b29ba1a5c3a0809b2da2148c2f497dc8a5316f42f492ad0fd5090e19682430ed237044e18007048614a43b48bc51b0114a62c18329178a364214dc58302a9090e19680070efe1d4c4e1806f15322b745d68529179242a456e875300de090c556876f11ca238c43c88b724da0a6c2b386bb16790a6e12182f32a9e08dc96384f3035e189414d4bc98a52001c4e18bc58b7e02425d6ca9915ba001c3bf8753138601bc4e392f1100114a654c8add0ea601bc2948ac78efe42a254cc9c3171e1f94335875300de1d143b78a9911c919ae36196bc800f0cb40034567aa9e550c08a8133024a142444a934287d71cfc17b82f50c7a0f8c1f5803480f71acc3578d0e800f1dfc3a989c300de1da43a2800700f62b1c5c7866b19461ebc3d08c990d5e159c3b790a911ca2a645324b3d975e2c8c3bf8c9914ca449a1f0c39111a60f82563cac700f63a143a9806f0ed21dbc472887912521ebc64c982901fe325a563cb8f00f619ae33589c280f7001c3a989c300de2e3c03d92610e8a1dbc4728b3d153321e4b3182332d764ab4185831107ae0bdc17a8115026600d428483e3180a647c747407b971e001c3bf8753138601bc09b92eb004a01ec1218a9893830f9c409407b804a1acc56e89c101ed009603d966304660094aa2918107da21b20e9c77f158d001e4e180070b922e3c0e6c12f03a60734adb9976974f1f4c419885c97131b2c0314b878d825b44ca14b638b9204c42cd9814800f1dfc3a989c300de1da45b18007193a1dbc472887917122e1c64c81510d663bfc1888233187d2e263a98b630efe270c3b48b891dfe2e46097954097131e0c03789c710012e1e08a812f06523654ac98d9696c71da40e18efe96c316f4b7140f781ee0c325acc22507492d0e436830a96835b4431f4b3b8b525262400cc9d193230fc643836502a1070e40081c307ca21ba14bc2952fde0a5a53aca7505e64ab497a8b3b264d2cf63bf8745175e2b1c61f4b3b846e245216dc6bf01820b6c2fdc5fb05212cde1b6836917b12c8e35986af1a752b7635986b11a6926163598150903f131c3f8429b8486261440f829a90e3598c36186390e7e21c256ac6b11c412a7e35986b11a350d7e54f835e90e360f44384ad186da0d845f64acf86da0dac5e34ac78d6665ea0d1c16303460592505d5310722282cb814025acda064c036873f0049061eb3186c31d3a5b6431f83ed030d14a62948bc4948f166c1d5465d8c3a197205ed1990179178e3a885e290bb1f4c42e47e98b921fa201ec03d2e4d1f4e30f8a4686a30d443e945798efe580a224c57908912b0e02c931a95771abc55d488daa9e223255fc745184505661b08158833f13cc0cf407bacc601ea0c9d6630325223ebe9888e8adb1d6c2b6486f90de1e8a55cc05528f92ade977990502c5181630e860491bf04ec46f986a95672fbc1b98d169563379c1b38bee8a3b21e428e4aad9a6e0dcc605429b8536304c1b98d3e954b47fc7e5841923ed2a363b2873f151a21b2550c73f0e761d041ea97cf0cf52a7625584e0953349948544a97aa9e0bcc97a812b090d0e5e0638396951b101433d4523847e189207bc7410a460bd41f480f710d91bfe37f92470d424772540cc6906c6323a430c861175a0dcc61e4a7d8b926214a6e4529938e14a253dc6cb0ab529d6117807094e304dcb1b4a6f835655ca535c1f52b4128f6640832f16390ba651e8287850e0ba2534c3b114b35e840f8819893571b044d54a4d822a204a501c77d140528c63578a98943b07e43034a15833604040cc4a1189561bb24fbc84d04fa26f24efca4d14b126ce5de8c4d012a33024d3c11b16ad26164c28bd106d6303a4c2c36d06e634e2457c8af11e30dc41b78ba691cf2eac1b98c3a915f2ea41b98c38903f0bccad547eb89e655f42d994d33006155a3e7c35303da052418647c98dbe0ec40fa855e8f631d0417b94988f470c2c188813910d91b967308d311a7d1b860fa81f10aad0196436806506191a16342836b06c23452342cde706ca345a294ca310a5233fc680429b86da0a6a180d8bb194d0a6e1b58bd684d72c8c5a3423d85e64ab411e829b258d08f617992ad29fa0d5a053c32d190d) (q (ReplayFast.packedGroup 6 0x174453889011972314c6638bc3012a2ac237ac02704831da42d086312a59041632183b0804f0414013830b06221cfc120947d00aa18ea120c02706220c2c17a82f70e7e1d049568105026618ecb1c83c70f0e25e2013c0270482169455b8801015a2c7a331c7670f4d090601381050fea0ed41d882b305c602ecb0e8b3d024a2e9c08a8375058a29642b08cf919a633741208bc084e319d450899330df5041608282710cbf0c442ffc04704f75fc494b4271ac3a0416013867d020a0c2c95683110e821cec2ff865f28fa16940aa80551dda2384b5c8b870f0e185c188947d009a015455b82cb0b4a09c42d282c5015a2dcc5d18b01172a2e3413d8b9c84e309c46a68d5d1ac23b146ab465f820a19b22ffc3110bfe51f40aa8055170e297a2ffc5ff14d118365c383e32c2621ca2ffd2ad0b42182c1da83b10c1a215c07a85292b49041608283b485b7197c0bcc3d125560872082c02704663bb411b8633006e17fc53a8ab70b4a1a5c30e810502f22e345d28b5f1662593c5aa41058b4a0b2c08a8141020a197c0598ec318323aec16d8e688bff009c318952d046616840fd45678cbe0f420fdc1990dbe5e8201bc233276e0acc1d84027806e009c0fd83b50eea1cec185830d00a6050408196e902aa01ca0fdc39d006e009c3ba873b06160c3408a92e10dce05a42ff812507620ed41ba936d056601ac2b38add03f661cc309866314e22a7c20e8fe70dea4fd2309c22f113107ee05592a7081e030c0fd8a71153e10a4568456785660dd408a86e705fe2b7411992c505c6159cc398a650072261411796888acf2accb10833e80d70acc26e80f50a820b8a01bc8012c3a2ab2013c5670d221b9c1d8839d06160bd4125828906220bfc085866d02aa168ca3e8857003e00dc02a804d2d721e1c52f840d0c2660ac0358027197e32a46618831197501ae035821f145a05d45638ca894bf297c1da466da55a0ed4336807296c72d8c7d749af858226ba5b1cfa908263eaa59ec30d021606422b3c2330ace2cde53a80728acf0ed41d88a59045e08dc11982b305c602ec4398031017e159a509c5ff046e08bc119863307620acc17180bb017e030c4398a130062159e0b381910612159a423c8470856107c8cf4847908e46a2591cf5d1ec6104c7af4add997262cc6564a138bd2103c059454d9f4a3eb2055ca130a9901ae19f8819103a4cf43d5972700d6521c055903f203e5d248204ad582e20c747c64ad19f723f6c3508fd0959f05d456390fc8fef1fdc87e40e3867e20743d5806b290e038c83e841920f12b1e21584192209299619f881d0f565c9ca438a649573015402b83109567521c558cab1085610dc83d4ab1a10e10c483c4aad8512063c1884a9f9fe63fa43508fba930b261454cc437084a41f24c2c985083e421a538cfeb1f7a1a847fe4a65a09a107c8244a5f81ea52ea503cb1f19f233746418cfd029a1b2c88f49d1a4b64784350924a930b490491686a123ad0b3636582cc917322e42c2856b172922e65ce85731e2120069c4938506211f9606a80c32c891e7698b939906165a2c1884751829a3372395c68119dd1a163ab8d0684f7131c38288cf10f260a4b29943317050906274850310ee49b443e88050d5e1dfc12092ad044a178cabd8ef51ae20dcc13d424184820eea336d6bb0d8608cc07e82d72ada1ca4c0f92ad31fd17fe1da859f0512509453445eb89823bca2f4c6dd0769179633d9963262e596a2b3c771045e18a43d3452981aa4d4a293c1f5005203541cd4523b266658a266c30b061a014c95042db89d20b6a1e0c115032e3c2cc1783ba85b71e041b383ba85433b0475c8ed72b123b2214dcf1f1e2e3c24ac48f30839b5aec288802482ab5aec11980a195720c42039c3b5076256841598a0680bf017c1e085270f39001e0038c7f000e02844e1806f171e01cc0aa80fd04865d7c0e6415580e6001c050806f0892055412181cd85360a8400389290afa31da0aac073171e05544e181cd0b2a08cc2944073971e05544e181cd0ed201cc2b340a1938605540e6982d0542001c03780a10bd2090c54f8c77125215f414d40a193862e3cc1682a1046603f445c92ad06220c2c09980a0839b001c16d89d1039a090c342806f0ed21ebc4948571158d0b6e5c781cd054205544e1823301fa5aec188830b255a607c96481330e820f1c2f540a185b6028426641cd971e05544e185c903990a860aa877f000e270c03787690542148c5c781930fca29c454f85e521521ebc2b8892888931abc56a42a1a5e22d8a11ec3912e0654c40938135112905560aa800713861da45c781931baa270c0aa8b8f01fa001c11e806f13a20a6e25e830082ab001c3b4829b1baa0a8414d80070efe01bc3a28155153e23d4854887f0e5611247148e1b0bfe1402224c00705360a843bf8155153e112463a85ff800e31dc1ec8c7282ab01bc003829b054205543bf82332d760c441eb81150bfe38a43368e1a8bff5aec1eb877f000e11243588c748893001c037844918ed05563bf87691b0235dc6cc86b108920f640aa42a1800e270c5c7823d847a090ca8c82a0847b2e4411e429b938601bc2ff829b026e1d443f5c5612aa51d4600389c300de17fc14d87e5153e04dc3bf90a90d0a1644a9c83e507da0c344be886c8d0b1d443b487ae85371da46c08d770d62) (ReplayFast.packedGroup 6 0xaa42d344d38a2a1e1c31e433fae020cfc3fb446980ae0f2c1ead2ad00e50cfe0b8827badf63dfa02bc0571d5a003a071c24104f60b2201dc027159e00ea02bc3d5001e0cfc234869701c6015c11783e52c4e249a071c0e3027a08bc51084d2867f0f54007833f0ef50f5600783d50a1a133e31a878887ab08dc1178469001e065c1e585a70fca103c2f4833f0eea02ac39c87370e961dac267844307aa134e7438926899f2a9c6588caf195a32cc65c85d52ced0cfe3189924819b0cfc066446988d20ed2238d30f072213c2234c3cb001e11bc2348057045e0f94493446f8176031c171446988d255c40074469801e065cbe085a68797003c11986c306160bd495698ff07960a441a883ac87970c2c188813d0e7e54c4cbe43b38982131c5c0433faf6222e2071d8cb0a3100ee19f881d0f560ce4071948700750b263368fab0c8a3eda13dc241030205d486a864b219d089e1138faf085e4682113c435084e3ea20b9c173044d01ae1148bb1195631046548747126d00ee01f831d2041003e007803b00d6133a13ad221243a10dc7ea41fba73264f41d941779f46462420f918680d700ec035800f076a028438996b8807701ac9c2817700d6003c55b9507106e0ed41d892f5061a4db41a883530e7607ec3ba85a505963dc45808afd15e22bb4037803a83f705dc186873b05d6003c97a83b106a60dd41da936d00d62adc41b95070e2e07ec13a8a6b0c2909d634a85a483f7168c16487771ee22c0457e8af12c662bb20bbc00f00d6045402983b5156e541c1d88141006229d435d81fb02ee09d43bd80ad12060b2cc878ee3081a48e458742758b4a11a497083ca82ef003c035811500a60ed455b9507061205040188a7503f60ec42d19839015a05dc206827511922c3a13ac3750ece11c20bbc00f076201aca838a752a1e3b8cc87846f02ed07ee16282250e2e18cc34a868f0b4a103405680b316de2da45b38b2516e609d45ad406b84f601ac00781fb099f0c2c39f82a483f707ec225cb3d076107ee0079507089607ea238c77b2ede5224238923915b911c623b94aa8897003c1da844b00d611a423887092a5911c635d871888d31c54b8b444b83160ec41ba81150b42112c56e445788d262c2225c00f076a01ac97095ff0eea1cdc39c876905aa4db416e83b12a0e4b140928169073a0bfc238808d03da035c247844b08ae4a9caee95b3131d115e3b486f305fe02ac3098dd90f6e212c001803909a60cfc410887511661a1c3258f931fbe3f747af8fe308ae039c2fe84ce89a73eac20e8fae80733ed47de8f9b1eca3e1c0f082a301ba0c749a7400394ca0cfc001803910321f0454c96c7204e5c34840444b811a035c24784bb0e1e2114c9c84d3115264a4b6583d7320e0edc225854d0cbe198c336c647331d198e6708ccd133233c232fca711f0e078418e8e368a9b3ed47d98fab1f6e3dd42a686451e29112e153844b084a4764345865f103a0cfa32fc7ab2d5a521c323908288970cfc40c881d267a1eaca439027292a41aa153c7b701b6109487091532362469c8c5868b03b20a9a06dc7b720b647048aa91b3231a471406d81dd054f1a8422582a70f6911c600783b500d64b8416a83b12a0e4b141848125258e5cb429498c51bb2584c5d3984280d709ec03541058cbe3ec2035c3b500d60c2c17b81050332003c389878908e216f42d0406b80d60ed22b3d9390ace4a12293c31d0a4d01ae035830d05ee19b41d8448d8e86187c246427584ea246a035c00f024a1c4c238810500d6066232fd1a3085646d219cd441067220743d5948720c210ac83344718d2a003a220c529081d0f061e0831d063243c21e0d0e3232d0a86a4883108537587432f400f801e197cb0e800e848311042384027908e2d8a007c663001e07ec119802680a308cc144400f80a2003c59b4051801e055201bcb1b043e3302007c00f255a01cc007802786160bd439f873b255a0142007c027196600dc31a800f00d754b42d0400f8466090401b8ab902d2009c1ce82ff0ed2167c970877530e61ce439d830d022a04940c583b10c260ed41ba82b300d60b8c14d89730b6617041f783b7001e1a04675400fad8e003c913844b10b6206c19f42418c6600de2b08027006e1da42d083b507620acc1ba823305c603d403786fb0ba2240467b40378ac2009c119803718663c647858eed1ad613a41d8837307822cf201bc037004e167c97087750e760c3408a83b1076a0dd415982e300d60a84061840f015500de1208561004e00dc76a8229182e3b0475c859f09d21d1c76482331a921dac1b983bb022a4bd47098e650ebe0fc476b4037804e08cc37a8f2f18663c2c2d08d6b076a4db401b80671dde130c1ec809520f11bd631896f714260ed2336c6430fc517ee98b9319075d1206350925880a301b4361878931fe0144240872932fa52ac06085fa804f009c331c155166d09eeb0e827a804f009c331827b862204cc13d4663ac3a009a306c31102660c2c17a92ad0c19149e19c944110323ddca148f8a804f009c336427189ba581c5d341778f9e584c29381770b75009e013823303f729640fd83ac804f08cc01387690b420ed41d882b305c608bc11b856126da2cf49628309024a03d405d8833112a1bd45d3931704e202ec331427180de02fc1ba972d299e09c437d85af078a)))) (q (q (ReplayFast.packedGroup 6 0x1a5c3fa846f09d60c2c41983e5259a29140524025876a000c0e68311061a0bdc153802508de036a153c3110c66204a0e6c3b5001e000c09e8a97039a0a8e1848604839b0c2c17a800f039a1014b0983e8839b0c2c39f812b001e1d940cb879d09d6526433d81cd056a18ac376427b801e16a4a4c8405046e3a1c01a4011a3723fc484391152466004492942578eca64cc1e5818b0aa9087e20287cc81b720cc74e87872301029634b84dd10660f940558041196a2a9c65484c50dce197a001c00300b32fac00740398a520ec2001c0030761009e188830d05ee20ca001c02701a6036c1da800f05b23a1c16a95a105b64bd40018401134229d2001c00f004e17c41da800f05b23a1c01380d32b424bd406d82d505b6095c10f812502d2045411282f332c20dd42478059014a0b1417f84b90d8e1c3437196e929fa0674279848d0e6e1d2c001818b119201aa001d8bd2d960f5c03587b7073a000c341806f19ce314466284c12b59000e5018039000623546298ce919aa35544918bc2843f0bcc2f8821e84af0ed401380d32b420b5416d82f304ae5cb42d6950e84af0b6496242278eca188c33d421f8b5213342ab402781b60ed416c8e8705ba0b5400780d70dbe009c02bc311061a0ec40fa87e30b524462013c3b1004e0ed416a82dd1d0e035c00781f503da600ccc14027876a0b5416e8e8701ae036c02c800f076207d40f69983001e0b6416a8e8705ba035c27987c90e760c2c3b2974d0e961cdc36f80a5073a0bfc1c681f503da1b84aec98bd0b5205a409286132d9619f473f8861004e173402b4027804e09ec18e821f0a4d036e02c83b5001e065c06d80d30762568497a9443044e12b42598512844f089c2f884b90aae143c12b4227895e089a11fcab9047d036e06d83b0844f1bac2ab40db876a0b5416e8e8701ae07d40f6885080b30ed416e84df091e129438b8157308a148ca2f98430976003c16c8e87014a0b541d895a132c20b6c17992f514b604541138169032e0494279998329fa12340ce873700b2151cb6583d7320e0edc37a80db32520a9c21c82a30d0601bc62895ad19890a8e4e881e7054606b4828932b204d0a8e15582a323c510e65de8c4d2b5a330202cc11505ba137c24784a50e2e055cc22945f09760b6405296cb07ae641c1db86f500b2036e5d88ca92b5a310202cc0590872120406d443980de10e42128cf523aa48a4350923a89031bec240842322e648f484081dd0359120624089b321191bee8ec82ab0846496237ac2dd09be129438b815728be0b6405286f500de0b2467746f59eca29c44d94227b086510c37a850f0b51041611381048deb517cc2285568dd7143ca87442d8b925224216967a8d1b185c30880f5291212a42704481a49212048ef468397761a0c5e0468b8a22643a343c2b12d2119b61e2944908161c64315c0d501860b8a291d48909b910b62f785ed10750e6e8bc841f22e509d64649457073609d421c842d08663f4a286cb1d163e2c84bea8b188a17291433b44e7845e187422543f9996e2f040dbd0a31eb2106481a800507f206dc850444b91f6247401a43f9a162106485943cb8eca148c2af439b84ea0e6c21784271fe10e6e7ec8435243d0ba60699442819b033426084c71985033667284c31979003e007961f0199003e066800f025e4e2216dd2ad07350336007949f019904e60fa88b0819b003c22580cd0b920ed4174813905b608cc14381cf035601ca16dc2e902720b6a174c3b50b920c4417494dc85b70ec41da92ad30f2569c9d9960c819b003c1e580cd0386168a066c00f019a1dec14482cb8c625af2086d11121fe3e0a066c44b001e0b2c06685cf07560f8ccc8886e819b0b2c55c800f0896237c1f783c50a164b240b183ab09ba033416d8b0f07664444917810d16122c7458b8b150ea614ac27342db801e0b2c46f92c90a16058c05642cb85b6003c406850b0596112c1d58ab71d0e21bc01887d304e209d447483f916e50b6e007850b0672003cb5d8e8710de1434059801f006200cc225869705b617a617980728b430cbc63a43f99d86385c22e83f88a1b003c1d5800f0896527c26e450b825e066a267c4a70bd109d613a84cf085210ac7fb44cf9fda10c4927445d9db23ac42628eca889760b400743cb825e112a086cb1f0ea2320a07ccb7116ca13145b5403781f204f4086400f801e065c400803687670ecc5cd84c316f509ae13d802700760c741358b2280af42a465b4037801e015c2e2950f079600dc1ea433991d232da13dd0fd158e09ea01bc00f006e588c02b421f959e0ce201bc037001e015c2e284ce806f003cab885a1001e143402b85c5319a142c2cc856108d20c242fd822f006e1e24315989c80cf01bc3958cf8806f0f2c02b845d001e019c0cb8ab70c3a00dc10f89ed2f9e124e15a87d4843f62044f640378796015c007861d0e861d2c0338d53032e2adc05592a7297200dc0378cc5043e2c7a22ec26104ca030406880d5111900de01b8a070dd629c43b78a3d085623ac3cf86fe80831b9c0558aa70cbe622c920922521223ff4249804108ba5a7a32fcff324ae422403796db0d1916861e583b5076203d42a6c2b305c5143600780570b8a18c43c44469a6da0ed202bc00f00ae0c2c95683112c26289402b830b001e11a439f874109a6003c185873f032e) (q (ReplayFast.packedGroup 6 0x1ae435b8ef281f30ecc07c425fafd663d42da41bd898a27320a0c1f7037903de0a089891469018e0318d3d00c603da12bc0d104c226f211fd8d72ae607c41ac423786ae26f41cc422babba64e438c4227844e2a920bec17d1eda0604857417d82fa05ec7c74227844e3f0c21291ee844f10c420b8fc4843308640bd817121290866857816d21a1083ec5197a083f7434418e914e839b1c4437e41b781aa5fca0cfc4f51b6505869089201084a3f320abc73b1045055632386452325050673b8ea306ee391209ec0c101861bba095c93d02c20e046f68e58820f1df49ee40f786da2f5206dcfcb2412107c8ff40a58b3e0a22050d97f052101c649f8e5706f60df46f5406ba4ba1172033c5bd1a15018e1b9836b1821016690191cf0d42483a02bc73f0e8228942694041808206040b88f7a808343440ba8f8e8073635ca2283588023456c8b586f922c9003e3aa83c280070a6c001800f00220ec41da85c92c1661e421681392ada582c1da842d07620acc1d582e301ea03b4b3d94dd14fa14dc29f82db06121232008c003001e00e411996bb2cc620bc74492ad06220c2c3d183c50e76004201cc003305a3a1c001886f0c3e007c018800f105e070c03992f705e624743a18763007100ee2638e20807316a419c869704e22e9c13a4011876251142af81f5004d000e00189dd002100de567833e8023004411983b5006e4bd4039403780224db47438003001e0c24029862b07620acc17180f50072215c41784e7006e165409281992e7615442464037b21e00da01cc58d0b8a212201bd63f0d2e17dc32a8041285a0502008c3b500060f5493a830b001e0b441d8801102aa5aecb318595047e1b8416d40118b1a17143464003802201640014027907a0ed2001c00f00221d8c3ba930d25f6000c31980a08007004400792fb261a0554743882f00061b043b187752d7218a42f4874280230ed4013803700063a1c008956f00720c44186936d047e015c24240398022009c16c80030d7a00dc9d380390076015e38b87d3295100eeab784850c6619b201cc027006e3a1c00186bd06161cfc11f863c8023009c16c8e87006e0044007840710761b7c02b802705b23a1c01b800f0eca004400193a70072003c20284070eca3a1c35e830b0e821cfc11f8687041e1c5c0ab980a804f00dc0018027099e00ecab78063078a102c11987e480c711a4242403b8d2e3a1c185873f047e6602013ce87006e003c2028027006e0044001800f00761d9401c403b861608fc5c34037806e26a40014039861220bc2468743024a04042d4865c806f3a1c01c8697000600dc01d830c806f0044743803900c61a5c0018ba70466049408085a91db60ce44648067015a00da033c62b0db9018e74380390d2e000c185803b85ee2e9a01cc00f0eca004401d8063061a0c2c02985fb007200bc10c82270cee1c341da4063801e1d943e6873f076a0ec438685e48077003c00880030076018c1868053045e00e2031c003002200ec00787410e7e0bdc17982371066018c007876500ce658c1d64067935e0eb2031c7cd0c664c5c11382b5154100ee007876506161d0417b860d167500e63b28309020e189409285a9056d00460018e8701ee000c0088e870b9651ec34b812b174d00de1d683750a1900460078a0b0546536a001c00f00221d8caab8775000614e429e8037007255bc31487430b760d4c1d840398076003a01bc00f0ec61dd498692fb255a0c44a3e801f00721a4420540038022000c01b83b5001e4c3497d8155001e1d8c3ba92fb08de08dc41786290c6218cc3a1878905ee21b4c7785ab0abe1b7c0af403b8ec64e7201bc01100060ed400792fb261a0284b5d87e506220c2c3a092ad00e209940fd84dd05fe4c3497d947d003e1d8c228804d0ed20e743e4944313da09ac01d833e804b630c20582e90ab100461da82c500060094031801106224bd4186822526da576417b8067046618ac2ae806b2ade00da033d5d926da089416282330c560294309855d00d600de34b84dd019a019c84391dd248e00dc92b40a58d2e0b1426e80ab00d500461da806300061a5c01282c509ba003c052822500a60c2400880db024a04f42378895148a09d4035413d801e08acb4c83d10a86154c0cc40db82820554018862b081500469b6830900a60894ba682c501b60494119846f112a20bc3a1806b02d21a5c26e88c90a8e14fc34b84dd019a019c00840db89ba16a4c8780b30671029634b800f255a0c2c39f82f705ea18e431d878715720f1c0cf4063804a0ed4001800f0eca0294188830d0e820bdc17a827b00c61f340cd98b5001d018e188830d0e82003c3b282f705ea09ec9b69317044a0b143198237046611bc54686c70cb6523405f94cb0336158403581b707f22eac5d98bbf0ea6018a052c3b50006003c30e80a500a60c24117823308de112a052c025001e0c2c0529825043e641a052c00f0eca0ed418592ad004a000c052813301b61014b09886c81b70ed40078003004a1d9418587410d0e029430e867b06161d0430e82570761029617a92ad09ba16a476d947d02aa1ec400f804d0c56097cb95845106720334928908523b6490c01bc6a11365009600180250d2e00dc18892f5061a584c17b80da806f000c0128697076a003c09e812b32fa1fd42378895014a0c245128036814b) (ReplayFast.packedGroup 6 0x2c3c65a837d0d9e5bc4484890d0f3e20e438a867d0fea310416386b732060e2c0fe84c517620b5465447158a26042462080fd1951134e4948c95196e0cac5878cb50ec21ddc2ce8597195632b43a3869132aa32e462086b709a50ade1c681ab30fd0096275858f0ec65814c3583e5004a0ada0f1c38103c5106e02d83812ed105de0bb8fa1086a106c7cf47118eda32da387cc8330fa31aa386c235045a00d21cdc39b1f351c261198efe8e0b1f643a746ff9afa35e46bd816b16691bf6630832518f11bee1c0840a8deb1aec34a8c2c8de305a403e9389043101f603f807d017e006c0af4263938e098a376d4a129521c62375c9c71b711b7636e841708623e4a06cc4e90aca03621fac74906e22372021c4e90eaa17542b1855b09ce1e344828907121621e444388a32b2614bc301804311ee0fd43dd416b8ac61754274855b0f1a24144858879114605acb16465b89d60f941f681b885b36434b3d42398cb65772106c21504fa083496082d904710b9e06880bf05cd1b8e9e68c928dbf5b7411b82bd2a051b768b684251f211b3606a93ea8d4310dc20e8fc48d1b08dc15995028d0f5b74ba6828e8d0731c40a68c9a8cff103c20680c313e502e605c840c8cf72dd45d083f3172d19de3c580408cdb0f9cca1465f95b22b8226bd88f09ad0ce6c9c840f2bba0ce226bccb7198a334c66e8c5109d2135a264c6810aca10f636784e907e61d6c92a99490cfe21f443b85df09922154456926d110610f405a97892f6a14ca32ed7f91b59194665c8cb1195632b42fdc6cf09cd0a5e2fd82968c9b1b243678cf6885b174421642978d860a5a127c24f318e0d5a314c51507ca17822a3c17b0a8d188eb6c8035046a2172306c6c3046a0fb45a045fb8d861884116863c89e31cf4bc684f084434aa411045f98baa17ae263855c8b1316241d245e98b1a02a22f2c3a310290f2e34083ca8bc71b5435981068b4316843108a288af3186c2bc45cd8f8223da2d6c6b90c9916ae2b586b9098213d22d4c40f246d16863e985e10f9516262768e252aa1133634084cc8aab131c2aa45838baa15722c0c7470e9236922bec46b30e618da2aec6012b165efa2acc6cf2835155e2ba890a8aab1a0426a454783023dba29fcca506da2f0229ed03b2a3d14de08e8cd28a5356241d192fc89a7158c2694303879e0c0caca44d389a60e7cacf45278eaa1d5c66c43cf8baa1d5c9ca935e817302e41e745238d9e041a289d63d0b01143e3918d8f06e2301a286c50d1a220d946c7450d86de0d8c69744f58efa4f6a273c9350ab51336266881e89c7013c01144d58efa1b3cb1244958baa255c3c8448ba54e125424544d38eae17543be98412c81133e3be9546899b60c42b644bd8982548a25cc57709d21754980406b80d63c8c2f58ed88443088405044ad81ea035c26a82e2891f375c6334295811a023c045960d0529123606880d30de112161cc82732cf51206bfa8c66868b59d4471926d0e9a55ecb8d834488d30dfc234898288e347fc327919a88df131c50e44698b361944ab88395041d117607984e088930f9c2384445846621c20c3c233030d10e628f85e2885b1ad4b23442186da1b321f8c75707e1033eaa780ce88171d5c22243338b7e0cccaa9440785da0bbc637440584e617d21e5c6cf0f8d0cd635a83ca84eb1a5cca840a78816029c13a82d1080e0cd4202440b814e1da42038dd5080b0b4413a982d080e029c63d83ad18fe31d4037842d080a3212203c2752b2e102a053c40b04ea1084203832905a21da461882d1080e0ca413a982d065e0cb43a981b300de1dbc47588ed0f3e228c1d68c6318ba25c44ba80a6880f0ca413a82d100de101c0038c6707620eac1ba8561075a5e5463643358bf2498c19a92f11de2160c5a2442d8e9a3212205c275080e001c1fcc9c700e50a9e1fc82a6880311242008e48880f60b413a43cb8d623cc21dbc4ab283909d613a83b7079631da202c76f2ba6201a1e5c3b705a201bc5d58c7f18ea31541b886b107950ede00382d100de0ca41db83ad18ce28c45728c6c876f09d4168832918be2ea462e8007076e0dcca838c38876f0ca41688a7705a2319c358806f076d100635786b51c3d0f2e639857d07950fe635b86b51a350f0e1b8836317d90d661b8836f178d017e24f805e84eb001c1e1950706b20f0c16883b307aa09d46408c5518ea2eac63986b506e22afc64242758ed21b0c5a083d705a201bc3a983290ede316c62e8c69019a239447586b510ca1e7c23282750e090fa61b888c087ab371c63143c386b20b441e183b3b00e0ca41d943c380de0f0c19488f118ea30ec35c83cb897a32121e1c2d118720b440378d0517520dcc1dbc4bd18d90ece63d858318e50d661ac82d10b8a543c1d6cc81065231a21acc00706b21bcc4c1837f0952138405d884e86b30d64168977f11d21624583435985a25dfc4748c6706b25d945c498d286b35dfc2d08b3886a71d94448433f83aa213438f4339b1b21c7217ac56f1ad10ba605f84e285bb2f04662809518a10b6e4e1989a85b30494099803485ab1f4c43742d18006001a143c04f050d0aae5dc836719190a9e69186b91c410a8e125974b32ad0a6e3e18c3e84f703d426f426b84d6355c35a8d6e84e309c460883671cbd09d6162980e800b40d49b9800484e30db41b08c0684d7))) (q (ReplayFast.packedGroup 6 0x4e4ad04069802a17243ba873b0f1241bc03483b5071a03b40d5960c80d312140688a6e802b1dd439d9867076201a43ba877b04da1604c3d840f05b201c400a8079161d01c6c3d826d0ef615843ba8581081e01a4038407981b61a848fd84251f8d01c61d8967b106e01042e881150256277c038820909d2144c28280aa80d34e2446240658aae54da02ecc6722b201ea02cc7750ef61cdc3b18a290b4500f603c86e300b201747e4802b22ce060401e812f02520b6c58482530781017603c86e300b200ac03b83c10de22c24097803d80b200ac03c86e3232e00f47e4807700ca459c1e090f118e22eac58481fd024a31ec02e81b105ce2d849d2405da28e5854a1c9975239d00f602c802b00f21b8c8cb805d00d247a414e80e122ba459c6388ca7130e2ebc1e0831f29a6451cb0a81d7007a1e943d587ad114a1f9c4088207059e176425f8920807b5c9c9e1803d007e460c8f9847b240a10dc319920c80d301a402c802b00f21b8c8cb82ff22ce05cc04b876913861e840cc94d32c29025e03c86e300b20bfc015919722ce05cc83a94870f56207404b83c10675025e371805920ea534cb0a81eb012e555c13493a528f105ce9b693a7230609a40b9803c80cb0164015807722ba0192129d55702c507ae02c87a11472585203cc0592a064ab437b8078830b24a465b407980b2457497a80592e8a00ac63883c103d651e40039557194901961e08c7080b301641c992f5030a0bcc41192eb022a4ab4c3b806506022f0c4ed8cd519fa01e467d82530dd20922129c747194e0e4c0689573033a280c67b86af10b2108466f963f19d101e6180955d19f9019602c839325ea061409282f330ee4ab40a98053072e094c03c86e903e25d0c16084f30c4a555c0038cf5194a33bc36a806484a701641c98185255a61dc124d3550331091e23f93f4830b61dc1c98059255a4bd402981b700564cec16d9445015a2c24aae9763163a2c84a288b190d9e0612118d763163106168df831d2235054e0a9839a80b361dc77f8059008f555c94b807f0036011c051c6430329027e6328c9f064a31f202cc0593126034477f95572f4101968f683a922f90166374819904a500ae015805930ee1164c9e82bd0cd20e649518661003a1b8494b865c80b300ac02c828900b200ac34696dd2f6e0194c57809f0eee1dec3b08249241e11fc9b893f480cb1b8c03296dd05f1027e61c8c3b064a30fa032c02b2ec6092a02cc67f00575b7477f82db0cd2540c0b486e3030a27e4109974b262e00ac06382bf0c8247a47e4920f01c201941188873000e33d40188cfd00b21b5c44c83cd23e648c48fe4065adba3bfc33495030dc6061498b91e913f203040638213239e0a6c1379075009e027c05180650fa618c493f41859dfe0b6c74496dd0cd2540c3718717315e1c5412380c105360a3c85a818506210a6e14d8c508e2b25bc00e87148e2f655c9cc471580662d0a346d7632e9919febb1974a8cd30e4c98c92ac8cbb07c452c8253815a5dec58341e38c361b54359825305e2078a2a6c3b50a9a0ec2328d1b924ae193c919464ba376192c91a447f8d9e1b2c67540af88fe02bcab0454390861efa0a3c833028d043e08787888a73150c29c88fc8bf70c9462f45818ec21d942d2453d976a317c08b8b128a271594b6241bd8d6a06f2149c25b0525139e35c8e9488371d6420d446998da0c9c642444b98f20c0c195800319350f7606f9336877b19a4639439b85e61a321c5c5d527a2156a181cc61064e2c5213bccdd06523182086c67f30e61034c9c803102c60432065c5c1019657aa114c01d325d087e1cd821f084a10747ca421fa2de10dc7c942038a7a40ec5f4411f805a087c225405180a21c44181405180a2000c62d811f195a4bec269411faf8232d4028827708aa11a408f8b0f0b3e32ba08fcc73196211541ce8cb90ac219f4114811f029f2c3c2ce8caa823f1b3cc1b89090f3e042448588a3120e221c48288790baa1d7c176874909d2564c92a838b0a62180c2ae811f023a0ef40a780e707ba080c3f3884088d332d413b8c730ebe19f43bb873908d2134c65c8cb10baa60dc3678905120e242443c88870f3e0424654994f1956158c27495930a620454102446988aa139c5878469195d139e6558cb1196a09dc63982ed09d232e43a4867d04520e2c30d8cb284ef0c0c13b84d388aa2c3a181c0510006316a16ac5c931e109de02887750ec632b439b877b0ac24b840018cb51ab2566c16a8db11b5236946d386cf0b06139c13b865c85ab566c6ac87750ec61cdc3bd856125c232d416a86c30c6e0f5c3288cae85ab01440018d590b02566c3ba8763195a1d2c9708cb505aa3af475b8eb51a861b3c2ea86b706de041a16ac0031ab21604acd87750ec632b439b877b0ac24b8416a83030d5a1adc31b8d471a8a0f5c2fd4303a5c21dd43b18cad2b36000c6ac858105aa134c1818ec689a71dec2b082290eea1d8c65684e925c2566c0018d590b020b544c983031a8a30541b789c71d92383cc43965085ab13a470c8ed11a9e0bb435b836f2ca23b5a028c05118b60b5464a438b8d9e1d6446388d9120e0c64bc442d5864a31ca028cc73125232d464a832b161e32dc16a8caf0b3e61b465c877b0e961d841be867d19620144367851318810b5665c8c9509a632c43ae898d0656) (q (ReplayFast.packedGroup 6 0x68a02cd789211615b201dc03b002a31ea01dc067000601640338069002a01c43ba877b3072104439b856101b6038c028803b015651c403f99710c7502ae02c806700e201a4071805100761dec00a983908221dd439b80db01c6014497080e50f0e1b0c1d8926f016e051405580b9138e1102072d4b50afa18dc3458547043d038e3ba8737002a60e43bd86bb1371036e00a84dd30865b2c0b28145283e20da03fc07f028a036c86b816d216d036e0b8817b212d01fe888817122ed00ee260803a80b3005402c807080cf01fc64280670fa6173cc4994eb10dd019e63a807f00ce1d1c3a480db1bfa070c6b940db80d231d403387490e8e01fc16d80150402038c6bc841101f631cc2ea84c101b5019e03480e70402039403f81c300cd039e03f82db00d2039c07a833100ce03ee20881c31af5019e03382da81eb0b6c00a8dff082260e2073c07f00d231cc2b785d50c06227443c982901ce37f40e180e481cf15bc2ea8603113a21e4c1487572b1a1df4198839f2c821ac463380e3838631da03fc07f3125036e7a28f473086639a03fc06901c6080416d80db082201fc3fa8bab18ea32144738c3b18f231cc04a85ab09820efc7a240e385b6036c208807f00d237ec5f78e091bfe37e40fc877d05ea15bc2ea87570982227444f8865110e5dec6b987f51a2e1ae416f92170e4e618c7a440db80fe01a406d8dfb1bfa2fbc7048747023207e43be80e30fea0396bbd8d7281c72fbc12184e71a2d036e03f806931261fd463b8bab18ea32144738c3b0e8e04643be86b9012a23d43ef97ca80ff0b6c03380e305b501a603f806901b62d1c071d4a31451036e034877b168a15845ab8015169a10445a585d5098242ec1c5889b24da2d443658ddf16a64b8c5a740d78eae175427485630efa1d1cb20885909ea23d4083935f03b6039c4458497055a03ec298406980fe019ec1c801580ce01a400a8b5530f61dec13687750ec22d5c5a58b450ac22d2439c87370e962d3c1f980d73292038c2e88b530b7a16cc35d96cb2abe119c2268c2c81af0f5c1ec9981168d0056033801500d2035c58087750e6e036ccc083d713ca2bcc3b08afb30f62be41368af70ef6158458180e309122bfa06dc067002a035c0348b0115e61dd43b08afb30f62be41f9874b0e6e1ce41368af70ef615845818af530520f6404b994915fe174406d40d780ce035c072987b04da1dd43b0885716fa2e145bc8b770e8e13a44f28b2706e62dfcafc831310150396033807f85b6000c03f40d793ca035a071c6810879035e229806900ce035c598987b0ef609b43ba876116662cac592856116521ce439b874b165a60a41f983d93292025c2e88b2f01b716f435d955f0b65035e071877d01b6035a071c0671641036e03480670e8e2c7c1368b1281af1ae41b9806900ce23d443f8b1f30f609b458a8b0f30522c4a034c76905b6000c3b4807f00cf019cc3d806900e3085c387406980ce61ec00182da80cf01c40348067042e320a033c00300cd01c60348067064e0cbc0018c6a80d300540348bab04da019c001806925c231cc3ba874b0e721dec2b08c5518f231f463b965307e613a443b888111061f84b6285330ba201c2057c119022e35e2034c06700060c9c62d801504da019c00187750e961dec2b092e100d1025e43b926d10fa22b434086cf0f1e0c6432b4069864e2ea4632830300d2317a033c01505b61dec13687750ec2158439c874b00ce0cac5d78c9b193e3264341807b2ca60fcc274838680cf31cc63c8bab18fa31dc638965306da0fcc08c88771102220c3f0930502821744033407182e216f42da819d068501a62749653029a0fcc1c34015812e01ec04b82db00e2030405793b930f603440b2829900d21dd43b0840f0ef60054305826d036617dc06b80db106e0394c3c82a301ea31f434080e30e0e320207ac32b193e1a04071870719450396bff95ca81b717dc0d9809705b661ec3ba876100d200543bd860b081e01c414c80d102ca030405793b901ae03049dc80d102ca2c5458c9929053217240d985f70d02036c59083f301ca45c47f1910903b2037c07a93790db246b415f923e81cb0a642ef85dd01ea3e4c99b80e51f820ad415882c881eb06b41ee86dd326a412206dd8c91265035ec948241162a2c8458c891707e6078491e917303ce17741ee40af812e0b6c3ba873b0616624a038c069012e0b6cc3d877b002a1dd406d8761081e1cec39c860b0b921e24057808d01ae02fc07984db1186624c0288103061601c437198890c26089a06bc5c900d2025c16d80150ef61e24057808d0c16035ca8786c10ffd02be0e781ff01de02ba06dc5c907320e4cc3b81a50f12043c09c409780d217241d883b52c160acc04b967b03ea035c07681cf03ea096203fc21700fe2cfa04bc3b1076a0accb05806901ea0e3406b837900e607b447f84e080ff126c5aa40698b9201fc0698069076a0354064956d095901fe03484a9094a172416d87750e7216ca038c237050653f2034c0c300fe025c03887750ec201a41d8987b00f602acad9967a812f01c43ba806907621cec2e48789312618d4185407b992a20b4587407185b6030c1d3967b096617b42d294b5319201441da83a70a9a01fc14580ab0a225372034c5c9036e1e24a8783b50d8618aa00ac01500d20e4c1bc83b530f2) (ReplayFast.packedGroup 6 0x51c590877d02662c542c7866f17ca2c4426e80f901261ad47aa802515d606f45868003160e5d8c1b88555163104ce58b8b21028e01a40a785d502da1d8458c85f902662c6a0b6c069162e05b404980652c5105b65908147029e2c5c263816d163500962c79763004906160018b06828f2c84034814f162e15ac58a866f162215845f280930d6a03e40a38b072ec61d2458c85550eaa15641b883630ba22bacbaa8b0a828f01a40a78b170ad62c543378b110ac22f9404986b501f213740e1800315d62c344a7836d1e8a1554118413381261aec58b869500ca1de459087371bbe18dc482890b07ae21e445181331356053c588856b217504ce58b8b1309d25d82098d4a305510196049813100ca038c34a856119aa329c3a397b70eea1cdc3fa96cb18a60f5c92a887f1b9233da098c06501c61a5435d851f0b3a053c4da92e30afa0ffc1f38131129e087cc21816519e2321459083f3029a4352098c1c3028d019697180e30262051c35d869501c604c403285610e9e21e40c2813318ee0df464c41858eae1754976890b030a15d40a7418598ee0c9464c406598aa31640a38c5f00ca053a0a3c59d312504c607186950d76147c2b081310b3a061c4da814f0672070c3ba894f0e6e087cb6584bb0a22102c97a86e28263175407186950d7615843a78879026204ce92a83d72f8504c635d856118ee32641fd96bd1769038e34a8561029e000c97181310baa1d5c0998c6507e6038c2ce877518be1cdc1fe9948826704cc071c69501c504ce3a481310eae1754971814f0d2a1aec2b0859d0eea541c39b874f2d9621e41eb92cb199a31141b785e3199d04c634a86bb000615846428c6d05da04c42ce87752a0e335439b96cb054a040c11293110c920fbca3f8bc28263000c63683271641024e0e780cd030a339497d8cdb01263344be08ced02660454ac98877110633ec25c8cb48127073c06692fb19b6051c627809318d204c45df8371030a33943a4859d2cbe33ec39c994f196a16ac661414782622efc049818519ca051c0fc8b1d0412336c97d81e6841333ec2a08757030a33942ea8131177e067c0498c6906e21d241d8837504124d7a0a3c19f012631a40988bbf06e2061467287492fee320467c8327163a4bec66d814719f60e1410483ce842f15ac0a74147a5f6336c0c28ce50266045466895930ac621e444e979b19f504c60498c691902051c0498c69026604540c28ce5026233441d68cf92f760ec497d837519b6562467d41cf839e33e2099c09303ce32040498c6902660c9c58e859d2aa504ce049813303cd082653c8cf2839f024c1d6419f81265eec6344147864e2c72099c13319b633440c28ce5012631a40cf8bbf028e328c67d93952e71067e668813319b613a465a8185012631a43a48ce519f61df43ab82a30aea330c48584030ab633cc5408c8f11ea0bbc34c8734828f024cbdc8c6882674bec066cb1d039e3202049cc810006328c10b818519ca0af467c80cd191e4bac66892f5024a04cc17980031946024c5df81fd190226b444a8147033e336c4048cfa819b06146728093177e32d40018ca319020ddc1788209022a04dc66887470582330c07e80cc858315dc4ea83d91fe9051e0a38b4284130af467c8311061a1cecb2f8cd10e8e3204178800319460ddc17f9269019b313c5288cf28127000c6518c81057a33e4049813b061a0cac3a08e111639024e65a8185000633443a38209163a4bdc0978e89293e330c06683d90466323c3c08ca3189e2a2404996a68413000c10442bda4be000c651421786562c720c2cc81030a328c195821716390ad64d48506831b1b041f5407d831a01f2106c08f04190ab6ba5868685470f6425e425986d6096214dc6b91dc10a4e340881e851f161478640178722005a144c3910b4109be1d68de084d321241da42598d6e543202bc30900ad094e35782cc848705d456a4217830a328c3de821718d216f42cf8789051218c4acd4217830a5eea104cca3065632020f5d63f03fd06160c28b1d03d6081e97d85bd03ff167c30b8611041e4a2c4c5801b03e6059a0f6c5c513060dfc4a3928b041d07ae00181e7875a33e20c2cc81064e06120f1c36503c5073e1958327194606160018c68823f187436196d90206047c1a9414f82ae053a03dc15718b6134c0f3807b030a1fa42cf81eb2b0e167c2e481cf0f72083a0f5c1e72b6e262a0d3c1a72a4217c444b41e7830a079c97d8b0e83cf055c22a8c5a82af06140f3807b030a01440e189dd0eea055cc1c41e78d2a014203dc07b029f076c62d407b976206140018c9500a201ec0b4869513ba07ac0f3877b195e32b465c83bd2b22053a0f5c003192a06140fe81f7195e566c5874185830a000c3888c5a83cf076c62d8003125201ec60f8cb683c363744a241db98e6014435d89dd06520c9c5878cb7195e4bec34a877b0eea053c6568cb90ac21cdc3a7851d2d95076613e871b076e1c820a0c393036e0754837814083af31ecc268c6283630b4c14941a5a7ea091c3d441a38fa6188a00bc5cb002d05ce4ee84e082db1b2c1c541458d2a60e20a0c9f70e35043e1ec8cac8207636c31c40fb9dba1c6207ac61f0c79039e35c88f881cb000c37140db99de33741f98cb68173198c65840b78d2a3bfa055c7751dfd01fe0b4806985b6000c0384067a5de))))) (q (q (q (ReplayFast.packedGroup 6 0x1bcc02180050eee1d2c39c955700a20c9c08c804702d602d40d98ccb19ae0fcc04b817683670ed49b18519076a04d494c41778aca359a05ac77b0eee010c3798327008e05ac028867d0e9605b400d85d12f7e241c484888711561e7c1e5817707e602d4329831d0e5e14d20bbd55703d6171c65d416b8de601443bb873902d633a402180050ef619f4aab802519be335400d83f30aca13a42e8824530d1011e3bb80430de6046402887392aae1b3c0b58ce90bfe0eac0b68cdf19aa2f0c2b2804682db0c9c012416baafe33a208cc6f300a2010cbb19557020a1934018410580a25d8c3bd9557047202cc24994d4806300c4082923b244610647fc4105820a48642118fda820b10542178fe680631034c9c840f022e00c4069810502ce0c74881911b084e445a08bc40d081e00cc3444043aec6010c670877b2ec61a540a78ced2aae5d8c66c84c70ef65d8c34a8cf10ad6091c1c540a3898e053a030c7770e72555c0f640438eee1ce4021957f0ef61714030404380865d8c3bd869519d9010ebb181170d6a1adc65f80432ec649d468f80a32a75045e1d58043000a5d8caab8ccd19e233643be811706e22eea08bc8590aca076a051c5c703d5010e001976318c9006e3bb87372aae366c30a8a69015e4d6431e40058eee1cecbb18115061a001400d82310086376c6e1955d01460eac0e58c63160e123c0b540a3800a1ddc39d8115061a5d8c0218da9000a1ddc39d8115061a5d8c11880431b86006c2b28be30422555c023c195033656dc10f4043808e1d24118801b000a010c3bb873b022a0c34bb182110756028ca3f840322b227fc50b832717422e641f88b5c814708c4002976301463b7c08d8b7c814708c400287770e760454186976304220eac00d8043064e2e2c5d08b9905462db200dc005022a5d8caab801b2aa63be200dc7770e76045418695572ec600146e5811b008e2e4a002d55d2aae5d8c08a87770e721dec39d830d000a006c664851930e60ee4a3184dd195a18cc05780a318c102bea6483b481470c140bb401b800a1ddc39d8115061a1decaab80af036608c466a853d18be0c1408c8195033607fcadb85c707620ed405194d7022e006c01881b5041a0d7208cc14f199603e434a8092822f568c0ca40af815e001408a9553176902be00280430eee1cec08a830d0e7261ac0238c5f064e2c4a002c117000a1ddc39d8115061a31b2002c0af02da0eac3bb873b022a0c34aab8ba9023200940cd819503d656dc2e383b529ae53247b884ff000905b6057811b040e0092057d557015e045c3bb873b022a0c3463040af815e045e08d8025008f555c1d88a69076a03c402340af89d2010c3bb873b022a0c3463185630baa02bc58392d7110e227cc2e40af822a079a021d557041255740de82a502da02bc08e8bf517fa045c0218bf6822f05b40de80af023a046c1038aee815f05b41528231037a082408a877b0eee1cdc39d97632aae389c5f98117015e2d24adb81870336045c5a48e2703b61ee40f583f322521e1c1d883b530e62f6c220416d854a08c4aae82092aae0eac1028e271c5e05b4665420587560454aae81cb054a06f4104955702362d2c1028b4c854b08c40de955d022a5d8c715811d02362fe40e58b4e84630454aa941bd822a554c3bb873b022a0c34aab8d79037a04640578b072b6e1ddc39d830d2aae35ec6ba85650336087e3dc8f7084131dec34a87770e7604541868d870412300408e95531c6508263bb873b022a0c346c3873930d6072c4d38e3283971ddc39d9557076229641da819501460acc07895b703e2006c0e582e311fe578cb964205823604540218b5303cf0ec41ba89430329010e2ea85630d9e03e42ae84c5008506f63bb873b061a5d8c3bd95571af235ec5ec8d871afe13a41d58c630baa158c34a8d830d9e1e3410286fe815f1ddc39d8115061a02bc0de8195160d06f63bb873b022a0c34057811d032a2d220c3cccb0d2a38bc0b6c0f91c15028e05183b0828f083c1ca87b3026a4a2a0a2cca1177a07f467141338ad613d207cc56b0bf1039e2e196e281b30dbc07340a987025d72012c02501f22c1a012c0a9004a000c586836d06d6036207cc0a9004a0dc41b780d995d6565c58240a980d22c840548b110d8249cc01240a9804a2774049877d01522c5407c8b1301b2053a07cc02513ba024c35a87570b32053c26180f90ab22c643b08691219103e601285c531ed02a601289dd0126246407c84eb0b1a02a432a84d9029e2c4459083e509861ad40998b1f0ec661ec33e86910c4e2c640dc800f16160e0458441338ed201a207cc06916261d1c01289dd012606f4012987b0d222c640a789dd012603e425d84c31622171c3ca8b210ba21d5429140f9804a61ec3488b190cfa27740b68092804b01a4012814701f22bac0998145162e053c348867d16261d1c0c381bd8d5e2c6a0c3c4c7163205b626a8b2082670dc41b6813281f3051458b8069028e053c2638691163203e401285a30cfa158458d87f10d92186c46b8abb1146110c30085d13141051e012983900d105160128069028a024a07cc025162601a458b80f901261aec5f28695162a1de427485630e6e2c843a7863710f255da07cc0f9162a01a4bb18b19029e00945898b170ac617e45904133830a2c3207cd55700d100960348b17029e) (q (ReplayFast.packedGroup 6 0x46e04280890106021ca8b886326ee046c51d8a5d2a922b6a08dc0890106545c43188b526ee1ad40428087006e1aa45218a630e620d3a087c0850112021c5258a8f152a2a2ca9788bf105606acaa48a32820b29b453f8a6714e600dc65a40f9838a071c3c4828d0622219a038d59700e1036682c908f0c9e41fa038c03101b201c4c3c8311061a1cec318877481b301c409d812f022a61e4356949f029e00944b68991136e26544c3836b0efa15fc0f740cd8832053a065c00f160d00c6018800310ce54b2038c86730f1010ebe0899e806302140418031000a000c033804318c624b497d859d155e29b466588670f125af42e0895b150e128497298288087019c001807100861e24b5e85c100f624444b4895325f62564151895080f7170c2df895480e3219c3c499250b8201c43a4837100f624945558a8325f62a6c1e786b1154501ee0028561010a020c08e84a10fb621ec284959300f601fe97d802480f7043c5424071940227ac4f48b0725f627bc15189e680cf000c007405d8a8228ca02cd6112a5d010e0018866806302240438ae7006225942e1800313f62b5c0218a4113e2209c45d952f2a1e2b7a021cad7006225942e18ac915ce271c513875900865b8c56f404383562b9c04280890106021c37986cb006e5e4c5488375013a0b941ad8521207900de0448083010e545ca92952e806300c400189fa80632b9c3be808501061d241b8803713ae010c3c288f52c621f844358aa9038200c4526404393ae1acc56b403786e22b9c3be8043006e2aa2021c085010658c40218a910d622b5a021c9a915be1abc56b40378e922b9c3be8089010e068456f951315ad00c61eb808905360f9c548401b85e61b7a007c03100360c9c03f8169029e0164066800f18c25f0463284cd18cd003e0a7803102d2016406684c7006e006c193807f0ec61dd433e97c118ca010c62e86b5001d010e02e800f801e31b201bc14f00360c9c5d4803100fe05a46338059019a010c450879f052600da02cc07f02ee001401885f702d21a5407198390822112a018c01b064e01fc0188037af823192018c01b064e01fc631963f18c205dc002859918be13a40a785610ebe05340b483f30a6622144448879115a594cc148ba918ba1724633947b0ada033200dc01b00e25f0463e401b82d231540388031006e58fc00d803b0cfa31cc2348c7918ee594c43e88ad0d0a31fa01bc599000a5dea018cc5502d25dec62a8071006231cc01b930d18f611a463c80f900c900de03881690076315401887710b4631cc2b0801b06e21d2463d846903f200dc34a80cc806f1df432085eb126217440658c748037053c62a8071006e01640bb8bab080631d42348169006231ec00d85a318f223bc07c80cc803705dc4be84690efa315401885610e924c3463b811b07b2142443d801b01b230ea02cc0712c7e05a401d8177175631e4c3c83b5076211a4389837500f6033402c8c7e806f01c4320816900760414b1f817712fa2eac1da83b10b92019c159936308821e2403d87130c5e04e4ab684ad006d0416038816900762eac34a8c5502d205dc234875518de0d8c63d8749007619f406686cf030e30ec35b8104830f0ec41ba878f22b224242238c7480e305a4038417782d2624a0b6d4f9128105ae986806882871d641294119a61a4bc4034410d806a217c8c240b5994a2f040fe8ce6815f64048ac8eec80c338ec21c8f1c80ab5b74ba68290808f1d6c3af8c7c80871614237401b8b86069ca9085f1056d003e3ac86cf001e4b441c085d12a42315a002c77b0d2a000c0188c552aae00140188c60800b011c0288093008600c40028b0701f2318c00d80610ba25efc48388870a26317a023c03118d9001602180052ec6555c0b48051060605a40a683f30ae6043488392ef217d00c63bd8695012600c402a816c8063555c002804300620154bb19873008e076c3bd862f2b020eac17f814318f20fcc85f85730049011e0188055008e0bfc02180af03b603e463d40afaaae0f5c02180050ef632b45a58e350b0a17ac2e8862f2d7a2fd419981f9015e38d471384c70aee3032057c4c9030d011e642804700aa2e7caab97630de632140189873008e015402880430eee1ce426380af064e2e5a057c3f30ad648bc26e909d08ce639c23b85b280ab555c53480af0061011e01880af008e0eacaab9763006261cc64282ff000a02d40b5805525de04fc0178119220e0c6c18e91fd318e46aa0b5d0bf02330c9c33d40b5aaae083c00d404780621decaab862f008e56042b44047aaae006c057820e806300c40238c84812f04f454e40478de6014402180310e92011c07c80970232010c367877b0cfa1ddc3a580b5020904661b783590756347205ac6f30d5a1adc15387890b8e347204bc777000a00c402183f30d9e1bcc3a4877b0cfa1d2c39b873900da089404b8177016a04143578401329e38b2082c77d2132230488940b5808603e43bb873b06e202d4082837500b238fc1d58bfa820b0ebc13e8356816b0d8c1e183ab1919025e367887d10ee2204456879f24da205cb7597890e620dd418383af0f065992023c0312aae31e2018c043008e555c0a7803119be133467b40318eee1cdc02186f3008e053c3a495570d9e03e40188097188e0dbc35b8554812f58740364031aec6555c0828030808f) (ReplayFast.packedGroup 6 0x1f84435807b000227944ad40018d5e00340048001010a0224041836d08c655a4a8a83f5038206fc26181f707be150c090407b93ca2a1a01bc77d00f61abc01b809912a501ee4ae8a8b29f253cca7d404380e215044d8800b008625745698a8b2dc61afc2de85bf15822a8ca7c87e10fb2229c34a807b013a0a3c539407b8ac61d3a021c77d0086026c358807a81372a1c5b08a8e80f726c400580850112020c043807b2dc61afc2de85bf12b6332c1b687472c625f14631899f010308ccb99407b93ca2b12021c00b0efa26c404480870086020404c895912be1754b7186bf1bba01ec4cf85630d261d3c1a3978081330224043836d29f21f743f088bb01dd020600589b10d5a1ac4c92895315062a1454794f90ac61a5438240439362002c0408089010e010c3588953151e53e434a87dd023e22ec355899e808726c4044808701321aac02140998016022404188bf117a1f8443594f912a62544260846080e315043be89b1001600c404280890106021c4a68a5d14961ac40098a612dc61afcc9285bd149e295cb1889e305e601c4529876309e61d0c52486190982549a038c03105462922009c031006e279452b400b936200c40388099138e002c04c80850112020c04383930026026c4dd8a43140a0df48a191cb20e6071ca878a3f058e479c1578266813702640058013072602140448083010e0d8404d89d914560ddc1a5914320e6209c0e3880504b2543c571409b8132002c0098393010a0224041837b228641cc7a981c7010a021caa4882b06c21e049814013810a26fc5178a6314ae28241b2838111b620ac48688cb0be61744c508a5280170264042800b0ba202f400989bf145e28241b288db104a179a009c393017a026c00585af010a020c4c0837b002640ca05ec0990136002c2d78acd1486298c042839314560ddc3759125040224e41928e891401026e00585af010a021c04d8a6314860e4c5158377226d026e00585af013628bc0428087072628241c091368137002c2d78085010e026c1c98a0506fa44da04dc085010e0dec087400b810e036400580e7017a026a073c08701b2002c0738a2f072628141be91d081cf021c00580d901ce0e4c504838123a1039e005808701b20dec04dc39323a1002e04c8085010e039c4cf800b013603e44df89bb2a92209c45d810525c6274a082c089010e54bc4e740f98132039c4cf800b01360224041808701f228bc9718a3f04b2200c93688b5099628ea07cc00b01ce267c04c80850106021c1b2834d104e201407c810515821acc686827881f30364073899f0016020c04392e30726417cab191570bfa4732077c6a90e4a1e1204ecab5183e24ba04dc0850106021c3728a6313b2290c1a68827100a09649718ae280170264005809b017a17543c580f88017036400580ef0139039e06c800b01ce0274077800b0236039c0e280d9010e0e4c8ab90bd02f601fa08dc00b01b2039c04e8083010e03bc1c9905e81df033c1be8381145d033e504837b14090276041808701de02741c980cf20bd03be521878101321b940428087038e0714c2a8aab017a1d1cb0d834c813b290c5318083010e41b4333809d20bd039e32080d901325b0c07380f901de2af405e8393010e47241f98a7e81df021404385d50eaa28dc7188a5281cf1904b6180d90016039c1c980cf010e455c07791cd0bfa2b3436a8ac081cf020c04386d30c9e4154067939b20bd03660058099010611d493d97ed04c603440d485b111c21d8c3b081672d86267c00980d901ce033c82b864f20e1039e83b9083205214ac09540138b860a143c4400b8132039c93d809901ce11d4042808304c61bac13280c101aa00cc11195ed096a267cb61811b0016047409c864f002640ba005c26504460214041800b207904e699198e508ea0214041811d0c9e40bc899912f22620a1437c878b0e3a2b8a08ec26504460214041903700170a14005863c8237453489a864f229103be25280ee820b021404180870235039e0428087227a0414073411b94ae2b3464689cb158a5524a85825881cf021c042913f01ce2b343c5810f872644da073c085010e13dc04c801301ce44ea082c085010e44f425886c709ee02640428087224603e42fe913b01df11b407784de81f30214041808714ae2b3464689cb1c6255243aa8827133e201497182591589039e2fe9122819f1e2c05eca63148602761bb8a2a8133456404c409b94a62af41bd8a368133170cb7180992c1e041409c409981ce03e404e85c3021e04ec0678a61151e2b8c65a84c101320df45114099813a170c09d8099013602140448087229644ec8a282b9023a02f425781f51125033e2e1809b013a02140448087019e046c0a68177229644ec8a282b92a36097c069980882ef131c2628a66829b02740a684c5152a0dec519414d810a021c89d827f0742450209dd56305d263a208dc11b1495033e05e85d1019e04ec5258a5d006e298a09dc13b152a0cd456d8a0129f61dfc3a48369277d04ee044808702762a2c507875906fa5e4a09dd4fb006e218cbd48a1e821f02240438a57158a2b3456086cb2a5e22ec50d89092fc104160d5810f020904e60428089010e295c5608ac5159a54bc45f882b2a9206ac646410f821e130408ec0850112020c043811b14c22b8c5698a3f0d625524230886b1051))) (q (ReplayFast.packedGroup 6 0x2f6088880e816f1a5435d97c30d2a04c405b80650156636434a89dd0c5a60e4514827a816f019405592e3291e3762032c6950ef6019434a86bb0e425e7c4ee80b707fe168c1f385113086059441b8024816f1a544ee858f3071019634a86bb0e421c6c25592e300ca02dc17981d4816f019405586950d761c6c9718721095626940ea406580ca02ac34a86bb0e36307c97189610e4212ac4ee87750e761cdc14f877b104618dc00184e30dc60e4c24696932bbe627c05e8477024a52f482280b680cb0ed434a8064803f007c9888e9d0fa663e2055c0912946024436186390466541c032c9dd0de6075c055877b00ca1d8c0538c9b064a043a016c64b0c8e19148d4401981225b64a8389dd0d8604ec00c802d01f6031c3a0873b0e7e0becba781030346196ca2b87751675031e09d827301f62774a8380912db20064361811f018e12a442681d5128a1e22063c0912db22774a83813b003203ec08f8273067e12dc6ec8120811f639c41a402d82760504016808f0e7e04aa047c0912db22774139840531ce12cc25b8499049d00b64ee950701225b6400c802d0e7e1874127402d8d8618e408f974a8033023c00c802d018e04e4062c0c5019217d20a0c9dd012204ec0a0814702aa26a4361814d0192054a0aad73d0cea12dc2024153827627740a089a912e6611404886c3029a034c41a414d93ba25ccc228c2c828f02444ee86c30966101439d873f2e9e28642be41418122307c090413baa0e03ec04886c302825e0cca8873d0e7e1cdc30f86ed0abe04ec11f414181f602444ee86c3028e662c08f815304b60534cc582352a0e0244361885f0282223a0a9c09101f6051ccc5811f0d86076404880fb3316047c11a96d92a0e27743618139029b1f4c0f08788828f08d404896d92a0e0b4c13e82370e821cec39f974f02720f142af86e906b6635c09dcc1f1dfd04e611b873f0e762244cc6888e81f70244a8380fb2e9e04ac09c988d143104e607d80910d8618e4a8381391dfe076469083568273541c04886c301f6040cba7863913ba06dcc3b98c5027204ec1cc987103624f1438f413b818a217c0a04139b0ee06dc4ee87d309be376477f412b81225b6412586c30122040cba796d9327a5b741ab888f078a1f3208ec9dd0de6043c0538325020b019464d40fb8e6e0244a8380aa816f04145db40a793ba1bcc07d8c6281231a54a8387090d86029c048811d016d0486a838efe816f541c05b40a7814e048434a950713ba3bfc6418ca5305a2834b3092ad016a0b1412881591921048609080a70d2a541c4ee8eff315660b49568a39072611ec05a916482431a54a8396bb1dfd04760c6957881cf5094073411b817204460aa8470821f27743798c7900ca31ea082c9dd0de601945dc40fb80ca318207cc0fb0e3503c64ee8ccb0de6019466440ef87ca03d2073d4c90c7d038e5dc80e3176d035e27794308003000406b405f8002017a06cc0011585033e4ee8696817b2e9c0b984de816714e42044055ae96015204ec4f10c52145a04dc9f932bd02662e19052812b4bec0c24029836e00a2044c39330ee054a043c40f3272577411580d501865c92042d65f026e560a02ec59d000901463f6800513ba014402e85ef0bda02140cd8199142a153c043990909c2265c4f0904f170d021e4c189e1016502161d883b5056603c4a49940e80bb27743f68005121e184430a8787076a262cb9d815b0222129cbec873303360e5402e408386fe051c4c140818b32001203dd7fb08a101c63b296b480bb50945a040598a6e31aa021c27718f100de25385390acd00c63a3878480275d44ab4953d0f3e608a005cdbd17d20254688400192f60004196800a801b1abcc13400b930e000c000897b065225d2004c3d3056900060008031130d0006004800112d9002600480310106021c00681fd03ee266c48b800b0fba201412c89dd033d002e4d8859f00120db4000800b006202140418013132a12840e08975022a4bd40cd819507261b8c3f794d32065004e4d885c503d50036004836d010a020c0df800906da020c04387dd100a003411282790d66268a006c08712f61f5c9bb926713020c949568974800300044db4009801624ea000c031010a021c0048001001a004c51d8a5d15a6552441487df29f227745604013801200040068031010a021c0098043006e01645178367069a651c06740598efa0214043954901321ac402e4043810a021c51f954914c100de0428087006e55245b08a56806f2d846464013800202240438827105222ec3ef86ab133e010c0098036808726c43618080806f002c01889e313ea05b44ee8c62802726c401892e32f7500364d8800b00620224043895d12be010c41388bb0d56267c34a876132aa02aa000c009001602240438001001a257402c8042801b02140448087001a53e43ee87d711764ddca979549147500360188089145e29741b386a30702033a000c0090efa0224043800d2a5e22fc45e88bb0fc220ac4358037008600040094043801600c40428087129255244a64037806e00c4525927514ad00de04480872a5e22fc41580852a92323493a8a32801b00c40048085010e28ec52e8ac12a92209c4348a73001a49d4545400d8112020cc0c4009801615040388043006e00244f28ac080131df40058089010e54bc45f88bd1176) (q (ReplayFast.packedGroup 6 0xf9401a873b0b7e22540ae944325e20884986851100ae098c1eb816f04d2010c19b84bb0581010e31c8043019d0886361822082df0914288845b00ae0fb41f28101112a0574a21930d07ce01ac97883d70581057639d84eb02ba04640b742458b7e4c3408e8068843f3bfc0ae802684230c1c1768158841f09e410f813a82573264133812b0a0107be3358244834309f40c2419f83421ad40cf410983de318a010c021041e0424108421f847615e20f7c1ef04dd074eaa7821e808b011403441d180060582057c66b138d024604886a50d4e110c30c81ab0b8616e43a084f909f641bc4e386c3021a1c340e8863c812302bc04889c682db024c36781c08223047c42c408183a605b202cc0810516000c08882c700b2078a163c59f00090a2e08a89dd29ba17240764081822a0204b35806881db0ed43c480ed05161532161c2c301920abc7cd42c39f26031c8b9416f82de64b2160c1c10efa05dc0b28161123e078a15ec2170715017602e8110857361dc0db84e4856f0414049414182ca05dc13882770d7205020e9c10f03a5053e21d814e856b10fc0a742b38826053a157c41d029d0aa6219814e854f10a40a742a5882e053a151c431029d0a7e1ed814e853710540a7429387e6053a147c577029d0a163a483e8810f1abcc104019803e021a004c019001101ee252807a81af0f9406b41a58c8206920eac78107ed074e09d81d50326106c0e941ef898a07ba005c74900163cfa113c5492b5255ea0a3c147044d09f61928658800331dc642800118f5048600f812084f70bbc176819a812302442228018826705640e0817b07e205ca07dc133029d010e02180fa8163010c05840078086001a005c04300150166021805880c3010c03040b5808602d2057c043015d036e02180da84f3010c6774277808662aa139c0430cbd09c602182dc84d7010c26b426780863a5a132c0430a19080e021820284c7010c287425f808609c2031c04300c501ae021806a84b7010c13541e58086079212cc0430f3508ee021823a849f010c51c42458086367a118c043305d08ae0218eec844f010cbb5422380862a4a10fc04313f9084e02189668423010c565420f80862b82106c04315d10826021833a840b010c78d4201808639ca0ffc0431b9d07e60218e5e83ef010c75341f58086388a0f7c0431b7907b60218ee483cf010c77441e380862f020f0c0431835076e0218c2a83b3010c61a41d58086363a0e9c0431b09072e0218e06838b010c67341c1808633f20dfc0431a7906f60218f22836b010c75541b380863cd20d8c0431de906a60218e82834f010c79241a38086394a0d0c0431cdd067e0218e808337010c6fb4193808637920c6c0431a49061e0218e4e830b010c608417b808632420bbc043198905ce0218cdc82db010c6884165808631420b0c04318d5056e0218ca482b3010c6414157808630920aac04317fd054e0218cd2829b010c61041478086541cc804141825659ba09dc04319e9043e0218de5021e09ba09cc6c107c603d2098c5cb272d037e06f80d882570f640a7411f8aca053a08ec591294d040e260814e80e347941d4916080df009463d832b1939014624584a72ee5010e03782d109020b444bb87691dfe0144bf48043068a024a021c2d1090201443b497e90e9a01bc3b788e324da23ac45688e50e8a04844ee982d07aa010c7eb86d50646235418c8c3b03a62eaa021c6bb016e1874bc1868f1dc64c44a768103134a00d41098071008619c44ce4071a62253b401a82130c3a121c15d87650a1601c4161854b032901463b482d11dfe053c2b883b30086014405b411b804a1b8c0204111800602da087c6cb18cd0416340814e81fb130c0a740fb994a33f4641837d012603ec082867d028633d207dc093029e130c66280fb1dda3bfc07e82da81f7024c0a784c3198a320c67e80fb194a0df43ac90990e8e1d246698c6b032601a2082ccfd19061d6404980fb0f1e302448499550f3e3bb43cd870281f71b2c67a40078006001c65240518b2a014207cc423029d03c6217814e81cf10d40a740e38856053a064c41f029d031e21b814e818b10940a740b19d063a043658e7c81570c6cc2440a794b25d12050d59b0029023e12e822d0141021e04887f50241019e04887f480cb0cac64c402d805a1942003c39d19de33f46418007012231440328c9103c633d2032c091305a055c4ee89a9255a18cc62880b50a7e2f0467e877d19ce33145ef82dd0b5a1ae46698813022a02c2003c7f5073a007c0038ca500ca1d1c00f982d000e018c6778cfd19ea320c70e8c5080cb001c00f8ead19a5007e00f869513ba1aec0328beb018a25cc047406581a64b8ca1986f50d2a277435d84df04f6637a00fc0ab0d2a277435d8087000a15840338c1f1ab21dd4001801f0e6e040c154863727560894a7683d707de51fc03295b70c860d6c07880a7080e1f140714065810e1a540338d590156000c3ba8737055253b435d86370206007c1f7947f13c201940738190816f003c0124067804a019c043c0650156636434a86bb016e307c9718c2d0976523caae859d010e039ccb293a530e227740a780c7044e05841eb811a818f1bcc4ee8695016e307caae80c7021e019435d80ab25c6523c07c82af274a61c4371837d2a06047467440c7820a327203cc079029d) (ReplayFast.packedGroup 6 0x60b4101805a80af0dc4036403180ae541c361800700121a5c2be803080b7001c004816102ca07040b98177038a09dc3a486b901f5015e02b8ead000d015e00380090d2e016c336805708d661cc31d405b800e002400c9311081a1a5c018c03100af09e415b8697000e00240b680db010e490404b92328063001c14480688033001c0cb8068801b034497f4007801a001c0e84013860e089402f4007802608c4003837103c5001e3a48067118224140068007076207040ac83750eb255ec09d40138cd602bc00680070de601ca003c0132f160034049950700ce05840e081650efa0dbc00c800702f61e14415815900b604ea00cc09313ba05cc0098161001a024ca83816506de0704bc58067079e0712009c003001b00640e7815b0026054c018813b0e8e015c0e0809104be003448297e10336019c3bf878510560034482837b0d4642643c984430e5a174424e819d02ee17042db4031827600c402bc6cb038100c600c809102a61d1c09d805700c6003446780670efe001c47a887f04b21c0c38082a7055249540b9401382a604ec048874703821b2c05480ab0026097c00689052fc2066a009c09103821d1c09d8057000e018c006890500260184abd4013815604ec033801901220704365874700ae018c00689052fc21dfc1ba80312a0609641288013031900c60b080570efe019c048806300621f840b285e5034102ae054813b01221d1c3bf81f9030a015c00381bf19360e24274887b025502a609d80670122070436587470efe0d0412f800d006255a4482882b117602a40e5809102760d0412f800d120a1b2c1bd957b09961e4c39687570886174424e819d0b7613cc0b94091803202ac17f833d01ce02ac17f80671b323684335800700c20bfc0f7874902761b2c3bf9569213222ec0d58f070121039e127801901560bfc0f7874900ce039c0fb81cb036a1d6484c86cb0275039e055832502b102ae05580af02f502ae0ad815902c20d041c9824f0032019c0558b9105b502ae1b085c304b20b847a781d5033a1fec16d401980ce05640ad815303821df400c816506d602ac018882b01ce05ec003826a81cf5bd409d40ab82b600640b2836b03821df40a9874702b20df403388c10f0a2274482882b015605ec00380ff0f5e5dbc24a81c481570bc436d813a80f702ac3c8406780f6039c03382ff0241019e073816100ce01ea073c0e7012503ae92a858701b9039e357813a81bb0a4c082814e819f23d44518115019e23d4435811509da16fcaa9851b0ac20f5c035966f08be06ec22181db085a16ca067c7eb122502360de86b503cd0146953848300a21372043c09301fa05da036c66b03c50086111821303a600843cf83f480bf27949568057011a150411881c1028e1cfc02f81392f1e217a02fc73f0276541c13a873f00d601b41eb99510cfa05843a4866b0c82033c0498665010e0dc446788d1119a235c0ed815503c20534432887910a649b445193af0286119414785011226176c1c180dd00be053a067c6c301de183442f408d80ae541c95681610e9219ac0e0877d027602340ec81bd06e215040a383f5050a22ec48295ab04f2033c102806b01f502360b081c1027619ac36586af011a1df43a486c32daa19f406780e706e2589405181c481cf076c0ab80a30579033e27982ba811b04ec02b95070cd609e430d8755011a0414361827902761abc36587490fe21c04162829104a2083c1b880a303b5023646788cd116e49b41134057b02e54640b04007938e015c4ee8009000e0564cb7808d04620bfc1018749028102364d4805680f70594359813a80af024c0039817038204ec36586af00ad013639882eb0e5a013202bc1c100ae1d640ac4057800e0bfc1018749272a4262026c2ed044e068a003c16100060584003804d00c60964170827905e604ec118822b04761b9c7a888f324da22d4ad581c0809b058417982bb03a620ba003c1d302c20bcc003985b2f06187447d8832800f001c0b0404398c6028c13740359f1e03248b14009801203ac0b54009a61a01a400480530b7e13ac093811d07ca00d4116870d078e02342dc403589d64c342df800925e2265c08e8ead0c6a18cc09b8bdf134a00d49aa80c101860aec377827904760adc0b74035801216fc08e86330c6a04dc275930d25e2265c1f28ead134a2f7c2c882bb04f20adc1388f65211a039c07c908729524202004cead001208f40b54009a61a002416d81371dfd0026986800900d216440cc930d001201a42df811929ae1644986803500d604741eb80032992654c16040358c2e07a422e81988013046401a804d026a04042df80090c4222540468056801316fc01a804d023a0f9409a8189026e1644021930d09d6033c046885f03720aec2a8855309220024228807b096208ec30a806b246a3fcc07c9250819f16fc01a804d026a040427580571ada15444284057823a13ac1e385b8809b0404c6b944528865d140688229027e0fb41af873f00da162a021c10107221b0411e85e92a62510c44a89a9009a4274098403588b6040498684eb048a0f9c1f683e5006a010c02b830b019e4bc40ae9959057609e434b82b704761b9c0b7c2712121057698696d90c0a1a5a067c101023204fa02bd30d305a091408083ed00860c2c10f813e808716fca8784eb048a0f9c1f6845b0202)))) (q (q (ReplayFast.packedGroup 6 0x5c04280030c2a00640098031999600f408f8cd68027000c00a83930025006600b8075017e02ec0ca8167005e0e3a00bc007017e030400b8771031e167c4b98019061a001c2cf818f00fa02143dc8003002a0e4c3a094cb2d22006c8228bab138a1ff45db8bb517722f0c295883e803700540724019800e030c348840e802f66240034015aa9e005c00a92f500324e240928ba6803300dc003801925ea005400b82f300061dec0188857003500de0038015002e00dc3ba8737330100de00a847908ee1e2200cc007002e5ac200ac007002e00e460f8007002e00e4c3d8019002a00dc01d4039800e006400b92f500720134025801b031e1dea025d2f50316012a00dc007009a021497a8115006e005c001801b00a6015c02d80512216032488a405ba37203248d74057a5ea045400b800300363ed40288f8680a7001c026808525ea0454001801b00a6015c1578faf00a23e0202bd2f5022a00dc001801b1f5601447bf4053800e013404292f5022a00dc001801b018a031c8d4910500a30c74022404d802a00dc00b803b85e6000c11f8801004a253c12082c31f2a03148b74039800e005c0504019800e005400b82f300060c2c97a805300321dec136959b2e2e086c48a835d2ae60a0c12b4015a5ee009440082f3000608fc01b80170036090400a87f9054a0a8c7d58f7f063a00ea00ac00705e600543b1954f079221ba00ad2f7004a20041798003047e5f9400b80ad002a168a01bc007002e5ac400382f306164bd402980170006006caa780370ec2103c06a82372af253f201bc3d103060874ace80d3139219ca018c18b047d005e179830b045e08cc00180310072005c01b8261046d00e6003803125ea0bcc01c92fb00974bd403b82f3007256dc05340378182092200bc0311002005a018c00725ea0454179830b00061dc43198037009608fc400802500621fe2025c0070b2e61b42ce80448063000c01b8c7105e60c2c4008025006206040b883a907463de40448040806f0bcc18586330006006c01b823f100200943fc8243009600c40c08f81009a18c4b8b404d804a0604001801b1002090c179823f00a100de00382f306164bd43b886330006006c2cb986d031e062c0268057006e592c064805b063a0c6487c90ed036e087202dd0df233e0c6c10e81b7232100de003800300360bcc18592f50ee218cc0c7818b30da013402b859702d200dc02d90df22a2467c18d9191011200a48c793d92349016e179830b00060c7418c90d321f243b40db9877011200a415c84df21d24404089829d03ba127c0d6902080af3df418e8fa8809b001c97a818b031e04942cb877105e6000c00d804b00ae0c7418d805b019a3ebc0268fa680b7001c3b8859725ea04940c7818b00060bcc00d804b00ae0c6c18e805b036e087402691a880b71fcc01b919480af0bcc18592f500a6000c00d8051007e033402b87f32a0608540bc405785e60c2c001801b036e022410e90d521d64414870829d04161bcc15c4051800e000c7c08f7506323dec026c01f0571012e00387710566038c0258f7f1eea0f440598319036e3dea025c0070ee20c7418d8fab1f4e0f440db80b2808b000c6428c7118f231ec2948c768063001c3b882f30006006c0188f730486321402282b31f260f44b9580b31f3a12cc0db86771f310116003800300363e341798f95006e3e4c0218c7d0c9e0a4c7ce8c790e1604f4255859309c9010e34880068063038c066817521aa00dc86b4021803e001a00cc007003e137200bc0ad0049004e371920680174a8c003c00700163bfa003c0130386001a009c0070012018400582db25d604dc3d781c1049e13b4aa9817f0ac202d449581c48017001c00585c52ada001c005806913061714276859b0a2a1e2423c83d70976291c00c82c08017004c02d80310032001c00b82650016020413d83e7000e08ac0f287490f0a205c409811516b20c1a005c0210026006400b8265000e13b42df805b04b61374035869d001601b40394021800e13b4004804b07ce001c0228017800e004c02d80190012058400b826306c64564646820103521f4405882bc802f004c02d8031008609cc026800709da00241d2801711a6653c01085a7089e1782026c007001201ac046819f00a21ad40d98205009a061a028c007001207b40d881f5009b085c37d4043802600640b0874900c5008600385cb0d8a586400483e7138208d422480510b4e035c2f040138086004c1c280068027004c00c804300ae0582009c147046204ec00c804302c2016c04980130e9202bc47988b5118224143c28817000e002403086cb009a008408385d10b7e21440d7805f044a0c1c08a91810e19004e3a488f3116a2304482820d034e06cc0d8804d015e1d243c28817000e033c00940438086016c035806700b6010c12d8019015e080c0438073800e00240d9820501f606f2033c04300b60064039404380b608ac021874903a1010e00c80af040607043be8785102e001c0488739003202bc101805b00620e949798225022a0844087804300cd024602d809300b608ac0038087003216240184087803202bc02d806d00e71d24084810f00cd01b60e082030efa23044828007001207140b98a7b0275019e003800903fe064c15e8c6280b700c4003835500b5018e00380090266071202dd5070032) (q (ReplayFast.packedGroup 6 0x7c2c18e028063001c0028023004a000c2cf81d6804b001cbb18024805b17442de860e804f0014aee95b3081e494492681b70091009600280250042000c64f8c712f6e024c01586cf236a494418e8319222248140f8943a804b001c0028003004a0024b1f8c99051e075a012c0050006326c10b811f193203a40eb401f805a175433c401b800e00142ce85bf0d860f840a8809d003a023a00cc03310be09741ab4015800a000cbdb40138bf631da007cc77000a3264192800318bd001600180b7000e00fc00a800f0e924bec163800519ae33645db8cdf06e2008404982b70146135435686b525ce32ea002c007002600fc0028561004a00646668cd5003600d200cc007004a00fc00a800f000a158401395932f32007c00c8bc31776160c0494027800e21dc44184e9004a009c3af8169007e00142b0802d19e20a4c299831d006200d600f8092806313a443b8883052614bc2e985d710f2227443e88ad10aa041405180dd0cae0ad4303829f0da2037a016c88324da175403d4025800e009c3af8013058e00fc002856119c200946658ce9052613a4281887724da220c299801f06365e240494027800e0b1c63d8007004e00fc00a800f000a15840098c77190a31f45d580470baa0a4c96f9798804f001c97d8c78804b016400a800f002625fa00cc059001e004c04980a312fd005e3328092802b00841da949f00320a1c01284dd00320b2c003949f00320ed414380250042024c00a8023002e4bec98b801325c2009c1eb945701721b9c0164027800e1dd439b80212e9e0fe2012c0070006004c16382d48033000c05b8007004a008400c83b507624bec018827f01da071c0e4819103e2042c1ae80268063001ca4f8019076a000c0098005002e00c401a8281006e0fbcc7c877105f900de14b8018806b52dc00c4031803252dc0038019002600141d896a70246005ca4f8295076a0a041a89393021a63e43b894ab01e9009600383b500320b5c002852d12964a5a00cc02107f1005e09696a6801f001c0018017058e318c00c8c5d020600940098c5f001e31840028561003e5f0404980eb18c9009600c80030026471a011c003016d0066a4f803f0a82000c0098c5f000e007c00c401b8146160a00cc0070e8e003c00285610006024c6368c6518c230e445786b70efa13a426783bb00b2318a00bc0030195003e0038003001e025200ac0a32cad004e02e80068023003c001c007002201fc001801507260044004801b003205a400b806f0af6008c4b59167002605f402099130a761514080815f04aa00d405f85b50b76115c8b240238032000c0b4806f002a0e4c00d8013004604a4020800702d2057c00f8093213a028c8b281811f8d008e0098003002a0e4c00d817c802f019463b40118076001c01f8025010a00e4adb814b003600640098011006e034c207805103160c44018909d30861af493f8017009e11f41468022806300c401f8013003600dc069840f004a00e4008805103165502018c0070026006c01f803701a6103c01c801103e6034400193a50096007c04986ef009a00f40669200802f006c00c9045002e2edc5e1883f176900460038013007e011401280850072006c00c83d730e60044a3c8311003e18cc03c84bb0dce02f405c4011800e007c003803901a6034401f987300260094042800300360064049909d05ce1bbc03c80110c663a2418881150316014c018404b8006006c00c916100e247c48fa85fd193900febe08006806f00fc01c402f849a092c068802f02cd009601c801b004a4bbc01b404580720114188947901a2026a022c03913f2034401fc16728f2641201ecfcd1f7e1be47e340398072009401e80132dba540c022801b003206447c7812f0136434406880d50532003415882bf029245a48ad916b03be449407084a309a203648b1803f28d64582022c05b000e39fc00c80850006006c0098191022a04bc029804519ae332c7898c8d05561d1c274850302220bc443b93770f2e0d2434d8144807b001c01c8025010a000c00d8019009643747a08f43007a017c0098191022a04bc02980451e260c5402b405f8072016c012404b807a001c01c8025010a006c00c82ff00960c7419083171e9a3d2c02b805b8ac2004c0cc4057800e006401c8025010a000c00d80150026064408a812f00a6335c6748c8d19960aac274850310ee49b49bb879714aa0d2434f814480a7014c02b958912c6326a02bcc9903fa2ed2029cca703fa2f0a025cc7918f632141048c7710321734ac4403d8032006c01e800700720094042801b003207ec63c8c7b0ac631da01ec04b007a31ea025c01b03f500f663c958f190900e600d80388077000c02540198036001c00180192c7e00ec2cf986d2b361cec3b0801500260e4c00f863300a208e4186804d007a3f3407891f880a301440298fc501e247f2029c29b019a3f22028d1f31f8603e48f7404d848e0694678403b8076012e00a83928077001cb1f8025006e4bbc01cc013008100de10c947102f9006600192ad0dc6001c00c800300264ab41c9963f006e0c3c17b8163039a009201bc0070032000c00992ad072658fc977811a803302940034013802603cc00c401390021ee404c801300334d541504013800e4bec0094017800600541c980f7208a2ee2009c0070026081c4b94013800e) (ReplayFast.packedGroup 4 0x12c02782170baa000494d920a8033002c01c8025011600ec00a80030496116400e8019005e4b5408b8459004e00ac123804521ee1494900403980721afc02a402580160ab2009c013004901462e885bd0c2100a601e80290b51010e90783a123d9002e021800a809f024c051804a804f1bf40134005800a027a026c005057100a60028028809700140eb400783d6001a015c00500550126c368006808f00143664045800a1b8a020c0050f3100fe0028edc807b00140db403baaae001a01cc773000d00de2cf8006806b165c00340338ef6001a018c00518e1009e0028c9a804b001464c4017800a325a008c005194100262ce8006800300140038023004a000c00080130b3a16fc004861703ad0026003800500060094000801300121bf4011859d2f6e085c20583a322ed0006003802325f6001400380250002000c1928c6d06fa008c630811f0816075c2cf986d0ec2319401380328003000c62a8007000a005c08f80032f6e147c018802500460044000859f2f82009c63e8033852648ba000c36909fa00043578c7e802f00c401283690046001400386f30e8e000cbdb8c790efa307c33e801718fd00c601a8006804b0014003803f004600942ce8c990b2e326c27485610042000c018803700665eda01bc0051c0a007c7544033800a))) (q (ReplayFast.packedGroup 3 0x457200bc00b0002000c00b8021009d005e001803b004e02dc00a85270002012439c8019023e004c010994f012603f400b4019805a00141498021012603f4bdf8017120e653c443930500250046010800300160014008803b004e005404980190d9e103c14986e724750066001803b004e02dc10b811f0096020c0094011800600ec013800b0032005401e80110042011c3738247003a000c05b8217023e012c0099597003500769078043237e0c6401840118042011401e80c30006005401d800b0a4e024c00e80330cfa004400080fd08e6005e00b8c5d064a31d2008c4bb04a6319cbd58010803b000c01d8027002a) (q (ReplayFast.packedGroup 2 0x2dc025804f006a000401384e9002a427402085d5003e0134c73915f0061001e00280370045001600b800b007664e40088015000602dc01380050526003400380b7004e006408f837f002500660289236800f005c3048006801b009c00282933272012c10b85d5005600a48fe91ab246e0c640068031007e) (ReplayFast.packedGroup 0 0x140018001001202da000c021000e003c00285610006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38858 : (runProg 6 (evenMask 217) (s38858,get4 s38858 0) p38858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [57] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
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
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h46 h64 h80 h84 h91 h94 h100 h109 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s38858 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,Z6885,(R u1 Z4 1)⟩,⟨Z777,(R Z4311 u127 127),Z7781,Z777⟩,⟨Z1802,(R (R Z4965 u91 91) u127 127),Z1802,Z1802⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5436 u91 91),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨Z194,Z3715,Z7020,Z194⟩,⟨Z1106,(R (R Z4512 u100 100) u127 127),Z1106,Z1106⟩,⟨Z1968,(R (R (R Z5099 u20 20) u84 84) u91 91),Z1968,Z1968⟩,⟨Z2672,Z5584,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z415 65),Z3880,Z7269,(R u65 Z415 65)⟩,⟨(R u28 Z1299 28),Z4749,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2157 u46 46),Z5195,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2900 u64 64),(R Z5770 u117 117),(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4135 u20 20) u84 84),Z7518,(R u28 Z563 28)⟩,⟨Z1566,Z4856,Z1566,Z1566⟩,⟨Z2258,(R (R Z5323 u91 91) u117 117),Z2258,Z2258⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6759,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3587,Z6909,(R u65 Z24 65)⟩,⟨(R u65 Z854 65),(R (R Z4356 u91 91) u117 117),Z7813,(R u65 Z854 65)⟩,⟨Z1826,Z5019,Z1826,Z1826⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z5461 u91 91),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨Z295,Z3761,Z7060,Z295⟩,⟨(R u7 Z1139 7),Z4564,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),(R (R (R Z5123 u20 20) u84 84) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2735,Z5636,Z2735,Z2735⟩⟩,⟨⟨Z464,Z3998,(R Z7293 u80 80),Z464⟩,⟨(R u28 Z1351 28),(R (R (R Z4767 u20 20) u84 84) u127 127),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨Z2194,(R (R Z5218 u91 91) u117 117),Z2194,Z2194⟩,⟨(R Z2930 u128 128),(R Z5848 u117 117),(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4172 u20 20) u84 84),Z7607,(R Z625 u45 45)⟩,⟨(R u28 Z1611 28),(R Z4897 u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2289 u100 100),(R Z5351 u127 127),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3337,Z6801,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3637,(R Z6933 u80 80),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),Z4415,Z7832,(R Z941 u20 20)⟩,⟨Z1844,(R (R (R Z5061 u20 20) u84 84) u100 100),Z1844,Z1844⟩,⟨Z2613,(R Z5491 u91 91),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z321 71),Z3818,Z7155,(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),(R Z4659 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2041,(R (R (R Z5144 u20 20) u84 84) u117 117),Z2041,Z2041⟩,⟨(R u126 (R u114 Z2815 114) 126),(R (R Z5676 u100 100) u117 117),(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z488,Z4059,Z7348,Z488⟩,⟨Z1447,(R Z4799 u91 91),Z1447,Z1447⟩,⟨Z2222,(R Z5247 u100 100),Z2222,Z2222⟩,⟨(R u121 Z2963 121),Z6197,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z677 u46 46),Z4204,Z7630,(R Z677 u46 46)⟩,⟨(R u1 Z1674 1),(R (R Z4919 u20 20) u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5375,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3422,Z6832,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3670,Z6974,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1072 u117 117),Z4459,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1948 u46 46),(R (R Z5079 u20 20) u84 84),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2649,(R Z5520 u127 127),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z340 7),Z3854,Z7220,(R u7 Z340 7)⟩,⟨(R Z1230 u84 84),Z4724,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2079 u100 100),(R (R Z5173 u20 20) u84 84),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2851,Z5715,Z2851,Z2851⟩⟩,⟨⟨Z541,Z4112,(R Z7453 u80 80),Z541⟩,⟨(R u62 Z1504 62),(R Z4825 u127 127),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2242,Z5296,Z2242,Z2242⟩,⟨(R u121 Z3046 121),Z6725,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z719 7),Z4260,Z7685,(R u7 Z719 7)⟩,⟨Z1743,Z4942,Z1743,Z1743⟩,⟨(R Z2423 u45 45),Z5415,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3458,Z6865,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,Z6889,(R u1 Z12 1)⟩,⟨Z811,(R Z4319 u91 91),Z7789,Z811⟩,⟨(R Z1813 u100 100),(R Z4979 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2482,(R (R Z5442 u91 91) u127 127),Z2482,Z2482⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3721,Z7030,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1115,Z4528,Z1115,Z1115⟩,⟨Z1974,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1974,Z1974⟩,⟨(R (R Z2689 u20 20) u50 50),(R Z5591 u100 100),(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨(R u65 Z424 65),Z3884,Z7275,(R u65 Z424 65)⟩,⟨Z1322,(R (R (R Z4753 u20 20) u84 84) u91 91),Z1322,Z1322⟩,⟨(R Z2162 u46 46),Z5201,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z2908,(R Z5783 u117 117),Z2908,Z2908⟩⟩,⟨⟨Z574,(R (R Z4140 u20 20) u84 84),Z7557,Z574⟩,⟨Z1578,Z4861,Z1578,Z1578⟩,⟨Z2262,Z5327,Z2262,Z2262⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R Z6764 u80 80),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3595,Z6916,(R u65 Z28 65)⟩,⟨(R (R Z887 u20 20) u50 50),(R (R Z4366 u91 91) u127 127),Z7819,(R (R Z887 u20 20) u50 50)⟩,⟨Z1830,Z5039,Z1830,Z1830⟩,⟨(R u114 Z2590 114),(R Z5466 u91 91),(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u7 Z304 7),Z3784,Z7067,(R u7 Z304 7)⟩,⟨(R u7 Z1146 7),Z4583,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),(R (R (R Z5127 u20 20) u84 84) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2744,(R Z5651 u127 127),Z2744,Z2744⟩⟩,⟨⟨Z472,Z4021,(R Z7300 u80 80),Z472⟩,⟨(R u28 Z1398 28),Z4774,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2204,Z5222,Z2204,Z2204⟩,⟨(R u57 Z2939 57),(R Z5864 u117 117),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u109 Z632 109),(R (R Z4178 u20 20) u84 84),Z7613,(R u109 Z632 109)⟩,⟨(R u28 Z1623 28),(R (R Z4905 u20 20) u84 84),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2294 u100 100),(R Z5358 u100 100),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3353,Z6810,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R Z6939 u80 80),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R Z4423 u100 100),Z7838,(R Z966 u84 84)⟩,⟨(R Z1895 u45 45),(R (R Z5066 u20 20) u84 84),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨Z2621,(R (R Z5503 u91 91) u117 117),Z2621,Z2621⟩⟩,⟨⟨(R u71 Z326 71),Z3824,Z7172,(R u71 Z326 71)⟩,⟨(R Z1203 u20 20),Z4667,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2049,(R (R Z5148 u20 20) u84 84),Z2049,Z2049⟩,⟨Z2826,(R (R Z5689 u100 100) u117 117),Z2826,Z2826⟩⟩,⟨⟨Z492,Z4067,Z7380,Z492⟩,⟨Z1469,(R Z4803 u91 91),Z1469,Z1469⟩,⟨Z2226,(R (R Z5254 u100 100) u117 117),Z2226,Z2226⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6341 u80 80),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z696,Z4216,Z7653,Z696⟩,⟨(R u65 Z1694 65),Z4923,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2390 126),(R Z5381 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3428,Z6852,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z141,Z3675,Z6978,Z141⟩,⟨Z1076,(R Z4478 u100 100),Z1076,Z1076⟩,⟨Z1952,(R (R Z5085 u20 20) u84 84),Z1952,Z1952⟩,⟨Z2656,(R Z5530 u100 100),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z344 7),Z3861,Z7240,(R u7 Z344 7)⟩,⟨(R Z1234 u84 84),(R Z4732 u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u57 Z2086 57),(R (R (R Z5177 u20 20) u84 84) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z2873 u117 117) u127 127),Z5736,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z546,(R Z4119 u127 127),(R Z7458 u80 80),Z546⟩,⟨(R u62 Z1513 62),(R Z4840 u100 100),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2246,(R Z5307 u117 117),Z2246,Z2246⟩,⟨Z3071,Z6732,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z725 7),Z4271,Z7701,(R u7 Z725 7)⟩,⟨Z1756,Z4950,Z1756,Z1756⟩,⟨(R u109 Z2428 109),(R (R Z5419 u91 91) u100 100),(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3473,Z6869,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,Z6894,(R u1 Z16 1)⟩,⟨(R u1 Z823 1),(R Z4328 u91 91),Z7796,(R u1 Z823 1)⟩,⟨Z1817,Z4989,Z1817,Z1817⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z5449 u91 91) u100 100),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3750,Z7036,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u94 94),Z4547,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1981 7),(R (R Z5113 u20 20) u84 84),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u114 Z2694 114),Z5608,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u65 Z431 65),Z3975,Z7283,(R u65 Z431 65)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R Z4757 u20 20) u84 84),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2177,Z5206,Z2177,Z2177⟩,⟨Z2916,Z5800,Z2916,Z2916⟩⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R (R Z4147 u20 20) u84 84),Z7597,(R (R Z593 u80 80) u92 92)⟩,⟨(R Z1600 u91 91),Z4869,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2272,(R Z5340 u100 100),Z2272,Z2272⟩,⟨(R Z3234 u64 64),(R Z6785 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,Z6920,(R u65 Z32 65)⟩,⟨Z907,Z4372,Z7824,Z907⟩,⟨Z1834,(R Z5050 u127 127),Z1834,Z1834⟩,⟨(R u114 Z2599 114),(R Z5471 u91 91),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u7 Z312 7),Z3799,(R Z7074 u80 80),(R u7 Z312 7)⟩,⟨(R u71 Z1161 71),Z4596,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 Z2780 62),(R Z5661 u100 100),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z479,Z4038,Z7323,Z479⟩,⟨(R u28 Z1406 28),Z4782,(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2212,(R Z5234 u127 127),Z2212,Z2212⟩,⟨(R u57 Z2946 57),(R (R Z5870 u117 117) u127 127),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z646,(R (R Z4183 u20 20) u84 84),Z7617,Z646⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R Z4909 u20 20) u84 84) u100 100),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u109 Z2339 109),(R (R Z5362 u100 100) u127 127),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3375,Z6814,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3653,(R Z6944 u80 80),(R u65 Z68 65)⟩,⟨Z1023,Z4432,Z7845,Z1023⟩,⟨(R Z1920 u117 117),(R (R Z5071 u20 20) u84 84),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2633,(R (R Z5507 u91 91) u127 127),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z330 71),Z3828,(R Z7193 u80 80),(R u71 Z330 71)⟩,⟨Z1210,(R Z4706 u127 127),Z1210,Z1210⟩,⟨Z2055,(R (R Z5154 u20 20) u84 84),Z2055,Z2055⟩,⟨Z2832,(R (R Z5701 u100 100) u127 127),Z2832,Z2832⟩⟩,⟨⟨Z514,(R Z4075 u100 100),(R Z7415 u80 80),Z514⟩,⟨Z1484,(R (R Z4809 u91 91) u117 117),Z1484,Z1484⟩,⟨Z2234,Z5258,Z2234,Z2234⟩,⟨(R u57 Z3021 57),Z6529,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4240 u117 117),Z7657,(R Z703 u94 94)⟩,⟨(R u65 Z1701 65),Z4932,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2401,Z5398,Z2401,Z2401⟩,⟨Z3445,Z6857,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3691,Z7002,(R Z165 u20 20)⟩,⟨Z1082,(R Z4496 u100 100),Z1082,Z1082⟩,⟨Z1956,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1956,Z1956⟩,⟨Z2660,(R Z5550 u127 127),Z2660,Z2660⟩⟩,⟨⟨(R u71 Z366 71),Z3868,Z7261,(R u71 Z366 71)⟩,⟨(R u57 Z1248 57),Z4737,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2119 121),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z5749 u117 117) u127 127),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4125 u20 20) u84 84),(R Z7471 u80 80),(R u28 Z552 28)⟩,⟨(R u62 Z1519 62),(R Z4846 u100 100),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2250,(R Z5312 u127 127),Z2250,Z2250⟩,⟨Z3105,Z6744,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z748 71),(R Z4299 u117 117),Z7771,(R u71 Z748 71)⟩,⟨Z1765,(R (R Z4954 u91 91) u100 100),Z1765,Z1765⟩,⟨(R u109 Z2438 109),(R Z5426 u91 91),(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3500,Z6876,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3581,Z6898,(R u65 Z20 65)⟩,⟨(R u65 Z847 65),(R Z4342 u91 91),Z7802,(R u65 Z847 65)⟩,⟨Z1822,(R Z5000 u100 100),Z1822,Z1822⟩,⟨Z2507,(R (R (R Z5453 u91 91) u100 100) u127 127),Z2507,Z2507⟩⟩,⟨⟨Z287,Z3757,Z7050,Z287⟩,⟨Z1129,Z4554,Z1129,Z1129⟩,⟨(R u7 Z1990 7),(R (R Z5117 u20 20) u84 84),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2720,(R Z5616 u127 127),Z2720,Z2720⟩⟩,⟨⟨Z453,(R (R Z3980 u20 20) u84 84),Z7287,Z453⟩,⟨(R u28 Z1346 28),(R (R Z4763 u20 20) u84 84),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R Z2186 u122 122),(R (R Z5210 u91 91) u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2925 u128 128),(R Z5812 u117 117),(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R (R Z597 u80 80) u92 92),(R (R Z4162 u20 20) u84 84),Z7602,(R (R Z597 u80 80) u92 92)⟩,⟨(R (R Z1604 u91 91) u127 127),Z4884,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2280,Z5345,Z2280,Z2280⟩,⟨Z3322,(R Z6790 u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,Z6926,(R u1 Z36 1)⟩,⟨(R Z911 u84 84),Z4396,Z7828,(R Z911 u84 84)⟩,⟨Z1838,(R (R Z5057 u20 20) u84 84),Z1838,Z1838⟩,⟨(R (R u114 Z2608 114) u122 122),(R Z5478 u91 91),(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u7 Z317 7),Z3805,(R Z7078 u80 80),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z4614,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2024,(R (R (R (R Z5137 u20 20) u84 84) u100 100) u127 127),Z2024,Z2024⟩,⟨(R u62 Z2792 62),(R (R Z5668 u100 100) u117 117),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z483,(R Z4047 u127 127),Z7337,Z483⟩,⟨(R u28 (R Z1415 u20 20) 28),Z4788,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2217,Z5242,Z2217,Z2217⟩,⟨(R u121 Z2956 121),Z6031,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z657,Z4192,Z7625,Z657⟩,⟨(R u1 Z1663 1),(R (R Z4914 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u109 Z2346 109) u125 125),(R Z5369 u117 117),(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3386,Z6821,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3663,Z6968,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z4444,Z7851,Z1049⟩,⟨Z1931,(R (R Z5075 u20 20) u84 84),Z1931,Z1931⟩,⟨Z2642,Z5512,Z2642,Z2642⟩⟩,⟨⟨Z334,Z3833,(R Z7198 u80 80),Z334⟩,⟨Z1223,(R Z4716 u117 117),Z1223,Z1223⟩,⟨Z2072,(R (R Z5160 u20 20) u84 84),Z2072,Z2072⟩,⟨Z2842,(R Z5705 u100 100),Z2842,Z2842⟩⟩,⟨⟨Z519,Z4087,(R Z7428 u80 80),Z519⟩,⟨(R (R Z1496 u94 94) u125 125),Z4813,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2238,(R Z5267 u127 127),Z2238,Z2238⟩,⟨(R u57 Z3031 57),Z6715,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4251 u127 127),Z7672,(R u7 Z710 7)⟩,⟨Z1723,(R Z4937 u91 91),Z1723,Z1723⟩,⟨Z2409,Z5410,Z2409,Z2409⟩,⟨Z3452,Z6861,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3708,Z7011,(R Z189 u100 100)⟩,⟨Z1101,(R Z4506 u100 100),Z1101,Z1101⟩,⟨Z1962,(R (R (R Z5093 u20 20) u84 84) u91 91),Z1962,Z1962⟩,⟨Z2664,(R Z5580 u127 127),Z2664,Z2664⟩⟩,⟨⟨Z387,Z3876,Z7265,Z387⟩,⟨(R u121 Z1279 121),Z4742,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R (R Z5190 u20 20) u84 84),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2888,Z5756,Z2888,Z2888⟩⟩,⟨⟨(R u28 Z556 28),(R (R (R Z4130 u20 20) u84 84) u91 91),(R Z7481 u80 80),(R u28 Z556 28)⟩,⟨Z1556,Z4850,Z1556,Z1556⟩,⟨Z2254,(R Z5317 u91 91),Z2254,Z2254⟩,⟨(R (R Z3121 u92 92) u122 122),Z6753,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨Z771,Z4306,Z7775,Z771⟩,⟨Z1788,(R Z4961 u91 91),Z1788,Z1788⟩,⟨Z2459,(R (R Z5431 u91 91) u100 100),Z2459,Z2459⟩,⟨Z3506,Z6880,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3527,(R Z6886 u80 80),(R u1 Z5 1)⟩,⟨Z779,(R Z4312 u127 127),Z7783,Z779⟩,⟨Z1803,Z4966,Z1803,Z1803⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5438 u91 91),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3716,Z7021,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,Z4515,Z1109,Z1109⟩,⟨Z1971,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1971,Z1971⟩,⟨Z2674,(R Z5586 u127 127),Z2674,Z2674⟩⟩,⟨⟨(R u65 Z418 65),Z3881,Z7271,(R u65 Z418 65)⟩,⟨(R u28 Z1300 28),(R Z4750 u127 127),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2159 u46 46),(R Z5196 u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z2902 u64 64),Z5772,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z564,(R (R Z4136 u20 20) u84 84),Z7535,Z564⟩,⟨Z1571,Z4857,Z1571,Z1571⟩,⟨Z2259,(R Z5324 u91 91),Z2259,Z2259⟩,⟨(R u62 Z3192 62),Z6760,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,Z6911,(R u65 Z25 65)⟩,⟨(R u65 Z856 65),(R Z4359 u91 91),Z7814,(R u65 Z856 65)⟩,⟨Z1827,(R Z5020 u127 127),Z1827,Z1827⟩,⟨(R u121 Z2547 121),(R Z5462 u91 91),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z296,Z3762,Z7061,Z296⟩,⟨(R u7 Z1141 7),(R Z4575 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),(R (R Z5124 u20 20) u84 84),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2740,(R Z5637 u127 127),Z2740,Z2740⟩⟩,⟨⟨Z467,(R Z4002 u100 100),(R Z7295 u80 80),Z467⟩,⟨Z1358,(R Z4769 u91 91),Z1358,Z1358⟩,⟨Z2196,(R Z5219 u91 91),Z2196,Z2196⟩,⟨(R u57 Z2933 57),Z5850,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z626,(R (R (R Z4175 u20 20) u84 84) u117 117),Z7608,Z626⟩,⟨(R u28 Z1612 28),Z4901,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2290 u100 100),(R Z5352 u100 100),(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨Z3341,Z6802,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R Z6934 u80 80),(R u1 Z44 1)⟩,⟨(R Z942 u20 20),(R Z4419 u127 127),Z7833,(R Z942 u20 20)⟩,⟨Z1871,(R (R Z5062 u20 20) u84 84),Z1871,Z1871⟩,⟨Z2616,(R Z5492 u91 91),Z2616,Z2616⟩⟩,⟨⟨(R u71 Z322 71),Z3821,Z7158,(R u71 Z322 71)⟩,⟨Z1177,(R Z4660 u117 117),Z1177,Z1177⟩,⟨Z2042,(R (R Z5145 u20 20) u84 84),Z2042,Z2042⟩,⟨(R u126 (R u114 Z2816 114) 126),(R Z5678 u100 100),(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z489,Z4060,Z7364,Z489⟩,⟨Z1455,(R Z4800 u91 91),Z1455,Z1455⟩,⟨Z2223,(R Z5248 u100 100),Z2223,Z2223⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6199,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R Z678 u46 46),(R Z4207 u100 100),Z7631,(R Z678 u46 46)⟩,⟨(R u1 Z1675 1),(R (R (R Z4920 u20 20) u84 84) u127 127),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z5377,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3424,Z6848,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3671,Z6975,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1073 u117 117),(R Z4467 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1949 u46 46),(R (R Z5081 u20 20) u84 84),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2651,(R Z5521 u100 100),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z341 7),Z3858,Z7223,(R u7 Z341 7)⟩,⟨(R Z1231 u84 84),(R Z4727 u127 127),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2080,(R (R (R Z5174 u20 20) u84 84) u117 117),Z2080,Z2080⟩,⟨Z2857,(R Z5716 u127 127),Z2857,Z2857⟩⟩,⟨⟨(R Z543 u91 91),Z4114,(R Z7454 u80 80),(R Z543 u91 91)⟩,⟨(R u62 Z1507 62),(R Z4837 u127 127),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2243,(R Z5303 u117 117),Z2243,Z2243⟩,⟨(R u121 Z3047 121),Z6726,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z720 7),Z4263,Z7687,(R u7 Z720 7)⟩,⟨(R u114 Z1744 114),Z4947,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2425 u45 45),(R Z5416 u127 127),(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨Z3469,Z6866,Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,Z6890,(R u1 Z13 1)⟩,⟨(R u1 Z814 1),(R Z4320 u91 91),Z7791,(R u1 Z814 1)⟩,⟨(R Z1814 u100 100),Z4981,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2485,(R (R Z5444 u91 91) u100 100),Z2485,Z2485⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3722,Z7031,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1118,(R Z4539 u117 117),Z1118,Z1118⟩,⟨Z1975,(R (R Z5105 u20 20) u84 84),Z1975,Z1975⟩,⟨(R Z2691 u20 20),(R Z5596 u100 100),(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R u65 Z427 65),Z3885,Z7276,(R u65 Z427 65)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R Z4754 u20 20) u84 84),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2166,Z5203,Z2166,Z2166⟩,⟨Z2910,(R Z5784 u117 117),Z2910,Z2910⟩⟩,⟨⟨Z576,(R (R (R Z4142 u20 20) u84 84) u100 100),Z7571,Z576⟩,⟨Z1579,Z4863,Z1579,Z1579⟩,⟨Z2267,(R Z5328 u100 100),Z2267,Z2267⟩,⟨Z3231,Z6767,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3596,(R Z6917 u80 80),(R u65 Z29 65)⟩,⟨Z895,(R (R Z4367 u91 91) u127 127),Z7820,Z895⟩,⟨Z1831,Z5040,Z1831,Z1831⟩,⟨(R u114 Z2593 114),(R Z5468 u91 91),(R u114 Z2593 114),(R u114 Z2593 114)⟩⟩,⟨⟨(R u7 Z305 7),Z3787,(R Z7068 u80 80),(R u7 Z305 7)⟩,⟨(R u7 Z1148 7),(R Z4587 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),(R (R (R Z5128 u20 20) u84 84) u100 100),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2745,(R Z5652 u127 127),Z2745,Z2745⟩⟩,⟨⟨Z476,Z4022,(R Z7301 u80 80),Z476⟩,⟨(R u28 Z1400 28),Z4775,(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2207,(R Z5223 u100 100),Z2207,Z2207⟩,⟨(R u57 Z2940 57),Z5866,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u109 Z635 109),(R (R Z4179 u20 20) u84 84),Z7614,(R u109 Z635 109)⟩,⟨(R Z1630 u64 64),(R (R (R Z4906 u20 20) u84 84) u91 91),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u109 Z2323 109),(R (R Z5359 u100 100) u117 117),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3355,Z6811,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R Z6940 u80 80),(R u65 Z65 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z4427,Z7840,(R (R Z967 u84 84) u91 91)⟩,⟨(R Z1897 u45 45),(R (R Z5068 u20 20) u84 84),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2623,(R (R Z5504 u91 91) u117 117),Z2623,Z2623⟩⟩,⟨⟨(R u71 Z327 71),Z3825,(R Z7173 u80 80),(R u71 Z327 71)⟩,⟨(R Z1205 u20 20),Z4668,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2052,(R (R Z5150 u20 20) u84 84),Z2052,Z2052⟩,⟨Z2827,(R Z5691 u100 100),Z2827,Z2827⟩⟩,⟨⟨Z493,Z4068,Z7383,Z493⟩,⟨Z1470,(R Z4804 u91 91),Z1470,Z1470⟩,⟨Z2230,(R Z5255 u100 100),Z2230,Z2230⟩,⟨Z3018,Z6413,Z3018,Z3018⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4227,Z7654,(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1695 65),Z4924,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2391 126),Z5385,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3430,Z6854,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3677,Z6980,(R Z162 u20 20)⟩,⟨Z1077,(R Z4486 u100 100),Z1077,Z1077⟩,⟨Z1953,(R (R Z5086 u20 20) u84 84),Z1953,Z1953⟩,⟨Z2657,(R (R Z5531 u100 100) u127 127),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z361 71),Z3862,Z7241,(R u71 Z361 71)⟩,⟨Z1235,(R (R Z4733 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u121 Z2112 121),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2874 u117 117),Z5745,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z547,(R Z4120 u127 127),(R Z7460 u80 80),Z547⟩,⟨(R u62 Z1515 62),(R Z4842 u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2247,(R Z5308 u117 117),Z2247,Z2247⟩,⟨(R u28 Z3080 28),(R Z6733 u80 80),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u71 Z742 71),Z4275,Z7702,(R u71 Z742 71)⟩,⟨(R u114 Z1757 114),(R Z4951 u127 127),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u109 Z2429 109),(R Z5421 u91 91),(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3489,Z6872,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3551,Z6895,(R u1 Z17 1)⟩,⟨(R u65 Z840 65),(R Z4330 u91 91),Z7798,(R u65 Z840 65)⟩,⟨Z1819,(R Z4990 u127 127),Z1819,Z1819⟩,⟨(R (R Z2504 u80 80) u128 128),(R (R (R Z5450 u91 91) u100 100) u117 117),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩⟩,⟨⟨Z247,Z3753,(R Z7038 u80 80),Z247⟩,⟨(R Z1126 u94 94),Z4548,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1984 7),(R (R (R Z5114 u20 20) u84 84) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2697,Z5610,Z2697,Z2697⟩⟩,⟨⟨Z436,Z3976,Z7284,Z436⟩,⟨(R u28 Z1342 28),(R (R Z4758 u20 20) u84 84),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2180,(R Z5207 u127 127),Z2180,Z2180⟩,⟨Z2917,(R Z5801 u127 127),Z2917,Z2917⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z4150 u20 20) u84 84),Z7598,(R Z594 u80 80)⟩,⟨(R (R Z1601 u91 91) u127 127),Z4871,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2274,Z5341,Z2274,Z2274⟩,⟨(R Z3235 u64 64),(R Z6786 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,Z6923,(R u65 Z33 65)⟩,⟨(R u114 Z908 114),Z4379,Z7825,(R u114 Z908 114)⟩,⟨Z1835,(R Z5052 u117 117),Z1835,Z1835⟩,⟨(R u114 Z2602 114),(R (R Z5472 u91 91) u127 127),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u7 Z314 7),Z3800,(R Z7075 u80 80),(R u7 Z314 7)⟩,⟨(R u71 Z1163 71),Z4602,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),(R (R (R (R Z5134 u20 20) u84 84) u100 100) u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2781 62),(R Z5663 u100 100),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z480,Z4039,Z7327,Z480⟩,⟨(R u28 Z1407 28),(R Z4783 u127 127),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2213,(R Z5235 u100 100),Z2213,Z2213⟩,⟨(R u57 Z2947 57),(R (R Z5871 u117 117) u127 127),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z652,(R (R Z4184 u20 20) u84 84),Z7621,Z652⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z4910 u20 20) u84 84),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R (R u109 Z2342 109) u125 125),Z5363,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3382,Z6815,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3654,Z6955,(R u65 Z69 65)⟩,⟨Z1032,Z4435,Z7846,Z1032⟩,⟨Z1924,(R (R (R Z5072 u20 20) u84 84) u127 127),Z1924,Z1924⟩,⟨Z2634,(R (R Z5508 u91 91) u127 127),Z2634,Z2634⟩⟩,⟨⟨(R u71 Z331 71),Z3829,(R Z7194 u80 80),(R u71 Z331 71)⟩,⟨Z1212,(R Z4711 u117 117),Z1212,Z1212⟩,⟨Z2059,(R (R Z5155 u20 20) u84 84),Z2059,Z2059⟩,⟨Z2834,(R (R Z5702 u100 100) u117 117),Z2834,Z2834⟩⟩,⟨⟨Z515,Z4079,(R Z7416 u80 80),Z515⟩,⟨Z1485,(R Z4810 u91 91),Z1485,Z1485⟩,⟨Z2235,(R Z5264 u117 117),Z2235,Z2235⟩,⟨(R u57 Z3022 57),Z6577,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4243,Z7665,(R (R Z704 u80 80) u94 94)⟩,⟨(R u65 Z1704 65),Z4934,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2406,Z5400,Z2406,Z2406⟩,⟨Z3446,Z6858,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3694,Z7003,(R Z166 u20 20)⟩,⟨Z1088,(R (R Z4499 u100 100) u117 117),Z1088,Z1088⟩,⟨Z1957,(R (R (R (R Z5090 u20 20) u84 84) u91 91) u100 100),Z1957,Z1957⟩,⟨Z2661,Z5557,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z367 71),Z3873,Z7262,(R u71 Z367 71)⟩,⟨(R u121 Z1268 121),(R Z4739 u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R (R Z5187 u20 20) u84 84) u117 117),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2878,Z5750,Z2878,Z2878⟩⟩,⟨⟨Z553,(R (R Z4126 u20 20) u84 84),(R Z7472 u80 80),Z553⟩,⟨(R u62 Z1520 62),(R Z4847 u100 100),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2251,(R Z5314 u91 91),Z2251,Z2251⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z6749 u80 80),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4300 u117 117),Z7772,(R u71 Z749 71)⟩,⟨Z1773,(R Z4956 u91 91),Z1773,Z1773⟩,⟨(R u109 Z2440 109),(R (R Z5427 u91 91) u117 117),(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3501,Z6877,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3583,Z6899,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),(R Z4343 u91 91),Z7806,(R u65 Z849 65)⟩,⟨Z1823,Z5010,Z1823,Z1823⟩,⟨(R u57 Z2518 57),(R Z5457 u91 91),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z290,Z3758,Z7054,Z290⟩,⟨(R u7 Z1132 7),Z4555,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R (R Z5118 u20 20) u84 84),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2726,Z5618,Z2726,Z2726⟩⟩,⟨⟨Z456,Z3988,Z7289,Z456⟩,⟨(R u28 Z1347 28),(R (R (R Z4764 u20 20) u84 84) u117 117),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R Z2187 u122 122),(R Z5211 u91 91),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2926 u128 128),Z5814,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R (R Z598 u80 80) u92 92),(R (R Z4163 u20 20) u84 84),Z7603,(R (R Z598 u80 80) u92 92)⟩,⟨(R (R Z1605 u91 91) u127 127),Z4886,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2281,Z5347,Z2281,Z2281⟩,⟨Z3326,(R Z6791 u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3620,Z6928,(R u1 Z37 1)⟩,⟨Z935,(R Z4407 u117 117),Z7829,Z935⟩,⟨Z1839,(R (R (R Z5058 u20 20) u84 84) u91 91),Z1839,Z1839⟩,⟨(R (R u114 Z2610 114) u122 122),(R Z5479 u91 91),(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨(R u71 Z318 71),Z3806,(R Z7081 u80 80),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),(R Z4618 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2030,(R (R Z5139 u20 20) u84 84),Z2030,Z2030⟩,⟨(R u126 (R u114 Z2809 114) 126),(R Z5670 u100 100),(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨Z485,(R (R Z4051 u20 20) u84 84),Z7338,Z485⟩,⟨(R u28 (R Z1418 u20 20) 28),Z4794,(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨Z2219,Z5244,Z2219,Z2219⟩,⟨(R u121 Z2957 121),(R Z6041 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z663,Z4199,Z7626,Z663⟩,⟨(R u1 Z1666 1),(R (R Z4916 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u109 Z2347 109) u125 125),Z5370,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3388,Z6824,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3665,Z6969,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z4450,Z7852,Z1051⟩,⟨Z1934,(R (R (R Z5076 u20 20) u84 84) u100 100),Z1934,Z1934⟩,⟨Z2645,Z5514,Z2645,Z2645⟩⟩,⟨⟨(R u7 Z335 7),Z3837,(R Z7200 u80 80),(R u7 Z335 7)⟩,⟨Z1224,(R (R Z4719 u117 117) u127 127),Z1224,Z1224⟩,⟨Z2076,(R (R Z5162 u20 20) u84 84),Z2076,Z2076⟩,⟨Z2848,(R (R Z5707 u100 100) u127 127),Z2848,Z2848⟩⟩,⟨⟨Z523,Z4095,(R Z7435 u80 80),Z523⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4814 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2239,Z5272,Z2239,Z2239⟩,⟨(R u57 Z3032 57),(R Z6716 u80 80),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4252 u127 127),Z7678,(R u7 Z713 7)⟩,⟨Z1727,Z4939,Z1727,Z1727⟩,⟨Z2411,(R Z5411 u127 127),Z2411,Z2411⟩,⟨Z3454,Z6862,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3710,Z7014,(R (R Z190 u84 84) u100 100)⟩,⟨Z1102,(R Z4508 u100 100),Z1102,Z1102⟩,⟨Z1963,(R (R (R Z5095 u20 20) u84 84) u91 91),Z1963,Z1963⟩,⟨Z2665,(R Z5581 u117 117),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z389 1),Z3877,Z7266,(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),Z4746,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z2890,(R Z5757 u117 117),Z2890,Z2890⟩⟩,⟨⟨(R u28 Z558 28),(R (R (R Z4131 u20 20) u84 84) u91 91),(R Z7483 u80 80),(R u28 Z558 28)⟩,⟨Z1557,Z4852,Z1557,Z1557⟩,⟨Z2255,(R Z5318 u91 91),Z2255,Z2255⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z6755,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z773,Z4307,Z7777,Z773⟩,⟨Z1789,(R (R Z4962 u91 91) u117 117),Z1789,Z1789⟩,⟨Z2461,(R Z5432 u91 91),Z2461,Z2461⟩,⟨Z3517,Z6881,Z3517,Z3517⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3531,Z6887,(R u1 Z6 1)⟩,⟨Z780,(R Z4315 u91 91),Z7787,Z780⟩,⟨Z1805,Z4969,Z1805,Z1805⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z5440 u91 91),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3718,Z7027,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,Z4519,Z1112,Z1112⟩,⟨Z1972,(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127),Z1972,Z1972⟩,⟨Z2683,(R Z5588 u100 100),Z2683,Z2683⟩⟩,⟨⟨(R u65 Z421 65),Z3882,Z7273,(R u65 Z421 65)⟩,⟨(R u28 Z1302 28),(R (R Z4751 u20 20) u84 84),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2160,Z5197,Z2160,Z2160⟩,⟨(R Z2904 u64 64),(R Z5773 u127 127),(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4138 u20 20) u84 84),Z7547,(R u28 Z565 28)⟩,⟨Z1574,(R Z4858 u127 127),Z1574,Z1574⟩,⟨Z2260,(R Z5325 u91 91),Z2260,Z2260⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z6761,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,Z6912,(R u65 Z26 65)⟩,⟨Z864,(R Z4362 u91 91),Z7817,Z864⟩,⟨Z1828,Z5027,Z1828,Z1828⟩,⟨(R u121 Z2548 121),(R (R Z5463 u91 91) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z297,Z3763,Z7062,Z297⟩,⟨(R u7 Z1143 7),Z4580,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),(R (R Z5125 u20 20) u84 84),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2741,(R Z5646 u127 127),Z2741,Z2741⟩⟩,⟨⟨Z469,Z4011,(R Z7298 u80 80),Z469⟩,⟨(R u28 Z1395 28),(R Z4772 u100 100),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2198,(R Z5220 u91 91),Z2198,Z2198⟩,⟨(R u57 Z2935 57),(R Z5852 u127 127),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z628,(R (R (R Z4176 u20 20) u84 84) u117 117),Z7609,Z628⟩,⟨Z1614,(R Z4903 u127 127),Z1614,Z1614⟩,⟨(R Z2292 u100 100),(R Z5353 u100 100),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3351,Z6806,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,(R Z6937 u80 80),(R u65 Z62 65)⟩,⟨Z943,(R Z4420 u127 127),Z7834,Z943⟩,⟨(R Z1893 u45 45),(R (R Z5063 u20 20) u84 84),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2619,(R (R Z5493 u91 91) u127 127),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z324 71),Z3822,Z7167,(R u71 Z324 71)⟩,⟨Z1182,Z4663,Z1182,Z1182⟩,⟨Z2044,(R (R Z5146 u20 20) u84 84),Z2044,Z2044⟩,⟨(R u126 Z2818 126),(R (R Z5679 u100 100) u127 127),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z490,(R Z4062 u91 91),Z7365,Z490⟩,⟨Z1461,(R (R Z4801 u91 91) u100 100),Z1461,Z1461⟩,⟨Z2224,(R Z5251 u100 100),Z2224,Z2224⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6329 u80 80),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z683,(R Z4208 u100 100),Z7632,Z683⟩,⟨(R u65 Z1689 65),Z4921,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2386 126),(R Z5378 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3425,Z6849,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3672,Z6976,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1074 u117 117),(R Z4468 u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1950 u46 46),(R (R Z5083 u20 20) u84 84),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2652,(R (R Z5528 u100 100) u117 117),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z342 7),Z3859,Z7224,(R u7 Z342 7)⟩,⟨Z1232,(R Z4730 u127 127),Z1232,Z1232⟩,⟨(R Z2081 u100 100),(R (R Z5175 u20 20) u84 84),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2858,Z5723,Z2858,Z2858⟩⟩,⟨⟨(R Z544 u91 91),Z4115,(R Z7456 u80 80),(R Z544 u91 91)⟩,⟨(R u62 Z1509 62),(R Z4838 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2244,Z5304,Z2244,Z2244⟩,⟨(R u121 Z3058 121),Z6729,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z722 7),Z4264,Z7697,(R u7 Z722 7)⟩,⟨(R u114 Z1746 114),(R Z4948 u117 117),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2426,(R Z5417 u127 127),Z2426,Z2426⟩,⟨Z3471,Z6867,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,Z6892,(R u1 Z14 1)⟩,⟨(R u1 Z817 1),(R (R Z4322 u91 91) u100 100),Z7792,(R u1 Z817 1)⟩,⟨(R Z1815 u100 100),Z4984,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2491,(R (R Z5445 u91 91) u100 100),Z2491,Z2491⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3729,Z7032,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R Z4540 u117 117),Z1121,Z1121⟩,⟨Z1976,(R (R Z5108 u20 20) u84 84),Z1976,Z1976⟩,⟨(R (R Z2692 u20 20) u50 50),(R (R Z5597 u100 100) u127 127),(R (R Z2692 u20 20) u50 50),(R (R Z2692 u20 20) u50 50)⟩⟩,⟨⟨(R u65 Z428 65),Z3886,Z7278,(R u65 Z428 65)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z4755 u20 20) u84 84),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2173,(R Z5204 u117 117),Z2173,Z2173⟩,⟨Z2911,(R Z5788 u127 127),Z2911,Z2911⟩⟩,⟨⟨Z581,(R (R (R Z4144 u20 20) u84 84) u100 100),Z7576,Z581⟩,⟨Z1581,Z4866,Z1581,Z1581⟩,⟨Z2269,Z5337,Z2269,Z2269⟩,⟨(R Z3232 u64 64),(R Z6780 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3609,Z6918,(R u65 Z30 65)⟩,⟨(R u114 Z897 114),(R (R Z4368 u91 91) u127 127),Z7821,(R u114 Z897 114)⟩,⟨Z1832,(R Z5041 u127 127),Z1832,Z1832⟩,⟨(R u114 Z2596 114),(R (R Z5469 u91 91) u117 117),(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u7 Z306 7),Z3789,(R Z7070 u80 80),(R u7 Z306 7)⟩,⟨(R u7 Z1149 7),Z4594,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),(R (R (R Z5129 u20 20) u84 84) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2772,(R Z5653 u100 100),Z2772,Z2772⟩⟩,⟨⟨Z477,Z4023,(R Z7303 u80 80),Z477⟩,⟨(R u28 Z1401 28),Z4779,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2209,Z5230,Z2209,Z2209⟩,⟨(R u57 Z2941 57),(R Z5868 u127 127),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4180 u20 20) u84 84),Z7615,(R u109 Z641 109)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z4907 u20 20) u84 84),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u109 Z2330 109),(R Z5360 u100 100),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3357,Z6812,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R Z6941 u80 80),(R u65 Z66 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z4428,Z7843,(R (R Z968 u84 84) u91 91)⟩,⟨(R u109 Z1899 109),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2629,(R (R (R Z5505 u91 91) u117 117) u127 127),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z328 71),Z3826,Z7179,(R u71 Z328 71)⟩,⟨Z1206,(R Z4671 u127 127),Z1206,Z1206⟩,⟨Z2053,(R (R Z5152 u20 20) u84 84),Z2053,Z2053⟩,⟨Z2828,(R (R Z5692 u100 100) u127 127),Z2828,Z2828⟩⟩,⟨⟨Z503,Z4071,Z7396,Z503⟩,⟨Z1471,(R Z4806 u91 91),Z1471,Z1471⟩,⟨Z2232,(R Z5256 u100 100),Z2232,Z2232⟩,⟨(R u57 Z3019 57),Z6415,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4228,Z7655,(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1698 65),(R Z4925 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2393 126),Z5387,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3441,Z6855,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z163,Z3689,Z6981,Z163⟩,⟨Z1078,(R Z4487 u100 100),Z1078,Z1078⟩,⟨Z1954,(R (R (R Z5087 u20 20) u84 84) u127 127),Z1954,Z1954⟩,⟨Z2658,Z5539,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z363 71),Z3863,Z7257,(R u71 Z363 71)⟩,⟨(R u57 Z1239 57),Z4734,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R (R Z5184 u20 20) u84 84),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z5747 u117 117),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4123 u20 20) u84 84),(R Z7461 u80 80),(R u28 Z549 28)⟩,⟨(R u62 Z1516 62),(R Z4844 u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2248,(R (R Z5309 u117 117) u127 127),Z2248,Z2248⟩,⟨(R u28 Z3091 28),Z6739,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u71 Z745 71),Z4278,Z7729,(R u71 Z745 71)⟩,⟨(R u114 Z1758 114),(R Z4952 u91 91),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2432,(R Z5422 u91 91),Z2432,Z2432⟩,⟨Z3495,Z6874,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,Z6896,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),(R Z4332 u91 91),Z7799,(R u65 Z843 65)⟩,⟨Z1820,(R Z4995 u100 100),Z1820,Z1820⟩,⟨(R (R Z2505 u80 80) u128 128),(R (R Z5451 u91 91) u100 100),(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩⟩,⟨⟨Z267,Z3754,Z7044,Z267⟩,⟨(R Z1127 u94 94),(R Z4551 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1986 7),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u114 Z2703 114),Z5612,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z440,(R (R Z3978 u20 20) u84 84),Z7285,Z440⟩,⟨(R u28 Z1343 28),(R (R Z4759 u20 20) u84 84),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R Z2183 u122 122),(R Z5208 u91 91),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2920,(R Z5807 u117 117),Z2920,Z2920⟩⟩,⟨⟨(R (R Z595 u80 80) u92 92),(R (R Z4151 u20 20) u84 84),Z7600,(R (R Z595 u80 80) u92 92)⟩,⟨(R (R Z1602 u91 91) u127 127),Z4874,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2275,Z5342,Z2275,Z2275⟩,⟨Z3318,(R Z6788 u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,Z6924,(R u65 Z34 65)⟩,⟨(R u114 Z909 114),Z4380,Z7826,(R u114 Z909 114)⟩,⟨Z1836,Z5054,Z1836,Z1836⟩,⟨(R u114 Z2605 114),(R Z5474 u91 91),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u7 Z315 7),Z3801,(R Z7076 u80 80),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z4607 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R (R (R Z5135 u20 20) u84 84) u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2786 62),(R Z5665 u100 100),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z481,Z4042,Z7329,Z481⟩,⟨(R u28 Z1410 28),(R Z4784 u91 91),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2215,Z5236,Z2215,Z2215⟩,⟨(R u57 Z2948 57),(R Z5872 u127 127),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z653,(R (R (R Z4186 u20 20) u84 84) u127 127),Z7623,Z653⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z4911 u20 20) u84 84),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R (R u109 Z2344 109) u125 125),Z5366,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3384,Z6816,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3656,Z6959,(R u65 Z70 65)⟩,⟨Z1044,Z4441,Z7847,Z1044⟩,⟨Z1925,(R (R (R Z5073 u20 20) u84 84) u91 91),Z1925,Z1925⟩,⟨Z2635,(R Z5509 u100 100),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z332 71),Z3830,(R Z7195 u80 80),(R u71 Z332 71)⟩,⟨Z1217,(R Z4712 u117 117),Z1217,Z1217⟩,⟨Z2064,(R (R (R Z5156 u20 20) u84 84) u127 127),Z2064,Z2064⟩,⟨Z2836,(R (R Z5703 u100 100) u117 117),Z2836,Z2836⟩⟩,⟨⟨Z517,Z4083,(R Z7421 u80 80),Z517⟩,⟨Z1487,(R Z4811 u91 91),Z1487,Z1487⟩,⟨Z2236,Z5265,Z2236,Z2236⟩,⟨(R u57 Z3029 57),Z6673,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z705,Z4244,Z7669,Z705⟩,⟨Z1706,Z4935,Z1706,Z1706⟩,⟨Z2407,Z5401,Z2407,Z2407⟩,⟨Z3449,Z6859,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z178,Z3696,Z7005,Z178⟩,⟨Z1098,(R (R Z4500 u100 100) u117 117),Z1098,Z1098⟩,⟨Z1960,(R (R (R Z5091 u20 20) u84 84) u91 91),Z1960,Z1960⟩,⟨Z2662,(R Z5558 u127 127),Z2662,Z2662⟩⟩,⟨⟨(R u71 Z370 71),Z3874,Z7263,(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),Z4740,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2123 121),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2884,(R Z5752 u127 127),Z2884,Z2884⟩⟩,⟨⟨(R u28 Z554 28),(R (R Z4127 u20 20) u84 84),(R Z7477 u80 80),(R u28 Z554 28)⟩,⟨Z1553,(R (R Z4848 u100 100) u127 127),Z1553,Z1553⟩,⟨Z2252,(R (R Z5315 u91 91) u100 100),Z2252,Z2252⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z6751,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4303,Z7773,(R u71 Z751 71)⟩,⟨Z1779,(R Z4957 u91 91),Z1779,Z1779⟩,⟨(R Z2452 u127 127),(R Z5428 u91 91),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3503,Z6878,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3585,Z6900,(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4350 u91 91),Z7808,(R u65 Z851 65)⟩,⟨Z1824,Z5016,Z1824,Z1824⟩,⟨(R u121 (R u114 Z2535 114) 121),(R Z5459 u91 91),(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨Z293,Z3759,Z7056,Z293⟩,⟨(R u7 Z1135 7),Z4556,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),(R (R Z5120 u20 20) u84 84),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2729,Z5623,Z2729,Z2729⟩⟩,⟨⟨Z459,(R Z3990 u91 91),Z7290,Z459⟩,⟨(R u28 Z1349 28),(R (R Z4765 u20 20) u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R Z2188 u122 122),(R Z5215 u91 91),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2928 u128 128),(R Z5816 u127 127),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z599,(R (R Z4170 u20 20) u84 84),Z7604,Z599⟩,⟨Z1606,Z4887,Z1606,Z1606⟩,⟨Z2284,Z5349,Z2284,Z2284⟩,⟨Z3328,(R Z6792 u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3633,Z6931,(R u1 Z38 1)⟩,⟨(R Z938 u20 20),(R Z4408 u117 117),Z7830,(R Z938 u20 20)⟩,⟨Z1842,(R (R Z5059 u20 20) u84 84),Z1842,Z1842⟩,⟨(R (R u114 Z2611 114) u122 122),(R (R Z5480 u91 91) u127 127),(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨(R u71 Z319 71),Z3808,Z7109,(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),(R Z4619 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2035,(R (R Z5141 u20 20) u84 84),Z2035,Z2035⟩,⟨(R u126 Z2812 126),(R (R Z5671 u100 100) u127 127),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z486,(R (R Z4052 u20 20) u84 84),Z7340,Z486⟩,⟨(R u28 (R Z1419 u20 20) 28),Z4796,(R u28 (R Z1419 u20 20) 28),(R u28 (R Z1419 u20 20) 28)⟩,⟨Z2220,Z5245,Z2220,Z2220⟩,⟨(R u121 Z2961 121),(R Z6043 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z675 u46 46),Z4200,Z7627,(R Z675 u46 46)⟩,⟨(R u1 Z1669 1),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z5371,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3390,Z6827,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3666,Z6971,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,(R Z4455 u117 117),Z1054,Z1054⟩,⟨Z1937,(R (R Z5077 u20 20) u84 84),Z1937,Z1937⟩,⟨Z2646,Z5516,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z336 7),Z3839,Z7218,(R u7 Z336 7)⟩,⟨Z1228,(R (R Z4720 u117 117) u127 127),Z1228,Z1228⟩,⟨(R Z2077 u100 100),(R (R Z5163 u20 20) u84 84),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2849,Z5710,Z2849,Z2849⟩⟩,⟨⟨Z526,(R Z4107 u117 117),(R Z7440 u80 80),Z526⟩,⟨(R (R Z1498 u94 94) u125 125),Z4821,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2240,Z5275,Z2240,Z2240⟩,⟨(R u57 Z3033 57),Z6723,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4254 u91 91),Z7680,(R u7 Z714 7)⟩,⟨(R Z1735 u50 50),(R Z4940 u100 100),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2418,(R Z5413 u117 117),Z2418,Z2418⟩,⟨Z3455,Z6863,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3712,Z7017,(R (R Z191 u84 84) u100 100)⟩,⟨Z1103,(R (R Z4510 u100 100) u127 127),Z1103,Z1103⟩,⟨Z1965,(R (R (R Z5097 u20 20) u84 84) u91 91),Z1965,Z1965⟩,⟨Z2666,(R Z5582 u117 117),Z2666,Z2666⟩⟩,⟨⟨(R u1 Z398 1),Z3878,Z7267,(R u1 Z398 1)⟩,⟨(R Z1282 u91 91),(R Z4747 u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2136,(R (R (R Z5192 u20 20) u84 84) u127 127),Z2136,Z2136⟩,⟨Z2897,Z5759,Z2897,Z2897⟩⟩,⟨⟨(R u28 Z560 28),(R (R (R Z4132 u20 20) u84 84) u91 91),(R Z7485 u80 80),(R u28 Z560 28)⟩,⟨Z1560,Z4854,Z1560,Z1560⟩,⟨Z2256,(R Z5320 u91 91),Z2256,Z2256⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6756,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z774,Z4308,Z7778,Z774⟩,⟨Z1790,(R Z4963 u91 91),Z1790,Z1790⟩,⟨Z2463,(R Z5433 u91 91),Z2463,Z2463⟩,⟨Z3519,Z6883,Z3519,Z3519⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3534,Z6888,(R u1 Z7 1)⟩,⟨Z783,(R Z4316 u91 91),Z7788,Z783⟩,⟨Z1808,Z4977,Z1808,Z1808⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5441 u91 91),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3719,Z7029,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,Z4527,Z1114,Z1114⟩,⟨Z1973,(R (R Z5102 u20 20) u84 84),Z1973,Z1973⟩,⟨(R (R Z2688 u20 20) u50 50),(R Z5589 u100 100),(R (R Z2688 u20 20) u50 50),(R (R Z2688 u20 20) u50 50)⟩⟩,⟨⟨(R u65 Z422 65),Z3883,Z7274,(R u65 Z422 65)⟩,⟨Z1313,(R (R Z4752 u20 20) u84 84),Z1313,Z1313⟩,⟨(R Z2161 u46 46),Z5198,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z2907,Z5781,Z2907,Z2907⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4139 u20 20) u84 84),Z7548,(R u28 Z566 28)⟩,⟨Z1576,Z4859,Z1576,Z1576⟩,⟨Z2261,(R (R Z5326 u91 91) u127 127),Z2261,Z2261⟩,⟨(R u126 Z3207 126),Z6762,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3594,Z6915,(R u65 Z27 65)⟩,⟨(R Z885 u20 20),(R Z4363 u91 91),Z7818,(R Z885 u20 20)⟩,⟨Z1829,Z5037,Z1829,Z1829⟩,⟨(R u114 Z2589 114),(R Z5464 u91 91),(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨Z298,Z3764,Z7064,Z298⟩,⟨(R u7 Z1145 7),Z4582,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),(R (R (R Z5126 u20 20) u84 84) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2743,Z5650,Z2743,Z2743⟩⟩,⟨⟨Z470,Z4014,(R Z7299 u80 80),Z470⟩,⟨(R u28 Z1397 28),Z4773,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2200,(R (R Z5221 u91 91) u127 127),Z2200,Z2200⟩,⟨(R u57 Z2936 57),(R Z5863 u117 117),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4177 u20 20) u84 84),Z7612,(R u109 Z629 109)⟩,⟨(R u28 Z1618 28),(R (R Z4904 u20 20) u84 84),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R Z2293 u100 100),(R Z5356 u100 100),(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3352,Z6809,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,(R Z6938 u80 80),(R u65 Z63 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z4422 u100 100),Z7835,(R (R Z964 u84 84) u91 91)⟩,⟨Z1894,(R (R Z5064 u20 20) u84 84),Z1894,Z1894⟩,⟨Z2620,(R (R Z5502 u91 91) u127 127),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z325 71),Z3823,Z7168,(R u71 Z325 71)⟩,⟨Z1197,Z4666,Z1197,Z1197⟩,⟨Z2047,(R (R (R Z5147 u20 20) u84 84) u127 127),Z2047,Z2047⟩,⟨Z2825,(R Z5688 u100 100),Z2825,Z2825⟩⟩,⟨⟨Z491,(R Z4064 u91 91),Z7366,Z491⟩,⟨Z1464,(R Z4802 u91 91),Z1464,Z1464⟩,⟨Z2225,(R Z5253 u100 100),Z2225,Z2225⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6337 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z687,Z4211,Z7639,Z687⟩,⟨(R u65 Z1692 65),(R Z4922 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2388 126),Z5380,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3427,Z6851,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3674,Z6977,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1075 u117 117),(R Z4471 u100 100),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1951,(R (R (R Z5084 u20 20) u84 84) u117 117),Z1951,Z1951⟩,⟨Z2655,(R Z5529 u100 100),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z343 7),Z3860,Z7225,(R u7 Z343 7)⟩,⟨(R Z1233 u84 84),(R Z4731 u127 127),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R Z2082 u100 100),(R (R Z5176 u20 20) u84 84),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R Z2872 u117 117) u127 127),Z5735,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R Z545 u91 91),Z4116,(R Z7457 u80 80),(R Z545 u91 91)⟩,⟨(R u62 Z1510 62),(R Z4839 u100 100),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2245,Z5305,Z2245,Z2245⟩,⟨(R (R Z3069 u91 91) u127 127),Z6731,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4267 u100 100),Z7699,(R u7 Z723 7)⟩,⟨(R u114 Z1755 114),Z4949,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R Z2427 u45 45),(R Z5418 u91 91),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3472,Z6868,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3548,Z6893,(R u1 Z15 1)⟩,⟨(R u1 Z819 1),(R Z4327 u91 91),Z7793,(R u1 Z819 1)⟩,⟨(R Z1816 u100 100),Z4986,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2501 u128 128),(R (R Z5447 u91 91) u100 100),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3732,Z7035,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1123 u94 94),Z4543,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1977,(R (R Z5112 u20 20) u84 84),Z1977,Z1977⟩,⟨(R u114 Z2693 114),Z5598,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u65 Z430 65),(R Z3927 u100 100),Z7281,(R u65 Z430 65)⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R (R Z4756 u20 20) u84 84) u100 100),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2175,Z5205,Z2175,Z2175⟩,⟨Z2914,Z5799,Z2914,Z2914⟩⟩,⟨⟨Z587,(R (R Z4146 u20 20) u84 84),Z7580,Z587⟩,⟨Z1582,(R Z4867 u127 127),Z1582,Z1582⟩,⟨Z2271,Z5338,Z2271,Z2271⟩,⟨(R Z3233 u64 64),(R Z6784 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3610,Z6919,(R u65 Z31 65)⟩,⟨(R u114 Z899 114),Z4371,Z7823,(R u114 Z899 114)⟩,⟨Z1833,Z5049,Z1833,Z1833⟩,⟨(R u114 Z2598 114),(R Z5470 u91 91),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u7 Z309 7),Z3795,(R Z7073 u80 80),(R u7 Z309 7)⟩,⟨(R u71 Z1158 71),Z4595,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2774 62),(R (R Z5659 u100 100) u117 117),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z478,(R Z4035 u117 117),Z7321,Z478⟩,⟨(R u28 Z1404 28),Z4781,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2210,Z5233,Z2210,Z2210⟩,⟨(R u57 Z2945 57),(R Z5869 u117 117),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u109 Z644 109),(R (R Z4182 u20 20) u84 84),Z7616,(R u109 Z644 109)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z4908 u20 20) u84 84),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u109 Z2336 109),(R Z5361 u100 100),(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3359,Z6813,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R Z6942 u80 80),(R u65 Z67 65)⟩,⟨(R Z969 u91 91),Z4431,Z7844,(R Z969 u91 91)⟩,⟨(R u109 Z1902 109),(R (R Z5070 u20 20) u84 84),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2632,(R Z5506 u91 91),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z329 71),Z3827,(R Z7189 u80 80),(R u71 Z329 71)⟩,⟨(R Z1207 u20 20),Z4700,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2054,(R (R (R Z5153 u20 20) u84 84) u117 117),Z2054,Z2054⟩,⟨Z2830,(R (R Z5698 u100 100) u117 117),Z2830,Z2830⟩⟩,⟨⟨Z512,Z4072,(R Z7414 u80 80),Z512⟩,⟨Z1472,(R Z4808 u91 91),Z1472,Z1472⟩,⟨Z2233,(R (R Z5257 u100 100) u127 127),Z2233,Z2233⟩,⟨(R u57 Z3020 57),Z6497,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4239 u117 117),Z7656,(R (R Z702 u80 80) u94 94)⟩,⟨(R u65 Z1700 65),Z4927,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2394 126),Z5388,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3443,Z6856,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3690,Z6988,(R Z164 u20 20)⟩,⟨Z1079,(R Z4494 u100 100),Z1079,Z1079⟩,⟨Z1955,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1955,Z1955⟩,⟨Z2659,Z5540,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z364 71),Z3866,Z7258,(R u71 Z364 71)⟩,⟨(R u57 Z1242 57),(R Z4736 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2117 121),(R (R Z5185 u20 20) u84 84),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2876 u127 127),(R Z5748 u117 117),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z551,(R (R Z4124 u20 20) u84 84),(R Z7469 u80 80),Z551⟩,⟨(R u62 Z1518 62),(R (R Z4845 u100 100) u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2249,Z5310,Z2249,Z2249⟩,⟨(R Z3092 u64 64),Z6743,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4279,Z7769,(R u71 Z746 71)⟩,⟨(R Z1760 u100 100),(R Z4953 u91 91),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2434,(R Z5424 u91 91),Z2434,Z2434⟩,⟨Z3498,Z6875,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3570,Z6897,(R u65 Z19 65)⟩,⟨(R u65 Z845 65),(R Z4334 u91 91),Z7801,(R u65 Z845 65)⟩,⟨Z1821,(R (R Z4998 u100 100) u117 117),Z1821,Z1821⟩,⟨(R (R Z2506 u80 80) u128 128),(R (R Z5452 u91 91) u100 100),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩⟩,⟨⟨Z268,Z3756,Z7048,Z268⟩,⟨(R Z1128 u94 94),(R Z4552 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1987 7),(R (R Z5116 u20 20) u84 84),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2717 u84 84) u100 100),Z5615,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z452,(R (R Z3979 u20 20) u84 84),Z7286,Z452⟩,⟨(R u28 Z1344 28),(R (R Z4761 u20 20) u84 84),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R Z2185 u122 122),(R Z5209 u91 91),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z2923,(R Z5811 u117 117),Z2923,Z2923⟩⟩,⟨⟨(R Z596 u92 92),(R (R Z4154 u20 20) u84 84),Z7601,(R Z596 u92 92)⟩,⟨(R Z1603 u127 127),(R Z4875 u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2278,Z5343,Z2278,Z2278⟩,⟨Z3321,(R Z6789 u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3615,Z6925,Z35⟩,⟨(R u114 Z910 114),Z4387,Z7827,(R u114 Z910 114)⟩,⟨Z1837,(R Z5056 u127 127),Z1837,Z1837⟩,⟨(R (R u114 Z2607 114) u122 122),(R (R Z5477 u91 91) u117 117),(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u7 Z316 7),Z3803,(R Z7077 u80 80),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z4610,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2787 62),(R Z5667 u100 100),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z482,(R Z4046 u127 127),Z7334,Z482⟩,⟨(R u28 Z1413 28),(R Z4787 u100 100),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2216,Z5237,Z2216,Z2216⟩,⟨(R u121 Z2955 121),Z6029,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z654,(R (R (R Z4187 u20 20) u84 84) u127 127),Z7624,Z654⟩,⟨Z1659,(R (R Z4912 u20 20) u84 84),Z1659,Z1659⟩,⟨(R (R u109 Z2345 109) u125 125),Z5368,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3385,Z6817,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3661,Z6962,(R u65 Z71 65)⟩,⟨Z1046,Z4443,Z7848,Z1046⟩,⟨Z1928,(R (R Z5074 u20 20) u84 84),Z1928,Z1928⟩,⟨Z2638,Z5511,Z2638,Z2638⟩⟩,⟨⟨(R u71 Z333 71),Z3831,(R Z7197 u80 80),(R u71 Z333 71)⟩,⟨Z1222,(R Z4715 u117 117),Z1222,Z1222⟩,⟨Z2070,(R (R Z5158 u20 20) u84 84),Z2070,Z2070⟩,⟨Z2839,(R (R (R Z5704 u100 100) u117 117) u127 127),Z2839,Z2839⟩⟩,⟨⟨Z518,Z4086,(R Z7425 u80 80),Z518⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z4812 u91 91) u127 127),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2237,Z5266,Z2237,Z2237⟩,⟨(R u57 Z3030 57),Z6713,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4247,Z7671,(R u7 Z707 7)⟩,⟨Z1712,(R Z4936 u127 127),Z1712,Z1712⟩,⟨Z2408,Z5409,Z2408,Z2408⟩,⟨Z3451,Z6860,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3707,Z7008,(R Z188 u84 84)⟩,⟨Z1100,(R Z4504 u100 100),Z1100,Z1100⟩,⟨Z1961,(R (R (R Z5092 u20 20) u84 84) u91 91),Z1961,Z1961⟩,⟨Z2663,(R Z5571 u127 127),Z2663,Z2663⟩⟩,⟨⟨(R Z386 u80 80),Z3875,Z7264,(R Z386 u80 80)⟩,⟨(R u121 Z1271 121),Z4741,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2125 121),(R (R (R (R Z5189 u20 20) u84 84) u117 117) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2885,Z5754,Z2885,Z2885⟩⟩,⟨⟨Z555,(R (R Z4128 u20 20) u84 84),(R Z7479 u80 80),Z555⟩,⟨Z1554,Z4849,Z1554,Z1554⟩,⟨Z2253,(R Z5316 u91 91),Z2253,Z2253⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z6752,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z770,Z4304,Z7774,Z770⟩,⟨Z1787,(R Z4959 u91 91),Z1787,Z1787⟩,⟨Z2454,(R Z5429 u91 91),Z2454,Z2454⟩,⟨Z3505,Z6879,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3586,(R Z6902 u80 80),(R u65 Z23 65)⟩,⟨(R u65 Z853 65),(R (R Z4355 u91 91) u117 117),Z7810,(R u65 Z853 65)⟩,⟨Z1825,(R Z5017 u117 117),Z1825,Z1825⟩,⟨(R u121 (R u114 Z2541 114) 121),(R (R Z5460 u91 91) u117 117),(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨Z294,Z3760,Z7059,Z294⟩,⟨(R u7 Z1137 7),Z4562,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),(R (R Z5122 u20 20) u84 84),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2732,(R Z5624 u127 127),Z2732,Z2732⟩⟩,⟨⟨Z460,(R Z3992 u91 91),Z7292,Z460⟩,⟨(R u28 Z1350 28),(R (R Z4766 u20 20) u84 84),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2189,(R Z5217 u91 91),Z2189,Z2189⟩,⟨(R Z2929 u128 128),(R Z5847 u117 117),(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4171 u20 20) u84 84),Z7605,(R Z621 u45 45)⟩,⟨(R u28 Z1607 28),(R Z4888 u127 127),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨Z2287,Z5350,Z2287,Z2287⟩,⟨Z3335,Z6799,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3635,(R Z6932 u80 80),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),Z4411,Z7831,(R Z940 u20 20)⟩,⟨Z1843,(R (R Z5060 u20 20) u84 84),Z1843,Z1843⟩,⟨(R (R u114 Z2612 114) u122 122),(R (R Z5490 u91 91) u117 117),(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u71 Z320 71),Z3809,Z7154,(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z4654,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2038,(R (R Z5143 u20 20) u84 84),Z2038,Z2038⟩,⟨(R u126 Z2813 126),(R Z5673 u100 100),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z487,Z4056,Z7342,Z487⟩,⟨(R u28 (R Z1420 u20 20) 28),Z4797,(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2221,(R Z5246 u127 127),Z2221,Z2221⟩,⟨(R u121 Z2962 121),Z6081,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z676 u46 46),Z4203,Z7629,(R Z676 u46 46)⟩,⟨(R u1 Z1672 1),(R (R Z4918 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z5372 u127 127),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3420,Z6830,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3668,Z6973,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R Z4456 u117 117),Z1070,Z1070⟩,⟨(R Z1945 u46 46),(R (R Z5078 u20 20) u84 84),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2647,Z5519,Z2647,Z2647⟩⟩,⟨⟨(R u7 Z339 7),Z3840,Z7219,(R u7 Z339 7)⟩,⟨(R Z1229 u84 84),Z4723,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2078 u100 100),(R (R (R Z5164 u20 20) u84 84) u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2850,Z5712,Z2850,Z2850⟩⟩,⟨⟨(R Z540 u91 91),Z4111,(R Z7441 u80 80),(R Z540 u91 91)⟩,⟨(R Z1499 u125 125),Z4824,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2241,Z5295,Z2241,Z2241⟩,⟨(R u57 Z3034 57),Z6724,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4256 u91 91),Z7683,(R u7 Z716 7)⟩,⟨(R Z1736 u50 50),Z4941,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2420,(R (R Z5414 u117 117) u127 127),Z2420,Z2420⟩,⟨Z3456,Z6864,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3713,Z7019,(R (R Z192 u84 84) u100 100)⟩,⟨Z1105,(R (R Z4511 u100 100) u127 127),Z1105,Z1105⟩,⟨Z1966,(R (R (R (R Z5098 u20 20) u84 84) u91 91) u117 117),Z1966,Z1966⟩,⟨Z2671,(R (R Z5583 u117 117) u127 127),Z2671,Z2671⟩⟩,⟨⟨(R u1 Z401 1),Z3879,Z7268,(R u1 Z401 1)⟩,⟨Z1288,Z4748,Z1288,Z1288⟩,⟨Z2151,Z5194,Z2151,Z2151⟩,⟨(R Z2899 u64 64),(R Z5760 u127 127),(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4134 u20 20) u84 84),Z7508,(R u28 Z562 28)⟩,⟨Z1563,(R Z4855 u117 117),Z1563,Z1563⟩,⟨Z2257,(R Z5322 u91 91),Z2257,Z2257⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6757,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z775,(R Z4310 u127 127),Z7780,Z775⟩,⟨Z1791,(R Z4964 u91 91),Z1791,Z1791⟩,⟨Z2472,(R Z5434 u91 91),Z2472,Z2472⟩,⟨Z3521,Z6884,Z3521,Z3521⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38858 ok38858)
