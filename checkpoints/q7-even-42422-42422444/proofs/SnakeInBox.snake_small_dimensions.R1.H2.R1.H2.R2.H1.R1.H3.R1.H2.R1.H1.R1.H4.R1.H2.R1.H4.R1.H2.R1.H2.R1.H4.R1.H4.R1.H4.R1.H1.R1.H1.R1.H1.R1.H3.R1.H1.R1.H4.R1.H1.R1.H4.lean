import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s17072 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 128658162139236) (lf 90117) (lf 90117)) (node (lf 1466515) (lf 999890385868931110) (lf 1466515) (lf 1466515)) (lf 135805726941383) (lf 3473785)) (node (node (lf 1187975) (lf 125355869110344) (lf 1187975) (lf 1187975)) (node (lf 106115624206496) (lf 8560027921910960783380) (lf 106115624206496) (lf 106115624206496)) (lf 132507192090855) (lf 100061329932299)) (node (node (lf 48930482233365) (lf 136347495612488) (lf 48930482233365) (lf 48930482233365)) (node (lf 5302214727) (lf 8191246171619522560036) (lf 5302214727) (lf 5302214727)) (lf 17114783927) (lf 1144050654123114616)) (node (node (lf 1035927981061849222) (lf 1035953265466703968) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 52232909840411) (lf 3359031) (lf 16644407416))) (node (node (node (lf 1597587) (lf 11543429160) (lf 1597587) (lf 1597587)) (node (lf 7010591510958326464662) (lf 891817188951375934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 66527500755017) (lf 1138712)) (node (node (lf 3288473613) (lf 1144014369366540342) (lf 3288473613) (lf 3288473613)) (node (lf 55531042021443) (lf 8191291198819703324692) (lf 55531042021443) (lf 55531042021443)) (lf 9372026984762365821102) (lf 9060483144)) (node (node (lf 12819112095) (lf 1144042956669141064) (lf 12819112095) (lf 12819112095)) (node (lf 1712209) (lf 936839987864404006) (lf 1712209) (lf 1712209)) (lf 1720444884563640382) (lf 4832165912)) (node (node (lf 97318390292621) (lf 9372063014101892137072) (lf 97318390292621) (lf 97318390292621)) (lf 139652943691934) (lf 3211601) (lf 1572960))) (node (node (node (lf 1105927) (lf 128649974579240) (lf 1105927) (lf 1105927)) (node (lf 12752142506) (lf 1044949471886901328) (lf 12752142506) (lf 12752142506)) (lf 136905372803301) (lf 1106006)) (node (node (lf 1543675923) (lf 126456722931784) (lf 1543675923) (lf 1543675923)) (node (lf 44535120453701) (lf 7305658333195195957270) (lf 44535120453701) (lf 44535120453701)) (lf 132507124957360) (lf 6443155467)) (node (node (lf 12886220944) (lf 1080989262411497556) (lf 12886220944) (lf 12886220944)) (node (lf 48933972254741) (lf 999906881764573252) (lf 48933972254741) (lf 48933972254741)) (lf 3482023) (lf 139646433132568)) (node (node (lf 11879702699) (lf 101165137199126) (lf 11879702699) (lf 11879702699)) (lf 15369789603) (lf 3408225) (lf 17046683720))) (node (node (node (lf 352267) (lf 1035953265466703912) (lf 352267) (lf 352267)) (node (lf 140200686117039) (lf 8191048000041778364428) (lf 140200686117039) (lf 140200686117039)) (lf 130857656139978) (lf 100059182333963)) (node (node (lf 10000416900) (lf 139650862661728) (lf 10000416900) (lf 10000416900)) (node (lf 1053955576127045770) (lf 7674638256163890004000) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 135255098540210) (lf 126452897726560)) (node (node (lf 6778298373) (lf 139646433230934) (lf 6778298373) (lf 6778298373)) (node (lf 53332287348809) (lf 891820484265033796) (lf 53332287348809) (lf 53332287348809)) (lf 3277079) (lf 15301640232)) (node (node (lf 132504104607919) (lf 747687707224096804) (lf 132504104607919) (lf 132504104607919)) (lf 127558718357668) (lf 3506539) (lf 16643981398)))) (node (node (node (node (lf 1138821) (lf 128658296356966) (lf 1138821) (lf 1138821)) (node (lf 34638307581975) (lf 93467615887402) (lf 34638307581975) (lf 34638307581975)) (lf 8781695141208057757862) (lf 3219847)) (node (node (lf 1302667) (lf 126455380754516) (lf 1302667) (lf 1302667)) (node (lf 13356277955) (lf 747678907909849108) (lf 13356277955) (lf 13356277955)) (lf 140203907735783) (lf 1026920777309929483)) (node (node (lf 10671579283) (lf 136347495694408) (lf 10671579283) (lf 10671579283)) (node (lf 7449731143) (lf 828759099599880230) (lf 7449731143) (lf 7449731143)) (lf 1693419988264484952) (lf 1572888)) (node (node (lf 57727112241189) (lf 1144040757645852768) (lf 57727112241189) (lf 57727112241189)) (lf 1826911) (lf 3326271) (lf 12214501430))) (node (node (node (lf 1409392645) (lf 136350985551912) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651826838) (lf 891820487486259268) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 62129454227529) (lf 9060401176)) (node (node (lf 5436219409) (lf 100062001315894) (lf 5436219409) (lf 5436219409)) (node (lf 15369543875) (lf 1044916484390453268) (lf 15369543875) (lf 15369543875)) (lf 62129856913489) (lf 131950724382792)) (node (node (lf 14966579355) (lf 6443155540) (lf 14966579355) (lf 14966579355)) (node (lf 53331750363153) (lf 101166881636400) (lf 53331750363153) (lf 53331750363153)) (lf 140204310257855) (lf 11543314456)) (node (node (lf 96768634470540) (lf 747678911131074580) (lf 96768634470540) (lf 96768634470540)) (lf 53332287299617) (lf 3391829) (lf 16107700336))) (node (node (node (lf 1122439) (lf 5772050472) (lf 1122439) (lf 1122439)) (node (lf 104465551409306) (lf 130851011412056) (lf 104465551409306) (lf 104465551409306)) (lf 136355549880550) (lf 786443)) (node (node (lf 12013707411) (lf 131954281152596) (lf 12013707411) (lf 12013707411)) (node (lf 57729796874311) (lf 792716003695263766) (lf 57729796874311) (lf 57729796874311)) (lf 974947) (lf 126453166162006)) (node (node (lf 11208532131) (lf 1080992560946430036) (lf 11208532131) (lf 11208532131)) (node (lf 1531272257522401300) (lf 108863999901766) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3178765) (lf 139646433148952)) (node (node (lf 11745452199) (lf 936831194992607254) (lf 11745452199) (lf 11745452199)) (lf 8634112179769926238370) (lf 3375461) (lf 15301640276))) (node (node (node (lf 1400971) (lf 1080990361923141672) (lf 1400971) (lf 1400971)) (node (lf 17114325175) (lf 828753600296828940) (lf 17114325175) (lf 17114325175)) (lf 1071985919098699946) (lf 9060433960)) (node (node (lf 47832447000599) (lf 1080992566315188330) (lf 47832447000599) (lf 47832447000599)) (node (lf 1663173) (lf 7674728328156437577760) (lf 1663173) (lf 1663173)) (lf 8121147479) (lf 139646433230859)) (node (node (lf 125355869642914) (lf 1117019159478976598) (lf 125355869642914) (lf 125355869642914)) (node (lf 48934106505241) (lf 8560226106682844512324) (lf 48934106505241) (lf 48934106505241)) (lf 3178785) (lf 17046683688)) (node (node (lf 132504104607889) (lf 936838891574001700) (lf 132504104607889) (lf 132504104607889)) (lf 57731273252903) (lf 3342703) (lf 15435874394)))) (node (node (node (node (lf 1138823) (lf 131957099724906) (lf 1138823) (lf 1138823)) (node (lf 101717107957927) (lf 96766150770736) (lf 101717107957927) (lf 101717107957927)) (lf 1908841) (lf 3408255)) (node (node (lf 1433735) (lf 125355869110358) (lf 1433735) (lf 1433735)) (node (lf 13624729795) (lf 101165002588180) (lf 13624729795) (lf 13624729795)) (lf 140203907735727) (lf 12886007880)) (node (node (lf 2214846487) (lf 1080989262411497544) (lf 2214846487) (lf 2214846487)) (node (lf 14966989007) (lf 909828290939273254) (lf 14966989007) (lf 14966989007)) (lf 136905775456441) (lf 737304)) (node (node (lf 1342097980609806346) (lf 9150639028225121796196) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 69825498701903) (lf 3227973) (lf 125356540198966))) (node (node (node (lf 9463472261) (lf 12885491752) (lf 9463472261) (lf 9463472261)) (node (lf 136352328261814) (lf 909835985507401798) (lf 136352328261814) (lf 136352328261814)) (lf 57731139051561) (lf 136348502523928)) (node (node (lf 14026940557) (lf 9371972910223507357750) (lf 14026940557) (lf 14026940557)) (node (lf 56630687899719) (lf 8781695095570539806740) (lf 56630687899719) (lf 56630687899719)) (lf 1657386792662138960) (lf 6040485899)) (node (node (lf 1318945) (lf 128649974726740) (lf 1318945) (lf 1318945)) (node (lf 16174948497) (lf 936845485422542896) (lf 16174948497) (lf 16174948497)) (lf 140204243140798) (lf 6443040792)) (node (node (lf 3288719399) (lf 81372987981844) (lf 3288719399) (lf 3288719399)) (lf 1585320401054597152) (lf 3359063) (lf 704584))) (node (node (node (lf 79174032212100) (lf 131948912214056) (lf 79174032212100) (lf 79174032212100)) (node (lf 11732696719070564040734) (lf 5682263784414951669772) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 1630363545429098570) (lf 15436177510)) (node (node (lf 14161207443) (lf 126456722931798) (lf 14161207443) (lf 14161207443)) (node (lf 57730333745221) (lf 828753601236353050) (lf 57730333745221) (lf 57730333745221)) (lf 679987) (lf 136348770959446)) (node (node (lf 11476983971) (lf 125351037190230) (lf 11476983971) (lf 11476983971)) (node (lf 52232641470535) (lf 114361558040656) (lf 52232641470535) (lf 52232641470535)) (lf 3162383) (lf 1409064)) (node (node (lf 16040452263) (lf 1071939183813967894) (lf 16040452263) (lf 16040452263)) (lf 13134550210374361710628) (lf 3506533) (lf 16643981396))) (node (node (node (lf 11611021453) (lf 1117024657037197352) (lf 11611021453) (lf 11611021453)) (node (lf 140200551833759) (lf 693635712381304852) (lf 140200551833759) (lf 140200551833759)) (lf 69826572574823) (lf 125353654517800)) (node (node (lf 819742003734659206) (lf 6443139144) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14027366541) (lf 828753601907441700) (lf 14027366541) (lf 14027366541)) (lf 8523800631) (lf 1080990363466727526)) (node (node (lf 56628540153895) (lf 126450683084890) (lf 56628540153895) (lf 56628540153895)) (node (lf 53332287332377) (lf 8560226107782356140102) (lf 53332287332377) (lf 53332287332377)) (lf 3244331) (lf 1409108)) (node (node (lf 1080969475564880016) (lf 765703205245239334) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 108203214782563847118798886) (lf 3391859) (lf 17046683738)))) (node (node (node (node (lf 1204363) (lf 139654083887216) (lf 1204363) (lf 1204363)) (node (lf 135802505339063) (lf 114361558433872) (lf 135802505339063) (lf 135802505339063)) (lf 57731273498665) (lf 9059893259)) (node (node (lf 1695919) (lf 1144039661221429348) (lf 1695919) (lf 1695919)) (node (lf 15235375299) (lf 8781532965983954173972) (lf 15235375299) (lf 15235375299)) (lf 140203773452463) (lf 131954281341040)) (node (node (lf 4228112407) (lf 1080990361923141704) (lf 4228112407) (lf 4228112407)) (node (lf 16040714443) (lf 1044936279760633894) (lf 16040714443) (lf 16040714443)) (lf 16712007864) (lf 15704342552)) (node (node (lf 15772016811) (lf 9150666050922397696102) (lf 15772016811) (lf 15772016811)) (lf 17047478478) (lf 3342663) (lf 1572936))) (node (node (node (lf 11074117765) (lf 5637734440) (lf 11074117765) (lf 11074117765)) (node (lf 12819259563) (lf 1044943974328762438) (lf 12819259563) (lf 12819259563)) (lf 66527500509225) (lf 1572875)) (node (node (lf 11879587985) (lf 9372026953419035902006) (lf 11879587985) (lf 11879587985)) (node (lf 1035941177349128326) (lf 7010501420816051503126) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507192074417) (lf 136347495596043)) (node (node (lf 10805821584) (lf 128649974775892) (lf 10805821584) (lf 10805821584)) (node (lf 6107603027) (lf 104465953390654) (lf 6107603027) (lf 6107603027)) (lf 3195139) (lf 5772050456)) (node (node (lf 7449468971) (lf 738672811387944982) (lf 7449468971) (lf 7449468971)) (lf 7181459491) (lf 3473755) (lf 15435874376))) (node (node (node (lf 9664798852) (lf 6443188264) (lf 9664798852) (lf 9664798852)) (node (lf 17114341567) (lf 6125012663782550487052) (lf 17114341567) (lf 17114341567)) (lf 13355938164155175485482) (lf 17046683659)) (node (node (lf 5704425491) (lf 126456722931802) (lf 5704425491) (lf 5704425491)) (node (lf 12175256455500754599946) (lf 828753601639006240) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 2023603) (lf 136347495645195)) (node (node (lf 1351717) (lf 126450683084886) (lf 1351717) (lf 1351717)) (node (lf 53332287348821) (lf 130854232637528) (lf 53332287348821) (lf 53332287348821)) (lf 3326223) (lf 688168)) (node (node (lf 1369121227842846736) (lf 101165808287776) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 128108474179749) (lf 3359083) (lf 15301640278))) (node (node (node (lf 647179) (lf 1116992774689718326) (lf 647179) (lf 647179)) (node (lf 106115288670369) (lf 8781370836397368541204) (lf 106115288670369) (lf 106115288670369)) (lf 110620845065368920025317422) (lf 136350985707640)) (node (node (lf 819742003734659206) (lf 131948912214088) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5436465227) (lf 101166076330020) (lf 5436465227) (lf 5436465227)) (lf 17114800375) (lf 1117021359777448042)) (node (node (lf 127005875298467) (lf 1080990361923141722) (lf 127005875298467) (lf 127005875298467)) (node (lf 66526963769417) (lf 1044949469739286608) (lf 66526963769417) (lf 66526963769417)) (lf 3391797) (lf 15302230116)) (node (node (lf 1499315) (lf 891803994811842598) (lf 1499315) (lf 1499315)) (lf 131407277777063) (lf 3375481) (lf 16107044960))))) (node (node (node (node (node (lf 548875) (lf 131956697071716) (lf 548875) (lf 548875)) (node (lf 303125) (lf 1044926382142717990) (lf 303125) (lf 303125)) (lf 135805726941351) (lf 3506553)) (node (node (lf 1302673) (lf 11543429204) (lf 1302673) (lf 1302673)) (node (lf 106115221553312) (lf 8781388850795878055956) (lf 106115221553312) (lf 106115221553312)) (lf 140203907735787) (lf 100064618561590)) (node (node (lf 1261056276323049492) (lf 131948912263240) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 6375989323) (lf 8191291207615796346916) (lf 6375989323) (lf 6375989323)) (lf 16577781943) (lf 327704)) (node (node (lf 1035927981531652230) (lf 1144039658134208608) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1558297154224275530) (lf 3424567) (lf 17047060606))) (node (node (node (lf 1597603) (lf 11543511080) (lf 1597603) (lf 1597603)) (node (lf 9076653869361651925158) (lf 936853185225162814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 66527500754985) (lf 9060024344)) (node (node (lf 5435957261) (lf 100062001283126) (lf 5435957261) (lf 5435957261)) (node (lf 55531042054213) (lf 8560226080294565445652) (lf 55531042054213) (lf 55531042054213)) (lf 9372026984762097385646) (lf 6443040779)) (node (node (lf 14966595743) (lf 1117024657037197384) (lf 14966595743) (lf 14966595743)) (node (lf 53331750412361) (lf 1044926379995103270) (lf 53331750412361) (lf 53331750412361)) (lf 1720444884563509310) (lf 126450682626072)) (node (node (lf 95119232770189) (lf 76974941470732) (lf 95119232770189) (lf 95119232770189)) (lf 53332690018385) (lf 3244369) (lf 15302393956))) (node (node (node (lf 188423) (lf 131948912115752) (lf 188423) (lf 188423)) (node (lf 12752142490) (lf 1071971069651173456) (lf 12752142490) (lf 12752142490)) (lf 1117024664621465828) (lf 737287)) (node (node (lf 1812127763) (lf 128655746220104) (lf 1812127763) (lf 1812127763)) (node (lf 48933166964805) (lf 7231916392896497319958) (lf 48933166964805) (lf 48933166964805)) (lf 132507124760752) (lf 125353386082390)) (node (node (lf 2617548835) (lf 1053968763756265556) (lf 2617548835) (lf 2617548835)) (node (lf 1531272257522516036) (lf 1044942878038360132) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3514795) (lf 6040502296)) (node (node (lf 11879702695) (lf 882787999464062998) (lf 11879702695) (lf 11879702695)) (lf 15772475619) (lf 3440993) (lf 704596))) (node (node (node (lf 614411) (lf 1080989262411497512) (lf 614411) (lf 614411)) (node (lf 140200686117023) (lf 8781343810401557757964) (lf 140200686117023) (lf 140200686117023)) (lf 130857656139946) (lf 12886007848)) (node (node (lf 1220740) (lf 1080990367291932774) (lf 1220740) (lf 1220740)) (node (lf 14027415749) (lf 792721501253402656) (lf 14027415749) (lf 14027415749)) (lf 2023543) (lf 136347495694347)) (node (node (lf 125905692565667) (lf 1035953265466703958) (lf 125905692565667) (lf 125905692565667)) (node (lf 66526963769431) (lf 8560181070686570725444) (lf 66526963769431) (lf 66526963769431)) (lf 3490073) (lf 15435874344)) (node (node (lf 106114751766673) (lf 792723703497883684) (lf 106114751766673) (lf 106114751766673)) (lf 1892455) (lf 3244399) (lf 17046683734)))) (node (node (node (node (lf 1204357) (lf 131956831289446) (lf 1204357) (lf 1204357)) (node (lf 11437512784544503578662) (lf 101166882029616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 9076843046387410583718) (lf 3416479)) (node (node (lf 1433739) (lf 128654404042836) (lf 1433739) (lf 1433739)) (node (lf 13624713411) (lf 8781397857995132813332) (lf 13624713411) (lf 13624713411)) (lf 132507192058063) (lf 1035927978913873974)) (node (node (lf 86871821664394) (lf 139646433230920) (lf 86871821664394) (lf 86871821664394)) (node (lf 7449862223) (lf 855785095410728998) (lf 7449862223) (lf 7449862223)) (lf 206716307161192) (lf 589848)) (node (node (lf 57727649128487) (lf 1144050653250650208) (lf 57727649128487) (lf 57727649128487)) (lf 53332690034775) (lf 3350935) (lf 12214517814))) (node (node (node (lf 2483134469) (lf 139649520484392) (lf 2483134469) (lf 2483134469)) (node (lf 9076653868811560468630) (lf 936856483760046148) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 62129454227497) (lf 9060483096)) (node (node (lf 9731940489) (lf 1116992771199811638) (lf 9731940489) (lf 9731940489)) (node (lf 15369543813) (lf 1071938082557329428) (lf 15369543813) (lf 15369543813)) (lf 62129856913457) (lf 136348502523976)) (node (node (lf 12819095703) (lf 128649974693972) (lf 12819095703) (lf 12819095703)) (node (lf 12396644407632502259728) (lf 999900284157935664) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 140203773386943) (lf 125355869110296)) (node (node (lf 95119165653132) (lf 792714907404861460) (lf 95119165653132) (lf 95119165653132)) (lf 1585320401457315920) (lf 3424597) (lf 16644571256))) (node (node (node (lf 1237127) (lf 6443139112) (lf 1237127) (lf 1237127)) (node (lf 1564735) (lf 1044957168468295774) (lf 1564735) (lf 1564735)) (lf 136355549880548) (lf 1138784)) (node (node (lf 14161191059) (lf 136352327729236) (lf 14161191059) (lf 14161191059)) (node (lf 57730333745223) (lf 101165136805910) (lf 57730333745223) (lf 57730333745223)) (lf 974931) (lf 131950455947350)) (node (node (lf 11476967587) (lf 1144042956669141076) (lf 11476967587) (lf 11476967587)) (node (lf 52232775721031) (lf 999907981276201030) (lf 52232775721031) (lf 52232775721031)) (lf 3195149) (lf 6443188248)) (node (node (lf 12819226795) (lf 82472499609622) (lf 12819226795) (lf 12819226795)) (lf 1876069) (lf 3391845) (lf 15435874388))) (node (node (node (lf 1663115) (lf 1117019159478976552) (lf 1663115) (lf 1663115)) (node (lf 17114325167) (lf 1044936278015803404) (lf 17114325167) (lf 17114325167)) (lf 1957999) (lf 9060483112)) (node (node (lf 84022336846697872777953286) (lf 1144046259633373296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 13624713357) (lf 882793493800976416) (lf 13624713357) (lf 13624713357)) (lf 8121147447) (lf 1035953267949748324)) (node (node (lf 125355399856260) (lf 1144040757645852758) (lf 125355399856260) (lf 125355399856260)) (node (lf 66526426882073) (lf 999906875724726340) (lf 66526426882073) (lf 66526426882073)) (lf 3211559) (lf 12215222326)) (node (node (lf 864788446912544912) (lf 90169081004068) (lf 864788446912544912) (lf 864788446912544912)) (lf 56631493189671) (lf 3408241) (lf 15704342618)))) (node (node (node (node (lf 1204359) (lf 136355146301546) (lf 1204359) (lf 1204359)) (node (lf 101717107957911) (lf 1044931879700856880) (lf 101717107957911) (lf 101717107957911)) (lf 62129454243941) (lf 3441023)) (node (node (lf 1695879) (lf 126455380754518) (lf 1695879) (lf 1695879)) (node (lf 14161600707) (lf 8560145015501272629268) (lf 14161600707) (lf 14161600707)) (lf 140203773485287) (lf 12886007894)) (node (node (lf 4228128799) (lf 1117018059967332424) (lf 4228128799) (lf 4228128799)) (node (lf 16040730831) (lf 936849888703545382) (lf 16040730831) (lf 16040730831)) (lf 16712122600) (lf 786456)) (node (node (lf 11745468587) (lf 9371999957110039068772) (lf 11745468587) (lf 11745468587)) (lf 69825498701855) (lf 3211591) (lf 128655075131446))) (node (node (node (lf 10000343173) (lf 125357211287592) (lf 10000343173) (lf 10000343173)) (node (lf 16644513974) (lf 936857583271673926) (lf 16644513974) (lf 16644513974)) (lf 66528037642313) (lf 136347495104523)) (node (node (lf 10805715081) (lf 9150620988537844842550) (lf 10805715081) (lf 10805715081)) (node (lf 98530627489893313900199942) (lf 6125039690877872898070) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1657386792662138928) (lf 6443139083)) (node (node (lf 53328528793625) (lf 131948912263252) (lf 53328528793625) (lf 53328528793625)) (node (lf 131955422773392) (lf 1044931877553242160) (lf 131955422773392) (lf 131955422773392)) (lf 140203706269886) (lf 125351037042712)) (node (node (lf 4228259887) (lf 1044916486538067988) (lf 4228259887) (lf 4228259887)) (lf 6913040483) (lf 3359067) (lf 737352))) (node (node (node (lf 79174032212100) (lf 6443155496) (lf 79174032212100) (lf 79174032212100)) (node (lf 12953575607) (lf 666609716570521612) (lf 12953575607) (lf 12953575607)) (lf 1630363545429098538) (lf 15704342539)) (node (node (lf 12013756563) (lf 136352327729238) (lf 12013756563) (lf 12013756563)) (node (lf 57730333810761) (lf 7010501426313609642016) (lf 57730333810761) (lf 57730333810761)) (lf 1666396739890462770) (lf 139647037456470)) (node (node (lf 12013854883) (lf 126450683035734) (lf 12013854883) (lf 12013854883)) (node (lf 52232641372183) (lf 1044949475108126800) (lf 52232641372183) (lf 52232641372183)) (lf 3244303) (lf 12214255656)) (node (node (lf 16040583343) (lf 747682209665957914) (lf 16040583343) (lf 16040583343)) (lf 128108474425541) (lf 3539301) (lf 17046683732))) (node (node (node (lf 11610988677) (lf 100067101540406) (lf 11610988677) (lf 11610988677)) (node (lf 9371810785588483047582) (lf 8781343814799604269076) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 69826572574799) (lf 126453166161960)) (node (node (lf 86871553228934) (lf 125351037141064) (lf 86871553228934) (lf 86871553228934)) (node (lf 1712269) (lf 747687704002871332) (lf 1712269) (lf 1712269)) (lf 7986798679) (lf 1080990363735162982)) (node (node (lf 30239724199971) (lf 136347495694426) (lf 30239724199971) (lf 30239724199971)) (node (lf 66526426865737) (lf 999907975236354118) (lf 66526426865737) (lf 66526426865737)) (lf 3309867) (lf 1409110)) (node (node (lf 1080969475564863632) (lf 792724803009511462) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 128108608643239) (lf 3424627) (lf 15301640288)))) (node (node (node (node (lf 1335435) (lf 139654620758136) (lf 1335435) (lf 1335435)) (node (lf 105015642841255) (lf 12349145176) (lf 105015642841255) (lf 105015642841255)) (lf 66528037642343) (lf 9060024331)) (node (node (lf 7600842271574581133446) (lf 1116998272918945846) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8338874188302428700867) (lf 891794095985967124) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 9372026984762366017742) (lf 136352327884920)) (node (node (lf 6375858207) (lf 1117019159478976584) (lf 6375858207) (lf 6375858207)) (node (lf 14966972615) (lf 1071957877524906022) (lf 14966972615) (lf 14966972615)) (lf 2089087) (lf 16107044888)) (node (node (lf 15771984035) (lf 9372063008604333998182) (lf 15771984035) (lf 15771984035)) (lf 14966964382) (lf 3457353) (lf 1572948))) (node (node (node (lf 11074183301) (lf 6443040808) (lf 11074183301) (lf 11074183301)) (node (lf 12819259547) (lf 1071965572093034566) (lf 12819259547) (lf 12819259547)) (lf 132506789404901) (lf 1573003)) (node (node (lf 14027071633) (lf 12885606472) (lf 14027071633) (lf 14027071633)) (node (lf 126457193447558) (lf 8191093041535610290198) (lf 126457193447558) (lf 126457193447558)) (lf 132507191877809) (lf 139646433132555)) (node (node (lf 12886220958) (lf 131948912312404) (lf 12886220958) (lf 12886220958)) (node (lf 5704933395) (lf 891820490707484740) (lf 5704933395) (lf 5704933395)) (lf 3227907) (lf 6443139096)) (node (node (lf 4228243495) (lf 747680010642702358) (lf 4228243495) (lf 4228243495)) (lf 15504023779) (lf 3490139) (lf 15704342600))) (node (node (node (lf 1138699) (lf 131948912263208) (lf 1138699) (lf 1138699)) (node (lf 106115691372719) (lf 7231817308207136849932) (lf 106115691372719) (lf 106115691372719)) (lf 131407411962027) (lf 11543052299)) (node (node (lf 5704458261) (lf 139650862661722) (lf 5704458261) (lf 5704458261)) (node (lf 13893198019) (lf 828759099197227040) (lf 13893198019) (lf 13893198019)) (lf 1859795) (lf 136348770959450)) (node (node (lf 6778298403) (lf 128649974775894) (lf 6778298403) (lf 6778298403)) (node (lf 48934106603593) (lf 1044957171689521246) (lf 48934106603593) (lf 48934106603593)) (lf 3162391) (lf 704552)) (node (node (lf 11216124826914795094032) (lf 87970057748512) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 127558718603460) (lf 3391851) (lf 15435874390))) (node (node (node (lf 647215) (lf 12886310998) (lf 647215) (lf 647215)) (node (lf 869299194036617376) (lf 7010501419716539875348) (lf 869299194036617376) (lf 869299194036617376)) (lf 110621361578709332567638062) (lf 105565331185718)) (node (node (lf 18143619768341) (lf 6443155528) (lf 18143619768341) (lf 18143619768341)) (node (lf 5436465223) (lf 7674728330355460833316) (lf 5436465223) (lf 5436465223)) (lf 16712130791) (lf 1144042956669141003)) (node (node (lf 127005875364007) (lf 1117019159478976602) (lf 127005875364007) (lf 127005875364007)) (node (lf 53332287234073) (lf 1071971067906162768) (lf 53332287234073) (lf 53332287234073)) (lf 3473717) (lf 15436447846)) (node (node (lf 12282388643) (lf 909818393321357350) (lf 12282388643) (lf 12282388643)) (lf 135805324288199) (lf 3408249) (lf 16643981408))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 136354743648356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 169328146415636) (lf 1071947979906990118) (lf 169328146415636) (lf 169328146415636)) (lf 9076870068535266394310) (lf 3539321)) (node (node (lf 1433745) (lf 11543511124) (lf 1433745) (lf 1433745)) (node (lf 4765294659) (lf 7231871355800711905300) (lf 4765294659) (lf 4765294659)) (lf 132507192090831) (lf 100064618610742)) (node (node (lf 1269787) (lf 125351037239368) (lf 1269787) (lf 1269787)) (node (lf 7449731147) (lf 8781587017975575740452) (lf 7449731147) (lf 7449731147)) (lf 1144050661371723958) (lf 1409048)) (node (node (lf 8486322024707295297670) (lf 1080990361923141728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 1558297154224275482) (lf 3522871) (lf 12886392886))) (node (node (node (lf 7158066364012550996100) (lf 125355869110312) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 9076653869361651925142) (lf 104462732165182) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 57731273269289) (lf 12886007832)) (node (node (lf 3288604689) (lf 1035927976699150390) (lf 3288604689) (lf 3288604689)) (node (lf 46734143692805) (lf 8781587009179482718228) (lf 46734143692805) (lf 46734143692805)) (lf 9372022478413690945710) (lf 126452897726536)) (node (node (lf 10671579287) (lf 1144046255204073544) (lf 10671579287) (lf 10671579287)) (node (lf 62128917192783) (lf 891813893100847152) (lf 62128917192783) (lf 62128917192783)) (lf 140204310388959) (lf 131948911853592)) (node (node (lf 97318390243469) (lf 675621317093015572) (lf 97318390243469) (lf 97318390243469)) (lf 53332690018337) (lf 3342673) (lf 15436611686))) (node (node (node (lf 319495) (lf 136347495497768) (lf 319495) (lf 319495)) (node (lf 12752076954) (lf 122054918258776) (lf 12752076954) (lf 12752076954)) (lf 131957033582820) (lf 737291)) (node (node (lf 10134659219) (lf 136352327729224) (lf 10134659219) (lf 10134659219)) (node (lf 57729259987013) (lf 7305703369191469744150) (lf 57729259987013) (lf 57729259987013)) (lf 1085498367650955440) (lf 125351037157387)) (node (node (lf 2885984291) (lf 1080990361923141716) (lf 2885984291) (lf 2885984291)) (node (lf 1531272257522515988) (lf 1071964475802632260) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3547567) (lf 6443155480)) (node (node (lf 12819243183) (lf 891795198718820374) (lf 12819243183) (lf 12819243183)) (lf 15504007363) (lf 3490145) (lf 737364))) (node (node (node (lf 1155211) (lf 1117018059967332392) (lf 1155211) (lf 1155211)) (node (lf 12819292335) (lf 6493974566855176880140) (lf 12819292335) (lf 12819292335)) (lf 130857655943338) (lf 9328721960)) (node (node (lf 1237015) (lf 1117019164310962278) (lf 1237015) (lf 1237015)) (node (lf 1712331) (lf 101165807894560) (lf 1712331) (lf 1712331)) (lf 8523817079) (lf 136348770959456)) (node (node (lf 125905692565637) (lf 1144039658134208598) (lf 125905692565637) (lf 125905692565637)) (node (lf 53332287348761) (lf 936856480538820676) (lf 53332287348761) (lf 53332287348761)) (lf 3162395) (lf 16107044904)) (node (node (lf 132504104607917) (lf 101166076723236) (lf 132504104607917) (lf 132504104607917)) (lf 61029942616135) (lf 3285391) (lf 786522)))) (node (node (node (node (lf 1335429) (lf 136354877866086) (lf 1335429) (lf 1335429)) (node (lf 11437512784544503578646) (lf 882802293115224112) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 9076870068535266164902) (lf 3359103)) (node (node (lf 1695883) (lf 136350985551956) (lf 1695883) (lf 1695883)) (node (lf 14161584323) (lf 792714904183635988) (lf 14161584323) (lf 14161584323)) (lf 132507192058031) (lf 1035927979182309430)) (node (node (lf 1302559) (lf 1035953265466703944) (lf 1302559) (lf 1302559)) (node (lf 14027448523) (lf 882806693175001126) (lf 14027448523) (lf 14027448523)) (lf 206716307161176) (lf 688152)) (node (node (lf 57727649128485) (lf 8855473108646722584676) (lf 57727649128485) (lf 57727649128485)) (lf 69825498701915) (lf 3547567) (lf 12214550582))) (node (node (node (lf 4630618117) (lf 100060390408232) (lf 4630618117) (lf 4630618117)) (node (lf 136902151184567) (lf 107761267048516) (lf 136902151184567) (lf 136902151184567)) (lf 66527500738633) (lf 126453166161944)) (node (node (lf 10805715085) (lf 1116992771199860790) (lf 10805715085) (lf 10805715085)) (node (lf 125357547602052) (lf 8560289130689348747284) (lf 125357547602052) (lf 125357547602052)) (lf 62129856716849) (lf 139647037456456)) (node (node (lf 14966579351) (lf 131948912230484) (lf 14966579351) (lf 14966579351)) (node (lf 12396716465226540187664) (lf 1044936280431722544) (lf 12396716465226540187664) (lf 12396716465226540187664)) (lf 140204243271902) (lf 5637734424)) (node (node (lf 96768634421388) (lf 101165002981396) (lf 96768634421388) (lf 96768634421388)) (lf 1585320401457315872) (lf 3473749) (lf 17047224446))) (node (node (node (lf 1368199) (lf 125351037141032) (lf 1368199) (lf 1368199)) (node (lf 69823216672815) (lf 1071978766232567902) (lf 69823216672815) (lf 69823216672815)) (lf 1925227) (lf 15301640199)) (node (node (lf 10403111059) (lf 12885688406) (lf 10403111059) (lf 10403111059)) (node (lf 48933703852101) (lf 999900282413105174) (lf 48933703852101) (lf 48933703852101)) (lf 811091) (lf 131948912230411)) (node (node (lf 12013838499) (lf 1117024657037197396) (lf 12013838499) (lf 12013838499)) (node (lf 52232775720983) (lf 1044943977549987910) (lf 52232775720983) (lf 52232775720983)) (lf 3244301) (lf 139646433181720)) (node (node (lf 16040452267) (lf 999881589775908886) (lf 16040452267) (lf 16040452267)) (lf 1603338648727339076) (lf 3424613) (lf 15704342612))) (node (node (node (lf 1206973497100812292) (lf 1144040757645852712) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 17114325151) (lf 8781650055176219508748) (lf 17114325151) (lf 17114325151)) (lf 62129856929895) (lf 6442778635)) (node (node (lf 84023517438318590189256710) (lf 1144050657679884408) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1663117) (lf 8191237162221244547104) (lf 1663117) (lf 1663117)) (lf 8523800679) (lf 1144039658134208523)) (node (node (lf 1026915284114751620) (lf 1144050653250650198) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 53332287332425) (lf 1044942872669519940) (lf 53332287332425) (lf 53332287332425)) (lf 3309863) (lf 1573036)) (node (node (lf 1080969475564880044) (lf 1044925282631090212) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 61029808136231) (lf 3457393) (lf 16107044954)))) (node (node (node (node (lf 1335431) (lf 139653681234026) (lf 1335431) (lf 1335431)) (node (lf 105015777091751) (lf 107764488667204) (lf 105015777091751) (lf 105015777091751)) (lf 66527500755045) (lf 3473791)) (node (node (lf 1433759) (lf 126455380754522) (lf 1433759) (lf 1433759)) (node (lf 15235342531) (lf 8781505944386189901844) (lf 15235342531) (lf 15235342531)) (lf 131407411994831) (lf 12886007904)) (node (node (lf 2080595991) (lf 1144039658134208584) (lf 2080595991) (lf 2080595991)) (node (lf 13893198023) (lf 101166210547750) (lf 13893198023) (lf 13893198023)) (lf 136905708339384) (lf 15301640216)) (node (node (lf 11611234467) (lf 9150666049822886068324) (lf 11611234467) (lf 11611234467)) (lf 69825364451415) (lf 3227975) (lf 136351656640566))) (node (node (node (lf 11074084997) (lf 136352327729192) (lf 11074084997) (lf 11074084997)) (node (lf 136352328261814) (lf 108860778676294) (lf 136352328261814) (lf 136352328261814)) (lf 66528037642281) (lf 1409163)) (node (node (lf 11879456905) (lf 9371981917422762115126) (lf 11879456905) (lf 11879456905)) (node (lf 98531217785703672605851654) (lf 7305631311597431685142) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1657386792259289136) (lf 131950455947348)) (node (node (lf 1297054836638023696) (lf 136347495645268) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1728595) (lf 1071953475720118320) (lf 1728595) (lf 1728595)) (lf 1148553160883421374) (lf 126450682888216)) (node (node (lf 7449485359) (lf 1071938084302340116) (lf 7449485359) (lf 7449485359)) (lf 7181475939) (lf 3391835) (lf 786504))) (node (node (node (lf 9195012228) (lf 126450683002920) (lf 9195012228) (lf 9195012228)) (node (lf 12953575599) (lf 6493929530858903093260) (lf 12953575599) (lf 12953575599)) (lf 1630363545428901930) (lf 16644137080)) (node (node (lf 14161240211) (lf 139650862661718) (lf 14161240211) (lf 14161240211)) (node (lf 12101532535098593321028) (lf 7231862355198526914592) (lf 12101532535098593321028) (lf 12101532535098593321028)) (lf 2023651) (lf 126452897726554)) (node (node (lf 15235080355) (lf 136347495645270) (lf 15235080355) (lf 15235080355)) (node (lf 103367511432038939215151174) (lf 122058139484248) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3260687) (lf 1572904)) (node (node (lf 1450033) (lf 891797397742075930) (lf 1450033) (lf 1450033)) (lf 128108474425509) (lf 3424615) (lf 737366))) (node (node (node (lf 774698310208405636) (lf 100067101556790) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 106115691389105) (lf 7674566191972782178324) (lf 106115691389105) (lf 106115691389105)) (lf 69826572574767) (lf 131950724382760)) (node (node (lf 100065692762246) (lf 126450682986568) (lf 100065692762246) (lf 100065692762246)) (node (lf 1613965) (lf 8191102056431446442020) (lf 1613965) (lf 1613965)) (lf 7986798647) (lf 1117019160485757030)) (node (node (lf 88858040197222780681601030) (lf 1080989262411497562) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933972287513) (lf 1044943972181147718) (lf 48933972287513) (lf 48933972287513)) (lf 3178801) (lf 1409114)) (node (node (lf 1466419) (lf 101166210940966) (lf 1466419) (lf 1466419)) (lf 135805726957799) (lf 3506547) (lf 15435874400)))) (node (node (node (node (lf 1597579) (lf 11543314472) (lf 1597579) (lf 1597579)) (node (lf 105015642841239) (lf 127555697967208) (lf 105015642841239) (lf 105015642841239)) (lf 62129454243913) (lf 126452897726475)) (node (node (lf 1187857) (lf 1144019870683217974) (lf 1187857) (lf 1187857)) (node (lf 1613893) (lf 8781541973183208931348) (lf 1613893) (lf 1613893)) (lf 9372026984762366017710) (lf 9060401224)) (node (node (lf 10805829787) (lf 1144040757645852744) (lf 10805829787) (lf 10805829787)) (node (lf 16040714439) (lf 882796792335859750) (lf 16040714439) (lf 16040714439)) (lf 69826438225983) (lf 16643981336)) (node (node (lf 8633859947400709554314) (lf 9150666053121420951658) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 17047478430) (lf 3195211) (lf 1572950))) (node (node (node (lf 13221666949) (lf 125351037042728) (lf 13221666949) (lf 13221666949)) (node (lf 12819194011) (lf 111059801931850) (lf 12819194011) (lf 12819194011)) (lf 136904835916005) (lf 688139)) (node (node (lf 14027202705) (lf 12885688392) (lf 14027202705) (lf 14027202705)) (node (lf 126457663250566) (lf 8781388851895389683734) (lf 126457663250566) (lf 126457663250566)) (lf 132506789224625) (lf 9060434006)) (node (node (lf 105563922088080) (lf 136347495694420) (lf 105563922088080) (lf 105563922088080)) (node (lf 6107619411) (lf 936856486981271620) (lf 6107619411) (lf 6107619411)) (lf 3318163) (lf 125351037141016)) (node (node (lf 7449468967) (lf 765694409152217110) (lf 7449468967) (lf 7449468967)) (lf 15772459235) (lf 3211615) (lf 16107044936))) (node (node (node (lf 106507) (lf 136347495645224) (lf 106507) (lf 106507)) (node (lf 106115691372703) (lf 7305604284502109274124) (lf 106115691372703) (lf 106115691372703)) (lf 131407411765419) (lf 11543863336)) (node (node (lf 1220754) (lf 126456722931808) (lf 1220754) (lf 1220754)) (node (lf 15772278987) (lf 7231916398394055458848) (lf 15772278987) (lf 15772278987)) (lf 1859763) (lf 139647037456474)) (node (node (lf 2751766533) (lf 131948912312406) (lf 2751766533) (lf 2751766533)) (node (lf 66526426882133) (lf 1071984267011932264) (lf 66526426882133) (lf 66526426882133)) (lf 3211543) (lf 737320)) (node (node (lf 106114751783085) (lf 999887087334047776) (lf 106114751783085) (lf 106114751783085)) (lf 127558718603428) (lf 3441003) (lf 15704342614))) (node (node (node (lf 81605370723245044590002182) (lf 136352328155256) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 106115624272048) (lf 738671708655091732) (lf 106115624272048) (lf 106115624272048)) (lf 110621361578709332299202606) (lf 100064618414134)) (node (node (lf 48929945346069) (lf 126450683002952) (lf 48929945346069) (lf 48929945346069)) (node (lf 6376005711) (lf 8191237164420267802660) (lf 6376005711) (lf 6376005711)) (lf 16712130743) (lf 1117024658043895920)) (node (node (lf 819750800901554310) (lf 1144040757645852762) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 66526963769369) (lf 8781650092559614853200) (lf 66526963769369) (lf 66526963769369)) (lf 3506485) (lf 15704883306)) (node (node (lf 12282388627) (lf 936839991085629478) (lf 12282388627) (lf 12282388627)) (lf 135805324288167) (lf 3424633) (lf 17046683744))))) (node (node (node (node (node (lf 1106053) (lf 139653278580836) (lf 1106053) (lf 1106053)) (node (lf 1499191) (lf 891806193835098154) (lf 1499191) (lf 1499191)) (lf 9076870068535266394278) (lf 3187075)) (node (node (lf 1695889) (lf 125355869110356) (lf 1695889) (lf 1695889)) (node (lf 5033746499) (lf 7674593213570546450452) (lf 5033746499) (lf 5033746499)) (lf 132507192090799) (lf 1026920779659116598)) (node (node (lf 1270031589404983306) (lf 128649974775880) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 6375989319) (lf 8781650068370359042084) (lf 6375989319) (lf 6375989319)) (lf 2039929) (lf 12214255640)) (node (node (lf 26940786663461) (lf 1117019159478976608) (lf 26940786663461) (lf 26940786663461)) (lf 1558295504352788506) (lf 3309887) (lf 12214403126))) (node (node (node (lf 1089541) (lf 126455380754472) (lf 1089541) (lf 1089541)) (node (lf 9076626847213796245654) (lf 999903580008464446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66528037642341) (lf 9060286488)) (node (node (lf 5436088337) (lf 1116992771199778870) (lf 5436088337) (lf 5436088337)) (node (lf 11953868501719538221060) (lf 999880487445659668) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1974385) (lf 126453166161992)) (node (node (lf 12819095707) (lf 6040502356) (lf 12819095707) (lf 12819095707)) (node (lf 62128917192777) (lf 936849889374634032) (lf 62128917192777) (lf 62128917192777)) (lf 140204310388927) (lf 12886310936)) (node (node (lf 96768634470564) (lf 720657313366802452) (lf 96768634470564) (lf 96768634470564)) (lf 53332689952801) (lf 3375445) (lf 15705047146))) (node (node (node (lf 581639) (lf 139646433034280) (lf 581639) (lf 581639)) (node (lf 11946770586) (lf 127552476479576) (lf 11946770586) (lf 11946770586)) (lf 136355080093924) (lf 1138778)) (node (node (lf 10403094675) (lf 139650862661704) (lf 10403094675) (lf 10403094675)) (node (lf 48933703852103) (lf 7674638250666331865110) (lf 48933703852103) (lf 48933703852103)) (lf 132506722107568) (lf 126452897726550)) (node (node (lf 2886000675) (lf 1144040757645852756) (lf 2886000675) (lf 2886000675)) (node (lf 1531270608053633044) (lf 936857586492899398) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3383707) (lf 126450683002904)) (node (node (lf 16040468655) (lf 909809597228335126) (lf 16040468655) (lf 16040468655)) (lf 15772442819) (lf 3514795) (lf 786516))) (node (node (node (lf 1269899) (lf 1144039658134208552) (lf 1269899) (lf 1269899)) (node (lf 12819292319) (lf 8781388846397831544844) (lf 12819292319) (lf 12819292319)) (lf 129207784521898) (lf 9060401192)) (node (node (lf 47830836387863) (lf 1144040762075234406) (lf 47830836387863) (lf 47830836387863)) (node (lf 14027415693) (lf 1044936279357980704) (lf 14027415693) (lf 14027415693)) (lf 8121147495) (lf 139647037456480)) (node (node (lf 94569074278532) (lf 1080990361923141718) (lf 94569074278532) (lf 94569074278532)) (node (lf 66526426882121) (lf 8191291225207982391364) (lf 66526426882121) (lf 66526426882121)) (lf 3244315) (lf 16643981352)) (node (node (lf 132503030833297) (lf 891802895300214820) (lf 132503030833297) (lf 132503030833297)) (lf 61029942616103) (lf 3309935) (lf 15301640282)))) (node (node (node (node (lf 1597573) (lf 139653412798566) (lf 1597573) (lf 1597573)) (node (lf 11437512780695877238806) (lf 891809492369981488) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 9076870067985174806694) (lf 3383707)) (node (node (lf 1302663) (lf 139649520484436) (lf 1302663) (lf 1302663)) (node (lf 15235326147) (lf 8781442893991406600212) (lf 15235326147) (lf 15235326147)) (lf 140203907735759) (lf 1080963975187660854)) (node (node (lf 2214846491) (lf 1053967664244621384) (lf 2214846491) (lf 2214846491)) (node (lf 14027448519) (lf 891813892429758502) (lf 14027448519) (lf 14027448519)) (lf 206716307046488) (lf 704536)) (node (node (lf 1400875) (lf 9150621013826612281444) (lf 1400875) (lf 1400875)) (lf 69825498701911) (lf 3195205) (lf 12214599734))) (node (node (node (lf 4630683653) (lf 1080963973643681832) (lf 4630683653) (lf 4630683653)) (node (lf 12886417590) (lf 1044942874817134660) (lf 12886417590) (lf 12886417590)) (lf 66527500738601) (lf 131948911722507)) (node (node (lf 11879456909) (lf 1144014369366736950) (lf 11879456909) (lf 11879456909)) (node (lf 47834058006599) (lf 8781650059574266019860) (lf 47834058006599) (lf 47834058006599)) (lf 62129454063665) (lf 139646433034251)) (node (node (lf 14966841503) (lf 136347495612500) (lf 14966841503) (lf 14966841503)) (node (lf 16174948559) (lf 8781532981377116962864) (lf 16174948559) (lf 16174948559)) (lf 140204243271870) (lf 5771952152)) (node (node (lf 3288719403) (lf 891794099207192596) (lf 3288719403) (lf 3288719403)) (lf 12986944728738332016672) (lf 3490133) (lf 688200))) (node (node (node (lf 1630343) (lf 126450682986536) (lf 1630343) (lf 1630343)) (node (lf 1432179319744348190) (lf 1071984263790706792) (lf 1432179319744348190) (lf 1432179319744348190)) (lf 61030076604459) (lf 15435874315)) (node (node (lf 12013723795) (lf 125357211287638) (lf 12013723795) (lf 12013723795)) (node (lf 57729796874309) (lf 936831191771381782) (lf 57729796874309) (lf 57729796874309)) (lf 811059) (lf 136348502523990)) (node (node (lf 15235063971) (lf 1144046255204073556) (lf 15235063971) (lf 15235063971)) (node (lf 48934106488855) (lf 1071965575314260038) (lf 48934106488855) (lf 48934106488855)) (lf 3326221) (lf 139646433230872)) (node (node (lf 12819226791) (lf 1044917586049695766) (lf 12819226791) (lf 12819226791)) (lf 1603338648727339044) (lf 3457381) (lf 16107044948))) (node (node (node (lf 147335631970314) (lf 1144042956669141032) (lf 147335631970314) (lf 147335631970314)) (node (lf 140200551833775) (lf 675621313871790100) (lf 140200551833775) (lf 140200551833775)) (lf 69826572574827) (lf 125351036780555)) (node (node (lf 100615985488019) (lf 5772050504) (lf 100615985488019) (lf 100615985488019)) (node (lf 1712325) (lf 891800693055733792) (lf 1712325) (lf 1712325)) (lf 8523800663) (lf 1053968765970890854)) (node (node (lf 125355869642884) (lf 125351037239386) (lf 125355869642884) (lf 125355869642884)) (node (lf 66526963769429) (lf 936857580050448454) (lf 66526963769429) (lf 66526963769429)) (lf 3195179) (lf 1409096)) (node (node (lf 1080961229026328720) (lf 1071946880395362340) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 108203214782563847118798918) (lf 3482023) (lf 16643981402)))) (node (node (node (node (lf 1597575) (lf 136355548954736) (lf 1597575) (lf 1597575)) (node (lf 105015777091735) (lf 108864000294982) (lf 105015777091735) (lf 105015777091735)) (lf 57731273498697) (lf 3506559)) (node (node (lf 1695903) (lf 126455380754528) (lf 1695903) (lf 1695903)) (node (lf 14161633475) (lf 882786896731209748) (lf 14161633475) (lf 14161633475)) (lf 131407411994799) (lf 126456723202150)) (node (node (lf 6375596059) (lf 1053968763756265544) (lf 6375596059) (lf 6375596059)) (node (lf 14966972619) (lf 999900283486847014) (lf 14966972619) (lf 14966972619)) (lf 16712122552) (lf 15435874328)) (node (node (lf 15772000427) (lf 9150639029324633423974) (lf 15772000427) (lf 15772000427)) (lf 105785658223678075989245982) (lf 3293511) (lf 139650191573046))) (node (node (node (lf 13221568645) (lf 139650862661672) (lf 13221568645) (lf 13221568645)) (node (lf 16644571321) (lf 999907978054975558) (lf 16644571321) (lf 16644571321)) (lf 62129453998121) (lf 12214919222)) (node (node (lf 14026940553) (lf 9371999931821271629878) (lf 14026940553) (lf 14026940553)) (node (lf 113263053914246) (lf 720658409657204758) (lf 113263053914246) (lf 113263053914246)) (lf 132507192074449) (lf 131948912214027)) (node (node (lf 105563922088080) (lf 126450683084884) (lf 105563922088080) (lf 105563922088080)) (node (lf 5839167571) (lf 882809992917844030) (lf 5839167571) (lf 5839167571)) (lf 3162371) (lf 131948912115736)) (node (node (lf 3154468903) (lf 720658412878430230) (lf 3154468903) (lf 3154468903)) (lf 7181492323) (lf 3440987) (lf 15301640264))) (node (node (node (lf 9664798854) (lf 136347495612456) (lf 9664798854) (lf 9664798854)) (node (lf 12953575583) (lf 5903651734897633214476) (lf 12953575583) (lf 12953575583)) (lf 1630361895557480490) (lf 17046683655)) (node (node (lf 7748434236364146507923) (lf 12885688410) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1663051) (lf 8781388857392947822624) (lf 1663051) (lf 1663051)) (lf 2023635) (lf 131948912263179)) (node (node (lf 15235113123) (lf 125351037239382) (lf 15235113123) (lf 15235113123)) (node (lf 103367511405016791359471638) (lf 127555697705048) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293455) (lf 589864)) (node (node (lf 62125695688745) (lf 747685508200841248) (lf 62125695688745) (lf 62125695688745)) (lf 125909316706469) (lf 3457383) (lf 786518))) (node (node (node (lf 139275) (lf 100067101638710) (lf 139275) (lf 139275)) (node (lf 106115691389089) (lf 8191075026037589147668) (lf 106115691389089) (lf 106115691389089)) (lf 69826438324327) (lf 139646432772107)) (node (node (lf 100066162565254) (lf 128649974677576) (lf 100066162565254) (lf 100066162565254)) (node (lf 114362766885004) (lf 7305703376888051138596) (lf 114362766885004) (lf 114362766885004)) (lf 7986667575) (lf 1117019160754192486)) (node (node (lf 88859811084653856798556166) (lf 1144039658134208602) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 66526426865689) (lf 1071965570348023878) (lf 66526426865689) (lf 66526426865689)) (lf 3375413) (lf 1409120)) (node (node (lf 450611) (lf 882796795557085222) (lf 450611) (lf 450611)) (lf 131407277777095) (lf 3252619) (lf 15704342624)))) (node (node (node (node (lf 1335443) (lf 11543412776) (lf 1335443) (lf 1335443)) (node (lf 135802505322647) (lf 130854232850542) (lf 135802505322647) (lf 135802505322647)) (lf 62129454243881) (lf 1105944)) (node (node (lf 2214731789) (lf 1080963973643829302) (lf 2214731789) (lf 2214731789)) (node (lf 46734143692867) (lf 936830092259754004) (lf 46734143692867) (lf 46734143692867)) (lf 8855513644349823500462) (lf 6040387595)) (node (node (lf 10805829783) (lf 1080992560946430024) (lf 10805829783) (lf 10805829783)) (node (lf 16040845519) (lf 891803991590617126) (lf 16040845519) (lf 16040845519)) (lf 1720444884563640414) (lf 17046683672)) (node (node (lf 97318390292645) (lf 9372063010803357253738) (lf 97318390292645) (lf 97318390292645)) (lf 139652943691934) (lf 3244363) (lf 1572954))) (node (node (node (lf 13221798021) (lf 126450682888232) (lf 13221798021) (lf 13221798021)) (node (lf 12013887643) (lf 114358336815184) (lf 12013887643) (lf 12013887643)) (lf 136905372803303) (lf 1138772)) (node (node (lf 7674638256168252833928) (lf 125357211287624) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1035941177349128326) (lf 828753600967917590) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 132507124957392) (lf 9060483158)) (node (node (lf 105563922088080) (lf 139646433230932) (lf 105563922088080) (lf 105563922088080)) (node (lf 14161559698) (lf 107764488273988) (lf 14161559698) (lf 14161559698)) (lf 3350935) (lf 136347495596056)) (node (node (lf 7449600047) (lf 792716006916489238) (lf 7449600047) (lf 7449600047)) (lf 15369789635) (lf 3318163) (lf 16643981384))) (node (node (node (lf 221195) (lf 136347495694376) (lf 221195) (lf 221195)) (node (lf 140200686117047) (lf 7674539165976971395084) (lf 140200686117047) (lf 140200686117047)) (lf 129207851638955) (lf 100064618266664)) (node (node (lf 10000416900) (lf 136352327729248) (lf 10000416900) (lf 10000416900)) (node (lf 15772246211) (lf 7305703374689027883040) (lf 15772246211) (lf 15772246211)) (lf 1728691) (lf 125353386082400)) (node (node (lf 6778331173) (lf 136347495694422) (lf 6778331173) (lf 6778331173)) (node (lf 48934106603545) (lf 7674737355146901635140) (lf 48934106603545) (lf 48934106603545)) (lf 3227927) (lf 786472)) (node (node (lf 132503030849709) (lf 1044923083607834656) (lf 132503030849709) (lf 132503030849709)) (lf 125909249589412) (lf 3457387) (lf 16107044950))) (node (node (node (lf 1187979) (lf 11543412808) (lf 1187979) (lf 1187979)) (node (lf 106115624272032) (lf 8191093040436098662420) (lf 106115624272032) (lf 106115624272032)) (lf 110621361574202983892762670) (lf 100064618528822)) (node (node (lf 48930482233367) (lf 128649974693960) (lf 48930482233367) (lf 48930482233367)) (node (lf 7449747535) (lf 891802892078989348) (lf 7449747535) (lf 7449747535)) (lf 17114783975) (lf 1144046255204073483)) (node (node (lf 1035923583015338118) (lf 1144050653250650202) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 66526426767385) (lf 1071984262045827160) (lf 66526426767385) (lf 66526426767385)) (lf 3522869) (lf 16107536496)) (node (node (lf 1466531) (lf 91268592631846) (lf 1466531) (lf 1466531)) (lf 131407143526567) (lf 3449251) (lf 126459138850916))))))
set_option maxRecDepth 524288 in
private def p17072 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26a630c1e50501317e0cb846298bb065c1204c5b83ca130a62cc14b0339315e03180611891315612c85310a5e09040e6831f093d314e2848c518bfa1772627c5b7189b17f42864c4b84b214ba624c3b508ad311e19c8386815b0194056809a988b002c0b34c4385120ada610c123017630822adc0290086027c03685d50ab61522620c3c308c130fe0d985570b0e093a61ec1c504ea306261dc0b500b130e6051802d00d90a5625d81f085270a5414984e0986f0c3c15f4c35891e14b260cc0bd183130ce0058ba2985f0ef41ed446589061192615c1c7097207ba611c273177707e41234b8184ae026a45ec1c5025e308a307c4a3094218261e184668c0f121404d45ff8256012c61745f7851e0ab210fc21f043a13822fac31b057917ce1de84668bdf074c25145e9863a0ae22b2c3b31731043e061810f0a92159408343ab817604e2147c28f051a1382114c5c50755088611084d90451166602e859883b706cc0ed45e788222eea2efc8bd170117560888c2a820f017c08342b5808e0ad2159c047056503b602180ec81d7010c07542d980c60b62036c05d00d901be02e806e8b9b17fc2f945c78bfe17522c1c5ff0b0516362ff85cc800b17dc00245518c0e154229bc6070a6d15fe2c6857e8b8b171c2e245bb8b8e16ea2d7c5c70b5d17662f785de8baf17bc2eb459b8bde166a2e7c5ef0b9d16fe30785d88b17162c2f4458f8b7e179a29cc6090a7114ee304858e89a717d426940058a76001229cc539000914de29b800498130134604415780d2055a5e7c069179d2e6e0278b9a973b02dc5ce417d809a05f20c2c04d03090606026818082ff01340bf4183809a060a0cec069033903de02580f681f3012c07c40f5809603d2079c04b01e52e2e0338b8a8217019c08542bb809e0aea15ec04f05792f6e27d8bda976b0a445da4c31806e05025c2c04d170930be0e98bfe81e3012c08f80f0857f013c15f4c2d890614ca2c3c5bf0b0d159630385649857030407d80ea9853057c5cc4053839a1292028c03500a100c6018804900a5309e01a8140984b00d45d24c23817a3086188809a983f02d402bc04900ad016601b8058983b12b4196459d8c12167260dc0690382026a2a9c1e7013501f603e855301d90b8603582e08c17021c0f8417582ea01f2128c51d04a115462a8807c8be3182c2f884d2983312f40f845678abe159a2b9c5bf0ae5305e025812d01e516462fb8590982b052c0d4416f818a05ba2acc55900f9304e0a581669823071c25f4bb382922eca607c50704653036025812b01e1302e1c589828bdb01342f645a586720d0a0c8c0610321153e2d2858b0a9d01d603280af034a01d238cc71901b61f32604c1c302f92fd619c837717e9150e2a185ae8bdb070c2f64c078b860eb2602c4e50a1516d630585b498070eb42e1850c8bfb17fc2fe45578aae01f22d4c60b0b511836307860d17e530060048bbe97ff0c4c04d416f809604ac0b7456f806a2efa02ac049016e015a019c049006601522a5c6090a9501d601c80748ad715ac304856e82ef01140bb459980fa01b42acc5510c0e152229fc59900fa14fc2ac45958bee16520bbc14702ed2ff601a8ba28ac30c3404d45558aaa01f22afc5f70abd154e2af85f70aa515562aa856101d5156e303855a9767073c026821502f905d60ba85568adb020c0f5453d80d62eca0bac1750a7a15b22edc611042f182c2ed416f842e03c20b4c169001a05ba0ecc1d900fa15d430385508bdb05240be45418a8217b25fdc4e50a422e465c8850897f3003c011816697ef00dc02840538156014a5cac4e517292f36244852e8b0b0de41938433179915162a2858482ab054c0aa84e097eb0d142d7850d0a87150c30145478a8e18325f9c4e50a4515e630585788a8f151c2fc850c97e313f4116851697df13942864bed829e00925f5c5ab06892fa627885228b03183c2c045c1875616a430585c097cf0ce41a24b7786c20ac45bb4be581d208322f9c5f309a52f8e19884c28b5717fc2d54be189f214ba2b1c5430ac52f7e1b489ca8b67183c2d94bdd8b66183c2fc4bdb887e144a5ecc4d30b6e17fc2f9435586aa169c2d8c60f0b612f5e121824503fe06725eacbd109c12f4e0f481e101352f4600f80210791055e0ab81cd03392f3e0e4819c979b14245e5c3ab0b8717f42ff85c297930d6c5e3c33706852f160a6814b048d2f0e121824700d2052c0e5819c978309641214bbf809201525dec06b062a0a441704bbb977628fc1648a349777179452082cb14652ee604380970271179616982c714710ade02782b68ac317942b04bb7811a024c012414f829a053c2704bb5809e0c5415b4bb3862e0b825d8c4f907312ebe25f84c7038e0c7c04d4bad82460e6a0a0c0b3174504ee0a0808302752eae27c851697530c441994ba789f6145a5d2c049016a014a5d1c04900a52e860e384a2973f048c09c439d861e0ae6027828905710e661ce809707312e76187833280a3012405b805097370c3c15b4b998a160f3c5cbc5fb0b97182c2e54b958a162e4e2908b918bf22e3e307860c971b13a41b5850c97170354085493b971624ec1ae895c97170d8c1b7892c971310e41bc850e970f13ac2864b8582a207240c24b8387160cf41c148bd97060d8c1b388bc970722ec1bc88cc9703234c46f83611189) (ReplayFast.packedGroup 6 0x28b4142802f058a01845238a09097a06840f741bd809a01244ff81b1037606f45088a25149209d414a86850d3105ce02486b501f614e44ed40eb8d2a012435f82ef0dbe286a014c02900ba030408889dd013e15342a4855f000a15440b980ea8a73023c0408138800f0e9c003406180c2051c29c49dd813e01b235fc049009e1afc51a46fd942e28541608a188c370b2430d46f5992612c2378c3bb07b51b86300850e8d0b12e434246df85862852365c4e90a191ad667186bf009226c2352c2cb05a228a234cc04f0092179c34c82c714811a6602780490bce291a34bc1b7191505de0db81768c1b18346024695809e012450b8a1b058e2862349ca39058628ba345c4f90a251a16048808103e1198e2808cda8c3b0d3c314461b858a28aa2a1c3bb07b910365098a028813112c22483bb07bd0ca620684d508110c8e2878543179105d6272851e800f0054003837906f618c2003c04f000e012451a4007864e005416382c90582001c37e850f0bf616a435a8bc90d9504fe13b813e800f0b241638049000e291a0a1c4ff19c1001e003804905820b1c5164007802e001c15683d908760b24163832306520c9c00a8093011e012434789eb073e012402689ff0096272c28d8685028614ac331861d0dea11f42878111180d050e026804913fe050c02589cb008228942978119041206ec25c8a11030e186c0ba447d809a01244ff80411492198c0de847c8d0b013402489ff0096272c280852509fe14a4331868514491a1e27c851485070794141468584121a2a32fc4fd045a1452311c0db0691005631186bf009229146758cdd0a261a44025804913962fc432f8bf1009a01244ff804b1396001c00a86a502d627ac0c38a1104ea2894104815f0d0d188e02486bf0c46013c026804b002e001c3478cdd0a261a4c5f889cb146a27fc1608a2d0cbe1a1415646938092013c51a869305621a54193869917b61a5a347c04914891a1621e84410d4a1a14193868f02e21bc2361c2c713f11a9621e86a48cd7061c5084663809e012452483ed1469188e37089dd0cc61afc3118cdd009228fc289804d009227fc0488007002a30645138a1102d6061c4f5466393ba337433186bf009228fc51385128cc71b840488049000e00540b5866b0d7e1b0c51f86630312061c5238c1914211b0e02489ea8cd7001c00a816b19d22b3436183650cd6057c36f4ce9809a01244ff46e1809a012437086bf13fd289e0498081144d2b36026804913c11b0e003801502d6013402486670d86057c4f046e1959a1afe3708ce90d7e0dec34e4ce986ca0da435046e18c56189c1b086288d0b1a140b886e099bb024c0478ce8959b2b3411689dd0126023c040804b0092001c00a89cb147e0e8432f84f919ba144c508818713d605ac513c441066527764ee89cd809e012c0248a45139a0d3c51b49dd959a01246778a450d26012c02489cd045a18a433f80ff144e09dc4ee4cef809a01245004acd99d6012c027804d16aa2d2c5668b17069e145c27d84fd19db1b1c33f81710ccd33ae049808f0a2e33a627c83a099cf286c07f89c099cb03ec4e04ce38026001c06f4a27809601244e68209144d08a611486169427061c5094ce1809e0134244840c852b0244040829499bf09641404cdd89f2024c0478275073614c266dc04d009609a40fc822a8cbf188c33380e90cbd1a9633e81710d4933661dd840a9967024c0408cb288bf117422f840499af07e41214cd5824a03ca669c28505860aca668c037177d15a618e82be826b15a409a4ccf8a0214ba666c15502f9094608d81bf04a1332e2ec85b88e2b1c5406d87c8879b17ec2e583cc9993122427f852c998f139c2844cc5899e0812661c2a319830ed41e64cbf8a02097c29841f3871a07cc26684cb08a2176e2ed851e83e70e340f98cb8997b057c102857b0afa173c2d783cf099a0d1265dc4e50a1131ce1518c7298f711bc1da8c7b08a132e61c68382996f11b41db84508c1301ac0348608996b15e41024bcd89fe2f32659c4b7066532c600d817c995f01940048069003605ac0d54cad80ca01a40f281a888fb11f42c7855699570ed41e74ca9886a142a653c42b079d18fe1b88be68c43188406d863e97cb13dc5f24ca5866e0d7c1a24ca38012006c0b545458a8a142a650c06b00d21192302c4eb041a14342a2c5450c09327e0e4815102fd32760e18aec96d701840d7855695db05240bf4aeb95d60e8c1d48aec95d72dac1d38aea993713b429041218242026a64cc0b90246026a64bc31d0579183630685f8972f2e5c2854c5198a2114a64ac4b3192715043004c91863a14b2647c1b1036a2a2a01dc03b01bd159e0e7817c80fb010c03e4107822a041c2b380ec991b00fc0124c8b828a0642644c3c5190f140c2704c8583c6320e03881a886130c241f282b4862b049406680f885230c5414844c988a6092c0c7824083e716ec30b85b90bb211bc22884c90a3d07b60f9808503d9320612981f9048131fe1d983ce81c70cdc1ac834481bb038c00580dc98fb11bc290429185220afa63dc3cd18f316342ee4c778a2613541ee4c75871a0eb2639c5a90b960f34266834298e30de42864c6f832e091a636c46f08a931ae1de846098d30f040124beb80be018c623833917d616da633c53b0b4131962fd850c8aa7077c2a94c638922)) (q (ReplayFast.packedGroup 6 0x20c04e88c701661c4c0798bf1018603ac0738a4881d711bc23b898481cf29340738a9914e62a7464780ea81e305640c9818f00d60b5c04d8bfd04ae090c66b828103ea03c40618713040a15ec2ec8c6d08b22612073cb2f06822a3a061c961121622bc3a780e917bd01f617080211792003c2ef8307177a01f406188d111ae231c05980e691af2ff4073c0e71499234623784771289039e1c6838f124d030e170800f0bbe0c1c07388c70166030a073cbfd018715f4524846f08ee29141c6897880fb064c57683070fa60a2c010801700d62344041809d119a03cc2be8a71153e2a3454b8a5315122a6c5538a6f191e2aac17f82c1008a045c1a980c301ce01f2468c19301362ff4086857d149228440da8a450616233454f8a9714a62a24051802d008a1662466c0db0e3d15f61b8891681c70b84010800f01c21fdc17080211792003c00b85df032601ac16b8815119a095c12181f50e3208142bb857d0b6616bc0718931170624aa071c0e30fb9233621e83070136231c0598719119a252447b8943064e11c452148cd95d61f741c78aa6918f2efc05f46df88e20e341938b7c8bbf13e4296831905c20a5c14c8c66873f2ef40c782d707ea1b7c197831905d2130c25f819f08222bec46d8cc308761e9c2ef88c711be238446b88cd073e2372463c8c719b632ec2fd85b5042e116446c8b8311a1336e46288e50752234a661c7a70f5a1e8c1da84570bba2a843d54bdd8a120ce45ee439f872a0e7a5b9c5bb16d70ce465c48db831e30d426a83df11b52bee0c782d70882236e57d87a68bcf0ed45b58cc28937179c24d48d5872a2562463c8d511b6239c46382b107162dca66ac201048603341158ca7846230f21cfc477073d2bf606d87088dbf0fd436f82e105160a640cf83df0f4e063c16b8afb8f421e8c1da84570bc21e7c3ce85bb17052b56151815f15fa2b541d38afa98cf13e466946df98ce0b8414c8297194e0b9426186df19a613642938242994f0654170800f02d6329a669c4e1047214c2653c2ed03592f765ee8cb898cf0b84010828b05320a5c1fa823f047a042c0418c67033e31ec652c3df09c21e9c27187ab0f461d54645c3b5185310bc6144c7b85c2003c14c82971392138417284fb00a612fc2888ba30d6b1e6c3d086b50e11319e1708021021604740928083047e003c070828b05320a5c1fa819505da06b460c83db088213845d182e50d7f1b7c28082310422151c478893d0e760dfc50d45478d7e286a108c2110a8e286a108c211143530f62ef8a1a98330b845e7c00f02d50fd60f28b7705c20084007829705322f2417681ad05ca130c2638bcf0472096427083f500a52f3e0f281950486136429886df02d52f2611e810b172304741404b77865e0c642614b6b98f2115a4a3c46d128d11661db847708b114ee29d891e95d70db41ac88fe95d318542904acd855605941ef4aa18bfa301253bc5cd0bb929d608e809a8a8f151c398835b0e891c4e06d8712944f0fa41cf4a1386da0dbc48944cd8f521eb43d18429054631ea1a1c5a9042e0d0c2668456941305ac0d64a0386c224aa4eec5330a6213fc2a649c989f214c24e1c0c701c124061b6836f06b2240248bc36d06b21cba36fc4c3098e073421d84a48d7f151c39f83630e711ad61b88a1a875311dc5bb4307839a1282108c21107460ea4575834114ed08461088b67074a2ba2108c34115420e9453a40eb860e03aa04fc415013d00ae015806c83e711bc0f941078186041a0edc0a503b5054e0a98210855f04a415746998252042a34ac0cd19a91a162098c7e88b704a45c5415788b6055a315c31f039a026a30ec4d9048118660ea82808bcb17f428545d581b632922e3c15f194d164e12f8cce8b07070c0c14573803e002c0b54211842206022afc1490301157626e840a8aab0ef41ee43af82620eba09bc279026d153618c81cd08ba127a2a3c9c101fe27621e6c429079914fe29d891d08da248229dc47108de245a29cc50307761012267c4cf083610d441f44cf908a107c48d449d848e067c5e1449b94821794523447d879a244c21a883c879b10dc2198864873f13945c8851e85cf0fdc2b442b382a22f3a157c317073d0a563a8815f0ef104de05c8136850b05240c2420b8936026424e41bd832e069a0d8c4710a42184c2c185c70416133c1f84173859a00b405182fb050a05cc66985930b2a14ec2d182a706e20caa0b9c2cd005a028c1af8365054e319c19540ed86be0d941b5893c81d7017c023834b022e14fc66940e7850a0bec0168c390b32153407385950565029e02b8bbf010e003c15b409f89ce0ecc1e6850a800f1afc003804b0092272c16382c313920bbc4e140918a8e147a030c111014a01f2020c16707bd00be0c8857316d500a619f84e0800f1ad400386bf01fa1872003c6b501821afc02481730a72276c088800705f60abc1808a3f01da28f42ae82e30a9628b401789dd05ce268a003c17300921ad429c861913b601344ff80eb0d7e01040308209144a001c0488a47058a28b417182f1147a268c1438028800f01244ed8a3f000e18aa048c111009a01244ff80c10126023c0408c3d142206c4052807d06a627341998cb30742129c28d847c80c318640888049009a27fc0608091010201042ea855d037a1554053809f014a28fc4d18a1105e2) (ReplayFast.packedGroup 6 0x63c16b80c30c9e0eec1ef819f17920a04084813881870174061846d14da1924322838d0cb107ce35b86b30d6207cc35d430d83460bac1ef42a7988e1912075c6b306821aea061c6ff061a1b5a03cc4570b6e08f403b83f505d201e404b83190216130c25f819f087611041ef8ba3193e135466a407985d20fd42dc8457138616dc11f8077002e064c03582e101360a5c14c812507be0f6c270819f08822e8c35f407785ca0b5c061807709a6177c420407781d6030c001cbbd00fa129c000c0770006000403c805f00ba0bb41748a5d14be298452d82c1065a168c2c882a701ba04ec5288a57074e1c4a075c0c3032a064c22b85b70bb60bb407545db88ae030c11e823f031e0b5c2ed802101aa0b8418c8533097e1044661843f17a22e8c27085110d69176e17680c308ae08f411f8017032a01ac0858025012e176c0cf8c7b05320a5c1748ca48bb7025c0ca8c19035916de04185b681870b5c0c783f50dbe176c0c985e5018517ae21c842110c117362e688168b87025c13943ad875a170c28445b9823a04f42dbc10b010e00841704537871e254222bc00b001e1026085809705c10ee600386ac873f001c3554343800e1a42152c40907c104d61938437096103660fb8204802f005c06c40e381b62fd206cc09305c101f60c782d7073e01f42f5810701b2038c3e640d98b6e173430280d918da11bc27285dd0bb2185428f813503e6313414fc3730f6904d63f28117871e1f5206cc7f10cae16e43fe83390f8210cc193850f0bf6180430185a90b6a085c1a185410b8a0d14623838308ae0a9414f84b50762036406d8117077214dc05281348c0b20543f587f70bc313941b78c4f16d5173640986170ff516de40b88190fda13943de8373189a16dc5b587f88b8f106c2e385bb9542184a2dcc36f0ff915361b78373120d14d620d8cc688b313b423b8459061a17641258ae8861b0ce41db84ed08b217742f085cd0b7607d41868c4688ab1a54112410785ae1b7c2dc87a10f361eac3cf833908aa041c29a84e30a0213fc3ce87850f4a2e0c0fb83b717b1041e19c836f049609a43c281f709d6181428685fb0b5216d41a28c471706041a22ac36f031e0b5c23583190a9a115417083bb0bba0a2c2fe83db0822143a378c4d10689041e06d81068dbf09644ee45eb80fa0e7c269c2d709a617aa30dc427096517ae0c785da8bcf094c66b45e5863212822edc5e70bb6038e07187c68bb7176c3fe87fb0fe617943fc45db8bd6185c1b7861b03e6176c403461b8fe21f9c63684e5084e314a30bc7ef03e6206a2f5c90b1031179e3e687f710221fac40a88130bce20022f2c42718da13942f285dc8bcf13941b7842717b9176e1da842708ae17742fe850e89a7277412c879b0b722774134825905ae176c29684e30f0a1e743cf87a303ee0cdc1da84d30b762e0c3d045db93ba0c6429382e1052e0a6466945b993ba09643d344cd84960c360828242860f10f41dd886e81d707c4504407d8bbe0e7c0c782d705d201f407587a70f361e8418687ad0bd60c1c2668b6b0b72176422c880a899b240c42d842512f10c3621e86f081d713343d3407d85d201f418c830d012e021c2ef839f032a064c5de818f05ae030c07385e70dbe03ac3e38341868207cc3e2434191a2251449984ed08b20e342ed40eb83260654073818f0bd610441f08bfd01ba04e41a080eb0e2626d21a0c3410c3517ae2f580eb0ff231b42ee85e10bb216ec30a87f50fca311c64d83b709da0ce4082824b0b9a07d412145eb901e31b40f9846f042e17ac30b87b2901f202c48787ec8dbf1f4c3fe80dd02722334457881908da203a30bc3270961179e40a85e7129224e449888f70dbe250a2f3c7f70fd60e345b585bb0c2e20442e3880881cf10f407345c789da11c428f40c38bbe06540c98bbd031e0b5c46d80c30cbe039c2e387d3100e206440787f10f2e0ed465b833903ee13d453b40e78cbe2362061c411122e030c073890b03e61ecc2f387e69217242c40149178fa6201c2f387c08187030c3e345c78b8e245c061c0c30f89171e07584550bba1fcc3af87f90b1a0ed42e34917922e31b40f985dd0b1a1f9c3ae87e902be1a1248bc90b12ea2634487cb6b19961162485c3b508ae17845b987ec91b7177c17487f7102a1f3440887eb10021eec1c6832705462d9a2bdc57b129123660be832880fb0e7c17682e500f9231e1938aa290df13ec20244cd8f3613343cc407d80fa177c16b88418f4e1e843d683070f5115ee2388942860f07cc3cf40f188ee287a070cb2715b60e9c595407d85c2008400780e105160a6414b80170bbe0c1c0ca8bbd031e0b5c03e819f03c60f7c60d82570af611145d180f104f21462078c0f110821f1c3f9875f0f6a10c42f348419082231c437861b8c36235c457c8af14f1235e23784771231231e101834111a22c1c58283a715ad21063e987690f822b5440340f18e322104540886f01e1210630d8841121e10ac48f461b8c3626ba457caaf074e2a92437cab115261474556457b89f6103c27081f918110d0606d871b03e61c42078c86f02be264a03ec2e105160a640078195035a01f41ed816a81cf1fcc2f387b481c71f143e980c383e61f3a03ec15905c200845e4800f01c2177c0ca8bbd02d610f4071807d0f8e064c576828b001e008400b830701e2))) (q (q (ReplayFast.packedGroup 6 0xce4001c5fb0bf216d45c78003070906be0d783ce9217153c19546e18912332426088bd097d06be2e786e0805f06bc017460589d61812481c18f08d6114a480c4fb087e145247dc9c9115e0e6a343c22f0d0d23d62158cbc91df10ac0fb80db06e232f246dca77116d236626583848e870e341c78742916f0ed422948b582e20fc2457cbe1063e272218bc31707352236011833e91170a4c15f488983a23332420c3db007e059a39cc73911de0d943964731908223ec1af8730910b021c1d048839726143243fc099039a21ce1cd853290df034407a485b88de1922427c217171e1322420c35b06ea1d1239cc36106f61ce236bc2b30d4308541204611996a184231fc2590d410e1e06d863e828b05140028571032106760a5819c841b07dc106438387061b5c1c348279796143240fc46f096120661dd8c868ff31fe4210842310710a7e1b7829e901f314428547f991ea10e442747f588de04d20d8c4f103611cfe359824081db1fd448086bb0e7e03b449747f58ff20a7c3fa47f9925224f41b388f08feb24241ad895e8e5f036c548471389ca13ac27388b48dff0c5c18c85468daf041436b46f5876e11b422946df8486091403486b28daf0e2416d46c180ce01a412246bf863e2eb235dc37d06c60de439746b78d6e0dac1bf88fa8d6f1cc41b387448d6b021c1cd46b383fe080401246a1848a090c03484d90d411ac604c808703dd0b6e16d86588d57096413f419d83820672351c4f90cb11a8612c8bd7048a1a7e0e6852e8d230e6c18f852e82af09040ab84e08cb30964298465788de05d2329c6f5197513261db84770992326a324cc9518091916238841b0961185e20584070bdb0c7415b45e583f209a4121459783f209a4120458d89ca13ac45b453788d61302266c38d0a6d115e0e184c088130e3430b43f5872a0e344af43a982be209a165c42d10610a6616982d105962d7a14bc39512ad0a2e26e824081d70eec21d83da802f06540d54003899a2fca000c003002e0004445401781d6000414b800101d6000c00b8bbd00d617942cb82e5051610fc25f85b706320b84011829907e90a2e17282d705160c6425282e100421912145c4bf0822223c444828b0bba163420441e183f213f427040eb80062ef42f2859703c20b94075845700820b8418c888f110a21fc44483a9110507862f2800301d6223407585970006005c5de806b03c20c64170802300420a6432282e50bd9191604a8255039a042c12245ed894a067464085ed07eb067464084c703d230241fa84d9081517b620885ec83c30b940f043f58136067412b824083c303ac00184c3097e078420883f50bdb21cc275850b0bf6172c204c8870c8a207a1facc810bce067400f8023081103ae1fa80ea88af2ef41dd843b08ae0f6c18c82a905c11796001879a8bc32e5c66045978002165a2d1c33712a9000e00180010eda165e12c853303e60c6424885ed05c1163e2c785968007000c000877c800717840008003052f0104170832f06321162001c2e505ae1de45de87830b4612fc2db8319094a0b8427d8023052e0a64001817d0815168e1da8411052a168c1e785c90bca1dd2322c3b502be0f3a30ec03f0559178616b80010f061e043ba85e10eed185e23b84ed0a3d18160fb85f118c917b6011819c8bcb16cc5b545df801e2e8a2edc15f105517361c7851e8b730f841ee82ab18d116de60884c68b470ed4208843f079e1fd42e485bf0515164606d870a8a8f13e4296421189ce0842269c32108d6130a22cc441097d115e21d83410652131429c85ec8083008c007804085170edc23b845080830a64145804086830eec21d83dc861b057c63f42db89b22f02108c4150a15041e13480f18a0214c203cc15f0ea9000e0fc8c8880030004075830d05da0ba40d481ab0006025c08382e105320842001c00101d60c3417282e905da06a40d581650682058c0ef81e7002e01ac03c8003027a0b6c25f8025087611041ea8201184a091c5c589c3019a138422b8273043203c222bc269194d0d0612084dd03f208461ed84410462309461e400380d60c640e9800281e308442a38939127e03c449b430d800203ac00b806b05da0b940d481ab03be15cc186834108ae025c09382e1178a2f3a22bc10b18450d06120824503fe115c0b5430d83e609b403c810b186a0c1e26c824683e71874298410783f2099c12040eb83ca039e17681a881870904093810a80fb001c35040798aa6000c0e984c280ef01cc0d440038aa6320c04d400185ca2ef40c9807d00be017403c80c3000601dc17685e514c6194c000846f0cb101de03b85df020d000e06180790005030e03c8bbd00fa017c02e83f50dbe030c52f8a5d14c20ba452d82c10d5e1a7c1c686a281870b5c03e83f50dbe2ef403b81930bca030c329818f03460bac18683e109ba0eec20882430c9e03ac12580e703e60dbc1ae86c083e70b5c2e640e78cb2116423b8bfb0db1030e0ca819300be0174073864f05da29745318c9f07da296203cc077177a06540c9807d05ae08f422b85b7138601e417682e913ba17941a085b9060e194c26981f3047a08fc0c780c30c9e0eec1ef8bfd09c2140c18a82310421134e14b80d5176e0b82183c18f060e193c3d380c301d50d0616b807d00f208f44ee81930bca0ba417685b700ee194c0f9823d13ba) (ReplayFast.packedGroup 6 0xe041cb85bd0b3a0b6232ec4d913b915ae035806908cd0c1e4f8844f1409086e0348067060e01a403383b90d82022c00d84110816086c4ee43b989ba091a0bbc06b00d2019c5188a0713aa19c40bb86090d821be422786d1147614ac1dc86da83d714ac360417780ca0024034801b082205dc32f816b13ce06ac0f5865d031a283a0bbc3e30116006c0be89f900121b1c0348a0703121a5c2b581768d2f01a434b8a068ce31b4c3388419082e1992338c08b0012006c36786708da31c0404680890dca0e8451b838f0da11b5651d83e713f11b4e339808b0012006c367c17f13f20624363c16b13cd1ab6034806b0be51aae11f84e08bdf0c642f7469d82be1d9a34cc03f02d61a3e01182ac8413080c1044683832e3202038c071035919fe4828a1311e519f606d87d0891b123426040df8e86037c3a7467b8a0608aa334c3c308c5189627a88b488b3110422c86250981106e1db846d0836203a16dc123023a0b6a331c259115e27243318be08ccf08fc22d81568cc7295c355464583aa023a320c25904f9086e10d817c8c6f073c10a8ccc8c63122421d8a5f097d18a618f8a52825f04a4097440d881a27b2313c043008e2712312c547117a2f8230fc38d02e90d565e3833706a916ce0cb82450482034c34c45b1878628222b2c4811881158603481cd14b91516105849f063e14c225ac30f0579112e1c68b8f0b66236428f442784c614c2209c42708962194438841310d511ce32284b4884f11cc213886308362182213c415084e21a2239c423085e10d44c6444b8896265420f898e88971064215899887df10c44ca43eb9962026a1dcca37070228c21cfc50708950e4609680f686af1f043da838d0f650726498824082a305440e4817c809b01340c180d1012a03e21a6c0f701ea020c619420f80860114107430388e60e4428f41d183a2060a095c12b01ed0826273856483b31224202416d807e05b209fc2450502047452e402f88de13941db8c05172a16ec2fd86010236085c2eb854107de011c017409381520bf40ec408f876a173c2ec8303079d012e02586df019a0092040c3ed07ce2d3203ec11d00ce02ec2b0404f81523072026c155030100561de84628027120c26040078a8a0d5c009807d009e012c049804d002a1a2c5d583890a6214b4040834d01020054003807d07720e9c04780e90c4d023e0258cb3159d02060478081027d013603e839f07d6013404980e90c49013603e8093073e0fac1ab804d04b229b458a820916710e7e1b1839e87d7024c103804b04662b2a049c3eb011e024c1cd43eb86ae004c32c83570cc619ea1dcc04f00962adc1a98aee874b0f0c62f435786ae024c04783a10d5a1a3a1abc3570772024c04783a1074a1b3c3568014874b01f41c789cc869b0d341a583a515690e7e1b2863086872d5c5a483e91629004e009834286a30b5c230401380260d5c1cf40138126023c00983a106a21a3a009c093011e0e6c009435787d601f2009c08f0026042c16d435186a20d5c3564545800e1a721f5c36306fa18a21abc5010c8218dc074861e86a31ab41cf84e309fe14041a8867f0d8e07dc3338ced08461514107435189fe01f41c586d500fa0e7c1b184e306a214342fc85810b620d5c33481f7041e0fac302466989c60d8c280850d0bf216c41ab82b10cf90d4603e838b06a2013c025804d1582140434181710cd11af61f68a268d5b01f4369838f071a1af21cfc07d000e0e7c00a84f90d3a0e3c3564a6d840e08ca324c36f18051916649850a87e303ec4ef4303916e05640c781a6828f079426040a198be065c145402f88e2139c65b83b708a61914324830307e2051c054802e805702840154a63822630fa01ac03517d929860f181dd01350f161e282b6893313fc24c852e94bf33242448bcd087622f42604a5d81762ffa52dc52f039a1a7c12280d3021529662478c6294af09f4529c1c71931098e1318261013515362a688f706f224e2528c38d17d124d65168935148d290e10c84e08807100c27049738782058c1ee46e787ea1b9c4b948c18846230247ec42311f9282e4ec8ce513592826240846293bb019c034824693b72cdc5a0851d168904be097824283d701fc04581ea93872ed4194486d8872108443649af813226ba3a5c3bd07ba1d2c4dac03f07b515b604a856c935f021c0f5484189ba0534420461183ee18424c9c01f188925e64bc89b0930f11ec2c58588930b07940d64979939625d607d89da8447089c111812b01e524c626f84dd12612216041888492c3073c0bf495f83a6129249ac2c51469168e59c8b550a3a2d6219ec33d0b4624d24aac50303f61382441c91d0846211a35bc6bb0d6d1d2e1de846718260f720fdc1fb0e951d36042808709491d2e0fe80248e9307440bf474589ca220a048c4e501211b9e1c789548dbb13f411746d38dce1b741c586d28e871d0c3a583950e891ce62be873881bf1d341c58748807b00f406f40c98192032c270495781a208aa49fc93f141525461588b4a9287217c0b88986927f062c4fa46118c2214822ddc5bb02e924f629384e0926f09545c04933810a020c139493185361aca497c289057511461da8450925710b421784271085249e0748aca838b0714139491f89b2245e1178514921f09ac248852e867b0ce419e892e8d3f09ac34f8240870b)) (q (ReplayFast.packedGroup 6 0x38a003c0070c550fbe00383ee8863001c21846f3800e1bca331c0070cc5048600381208c53001c3144077800e01da265c00709950076003801c872f001c1cb41f1800e07c2435c00712a9109e00384268c63001c3184459800e11622b0c0070ac11cfe003873e8393001c0e44865800e2982131c00704c501f6003807c90c7001c52c413f800e04fa430c0071261214e003893683f7001c0fd46b3800e1aca36fc0070dbd16e600385b8908f001c60d4553800e154a056c007015921160038c20907f001c45e483b800e2f4a232c007175d026e003809a804b001c01243178906317c0cb84dd09aa119412383170a591a361c5868c881f2ed420746458a82191425947d180261f4425f480f885e105441f47d1800e140466788bd0a591d3e00f888c8517065c145840c8cbf0c5c230441f96922c541f68b58836305c420f81b089530d8c346443184b21b0432f440b881612a44c78431123512a621284191225102e4228865082e21aa008c4dd09b2137c2058889002105261e0814907b911f61348594872b1f943eb83950ff910ae25484af16690fbe0338a74879b0f34495847d122210e443143cd879a248c1f78870879b0f3423e842b108905f6162817c8e872db45ba82c116f11cee5ac84ad16511ce61ae836f10a516662cc86708e6300ec01e83de8e3709a42cb89030a5d0d162d483448837139c20d4717881a0c6462f41d983aa0762315c0690c550cce041809706650a5e14b89828e03096412046f9982e08aa37bcb5d01022c622a8c5510e3512ae5bd84ab16611bce0fd8a428ceb02f419946738cea19ca377c19700291bae26c84dd080d1b9622485548dc30dec08146dd86de2f9a36dc49318811b5627384230a151b4e57c8b29030e2c52368c7b908461d5a17cc0a305f11b3e07f89a48d9723343e942cb859610bc21c88be85970b2c4194599892e310217cc2f90b3119f633e871c8d93033c60646c78dce25fa2e6c6c117ad048605d81208b1f07f42c744ef89de1732027c2ff009d050e0a18bcc8d37025434d46a983ca069a024c26b14b500d602480348d4f0294531414382861b8234dc26110fd17ae07e897488ff10b42f5438188fe0e0416382c3145511fe23f8a29059a28ca303c4d509ba181a11fc1cf030501de11f80770d651a5e0bf8c9d07820f72347c4890b251a3660386ca8d0f079432e898487432ea4188808307410ebe62d8c6106420eba099c1330b3119ee34a85e68cf3146436e851282430c4c090436b86d6249a33ac675133211dc4ce467588de11c44cb467393362684236899e8ce3119c23081cd09450da639c873111e21cec1b489288ccb05440c181cf0481197e12c86298c52196232ec169182a05aa1fcc3f903a118a613f827d0c5214ba149c293056d0b8617082f68ca3120c2c9463b89fe14c231ac05312be0902316c0c70215181e14982ba8c0b211c217891485d7119c17581aa8bc71b9c4c543cf8b9615e466283ce83d7293c0f58a048b7b277c1d38a4a8b3b09644574595890614ba2c7c5e71902094c0668c9f045515ae0f284c68997121c303434589960d122aec2b30cf5154606d87ce8a9f254c1c78970862f04a418b45399436270407e89ac8a57135c26f82248a37079413e44a1948a292428e8a2488ff0e0451a446999ce2762227c151138510a61da8604881b065c233412183a60482202cbbd05ed070610584a30632119a0d9c1c10365100e0aa817e87ff016417b43eb877a0f7a1dcc52b11090b9e1ff840283e3071c52c809b03e20c7c65f41b3833e07ba00ec1d305ce0c7400e809a8227044c0d98550872f0a3c6464381945a0b0451f429f853e0dfc1bc873a865b2e1c45843098e0a036c3b8430790720dbc41d40d7824e035a180c54f0659062650e89f50312279215ac247024e0902143c71701b61f2a10dc93f143907ae0c489ee83b305640de41b7935626cc0c589a8831b10340c681b713c60636206818d031227ca0dbc18b13c105f61678b6e82db0ab4011816c82ef00343474115894214e2046c4db09ae0762045c33706ba0d12004c0090c7632b431a40098012022c35484390ce9022e00484350866199203fc4fb0a250026004808d003a0ada00dc17d080d004626c84dd0809002607c8411001202340458089002201fc1f581148013006c600806900ce10440bb86c104b2091c13a800909b2145437b41778d36197420889168037300436081770036096420886870cf1006e00d80090ca1006e045801b082205f408ac06900ce0454123400981160024356808d094a006c0c286d507d206da0bbc06500d206a208ac4d90ab90026600800901f301a40338bba8013086c0bb80890032002400d8115036e0fa4346862d01f219cc0b5838101d206244dc41b7811602340348067036e12941dc856a836f022c00d818500d627ec0338069060e28141f286ef077211a208ac08b0036061403580690a3604540db89f113f60c1c5028301050e0f940dc847f0dd61bbc2f184650b2a1bcc21482b4836f146c044806b003201a41f486eb0d1a0e0407c81eb0c5a03a44de89c713a206dc1808287089e11fc2c7830887030fa43644115822a0fa437586a703d710c433941158116006c0c280890032045407c89ba822b022c00d81850a3604540f58a00822b019c4e9811500d627ec143830106a6) (ReplayFast.packedGroup 6 0x122089c1c30d2d0296052811280971b04025402f884600ba165c6c10e7d0aae5a18b4d05822d4a045c7cd01161f7214bc0ed16ad09c660286450c0109be12c854484bb10ac25541fb84b218ea0f8c4df09b23334375417f899a0a5a0bdc553033e0ad20bcc02100161cfc36f81930212026a0a1c4e70285055e2a7838d11a9050e27484eb114903460a180d10da1050e068843908421d8a096c23308610456094815681df069417840d181a20eec077812d022a03441dd80ef082204b41ee81590076050c21a882d09d60d74390414387760f740ac889f09d60d7439b412d887210cc428841107ba056401d882f09d60d74392411591f210d441c40ef8fa20454068834101d600fc2088993182621045e1824104ae042a068c507079a03bc28383cd0cfe034409682cb0c0a2fbc30185c5082215ac190883f04ba318409883b10fe504b6217842d107204b401d842d085e20b4216871b11860cdc214412d81a2045641f803b181d03463df80d1110103be00484110285038e1bf83730e79034621c842d104901d615483da807b327c0bf403b807609a403a8167091a03bc03a803b0a0e045409683bb0a02002420883db0ade0314154817910d6009401e80d10a5608dc18f8cbf056e2eb4177849b12f2038c396412d891a00ec2088165007e30bc24c8c590b2d03be03a817b02cd03161dd8cd90512185a03ac03b091a0314096800900761234318826f0a02104403a83d7007e24bc15481fb09c203bc1388827098e309417040ef8a02104419f801f08ae255a03ac26f0e8e002420883db077e03bc138882700ea052624784be81df09bc3a380090c6214046678531091e03ba096c26f0e8e00243188501063e097c65f8009082203bc01f82a90f7207ec0a489930df103be20883db101e0efc0968074818b141c246803b01de0024318841107c224bc18387f907ba21140f880c5055608dc39741f1801200ec246863108220f0422b84dd04de14041158271104e131c25f81f1016a0b8624d853681df1044004863107ba0f0422b84dd04de140418f825f197e08ac37c80ef107620f203ac0090822209c263807505c109be1378491199d0d7606d83770195096e0fc84c8819714342fd85a90af21bc4102403d819600f201dc25b0076059a159c095010607ba0bfc74502fd059e0b38507099e210c211891882cf10e4219842110d1045649d84350e721eda01dc48d08220eec1ed82a90a0e03b4208848d007619ec1dd83dd02ca25cc2818009004a21ac06480d101aa1c8c2f382368077096c283848d0776140c208817b0ade264c5fc803b0c2e05e40b3803f185e0454159809701e60d74640823686bb0acc29c8c810e4d05ee24684110a8504565fc83bb0a06185c15b817b02290c1e3fc8367060e0d7447e4367887210841b3885488af05fc3a484568e8b070c0d34723873214e406f8b5485e30bc42624537918220c212ec24b04ea14dc3a2425b8d6e1f04283825b046e097233dc56f19a20f82155c2ab084610e439a42ab8e421084391425b8cf61f0440e86b7091a1044155825b01ba203c66882ef098e12fc13c846b12f2037c048414982921d240a38166901f0f841ed84dd09aa0f041158749193a1302155c83f0012104442482a9055607ec40784d507ba304c640484987c20f6c42084d5101d097606e8a91050e108c3aa425b8012104412d825d04ea20f2422c009082216e61f082a90b7120fe1418009082204860a3856b0242146a407c227101e089241ec4c7104f0cc4197809a903b21b4441480f829225823e0c48d0f821f463aa84390f311f060758341007e0eec28184110552185c0bc81670f730bbc2b547478012104424187d086c70df41b187468d0b0c4425f4663801210442a984c6891b123423f4297852e25ba23fc47f101e11fc331883c891b1a14165868f0f720cbc19886050cfe015c246809504ba07e42f3812f07de0a0425d84a0891b0024208883b091a026a3dcc4110d0a0b2c3dc856b0ab91efe216842f103915760fc82530bce320434a855c8f73120425f47b790920d8c425426584ca099c04d4407907e12fa1e2c329080e0c6c1e246058c0a10e421688668cff141c3db867f085e0c1a3dbc439085a0dcc426473b89ca0e34413471b919e10b445d431f997e0c7c2c9445583f2094c22a85e68d0b141c1e6461b83f2090c307c695045518261c78363012107661e681d90edd125639d8b5083b31ef43df87b702461c6c30081d90c8a1eea0ecc7b702461efc38d86010a821e640ec87b9032e32141d2860908d6125424b860f0c36214c16f81d5048201dc12241d98c0215042fd85cb08e21a140ec861a8f7f048c3e0464588de191238dc50b180a13ac45046bf892a125c04d440f881e3102333c1f90252090a32fc2590a0232fc33385928b2b120c2ca8c2d09b2135432f82428d1b07a45f146678cce3202343c3630d19198e211890c8b93120c25f45458a8a14ba2dfc5c90b7e22da08fc4ff086103de08f80f68b3b140438d422d8a621afc29741238f321a44116876f04b21b044e4859d09f216544878c610246211405689850d0e003c01f82e0845b1ebc3cc82590d221b0433187b70b221ef411687b50afa1efc0fb87868f7f23d43ab469181c61eba315c2590d2219620abc45b021608040ab40e38f7e1ec43d9870b09d2)))) (q (q (q (ReplayFast.packedGroup 6 0xb2c35981d318de0ad40048b8b127913b6068850a86a317ec2fc85b5171e0d421fbc3f7192d053e3a7814e882b05fc29f434f882a13b40c38535069e26ea276c9e7069e26e2252c979094a17ac08089b6894b1b3c4d34173894a2b145638a5502e62b0a252c0ff0949105620a834f137d12965708a6515ba05cc56f44a394420b1c51144878132182a22fc4170ec51156255875488a700c402b81e7035911460db845108a603f44df818b1375114e4ff818b1421114652380fd139d0ab600582ac885b00c431d8056882b14d457b41d1847e07445f0409f8e6a027c3994405857a0aec04385de878313f428b43878bea325c296435585762d2219dc313094507f60fe8bd4860b117425242df8aa21b2c2388286835f231446588df11ca234c0d788ec85b3327c4b08240822f0e3408b42d792e600940b285b885430f040b183de84bb0e342e08be68443082c12e421d81ba2aa45ba8b230d961af414341d98cfa03740ec420f8c0e24bc1ed41fb8822087428185b103f61592104c2210a0611520fdcbb508bd076665f853b154d06be1b684ed05620e3c1aa419183f209a462e4161973a0bda0adc4510809051604a80970949023e16f802481170c6c18e853280f7008c5e74005800a05e2004c1970ad1001600280d1085a002420883cb00f607640f2856b028e0cbc198848710a6065c09f407b8f7e00160458005076a1e242758c290eb100161da808f09d607dc2858b990bc217ec2fc816102b60a8410b85f10b02315c19c833b041e00140a285710b3e0b6403d83050322114a047c3b50f1e0dbc0d7815f0ea5022e16b8387011e205410487f70f9a1e4c408836f09d6143c2fd86010b521504045825903f613fc1c4852f0c9211ac098861909650826047881504b22f3420a85fb0b52022e4048209011510562a6850e870f0e0c047879709d6142c2fd85a90fa61fc43fe83870e3d0e0e12c81f285af023c3c1877d0ee21ddc1b7850f0bf616a42da877506721b741c1820905ae1b6c3bd408f8d8e30142fd85cb1956056430b86010c8a105434b81e5130a023c23582f318b51b1e20a8c050bf61fdc3e6836f18e61eea20ac4150c2d1b0e119851a882b30142fc8b8f0bf616a427286c30d8e187c1c6846b082a148a363c7c70cbe1ed2361c7e50f661f141bc8c7286a3187c1a88cb88d6b065c62e8717190a214a24bc197074a125c2b4465f85461812233c3c310d5103e2d88151081d105612580a0878f0f1c2334209882a0822312c65f0bcd01de0338076863f0c7c65f80f919020b840c988650c4a06b2352c2e70c3507ce0cb85b303e502b635480ad13091a862838446815b09640c98c6105b602b424785bf18b5190611986408d2f13943b28c8b1021134e30f84d30e75185e60285fb0c2e1dc4639876e8d27060c0e7827c86470dcc191467f83f22062183c8e9060e23aa003c5e9000d11f6280847c86a311ac1a846758692169406d871084b717ec2fc8217171e1e9c3d6825b0f49088664085e7193e0882064c0c90e61088634a82208cd714042a2462984be14043144667864e1cea029c31300a518ee05a81ac8b2b09642ca462584b20a045dc82db0159185e3b783790eed0bae0cb82ea813704a404d4609993e1a82302c3730b4917fe208855501a117f629c84b7070105563a781548bd3020c35a45bf86260c44299453593f2061c507440f890613fc1e1840e89ef16fc65544f585520a9224cc5fd0a690986130849889e713d445384f3116513d627a84f712d1178e23b82808b8700a41ef457b81da25e2014c28f005115a612082b504e5153e14885e908c1061604c818487e30fc44d945478fb20ac43ff453d8132170a14cc29911a215ea14dc4df05350a664a789471295055e0ab853c82fb05f414c854716d20b1c5b1417d8e8605f45b282c916c1151e16682c316e114fe605897688cf0b7c233415782ae25f41c5896a8a7b055c4c4453b8dce178c363838b12d91206389850a889f0b7c2f9436b8d6219d2169c36b041607aa06bc4c709820cc419781d30bfe035c04d42d18902113c16882d3145514e649a86a50d2514de148856918d512062278a2f059a2902156c02105590dfe1bf837b10bd113e5168a3f059e291a1f8c3f1139d10a62408565089e16c2090c12105050f9e5da8c9718d50dae214836a87cb0f941f383e9169d0f9658783e5163514ae58f8b1d05822c82267c00f0575133641488231042182441541c18382118a256cc090ace0a02255c9ff0cd627aa246c3d907010486656812082db0f640b6447f8d8627f21fdc3fb052511de0428095027106760cf819c88a30c3c33a44298a7e10a212ec25d16fe2ccc2568b788537137414d442f8bea325c2a3442b82560e44298442991ae2492205c1c7093d0dde5a78b1b07d22d721acc37711fe23dc1ac890686ef0ddc575835b12b50dde5018938844f2584113436b8a762482032c06900ca06aa0dcc3b708ee18920a2cc5708a231240dc814486cf1f0c3e582b10f5d0d760188c3b035905e6384817906fe1e620bcc1790f09000629e8000866f060411ac00d177d05e6283823502f10c8657e879a82f31c240bc879c860f1324471417994360d341b54019803205e2170c2670ccd076628381d8843b11fc2054075877e01d20e4c21d0d9104fe360813e83871b040e44049812a) (ReplayFast.packedGroup 6 0x137406b8018847f1ee4075416f8ade114a07fc277047e275c4ff810101fe26a40b789ba84f710ec21441498822052433140a183be028208fc25909fe14bc249811f03f21b5c30d426188b61aaa128c1710042089e2c18692814708dc113402b814600aa11dccad0b8218a2114c31b192101fe21e807e825703dc09582808443214c13281788427084c07a421d83320a1c158870e841305ec26041fb936a0f720f5c3d90536058a0edcc25091907561df83de80bb08c402e41c987ca1bda0dfc5db113106d60bc87aa80bb0174010414186720d42088c3b50b39043e03e8004802b304c00a40f388de194a055c4c317c21a341978262814b05c40104081935e15b4423406f8ade10b202ec05d101901b60c184ff199901760408376809f076c052857480870bec16080a3060201b2010c9f50042015a015c90b187100860218ad913ea02ac53480b51612013c010805d039208ec55f8ad1021e00aa02ec27b0f31013e03780f3161e050453489f5037e2c4c05a8b090042017458d804f0b42152c015405d808e06fc58982fb00ba0ee4585405d81662b6405a8b0900ba02942a4802a81e706d403781bf1626021c0798b190042075425785f505261ef420084c481e70fec2fa406f837e2c4c58b806f074e03ca037cb17028229a40df8b1305fa04442d0854b013a01ba0dacb09016a27d20a0c0ab13e9044601081bf1626027419540f395b2010e05989f4804306fc589808703d6008458c82cf008500860f583f700422c6a021cc43161900860df8b1305fe07ac04e808701062ed458882b700c6008400789f5028202d405580f315b22c245348abf005606d402181110ab107ae0df8b1313ea2c3c1608cd1161900ae015856f15e106fe05b89f48037066433d807500361ee407585348037066403a867b12e615440df83bb07b60bbc00d85ed0935006e38c81eb08de1b2c27f82610b26006a0f5ca4f01a201fc33e41bf837e0f6c26a84dd0aa21c64143846d03d6315410541eb89aa144c0fd41bf80ea188416b81bf02ca19ec1eb82ef05ea07aa0fdc0ed0cfa059c5bf41eb8aa21c64143846d0c421acc0f584e303f6067c38082cb0d96092c13a85210a32184c07684990cf907ee0d4818f03f613e4280864083f71c642a882870dea176430a84e308da1b2c290851f04960a045dc82bf09360d5a0f5c6b309c203541b48bc1093a08820dfc67b12e615541ee854307c2135414e81fb050e1c640df803d05ea06ac0c7819304120794137855104160b7c37a81eb0bba1d642d585910cea0db43af420983f60f7426a83690a2608dc33e85ff16ad07ee2a1897303f6115c1f087b907ba135433d87550312144c11b41fb81ba0f7426a83e10a86155433d8973041206fc01e82ef03ba09bc10e87650eae1d7c0fd88c6843b0b4c4d98437084a202a104c3dd09ba0f842a185550cf625cc16c81bf0f4a121c20587550f4e1ea423681ea83f71d5c20e876283b3154433e828708361c620dfc2f5035902860c981a880ef31740cb80a1051616cc1e384d9048a321418c8427174201da0cdc4a3144906662c887ae831b0d3c2554125871e08a42774119880a0aec01080f51395027e23f89fe80fb179c6408199033607e44ee868304a6063425386510082027c22e81fb055e01f40f4883b07de049414a80dd02d2081c0df811915a614e438241bf95ae2af4541855b05da299a03ec4c300fa0a0208cc44d040e04640df830b04a214744c34119837e113410386951576046412785890b16076417f82e5160507660df81f908f207641f1829083f70b7404f41d9837e11ec23c851d07c62c0416c83ed15e9027e640819b03f206342b282d90bce094c04f80bb89aa183a04fc461031a12146408565008206642f3825317e202ec1f782810976027c01883fe813f06341298485190206642f383ef050212ec25c81f913ba132c094869500822fc40fd829d0572037407681d9094a126c04f41fb9902066c0fc82d9031a1214020865117e203b40ec82d103f60af41ab821c817715940f482810176111c2634041831a19446408199033607e434185e704a62fc41de80410aca11843a582d908d6121425c8281023a0fbc059820901da12ac26642099326042a020c18d19021174346818d0d060104640845d04120ba4172805701d614dc26180dd05ca0ba42f3869517e209e42bd83810e1508261298208831b094c2f38683056632040cc81f913ba18941048695021618b45c5800b0042119c2c784d5031a09e40f786b1016a02f433882bf05d20e042528728831b094c2f386830566042c0fc89dd1716002c01084671902066c16c899317e20a040a08497088606343a844978bce1a0c12982b30216002c0fc89dd17160084233899317e21b92159c2b31721113e0688b94881b141c27a42b5877a2b340cb8c5f081a113c16586b30bde31bc35a82b5092e2e2c23342eb877a0bac1f542d38aaa0b4a2a2c1f30a89170612f85010b81177e0c880088b8307e4304861a8b7311044b9844109fa115c30d45b181a2216a2cfc9eb13d20b1c4f3416382ca058c0124571845e13f411b454d941e28e40c589f88a7f14fc1ef8bf71876130a29fc051184a130a29cca7b01f62ae220ac97b115605c442e417f882a05fc4b2453585a230dc29c41d398de13742064009877a1bbc0cb8acd078e)) (q (ReplayFast.packedGroup 6 0x140427f851b0186001406780ad013e258a056c51b026213fc27180ad10aa25644b3843506c60eb2056c51b09f213fc05640cf8a02030c09884ff019e12a44548859014a25c2067c5010186001428d813109fe1a1c067809f1301033e27c84ff09aa136406782ff07b9033e28d84488187146c27c84ff101a027c056c449004213fc26a83db015a022c0e48525015502b65d682b901572d6c1f48b4a813f13e427f84130886027c5ad808b1759027e27c84ff0826110c5ad85250391026e32c812f0c55023e188809a80c7205c409846f1035017e20c830c80b7023c02f805b01560344031808f0156034405680e500be18e4002809f0566030c37d40ab8c72023c08780e500b6017c04780ab019e1bb460284110852193c36a866e819f03942ca8638815b039402d808f015a001406786ed01ea03a4207864e81eb016c04780ad000a1a24275805f09d903a602d808f015a001406786ed0d1213ac02f850b0842048a067c0e500b602b4047800500be301420880d10852193c211866e815b02b405540c38d1e03a2055c08f00be0acc01d80e500b618e405586ec815b05640af808f00be0acc07286390cee02b432d405b81ca017c047805b01ea193c31880c3019e1abc5c486e8819f023c27282b3019d030e04786770566030a07ac50709ce1b54286870306fe1d5a072c0e500be023c3178b8d0d990396047805f01ea023c27484eb01ca1a0207acca90a1610cc3ab40e98422193a072c08f00be037e01d86b70a1d033e047850b0daa104406884290c9d030e04787570cc219b42758c7081571a3c35b8cc70c9d018e03184e90d89018e285808e80bf17ec2da805f00c60a9c31e4085990206740428c588083179c020825303f20794630811d17720eac26184c7087608ec31a409f995631e462b408f8c72006c319808f00361b6435c80db06e22faa047c01b0dc5021612a85e280ff30540d6406f8f5600143d1406b80d6023a026c14d0296030c5e24039872a0e3c16f403386c20d94385401b8036037407b803317e20da401c804d00de01fc53e8085050e0664158817115fe0614579407f86122a340c389b1066e2a22037c07f052a0c2453e404d81ba006c1b48c1f061226c201cc25117e22fe40b489930ade01fc07a82bb007209e4252870b009a14d417782d0809b11041b581da80732fe40b4807f05762fc42af856f132603d407b809f02da1104026401b81ba03dc5f8806f0ade00e4289807509f60aec2af801b0256027e2a681b708a2087200dc513176213ec26a825100ea1a2c1b4856f17e209e40ee81e5033e070404f861d05de006c1688357154d027e03a83db0a6a15cc38580f5094900e606e806f0ade09445f88511007201fc220816507b20f5404f827904ea06940cf80ab01be1c2c252886f019e138206fc3d903b60b940e140ab87ce056a04fc03306d22fc4095804d085e027a026c36901560e0419989b1139628d41d585eb043900e603782510a22053c2b7807b0c3a05ac01c80fd009a2f6c06f812307020ccc31540df81ba01bc2b7803317e215cc07a8369013f0e6452289b11396037c0748084809b00cc5f8857301ea01ec30e8ca306d20134222809f0732041a055c1991361027e09185fd015501be037806501ba03dc1288bf101ca0e441cc8bb10bd21a2c5cf84a501fe040413a81e511f62f841b4870b17520fdc086819b0c4e167c1c0809f02ba0bd417481bb134628f417c8a3e820303dc0198281031a08a413140ff82aa12b2072c25117e203fc03f8c770a220da408080e502a2160c0d340e581ee00cc1288bf1095609e452280df02ae0d5c25282b101ca046451a410181ee00cc1288bf10856272421781d104ea063207fc6a301ee03fc38a815f06d227aa07fc0ff02be05fc1b48aa681ff00cc53f8a7d01be0d7c1b287c681fb2ed45cd82f681ef2fc4128803301fa1d6438182d701ba17542d385810ea603a40fb8be514de092c07b40fd8e0600cc1af875881ef0c54067824280671d6c01984fb0a2610f45ed8bf10e1e1f5c3c587c30fbe23bc3ec40858e0e036c3c4404d82d2079422240338e1e1ec43ed8bf100661e2c0b8804d19a2015c202834d00aa021405981830a56040407e8ab2809b09445f880ff02a627fc08080fd13ae03dc4dd40338f621f6c1288bf10066037421289b113660dec28888a302e226a40c1804d08ee1292019c7b1183e33440188057006615bc202834d00aa0214059818302e60c040b8818711460dec53e4301950e2a241668a8482a72e140a9824085a3126c49782d08363092c0d8425186d20944548803314350bfe13e819f0481061615d82bd00460612128c251174e0a1a128cba717e2089c12882ff004205c43ac425185fe2e9c5f880db04a21c0a17fcbf105fe036c38342ff97e21e22083c2bb139629141a98a34800f14042f282690b2e041c09480070a5d0b7e1c587f082e705cc5718ac901f62a3203ac07500f50b7615a83830bbd035e22080d685af036c3ac423b8d1e08ea106c4eb04190b4e22685b0842701a435940cf819e084a167c14309e505b601f816c808701f42ae402d805a010a159c03b18090abe2b9810a80a7067c2608053098d082629e863513ba0822004c6ad00110a464a188ac84ef0f6417a898481af051c2b5831303ca32b4198807505ae1ee406e83db09b6) (ReplayFast.packedGroup 6 0x15c06f85fb042e026e3d381110f4501d60208075011706443b640758a0e0104037405d80821e8a02bc04102f1012602480410a0205e2029c3b3076e2642024c04909f21eaa025c1f90d490106029850704b2027c020804b003a096432c822d0c56026c2f48281025213741228acd042606cc20640538096010400e850104be07e434f80390a89012e02484310c4a303a024c2590171010609180410096014c02b825903e6012426c8bc1013a025c2df808b02160ab40be4049809209ba02bc053008215ac0f28147014e096409f8cdf01661582029c625000a1de2025c04b09fe141c096404b997e047c1708057063d0106350839f04b22f32013c441003619e2008c01101560e62008c0ab0056007402583dd07b6004402080c509b213ec281802705120adc2f68b9b013213140cf8568804f08c4010817913ba0ca4245817b004e20d410d818b184e2fdc5938b2501c20b244844027804e2872020c04b002200ac1ee80ab003a083c020817900ba01d4029891f048101d611880ed0686203202ec01d008200ac02581fb07b60f74055853d12be01d402e8273038a0bc4050405d81121acc10440418056012c1ed80ab003a07e402e8041051a0a3c0f0821f0432016c051404184ce07e407c802b03f60f6c1ee801d02c602b412380d5019a031c0f086f30186033c02040c383ce1d3407781a8815b00ac02983dc814704ec07b405d83f200ac02583dd0156014c1204011805625cc008818103f20b62008c02b03f60f6c4b9805d0ace054412082cb0512004202ec02b07ba0f6c4b9801d01f207e4281803910320e5c06a8243176624043d5404b89ba0174120819307760efc26a84db015600ac00e84030146012c2dc89168147007430d8178809700740158973009605941f0829d035d012e40682bb009608ac29d8231015a2544462405d8156007402e853d010e02641dd84d509ba136c01589730806030c11b80a304461a5400582471746014c0c4875481871354015851280bb13741dd84d511160eec05584dd0c6a277426a802b003a13040f3811304ca088448b805c815700ac05380ab09ba13544ee80c301ea14c413680e681eb277401580a7025e039e2a9883c8157007400381790056039c13680ab0a52030c1cd40ab80560f6c1778cc900560f6c00e800702f20f7407380ab018609b4263814903ce154c086813d0c9616f452040ab8156149c1ce84be81cf00ac1ed83dd014e00745e680e70a6614c424782b90155039e360802b03f60f742f480d700ea1b7a06bc08f02521192032c4c10a5e101c296403d81be1202015c065007a0f6406b819f034600ac63582e5098500ae25b802a81af019401e83d508c617cc25c80e680cb019406b80df08760074003825a81af007422087aa80cb110400e81b480832ff409e80fe807b007421d844100ca05e407a82a1007a08c401080411069019600e807101ea0f7c17583bf0002135421d82a1007a1104032861b04ca0cbc17b803101ad03d61ae8441003a035e11b80ed143501c60f38070808320340b8889a803b010406b810108821b0c00e81cb01ea316c6568257104d03d622082330242079407a801d0876047425b851b050608f411c81d30c6a0c7413b86fd184e00c44c2412188d6007421d8c9f0882104407a87570f0e048428d8021049605c44068b95123904862208232823b07345bb8304803b048407a811d03ca06a464282f309860bb42f98145024e007409c8c60824f03d40f2812103520bcc261811d05da17cc0a2812702161aa465681eb048d049e0f2812103520bcc26180f5023a0bb42f981450d520f542208201048e2e2c28284e0824307940d482f30ad5047621d823e81eb035c12c80f4820308cc09040a981520bf408040ad846202b208cc6250ed904366128c3b07c1030e2478685186902ae27f84f9101a1404118855f0392008429280c3015503262ca86ad0906116423e83bd046203b429f8a1a8073140c1dd86b703f2037c00380390fc61f5c3e187d5022e0e1201cc3990192043401c86cb154d04361cc803909d207e427080df0bf22e3c2918175049611ac12180d50b8615bc250405b8ade33441ef404f80b6013a049c05b0125018602d8060820f016c353410180b6155a07fca0b0e3903f6105833b06260b8c2cc40f788d21c7401d86b716ad02b6056880c81eb010436140e98cd22032072c1270252272205bc4f91992122421f83c481670b6c66f40a78922077c260409d89b21c0434d84ff04b2127c299812f10e5015e15785e6805b11b450f402b88ba0bda013c0a700ae02cc57380b5165a02dc5a9809d006229ac5a6804705f62efc668802716860aac016870b0eae00ac0eb81328173140427c809f846602e428084ff044e027c28d850109fe13e401080c302ce146c27c84ff08920a5a05cc50109fe13e41138021013e030c13e83890a66071c13f80b9185607bc24180cf8d6e03445ab40c3901a1054148838b0159027e27f8501044e09fc27c809f01ca20a427f850109f2089c01080e504fe04c404f80c3019e05c443c40e584fe04c427f8501044e027c06184a904fe04c427f8501044e027c06180cf01ca00840b8887681cb09fc27f8501044e027c09880c30952208a067c4ff09f2203444b86871129030e1138893004220840b88874815b229c0528856813f))) (q (q (ReplayFast.packedGroup 6 0x2cc12284df031e0bcc17781ad00de0af414d8159006a01ec02687a68027019c1368083012a022400984bb00ca14cc26c808f04922f04040401380ce09b404a8013013203942e6409980ce02cc056406780ce0264248826b10e5019e0338826809b013427b406982162e2c0698bd480cf019c03480c70eda02360558cae80f71d842a3854c809b117c05b854c807f0234070808d0195009608a852e80030044657857300f60134000802500e600fc17b40e181da05bc06180dd1361000e001869c81bf000c40240a180060282029c00300a5018e001806281a3000c38e40cf80062032065c0030f010316001833c8187000c33e40bb800619ca056c00310f9028e00183f48123000c3d5408b8006195202ec0030ecd015e00187fa808b000c40b4043800625b2020c003131500f6001881a8077000c3f0403980061e5200ec0031025005620b806e8013140413480f105c22f340fc82430156116c0fe810a800b0aa40ea4003800a00240018507002a00ac2244015808201bc21c801d000a0174001803d0bf616a414f83bd185e153c14e801506ce2dd2017c48319420192002c0ad003a001403e87a2802b181404940098eda007400a807d001100563bf808b0f06000c3bd8777022e171a001c015015a07e400e80150786140c270833501be001402e8807012605fc00140158072005200ec015005e010c02e80d1000a141c10380df0c02180c2a08563003a3204129818f0072082c64f803b01ba07643e38299152a2a2c02280c30e1a12cc258837d064a041c081403b805e32040fc82530bce00740218c9f00ae02ec01d40578a0e063c0ec80df0bf6056435b80568077141c01d4085864e01ba00ec04300ba00bc00e80df0bf22e3c042834101261df43c1877708121dea017c02f008600443b6402f80ba010c020809102f200e43d687a7005e1e92048c04300ba05e406f85f9171e17ec10b803903f20c1a021c043000a1de2021c04300ba00144034043808600144004043800a1fcc02180d1180a180c2e28005022e1834062846b0f92092c002836f075e1e8a021c0d1180a17e45c786010a8213940028041008602b410380910cae0b4c40f8c7d0726075c32680a2812300144014043800a1fca020c04101961d44272875f01260e34048801100861d92048c093071a1bbc23586bb0121032e0028760808301743b4403b88920f72002c041000a00ec06f85fb0bf2180c2d48b8f0ac601bc02e80cb053e024c32f87c7019e07941298c6109a604c436586e10e81033e639879a81970174002803b0082032c2a886cb04e20c8408787188197001406f85fb00760f3c0af875f000a037c2fd803b079e057c3ac800501be17ec2d486dd0125010e2c2806e808301043be810f0ed901063b6800501be17ec2e5803b00820f2c65581bf0eda001401d80df0bf6172c65585f9171e085c0fc84c900860ea205bc2c513ee062c506408d89f210fc48080b7179a332424481cf042a18dc0f8808d06360a4a064c35b00dd031e12c8244818b03442dd40c39282252446481f917e2253406f8039008217ec2fc8945109e253a060c3f307fa138205cc38100dd0186006800f07910056283801504661adc2b78a1a80af0d140654015815a002403780150bfe01741f5829d0d5a0ad43b883230ee5005602b80ad0bfe0024283806f054a0a7400a80b906e6143c2fd86010b5215040308bc70fbe1e3c3a987f50f2d0186056806f01720dcc0048507054a0a742ff80570a1e17ec2d48bc706921f7c03787d70fc61d6c1018060817301bc14f80090f9e02b4037800900ae141c152829d002a1f4c2ff80f3064e1f1a00ac7cd0bfe015c2c6850b0c02166c1b988110fee0c9c16a4009801202b400880d100de0a7c05c80eb053a005428740b9815a0024008806f0ea20a7c068805d0e26142430085d70efa1e0c3bd81b90ed500562fd85a9053e02e2004c0ad001202b41de805d00de0a7c00a84110876050c28480930ee21e0c0a087768173024c2d28770802b02b413d80ad00de0a7c00a846b00ba1c4c617829d0a1a024c2fd85f90b522e3c05c4015877a07ec00a8554817301742d287c70c3e223a056c17900de02b400280e3008202e42fd85a90e56221c2ea889081732fbc19640ad80de00143f9829f008200144038bef0c0617142fc8b8f0f22024c63a8a510cce04c41258c61100502a620e806e8147093c2c380a880c3139465485f9171e0c0c30185c50b0218042a085fb0af20c9c1bc843501b204d42398585076211d428e838f041a030407d8060814311ac23880e8813f0a8c037409d809210c2049c0930fde006c3cf4093813a1e7c3238775008200143f3800901260ad43f540938eea027400287e700121fb43cf80410fe21e342758643089a0b4c23780d10b76113c285811b049a18042a0881f012601bc09a87e4813b1e7c03e8bf10fd61fbc04f8041013a1fc204fc7e70f3e010408787f10fd613941da8c290eb9027606f85f9171e17ec10b81f9099200e43f4409b858e01ba03ac2cd00df1e6400d869080130074004801080bb01bc02e83cb00ae037c2fd82170082026a02ec05d00821db4024806f013a015c03a826903f21a7c2a2409d80ae004408c406f8082141c037804101921ab416e876c811701043b6407580ea00e402b406f811601ba03ac04100ea) (ReplayFast.packedGroup 5 0x22e005848681130f040014081801614f203ec00b0f4501ee0058afc80f32eac0014077801624ca039c00b0f4901c600587a080df2f6c001406d8a32000a035c513000501a627e800280cf13ec001406580162372031c00b1065018600587a880bb002c09d405780161c22029c43d0005013621f80028097002c0f640498a2e000a022c00b1139010e00588e68083002c03c403f80161e7201ec00b0f3500e65a8803d00722d1a01ec03b080a286201dcba7000500e60088a1919a22cf201ac00b0f5900be00588368057002c470402980161db200ec00b045d006e4978a168017006c0014009800610fc15e40058006006c22a40038186001404880cb000600e402b808b001600ac01e8197014200740f1805d00120e9435f8257006a09140d5810501260564225857701b10076065800b005600f40cb80a10122000c01c84f1035206f401a815904961842005c02f008900160658091013a08cc001cbf10bce094c03e803f0a06000c01d86591896116c025400397e200fc18f8c81001601f40c780e1000619fc002833e8007037c001801c80172fc403e803f0a060c7c04980dd0bce094c07081f90016033406a81090456089433f80c105ce00a406880e1026e2e941e683f080530e6401481ad0062018c526403f97e203841298c81032601f433580bb0416030c06e80ed155500ee0488c81032a179c28180c301ba00ec0b583bb04c203b45538029012500ee0488c8102b2063c0708165003b037c00e83cd007500ae0708063005600f201dc06309ed00ae02b803b010a00aa01ac197048207fc100828b00e601aa017c0e1019500ae0198124803302a400c87648053028c020838b00850096160806e80331094037401386ea01ba008c2c300dd002625380cf036201da000c0010eda1654000863f04b20124012865880030c5c00084f901c10006487808d001200ac01f80130a5e14b413680e1104e01a4261800104da0e1c1cd86ff0022091c0d082f7055a17dc0308028802308e400881ab00e62182009c009011a00fc25b84b9000206b403882f500e60bb4009838710c1004617a869903550026017808d001212fc24784c70aa6001c13681e708d616dc2e480ab0ad600fc0248013002208bc0fa80d70a2a091400e818f003100be01784f9019500be3b68009098e243c2e482590c7e19640f486c101ad004e008812f10c50046296853104da218a004c0130022029c00484d70a0201b2004c0a7011a004401f802f00ca002425d8b85050a069a00cc0cf01be014c16780c511b50046033826d00260c5c1728097010600640088095011200fc024852f0a6211ac25d808f025e)) (q (ReplayFast.packedGroup 4 0x7a006ccd1000b001403780170072000425a82ef0019001601d8005002e00e2002c00100f212d400682e3000a006c3ed8019143a11141e980fd08c200b41ac401b800a24b42be895c800300ec03c801b094e000c036804900d2003c5948021096e0fdc1fc803916920bec00b8047004a2cfc02c80371862000403b816b15ca2ce4369804e801f01b425e8039002e02d461d8ba3167e003c01283548043006c50d80550985006e00d8b5500f20e6200dc01b0fb601e4032838f0085006e00d8b570046009c0108079009201a4014802f02e20112014c03f071e01c2013c08907f1008e011841f00921364034866480470e240448079030a0af40458081061e12542d18765014a22e200dc41100d9005e01180170035008e50d80751429007e04d8b3b063a0c6c5a089db074600aa00bc09b1435003650b80111429001606480330f8d000611a80230106007c006800102161b7a000c0870046009c15f8029000605dc05c80b1002e003432e800100ee01a4024821506d20012014c053004e111402582a10051012e177801700ba0bd405f401780a6021c0118027057e02f405780b902ee000c1ec80170095014e035808d00d9009e0438023056e009c0298177017202f4058807f0051009e033806a8007009c001400b801621ea046c00b0ae1) (q (ReplayFast.packedGroup 3 0x1ac02680608007000c0394001894e0002001c00500fa000c0004005807a01ec002815f00be17442e985af0afe0814268809f068d001638183b30796005404f80130c4616b42e783d10082018a000c0570002036c01e400180c200f403883710002021412e8092800300d4003801d00760014000806d0092111426a805a8003015401c8001001e02d461d809b00ea2e8c2678b3a800300240028031000201e46688011001a026c00583a1007100465da8160801700c404d801100722d04028834b035a002a006c00519a2000459d807500aa00e2004c0050002015401c800d013601d4024806900da01e459d80090102) (ReplayFast.packedGroup 0 0x800300ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17072 : (runProg 6 (evenMask 217) (s17072,get4 s17072 0) p17072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4117 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h93 h100 h102 h107 h110 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u14 := (R u62 (R u30 (R u26 Z1519 26) 30) 62)
  have u109 := (R u126 (R u110 (R u102 Z2382 102) 110) 126)
  have u112 := (R u126 (R u110 (R u102 Z2388 102) 110) 126)
  have u106 := (R u126 (R u110 (R u102 Z2391 102) 110) 126)
  have u78 := (R u126 (R u110 (R u102 Z2394 102) 110) 126)
  have u108 := (R (R (R (R (R Z2290 u76 76) u100 100) u106 106) u107 107) u112 112)
  have good : Claims4 f s17072 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5043 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z6815 u4 4),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2656,Z3862⟩,⟨⟨(R u71 Z319 71),(R (R Z5252 u22 22) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1656 u94 94) u128 128),Z7093,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2852,(R Z4335 u107 107)⟩,⟨⟨Z559,(R (R Z5678 u100 100) u107 107),Z559,Z559⟩,⟨(R u7 Z1990 7),Z7549,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z3057 121),Z4732⟩,⟨⟨(R Z967 u84 84),(R Z5838 u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2310,Z3572,(R (R (R Z4935 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5064 u22 22) u84 84) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1388,(R Z6849 u4 4),Z1388,Z1388⟩,Z2674,(R (R (R Z3976 u14 14) u76 76) u78 78)⟩,⟨⟨(R u7 Z337 7),(R Z5453 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1720,Z7164,Z1720,Z1720⟩,Z2875,(R (R Z4486 u100 100) u112 112)⟩,⟨⟨(R u71 Z739 71),(R Z5704 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z2030,(R Z7623 u108 108),Z2030,Z2030⟩,(R (R Z3233 u61 61) u64 64),(R (R (R Z4756 u76 76) u84 84) u100 100)⟩,⟨⟨Z1105,Z5872,Z1105,Z1105⟩,(R (R Z2452 u107 107) u112 112),Z3690,(R (R (R (R Z4984 u14 14) u32 32) u78 78) u112 112)⟩⟩,⟨⟨⟨Z88,(R (R Z5134 u84 84) u100 100),Z88,Z88⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z6876 u4 4),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,Z2703,(R (R (R Z4086 u14 14) u78 78) u107 107)⟩,⟨⟨(R u1 Z389 1),(R (R Z5593 u32 32) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1819,Z7220,Z1819,Z1819⟩,(R (R Z2926 u118 118) u128 128),(R (R Z4595 u107 107) u112 112)⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u112 112),(R Z5776 u106 106),(R (R (R Z810 u76 76) u78 78) u112 112),(R (R (R Z810 u76 76) u78 78) u112 112)⟩,⟨Z2151,(R Z7745 u28 28),Z2151,Z2151⟩,Z3335,(R (R Z4867 u76 76) u106 106)⟩,⟨⟨(R u71 Z1158 71),(R (R Z6754 u4 4) u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2542 121),Z3759,(R (R (R Z5001 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5178 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1588,Z6929,Z1588,Z1588⟩,(R (R Z2766 u118 118) u125 125),(R Z4131 u84 84)⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z5637 u32 32) u112 112),(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨(R Z1923 u109 109),Z7439,(R Z1923 u109 109),(R Z1923 u109 109)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4654 u112 112)⟩,⟨⟨(R u26 Z884 26),(R (R Z5801 u107 107) u112 112),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2247,(R Z7799 u108 108),Z2247,Z2247⟩,Z3427,(R (R (R Z4915 u14 14) u78 78) u84 84)⟩,⟨⟨Z1217,(R Z6793 u4 4),Z1217,Z1217⟩,(R (R Z2612 u118 118) u122 122),Z3808,(R (R (R Z5027 u14 14) u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5047 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1358,(R (R Z6825 u4 4) u108 108),Z1358,Z1358⟩,Z2662,Z3868⟩,⟨⟨(R u71 Z324 71),(R (R Z5272 u22 22) u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u65 Z1689 65),(R Z7103 u108 108),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2856,Z4347⟩,⟨⟨(R u93 Z637 93),(R (R Z5691 u100 100) u112 112),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u7 Z1996 7),(R Z7578 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3092 u58 58) u64 64),(R (R (R (R Z4738 u14 14) u32 32) u76 76) u78 78)⟩,⟨⟨Z974,(R Z5846 u112 112),Z974,Z974⟩,Z2401,Z3612,(R (R (R Z4956 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5071 u22 22) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1392,(R Z6856 u4 4),Z1392,Z1392⟩,Z2678,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u7 Z344 7),(R (R Z5481 u109 109) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u102 Z1744 102),(R Z7168 u108 108),(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2884,(R Z4504 u100 100)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5754 u106 106) u107 107) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2048,(R (R Z7693 u28 28) u108 108),Z2048,Z2048⟩,Z3256,(R (R (R Z4772 u22 22) u76 76) u100 100)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),(R Z6735 u4 4),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2472,Z3708,(R (R (R Z4988 u14 14) u32 32) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5148 u84 84) u106 106) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z6880 u4 4) u108 108),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R Z2717 u84 84) u100 100),(R (R (R Z4095 u14 14) u78 78) u112 112)⟩,⟨⟨(R u65 Z421 65),(R (R Z5614 u32 32) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1824,(R Z7244 u108 108),Z1824,Z1824⟩,(R u57 Z2939 57),(R Z4604 u107 107)⟩,⟨⟨(R u65 Z840 65),(R Z5783 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z7750 u28 28) u108 108),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3372,(R (R Z4875 u76 76) u107 107)⟩,⟨⟨(R u71 Z1167 71),(R Z6759 u4 4),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2556,Z3775,(R (R (R Z5015 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5184 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1592 93),(R Z6961 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2771 u125 125),(R (R Z4158 u84 84) u109 109)⟩,⟨⟨Z503,(R Z5647 u32 32),Z503,Z503⟩,⟨(R u110 (R u102 Z1955 102) 110),Z7463,(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩,(R u57 Z3021 57),(R Z4671 u112 112)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5809 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2251,Z7810,Z2251,Z2251⟩,Z3469,(R (R (R Z4920 u14 14) u78 78) u84 84)⟩,⟨⟨Z1228,(R Z6801 u4 4),Z1228,Z1228⟩,Z2623,Z3825,(R (R (R Z5031 u14 14) u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5051 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1369,(R (R Z6835 u4 4) u108 108),Z1369,Z1369⟩,Z2666,Z3882⟩,⟨⟨(R u71 Z328 71),(R (R Z5279 u22 22) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u65 Z1698 65),(R (R Z7133 u28 28) u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2860,(R (R Z4422 u32 32) u100 100)⟩,⟨⟨(R u7 Z710 7),(R Z5695 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u71 Z2012 71),(R Z7591 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3106,(R (R (R (R Z4743 u14 14) u76 76) u78 78) u109 109)⟩,⟨⟨(R (R Z1044 u22 22) u29 29),Z5858,(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,Z2409,Z3635,(R (R Z4960 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5115 u32 32) u84 84) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6863 u4 4),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2682,(R Z4042 u76 76)⟩,⟨⟨(R u71 Z364 71),Z5498,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1773,Z7172,Z1773,Z1773⟩,(R (R Z2899 u54 54) u64 64),(R (R Z4559 u106 106) u109 109)⟩,⟨⟨Z758,(R (R Z5764 u106 106) u109 109),Z758,Z758⟩,⟨(R u102 Z2072 102),(R Z7723 u108 108),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R (R Z3260 u125 125) u128 128),(R (R (R Z4842 u76 76) u100 100) u112 112)⟩,⟨⟨(R u7 Z1135 7),(R (R Z6744 u4 4) u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2480 u46 46) u64 64),Z3716,(R (R (R (R Z4993 u14 14) u78 78) u100 100) u107 107)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5154 u84 84) u106 106),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1579 u29 29),Z6885,(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R (R Z2740 u54 54) u61 61),(R (R Z4104 u14 14) u78 78)⟩,⟨⟨(R u65 Z428 65),(R (R Z5620 u32 32) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1832,(R Z7322 u28 28),Z1832,Z1832⟩,(R u57 Z2947 57),(R Z4616 u107 107)⟩,⟨⟨(R u65 Z849 65),(R (R Z5790 u107 107) u109 109),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2200,(R (R Z7759 u28 28) u108 108),Z2200,Z2200⟩,Z3382,(R (R (R (R Z4904 u14 14) u22 22) u78 78) u84 84)⟩,⟨⟨(R u71 Z1174 71),(R Z6763 u4 4),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2584 u58 58),Z3782,(R (R (R Z5019 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R Z5190 u84 84),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1598,(R Z7064 u108 108),Z1598,Z1598⟩,Z2830,(R Z4168 u84 84)⟩,⟨⟨(R Z540 u76 76),(R (R (R Z5665 u100 100) u106 106) u112 112),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u102 Z1963 102),(R Z7491 u28 28),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u57 Z3031 57),Z4698⟩,⟨⟨Z926,(R (R Z5818 u109 109) u112 112),Z926,Z926⟩,⟨Z2255,Z7825,Z2255,Z2255⟩,Z3521,(R (R (R (R Z4927 u14 14) u22 22) u78 78) u106 106)⟩,⟨⟨(R Z1233 u84 84),(R Z6806 u4 4),(R Z1233 u84 84),(R Z1233 u84 84)⟩,Z2635,Z3835,(R (R (R Z5035 u14 14) u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5055 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1374,(R (R Z6843 u4 4) u28 28),Z1374,Z1374⟩,Z2670,(R Z3895 u76 76)⟩,⟨⟨(R u71 Z332 71),(R Z5302 u22 22),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1704 65),Z7151,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2869,(R Z4458 u32 32)⟩,⟨⟨(R u7 Z722 7),(R Z5699 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u71 Z2019 71),(R Z7595 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z4747 u14 14) u76 76) u78 78)⟩,⟨⟨(R u93 Z1064 93),Z5866,(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R (R (R Z2448 u107 107) u109 109) u112 112),Z3651,(R (R (R (R Z4979 u14 14) u32 32) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5128 u84 84) u100 100) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1484 93),(R Z6867 u4 4),(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2686,(R (R (R Z4071 u14 14) u32 32) u78 78)⟩,⟨⟨(R u71 Z368 71),Z5507,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1814 u100 100),Z7206,(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2911,(R Z4583 u106 106)⟩,⟨⟨(R (R (R Z806 u76 76) u78 78) u112 112),(R (R Z5770 u106 106) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112),(R (R (R Z806 u76 76) u78 78) u112 112)⟩,⟨(R u57 Z2089 57),(R (R Z7737 u28 28) u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3319,(R (R (R Z4859 u76 76) u106 106) u107 107)⟩,⟨⟨(R u7 Z1145 7),(R Z6750 u4 4),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u57 Z2525 57),Z3738,(R (R (R Z4997 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z5165 u84 84) u109 109) u112 112),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1583 93),Z6919,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R Z2745 u61 61),(R (R Z4119 u14 14) u78 78)⟩,⟨⟨(R u26 Z450 26),(R (R Z5627 u32 32) u109 109),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1893 u38 38),(R Z7413 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z2957 121),(R Z4643 u109 109)⟩,⟨⟨Z864,(R (R Z5797 u107 107) u112 112),Z864,Z864⟩,⟨Z2243,(R (R Z7765 u28 28) u108 108),Z2243,Z2243⟩,Z3390,(R (R (R (R Z4911 u14 14) u78 78) u84 84) u106 106)⟩,⟨⟨(R (R Z1203 u22 22) u32 32),(R (R Z6783 u4 4) u28 28),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,Z2602,Z3801,(R (R (R Z5023 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z5220 u22 22),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1649,Z7081,Z1649,Z1649⟩,Z2848,(R Z4248 u22 22)⟩,⟨⟨(R Z545 u107 107),(R (R Z5669 u100 100) u106 106),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u7 Z1981 7),(R (R Z7527 u28 28) u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z3045 121),Z4716⟩,⟨⟨Z958,(R Z5829 u109 109),Z958,Z958⟩,⟨Z2259,(R Z7844 u108 108),Z2259,Z2259⟩,Z3564,(R (R (R Z4931 u14 14) u22 22) u78 78)⟩,⟨⟨(R u121 (R u93 Z1274 93) 121),(R Z6811 u4 4),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2646,Z3858,(R (R (R Z5039 u14 14) u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5044 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u30 (R u26 Z1305 26) 30),(R Z6816 u4 4),(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,Z2657,Z3863⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5268 u22 22) u106 106) u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1658 u94 94) u128 128),Z7094,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2853,(R Z4338 u109 109)⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R (R Z5684 u100 100) u109 109),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u7 Z1992 7),Z7558,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z3059 121),(R (R (R (R Z4733 u14 14) u76 76) u78 78) u84 84)⟩,⟨⟨(R Z968 u84 84),(R Z5842 u112 112),(R Z968 u84 84),(R Z968 u84 84)⟩,(R (R Z2316 u46 46) u61 61),Z3575,(R (R (R Z4936 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5066 u22 22) u84 84) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1389,(R Z6851 u4 4),Z1389,Z1389⟩,Z2675,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u7 Z338 7),(R (R Z5474 u107 107) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1726,Z7165,Z1726,Z1726⟩,Z2876,(R (R Z4487 u100 100) u112 112)⟩,⟨⟨(R u71 Z740 71),(R Z5705 u100 100),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z2035,(R Z7628 u108 108),Z2035,Z2035⟩,(R (R Z3234 u61 61) u64 64),(R (R Z4763 u76 76) u84 84)⟩,⟨⟨Z1108,(R (R Z6727 u4 4) u108 108),Z1108,Z1108⟩,Z2459,Z3691,(R (R (R Z4985 u14 14) u32 32) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5135 u84 84) u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z6877 u4 4),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,(R Z2714 u84 84),(R (R (R Z4089 u14 14) u78 78) u109 109)⟩,⟨⟨(R u1 Z398 1),(R (R Z5594 u32 32) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1820,Z7240,Z1820,Z1820⟩,(R (R Z2928 u118 118) u128 128),(R Z4598 u107 107)⟩,⟨⟨(R u1 Z814 1),(R Z5779 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7746 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3337,(R (R (R Z4868 u76 76) u107 107) u109 109)⟩,⟨⟨(R u71 Z1161 71),(R Z6756 u4 4),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2544 121),Z3760,(R (R (R (R Z5012 u14 14) u78 78) u106 106) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5180 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1589,Z6931,Z1589,Z1589⟩,(R (R Z2767 u118 118) u125 125),(R (R Z4138 u32 32) u84 84)⟩,⟨⟨(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106),(R Z5644 u32 32),(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z492 u76 76) u78 78) u90 90) u106 106)⟩,⟨(R u102 Z1951 102),(R Z7440 u108 108),(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z3018,(R Z4667 u112 112)⟩,⟨⟨Z897,(R Z5802 u107 107),Z897,Z897⟩,⟨Z2248,Z7801,Z2248,Z2248⟩,Z3437,(R (R (R Z4916 u14 14) u78 78) u84 84)⟩,⟨⟨Z1222,(R Z6795 u4 4),Z1222,Z1222⟩,Z2613,Z3821,(R (R (R Z5028 u14 14) u78 78) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5048 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1363 u28 28),(R (R Z6829 u4 4) u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2663,Z3875⟩,⟨⟨(R u71 Z325 71),(R (R Z5273 u22 22) u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1692 65),Z7106,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2857,Z4350⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z5692 u100 100) u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u7 Z1997 7),(R Z7588 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R (R Z4739 u14 14) u76 76) u78 78) u100 100)⟩,⟨⟨Z977,(R Z5852 u112 112),Z977,Z977⟩,Z2402,Z3613,(R (R (R Z4957 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5072 u22 22) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1393,(R Z6858 u4 4),Z1393,Z1393⟩,Z2679,(R (R Z4022 u76 76) u112 112)⟩,⟨⟨(R u71 Z361 71),(R Z5486 u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u102 Z1757 102),(R Z7169 u108 108),(R u102 Z1757 102),(R u102 Z1757 102)⟩,Z2885,(R Z4506 u100 100)⟩,⟨⟨(R u71 Z748 71),(R (R Z5757 u106 106) u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z2052 u38 38),(R Z7694 u28 28),(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3257,(R (R Z4778 u22 22) u76 76)⟩,⟨⟨(R (R Z1127 u94 94) u118 118),(R Z6737 u4 4),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2475 u46 46) u64 64),Z3710,(R (R (R Z4989 u14 14) u32 32) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1553,(R Z6881 u4 4),Z1553,Z1553⟩,(R (R Z2718 u84 84) u100 100),(R (R (R Z4096 u14 14) u78 78) u112 112)⟩,⟨⟨(R u65 Z422 65),(R (R Z5615 u32 32) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1826,(R (R Z7253 u28 28) u108 108),Z1826,Z1826⟩,(R u57 Z2940 57),(R Z4610 u107 107)⟩,⟨⟨(R u65 Z843 65),(R Z5785 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2194,(R Z7751 u28 28),Z2194,Z2194⟩,Z3373,(R (R (R Z4876 u76 76) u109 109) u112 112)⟩,⟨⟨(R u71 Z1169 71),(R (R Z6760 u4 4) u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2560,Z3776,(R (R (R Z5016 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5185 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1594 93),(R Z6999 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,Z2825,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z514,(R Z5651 u32 32),Z514,Z514⟩,⟨(R u102 Z1957 102),(R Z7464 u108 108),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u57 Z3022 57),Z4676⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5810 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2252,(R Z7812 u108 108),Z2252,Z2252⟩,Z3500,(R (R (R Z4922 u14 14) u22 22) u78 78)⟩,⟨⟨(R Z1229 u84 84),(R (R Z6802 u4 4) u108 108),(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2629,Z3827,(R (R (R Z5032 u14 14) u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5052 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1370,(R Z6837 u4 4),Z1370,Z1370⟩,Z2667,Z3883⟩,⟨⟨(R u71 Z329 71),(R (R Z5280 u22 22) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1700 65),Z7143,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2862,(R (R Z4434 u32 32) u107 107)⟩,⟨⟨(R u7 Z713 7),(R Z5696 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u71 Z2013 71),(R Z7592 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R (R Z4744 u14 14) u76 76) u78 78) u112 112)⟩,⟨⟨(R u93 Z1051 93),Z5859,(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2411,Z3644,(R (R Z4962 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5121 u32 32) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6864 u4 4),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2683,(R Z4043 u76 76)⟩,⟨⟨(R u71 Z365 71),Z5501,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1787,Z7189,Z1787,Z1787⟩,(R (R Z2900 u54 54) u64 64),(R (R Z4563 u106 106) u112 112)⟩,⟨⟨Z765,(R (R Z5765 u106 106) u109 109),Z765,Z765⟩,⟨(R (R Z2081 u100 100) u112 112),(R Z7728 u108 108),(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,(R (R Z3261 u125 125) u128 128),(R (R Z4843 u76 76) u100 100)⟩,⟨⟨(R u7 Z1137 7),(R Z6746 u4 4),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2509 57),Z3733,(R (R (R (R Z4994 u14 14) u78 78) u100 100) u109 109)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R (R Z5158 u84 84) u107 107) u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u93 Z1580 93),(R Z6897 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4107 u14 14) u78 78)⟩,⟨⟨(R u65 Z430 65),(R (R Z5623 u32 32) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1835,Z7402,Z1835,Z1835⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4618 u107 107)⟩,⟨⟨(R u65 Z851 65),(R (R Z5791 u107 107) u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2207,(R Z7761 u28 28),Z2207,Z2207⟩,Z3385,(R (R (R Z4906 u14 14) u78 78) u84 84)⟩,⟨⟨(R u71 Z1175 71),(R Z6766 u4 4),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2589,Z3783,(R (R (R Z5020 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5212 u22 22) u106 106),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1604,Z7067,Z1604,Z1604⟩,Z2833,(R Z4172 u84 84)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z5666 u100 100) u106 106),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u110 (R u102 Z1965 102) 110),(R Z7497 u108 108),(R u110 (R u102 Z1965 102) 110),(R u110 (R u102 Z1965 102) 110)⟩,(R u57 Z3032 57),Z4700⟩,⟨⟨Z928,(R (R Z5821 u109 109) u112 112),Z928,Z928⟩,⟨Z2256,(R Z7827 u108 108),Z2256,Z2256⟩,Z3524,(R (R (R (R Z4928 u14 14) u22 22) u78 78) u107 107)⟩,⟨⟨(R Z1234 u84 84),(R Z6807 u4 4),(R Z1234 u84 84),(R Z1234 u84 84)⟩,Z2643,Z3837,(R (R (R Z5036 u14 14) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5056 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1378,(R (R (R Z6844 u4 4) u28 28) u108 108),Z1378,Z1378⟩,Z2671,(R Z3903 u84 84)⟩,⟨⟨(R u71 Z333 71),(R Z5441 u32 32),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1706,(R Z7154 u108 108),Z1706,Z1706⟩,Z2872,(R Z4464 u32 32)⟩,⟨⟨(R u7 Z725 7),(R Z5700 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u71 Z2021 71),(R Z7596 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3211,(R (R (R Z4748 u14 14) u76 76) u78 78)⟩,⟨⟨(R u93 Z1067 93),Z5868,(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R (R (R Z2449 u107 107) u109 109) u112 112),Z3656,(R (R (R (R Z4981 u14 14) u32 32) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5131 u84 84) u100 100) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1485 93),(R Z6868 u4 4),(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2693,(R (R (R Z4072 u14 14) u32 32) u78 78)⟩,⟨⟨(R u71 Z369 71),(R (R (R Z5589 u32 32) u100 100) u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z7212,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,Z2914,(R Z4587 u106 106)⟩,⟨⟨(R (R (R Z807 u76 76) u78 78) u112 112),(R (R Z5771 u106 106) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112),(R (R (R Z807 u76 76) u78 78) u112 112)⟩,⟨(R u57 Z2093 57),(R Z7741 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3321,(R (R (R Z4861 u76 76) u106 106) u112 112)⟩,⟨⟨(R u7 Z1146 7),(R Z6751 u4 4),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2535 121),Z3739,(R (R (R Z4998 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨Z194,(R (R Z5169 u84 84) u109 109),Z194,Z194⟩,⟨Z1584,Z6924,Z1584,Z1584⟩,Z2758,(R (R Z4123 u22 22) u84 84)⟩,⟨⟨(R u26 Z456 26),(R (R Z5631 u32 32) u109 109),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u102 Z1898 102),(R Z7434 u28 28),(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R u121 Z2961 121),(R Z4644 u109 109)⟩,⟨⟨(R u26 Z873 26),(R (R Z5798 u107 107) u112 112),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z2244,(R Z7766 u28 28),Z2244,Z2244⟩,Z3422,(R (R (R (R Z4912 u14 14) u78 78) u84 84) u107 107)⟩,⟨⟨(R Z1207 u32 32),(R (R Z6789 u4 4) u108 108),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R (R Z2607 u118 118) u122 122),Z3803,(R (R (R Z5024 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R (R Z5238 u22 22) u32 32) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1653 u94 94),Z7086,(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2849,(R Z4318 u32 32)⟩,⟨⟨Z547,(R (R (R Z5673 u100 100) u107 107) u112 112),Z547,Z547⟩,⟨(R u7 Z1984 7),Z7541,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z3046 121),Z4719⟩,⟨⟨Z961,(R Z5830 u109 109),Z961,Z961⟩,⟨Z2260,(R Z7845 u108 108),Z2260,Z2260⟩,Z3568,(R (R (R Z4932 u14 14) u22 22) u78 78)⟩,⟨⟨(R u121 Z1276 121),(R Z6812 u4 4),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2647,Z3859,(R (R (R Z5040 u14 14) u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5045 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z6817 u4 4),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,Z2660,Z3864⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5270 u22 22) u106 106) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1663 1),Z7099,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2854,(R Z4342 u112 112)⟩,⟨⟨Z599,(R (R Z5687 u100 100) u112 112),Z599,Z599⟩,⟨(R u7 Z1993 7),Z7560,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3069 u107 107),(R (R (R (R Z4734 u14 14) u22 22) u76 76) u78 78)⟩,⟨⟨Z969,(R Z5844 u112 112),Z969,Z969⟩,(R (R Z2318 u46 46) u61 61),Z3579,(R (R (R Z4953 u14 14) u32 32) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5067 u22 22) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1390,(R (R Z6852 u4 4) u108 108),Z1390,Z1390⟩,Z2676,(R (R Z3998 u32 32) u76 76)⟩,⟨⟨(R u7 Z342 7),(R Z5476 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1727,Z7166,Z1727,Z1727⟩,Z2877,(R Z4494 u100 100)⟩,⟨⟨(R u71 Z742 71),(R Z5706 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2038,(R Z7690 u28 28),Z2038,Z2038⟩,Z3254,(R (R Z4765 u76 76) u84 84)⟩,⟨⟨Z1114,(R Z6731 u4 4),Z1114,Z1114⟩,Z2461,Z3696,(R (R (R Z4986 u14 14) u32 32) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5136 u84 84) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z6878 u4 4) u108 108),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R (R Z2715 u84 84) u100 100),(R (R (R Z4091 u14 14) u78 78) u109 109)⟩,⟨⟨(R u65 Z415 65),(R (R Z5596 u32 32) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1821,Z7241,Z1821,Z1821⟩,(R Z2929 u128 128),(R Z4599 u107 107)⟩,⟨⟨(R u1 Z817 1),(R Z5780 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7747 u28 28),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3339,(R (R (R Z4869 u76 76) u107 107) u112 112)⟩,⟨⟨(R u71 Z1163 71),(R Z6757 u4 4),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2547 121),Z3762,(R (R (R (R Z5013 u14 14) u78 78) u106 106) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5181 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1590 93),Z6935,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2769 u118 118) u125 125),(R (R Z4144 u84 84) u100 100)⟩,⟨⟨Z493,(R Z5645 u32 32),Z493,Z493⟩,⟨(R u110 (R u102 Z1952 102) 110),(R (R Z7449 u28 28) u108 108),(R u110 (R u102 Z1952 102) 110),(R u110 (R u102 Z1952 102) 110)⟩,(R u57 Z3019 57),(R Z4668 u112 112)⟩,⟨⟨Z909,(R Z5806 u107 107),Z909,Z909⟩,⟨Z2249,(R Z7808 u108 108),Z2249,Z2249⟩,Z3441,(R (R (R Z4918 u14 14) u78 78) u84 84)⟩,⟨⟨Z1223,(R (R Z6796 u4 4) u28 28),Z1223,Z1223⟩,Z2619,Z3823,(R (R (R (R Z5029 u14 14) u78 78) u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5049 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1364 u28 28),(R Z6831 u4 4),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2664,Z3880⟩,⟨⟨(R u71 Z326 71),(R (R Z5275 u22 22) u106 106),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1694 65),(R Z7124 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2858,Z4352⟩,⟨⟨Z705,(R Z5693 u100 100),Z705,Z705⟩,⟨(R u71 Z2007 71),(R Z7589 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R (R Z4741 u14 14) u76 76) u78 78) u106 106)⟩,⟨⟨Z983,Z5854,Z983,Z983⟩,Z2404,Z3620,(R (R (R Z4958 u14 14) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5090 u84 84) u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1427,(R (R Z6859 u4 4) u108 108),Z1427,Z1427⟩,Z2680,(R Z4032 u76 76)⟩,⟨⟨(R u71 Z362 71),(R Z5492 u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1762 u100 100) u106 106),Z7170,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,Z2888,(R Z4510 u100 100)⟩,⟨⟨(R u71 Z749 71),(R (R Z5758 u106 106) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z2053 u38 38),(R Z7695 u28 28),(R Z2053 u38 38),(R Z2053 u38 38)⟩,(R (R Z3258 u125 125) u128 128),(R (R (R Z4839 u76 76) u100 100) u106 106)⟩,⟨⟨(R (R Z1128 u94 94) u118 118),(R (R Z6738 u4 4) u28 28),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R (R Z2477 u46 46) u64 64),Z3712,(R (R (R Z4990 u14 14) u32 32) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5151 u84 84) u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1571,(R Z6882 u4 4),Z1571,Z1571⟩,Z2719,(R (R Z4097 u14 14) u78 78)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5618 u32 32) u107 107) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1829,(R Z7254 u28 28),Z1829,Z1829⟩,(R u57 Z2945 57),(R Z4611 u107 107)⟩,⟨⟨(R u65 Z845 65),(R Z5786 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2196,(R Z7752 u28 28),Z2196,Z2196⟩,Z3375,(R (R Z4882 u76 76) u109 109)⟩,⟨⟨(R u71 Z1171 71),(R Z6761 u4 4),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2581 u54 54) u58 58),Z3778,(R (R (R Z5017 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z5186 u84 84),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u93 Z1595 93),Z7035,(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2826,(R (R Z4163 u84 84) u112 112)⟩,⟨⟨Z515,(R Z5652 u32 32),Z515,Z515⟩,⟨(R u110 (R u102 Z1959 102) 110),Z7465,(R u110 (R u102 Z1959 102) 110),(R u110 (R u102 Z1959 102) 110)⟩,(R u57 Z3029 57),Z4691⟩,⟨⟨(R Z915 u90 90),(R Z5816 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z2253,(R Z7813 u108 108),Z2253,Z2253⟩,Z3505,(R (R (R (R Z4924 u14 14) u22 22) u32 32) u78 78)⟩,⟨⟨(R Z1230 u84 84),(R Z6804 u4 4),(R Z1230 u84 84),(R Z1230 u84 84)⟩,Z2632,Z3829,(R (R (R Z5033 u14 14) u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5053 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1372,(R (R Z6840 u4 4) u28 28),Z1372,Z1372⟩,Z2668,Z3884⟩,⟨⟨(R u71 Z330 71),(R (R Z5287 u22 22) u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1701 65),Z7144,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2863,(R (R Z4442 u32 32) u112 112)⟩,⟨⟨(R u7 Z716 7),(R Z5697 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u71 Z2016 71),(R (R Z7593 u28 28) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3119 u122 122) u128 128),(R (R (R Z4745 u14 14) u76 76) u78 78)⟩,⟨⟨(R u93 Z1054 93),Z5860,(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2413,Z3645,(R (R Z4964 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5125 u32 32) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z6865 u4 4) u108 108),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2684,(R (R (R Z4056 u14 14) u22 22) u78 78)⟩,⟨⟨(R u71 Z366 71),Z5502,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1788,Z7195,Z1788,Z1788⟩,(R (R Z2904 u54 54) u64 64),(R Z4578 u106 106)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R Z5766 u106 106) u109 109),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z2083,(R Z7729 u108 108),Z2083,Z2083⟩,(R Z3263 u125 125),(R (R Z4844 u76 76) u100 100)⟩,⟨⟨(R u7 Z1139 7),(R Z6747 u4 4),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2512 57),Z3735,(R (R (R (R Z4995 u14 14) u78 78) u100 100) u112 112)⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),(R (R Z5160 u84 84) u107 107),(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1581 93),Z6906,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R (R Z2743 u54 54) u61 61),(R (R Z4116 u14 14) u78 78)⟩,⟨⟨(R u65 Z431 65),(R (R Z5624 u32 32) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1844 u4 4),Z7403,(R Z1844 u4 4),(R Z1844 u4 4)⟩,(R u121 Z2955 121),(R Z4630 u109 109)⟩,⟨⟨(R u65 Z853 65),(R (R Z5794 u107 107) u109 109),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2210,(R (R Z7763 u28 28) u108 108),Z2210,Z2210⟩,Z3386,(R (R (R (R Z4908 u14 14) u32 32) u78 78) u84 84)⟩,⟨⟨Z1182,(R Z6772 u4 4),Z1182,Z1182⟩,Z2590,Z3787,(R (R (R (R Z5021 u14 14) u78 78) u107 107) u109 109)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z5213 u22 22) u107 107),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1637,Z7077,Z1637,Z1637⟩,Z2834,(R Z4180 u84 84)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5667 u100 100) u106 106),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u110 (R u102 Z1968 102) 110),Z7498,(R u110 (R u102 Z1968 102) 110),(R u110 (R u102 Z1968 102) 110)⟩,(R u57 Z3033 57),Z4702⟩,⟨⟨Z938,(R Z5825 u109 109),Z938,Z938⟩,⟨Z2257,(R Z7828 u108 108),Z2257,Z2257⟩,Z3545,(R (R (R (R Z4929 u14 14) u22 22) u78 78) u109 109)⟩,⟨⟨Z1235,(R (R Z6808 u4 4) u28 28),Z1235,Z1235⟩,Z2644,Z3840,(R (R (R Z5037 u14 14) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R Z5061 u22 22) u84 84) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1379,(R (R Z6846 u4 4) u28 28),Z1379,Z1379⟩,Z2672,Z3955⟩,⟨⟨Z334,(R Z5442 u32 32),Z334,Z334⟩,⟨Z1712,Z7157,Z1712,Z1712⟩,Z2873,(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u71 Z733 71),(R Z5701 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2022 71),(R Z7608 u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3231,(R (R (R Z4749 u14 14) u76 76) u78 78)⟩,⟨⟨Z1072,Z5869,Z1072,Z1072⟩,(R (R (R Z2450 u107 107) u109 109) u112 112),Z3663,(R (R (R (R Z4982 u14 14) u32 32) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5132 u84 84) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1487 93),(R (R Z6870 u4 4) u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,Z2694,(R (R (R Z4083 u14 14) u78 78) u106 106)⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5591 u32 32) u100 100) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1816 u100 100) u107 107),Z7214,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,Z2923,(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R Z5772 u106 106) u112 112),(R (R Z808 u78 78) u112 112),(R (R Z808 u78 78) u112 112)⟩,⟨(R u57 Z2095 57),(R Z7743 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3326,(R (R Z4862 u76 76) u106 106)⟩,⟨⟨(R u7 Z1148 7),(R Z6752 u4 4),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2538 121),Z3752,(R (R (R Z4999 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5170 u84 84) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1585,Z6925,Z1585,Z1585⟩,Z2761,(R (R Z4124 u22 22) u84 84)⟩,⟨⟨(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106),(R (R Z5633 u32 32) u112 112),(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106),(R (R (R (R Z489 u76 76) u78 78) u90 90) u106 106)⟩,⟨(R u102 Z1900 102),Z7436,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u121 Z2962 121),(R Z4646 u109 109)⟩,⟨⟨(R u26 Z878 26),(R (R Z5799 u107 107) u112 112),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨Z2245,(R Z7768 u28 28),Z2245,Z2245⟩,Z3424,(R (R (R (R Z4913 u14 14) u78 78) u84 84) u109 109)⟩,⟨⟨Z1210,(R Z6790 u4 4),Z1210,Z1210⟩,(R (R Z2608 u118 118) u122 122),Z3805,(R (R (R Z5025 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R Z5245 u22 22) u32 32),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z7091 u108 108),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,Z2850,(R Z4322 u100 100)⟩,⟨⟨Z550,(R (R Z5675 u100 100) u107 107),Z550,Z550⟩,⟨(R u7 Z1986 7),Z7543,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z3048 121),Z4722⟩,⟨⟨(R Z964 u84 84),(R Z5831 u109 109),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2261,Z7847,Z2261,Z2261⟩,Z3569,(R (R (R Z4933 u14 14) u22 22) u78 78)⟩,⟨⟨(R u121 Z1277 121),(R Z6813 u4 4),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2648,Z3860,(R (R (R Z5041 u14 14) u78 78) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5046 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1341,(R Z6822 u4 4),Z1341,Z1341⟩,Z2661,Z3866⟩,⟨⟨(R u71 Z322 71),(R (R Z5271 u22 22) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u1 Z1672 1),Z7102,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2855,Z4346⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R Z5689 u100 100) u112 112),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u7 Z1995 7),Z7565,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3071,(R (R (R Z4736 u14 14) u76 76) u78 78)⟩,⟨⟨Z971,(R Z5845 u112 112),Z971,Z971⟩,(R (R Z2320 u46 46) u61 61),Z3611,(R (R (R Z4954 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z5068 u22 22) u84 84),Z35,Z35⟩,⟨Z1391,(R Z6853 u4 4),Z1391,Z1391⟩,Z2677,(R (R Z4002 u76 76) u100 100)⟩,⟨⟨(R u7 Z343 7),(R Z5479 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1734 u38 38),(R Z7167 u108 108),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2878,(R Z4496 u100 100)⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5753 u106 106) u107 107) u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2047,(R Z7692 u28 28),Z2047,Z2047⟩,Z3255,(R (R (R Z4771 u22 22) u32 32) u76 76)⟩,⟨⟨(R (R Z1124 u94 94) u118 118),(R Z6733 u4 4),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2463,Z3707,(R (R (R Z4987 u14 14) u32 32) u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5137 u84 84) u100 100),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z6879 u4 4) u108 108),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,(R (R Z2716 u84 84) u100 100),(R (R (R Z4092 u14 14) u78 78) u109 109)⟩,⟨⟨(R u65 Z418 65),(R (R Z5597 u32 32) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1823,Z7243,Z1823,Z1823⟩,(R (R Z2930 u118 118) u128 128),(R Z4602 u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z5782 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z7749 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3341,(R (R Z4871 u76 76) u107 107)⟩,⟨⟨(R u71 Z1165 71),(R Z6758 u4 4),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2550 121),Z3763,(R (R (R (R Z5014 u14 14) u78 78) u106 106) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5182 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1591 93),Z6958,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R (R Z2770 u118 118) u125 125),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z500,(R Z5646 u32 32),Z500,Z500⟩,⟨(R u102 Z1954 102),(R Z7451 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u57 Z3020 57),(R Z4670 u112 112)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5808 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2250,Z7809,Z2250,Z2250⟩,Z3445,(R (R (R Z4919 u14 14) u78 78) u84 84)⟩,⟨⟨Z1224,(R Z6799 u4 4),Z1224,Z1224⟩,Z2620,Z3824,(R (R (R Z5030 u14 14) u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5050 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1365 u28 28),(R Z6832 u4 4),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2665,Z3881⟩,⟨⟨(R u71 Z327 71),(R (R Z5276 u22 22) u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u65 Z1695 65),Z7127,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2859,Z4358⟩,⟨⟨(R u7 Z707 7),(R Z5694 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u71 Z2010 71),(R Z7590 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R (R Z4742 u14 14) u76 76) u78 78) u107 107)⟩,⟨⟨Z1023,Z5855,Z1023,Z1023⟩,Z2407,Z3633,(R (R (R Z4959 u14 14) u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5099 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6861 u4 4),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2681,(R Z4039 u76 76)⟩,⟨⟨(R u71 Z363 71),(R Z5493 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1770,Z7171,Z1770,Z1770⟩,Z2897,(R Z4511 u100 100)⟩,⟨⟨(R u71 Z751 71),(R (R Z5759 u106 106) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u102 Z2059 102),Z7711,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R (R Z3259 u125 125) u128 128),(R (R (R Z4840 u76 76) u100 100) u107 107)⟩,⟨⟨(R u7 Z1132 7),(R Z6741 u4 4),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2479 u64 64),Z3713,(R (R (R (R Z4992 u14 14) u78 78) u100 100) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5152 u84 84) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z6883 u4 4),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,Z2735,(R (R Z4103 u14 14) u78 78)⟩,⟨⟨(R u65 Z427 65),(R (R Z5619 u32 32) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1830,(R Z7283 u108 108),Z1830,Z1830⟩,(R u57 Z2946 57),(R Z4614 u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z5787 u106 106),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2198,(R Z7753 u28 28),Z2198,Z2198⟩,Z3380,(R (R Z4888 u76 76) u112 112)⟩,⟨⟨(R u71 Z1172 71),(R Z6762 u4 4),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2582 u54 54) u58 58),Z3780,(R (R (R Z5018 u14 14) u78 78) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z271 u14 14) u22 22) u38 38),(R Z5189 u84 84),(R (R (R Z271 u14 14) u22 22) u38 38),(R (R (R Z271 u14 14) u22 22) u38 38)⟩,⟨Z1597,(R Z7049 u108 108),Z1597,Z1597⟩,Z2827,(R Z4167 u84 84)⟩,⟨⟨Z531,(R (R (R Z5663 u100 100) u106 106) u107 107),Z531,Z531⟩,⟨(R u110 (R u102 Z1961 102) 110),(R Z7470 u108 108),(R u110 (R u102 Z1961 102) 110),(R u110 (R u102 Z1961 102) 110)⟩,(R u57 Z3030 57),Z4696⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5817 u109 109) u112 112),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z2254,(R Z7823 u108 108),Z2254,Z2254⟩,Z3519,(R (R (R (R Z4925 u14 14) u22 22) u78 78) u100 100)⟩,⟨⟨(R Z1231 u84 84),(R Z6805 u4 4),(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2634,Z3830,(R (R (R Z5034 u14 14) u78 78) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5054 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1373,(R (R Z6841 u4 4) u28 28),Z1373,Z1373⟩,Z2669,Z3885⟩,⟨⟨(R u71 Z331 71),(R (R Z5293 u22 22) u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1703 65),(R Z7148 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2864,(R Z4450 u32 32)⟩,⟨⟨(R u7 Z720 7),(R Z5698 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u71 Z2018 71),(R Z7594 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z4746 u14 14) u76 76) u78 78)⟩,⟨⟨(R u93 Z1058 93),Z5864,(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2427,Z3649,(R (R Z4965 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5126 u32 32) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6866 u4 4),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2685,(R (R Z4062 u14 14) u78 78)⟩,⟨⟨(R u71 Z367 71),Z5505,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z7198 u108 108),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,Z2910,(R Z4579 u106 106)⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R (R Z5769 u106 106) u112 112),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u57 Z2086 57),(R Z7733 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3317,(R (R Z4846 u76 76) u100 100)⟩,⟨⟨(R u7 Z1141 7),(R Z6749 u4 4),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2518 57),Z3737,(R (R (R Z4996 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),(R (R Z5163 u84 84) u107 107),(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨(R u93 Z1582 93),Z6917,(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4117 u14 14) u78 78)⟩,⟨⟨Z436,(R (R (R Z5625 u32 32) u109 109) u112 112),Z436,Z436⟩,⟨Z1871,Z7410,Z1871,Z1871⟩,(R u121 Z2956 121),(R Z4639 u109 109)⟩,⟨⟨(R u65 Z856 65),(R (R Z5796 u107 107) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2213,(R (R Z7764 u28 28) u108 108),Z2213,Z2213⟩,Z3388,(R (R (R (R Z4909 u14 14) u78 78) u84 84) u100 100)⟩,⟨⟨Z1189,(R Z6780 u4 4),Z1189,Z1189⟩,Z2596,Z3789,(R (R (R (R Z5022 u14 14) u78 78) u107 107) u112 112)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5215 u22 22) u112 112),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1638,Z7079,Z1638,Z1638⟩,Z2836,(R Z4187 u84 84)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5668 u100 100) u106 106),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R u102 Z1973 102) u118 118),Z7515,(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,(R u57 Z3034 57),Z4704⟩,⟨⟨Z940,(R Z5827 u109 109),Z940,Z940⟩,⟨Z2258,(R Z7829 u108 108),Z2258,Z2258⟩,Z3563,(R (R (R (R Z4930 u14 14) u22 22) u78 78) u112 112)⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),(R Z6810 u4 4),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2645,Z3854,(R (R (R Z5038 u14 14) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5063 u22 22) u84 84) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1386,(R (R Z6847 u4 4) u28 28),Z1386,Z1386⟩,Z2673,(R (R (R Z3974 u14 14) u76 76) u78 78)⟩,⟨⟨(R u7 Z336 7),(R Z5451 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1714,(R Z7163 u108 108),Z1714,Z1714⟩,Z2874,(R (R Z4483 u100 100) u109 109)⟩,⟨⟨(R u71 Z736 71),(R Z5702 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2023 71),(R Z7614 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z4750 u14 14) u76 76) u78 78)⟩,⟨⟨Z1103,Z5871,Z1103,Z1103⟩,(R (R Z2451 u109 109) u112 112),Z3665,(R (R (R (R Z4983 u14 14) u32 32) u78 78) u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5133 u84 84) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1490 93),(R (R Z6874 u4 4) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2697,(R (R (R Z4084 u14 14) u78 78) u106 106)⟩,⟨⟨Z386,(R (R Z5592 u32 32) u100 100),Z386,Z386⟩,⟨(R Z1817 u107 107),(R Z7217 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R Z2925 u118 118) u128 128),(R (R Z4594 u107 107) u112 112)⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R (R Z5773 u106 106) u112 112),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R Z7744 u28 28) u108 108),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,Z3328,(R (R Z4866 u76 76) u106 106)⟩,⟨⟨(R u7 Z1149 7),(R Z6753 u4 4),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2541 121),Z3756,(R (R (R Z5000 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5176 u84 84) u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1586,Z6927,Z1586,Z1586⟩,Z2764,(R Z4130 u84 84)⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R Z5636 u32 32) u112 112),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u102 Z1903 102),Z7437,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u121 Z2963 121),(R Z4650 u112 112)⟩,⟨⟨(R u26 Z879 26),(R (R Z5800 u107 107) u112 112),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2246,Z7798,Z2246,Z2246⟩,Z3425,(R (R (R (R Z4914 u14 14) u78 78) u84 84) u112 112)⟩,⟨⟨Z1212,(R Z6791 u4 4),Z1212,Z1212⟩,(R (R Z2611 u118 118) u122 122),Z3806,(R (R (R Z5026 u14 14) u78 78) u107 107)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z5248 u22 22) u100 100) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1655 u94 94) u128 128),Z7092,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2851,(R Z4334 u107 107)⟩,⟨⟨Z553,(R (R Z5676 u100 100) u107 107),Z553,Z553⟩,⟨(R u7 Z1987 7),(R Z7548 u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z3055 121),Z4727⟩,⟨⟨(R Z966 u84 84),(R Z5837 u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2262,(R Z7851 u108 108),Z2262,Z2262⟩,Z3570,(R (R (R Z4934 u14 14) u22 22) u78 78)⟩,⟨⟨(R u121 (R u93 Z1279 93) 121),(R (R Z6814 u4 4) u108 108),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2652,Z3861,(R (R Z5042 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17072 ok17072)
