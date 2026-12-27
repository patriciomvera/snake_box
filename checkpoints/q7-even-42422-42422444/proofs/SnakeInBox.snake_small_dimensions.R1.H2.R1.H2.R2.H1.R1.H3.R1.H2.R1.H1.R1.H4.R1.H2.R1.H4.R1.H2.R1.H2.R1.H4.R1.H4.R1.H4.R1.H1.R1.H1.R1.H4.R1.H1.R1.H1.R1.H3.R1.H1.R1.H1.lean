import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s35293 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391821) (lf 16845881406) (lf 90117)) (node (lf 87045020344130017658339344) (lf 8855392002071987912728) (lf 7453277329477995986980) (lf 87045020344130017658339344)) (node (lf 55530505183301) (lf 9371810779537410097204) (lf 55530505183301) (lf 55530505183301)) (node (lf 130307497435301) (lf 1144039658134208584) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 221195) (lf 3408255) (lf 909828288926007304) (lf 221195)) (node (lf 1351817) (lf 9371765730346996776988) (lf 12752191550) (lf 1351817)) (node (lf 1679437) (lf 1053942375476953142) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 1080990361923141718) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161207443) (lf 105557948628999) (lf 675621310113693716) (lf 14161207443)) (node (lf 16174817457) (lf 918833285130780716) (lf 16174817457) (lf 16174817457)) (node (lf 52232775720983) (lf 139646433034298) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798647) (lf 1130494775330652172) (lf 7986798647) (lf 7986798647))) (node (node (lf 119307280507029) (lf 1026904284635430936) (lf 7453376400973216923670) (lf 119307280507029)) (node (lf 9150449853405433594008) (lf 116554004594732) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 53332690034775) (lf 981890277923536960) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 134703730999328) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597575) (lf 3490139) (lf 1103503968053215306) (lf 1597575)) (node (lf 11476983971) (lf 9371954879332323426328) (lf 122056797306916) (lf 11476983971)) (node (lf 1630279) (lf 8486457135990288580660) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 9371927886321861476428) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7526974222789667537028) (lf 1026904287253135384) (lf 8191264170624869285896) (lf 7526974222789667537028)) (node (lf 1053937981793255562) (lf 9371810766343270563868) (lf 972888582535184458) (lf 1053937981793255562)) (node (lf 1062970472097464460) (lf 1026920777310191670) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 9372026984762366017710) (lf 9371981937213971415130) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136283283) (lf 981896878281670732) (lf 7453232284685629177876) (lf 117110136283283)) (node (lf 1387137825643986964) (lf 100061329932332) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769431) (lf 125351037157434) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521802424) (lf 1130496974890811412) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 85232590957989897477251082) (lf 8855247886883911794712) (lf 7453277323980437848090) (lf 85232590957989897477251082)) (node (lf 1564735) (lf 1144034160575987756) (lf 1564735) (lf 1564735)) (node (lf 140202699612319) (lf 9371954901322555981888) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244315) (lf 1103500666968145956) (lf 3244315) (lf 3244315)))) (node (node (node (lf 2483200005) (lf 3424615) (lf 6124994647185017716744) (lf 2483200005)) (node (lf 15369412773) (lf 954848888547016732) (lf 122056931524646) (lf 15369412773)) (node (lf 126457193447558) (lf 9150593965840568942644) (lf 126457193447558) (lf 126457193447558)) (node (lf 58830516477995) (lf 8634085149367948017748) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1433739) (lf 3892674571) (lf 7969687071156861091852) (lf 1433739)) (node (lf 4228259887) (lf 9371864809538799108124) (lf 7969903271426765963326) (lf 4228259887)) (node (lf 1071978770998051014) (lf 9150611981338590085174) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 811091) (lf 9150639028225121796196) (lf 811091) (lf 811091))) (node (node (lf 7822230220957885309060) (lf 1026943869403299936) (lf 8781559987581718446100) (lf 7822230220957885309060)) (node (lf 105015777091763) (lf 126450682773548) (lf 105015777091763) (lf 105015777091763)) (node (lf 123709622493337) (lf 1053967664244621370) (lf 123709622493337) (lf 123709622493337)) (node (lf 140204310388927) (lf 138001058545686) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214830101) (lf 1026904284635545624) (lf 11006148640) (lf 2214830101)) (node (lf 1144019871287656606) (lf 819754092120686644) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15101313244) (lf 1117004865827602504) (lf 15101313244) (lf 15101313244)) (node (lf 3244331) (lf 138001058709546) (lf 3244331) (lf 3244331)))) (node (node (node (lf 581639) (lf 3424627) (lf 7231862342004387381256) (lf 581639)) (node (lf 8486322024707295297670) (lf 8633886960198017777692) (lf 909828291610361904) (lf 8486322024707295297670)) (node (lf 99740291179273090748661770) (lf 864791188845625398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726093) (lf 1026940568519524438) (lf 15906726093) (lf 15906726093))) (node (node (lf 9731940489) (lf 98959939239947) (lf 891813890684928012) (lf 9731940489)) (node (lf 16040452263) (lf 8412724189696705167388) (lf 130856380121176) (lf 16040452263)) (node (lf 1531272257522515988) (lf 1026926274868150330) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1859763) (lf 1130496974085505032) (lf 1859763) (lf 1859763))) (node (node (lf 819742003801809030) (lf 702645109585575960) (lf 91269531746326) (lf 819742003801809030)) (node (lf 12953526455) (lf 112155286896684) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 1026926274868215872) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 138001058578458) (lf 3326211) (lf 3326211))) (node (node (lf 6375596059) (lf 981868287690866712) (lf 122058139484192) (lf 6375596059)) (node (lf 5033730115) (lf 98961818337332) (lf 5033730115) (lf 5033730115)) (node (lf 15504007363) (lf 136347495612488) (lf 15504007363) (lf 15504007363)) (node (lf 3277119) (lf 1130525564072607792) (lf 3277119) (lf 3277119))))) (node (node (node (node (lf 286731) (lf 3391829) (lf 16443277380) (lf 286731)) (node (lf 87046201075363972919787536) (lf 1008889885857857560) (lf 12349374500) (lf 87046201075363972919787536)) (node (lf 97926090784102505085681668) (lf 981883680853655604) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 56631493189671) (lf 1080992560946430024) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1269899) (lf 83571943604235) (lf 1071957875511640072) (lf 1269899)) (node (lf 1515657) (lf 85767678803996) (lf 891820490707484740) (lf 1515657)) (node (lf 182524098199564) (lf 918834385313693750) (lf 182524098199564) (lf 182524098199564)) (node (lf 132507192090855) (lf 1144042956669141078) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 46730922074131) (lf 918839882200645643) (lf 7969669061156398088212) (lf 46730922074131)) (node (lf 3959857203) (lf 1008905279020367916) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1008918473160097850) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130743) (lf 1130507969470382092) (lf 16712130743) (lf 16712130743))) (node (node (lf 119307280490633) (lf 1116976278525018136) (lf 8191264178321450680342) (lf 119307280490633)) (node (lf 34638576050203) (lf 1053958868151468076) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701911) (lf 1053947873035206720) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293455) (lf 138003608223776) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1335443) (lf 3408225) (lf 16846094424) (lf 1335443)) (node (lf 15235113123) (lf 8634112137980363456536) (lf 909828290939273254) (lf 15235113123)) (node (lf 56630151028807) (lf 9371900851529957670964) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892581) (lf 8634112166567665778764) (lf 1892581) (lf 1892581))) (node (node (lf 253969) (lf 1080947482781679640) (lf 8191327221019652587528) (lf 253969)) (node (lf 26941055131685) (lf 1008892084880998428) (lf 14899675230) (lf 26941055131685)) (node (lf 5302214727) (lf 1144014369366655030) (lf 5302214727) (lf 5302214727)) (node (lf 9372022478413690945710) (lf 9150666044325327929434) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 99516071190661) (lf 116557292945492) (lf 96766955749396) (lf 99516071190661)) (node (lf 1098979476296319140) (lf 1035927976698888236) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882073) (lf 139646433148986) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056429) (lf 1130512368053829652) (lf 2056429) (lf 2056429))) (node (node (lf 711654513434574986) (lf 819738699897421848) (lf 909828290133966874) (lf 711654513434574986)) (node (lf 69823216705591) (lf 1144037459110920236) (lf 69823216705591) (lf 69823216705591)) (node (lf 9371954918371161129118) (lf 8634112159970596012096) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211553) (lf 1130500274633703462) (lf 3211553) (lf 3211553)))) (node (node (node (lf 11074084997) (lf 3441003) (lf 82472499068936) (lf 11074084997)) (node (lf 1368103) (lf 1053928081825562652) (lf 909828291207708714) (lf 1368103)) (node (lf 40136939708425) (lf 9372062981116543303732) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407546245347) (lf 8855464092651374805076) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1695879) (lf 9060401196) (lf 972854491231813644) (lf 1695879)) (node (lf 7449468971) (lf 8486457122796149047324) (lf 8781623061066245931070) (lf 7449468971)) (node (lf 5704933443) (lf 9371981917422762115126) (lf 5704933443) (lf 5704933443)) (node (lf 2023669) (lf 9372063008604333998182) (lf 2023669) (lf 2023669))) (node (node (lf 30238650343447) (lf 1117015862219309152) (lf 828747003898052630) (lf 30238650343447)) (node (lf 105015642742935) (lf 139646432919596) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866671256) (lf 1053968763756265530) (lf 123159866671256) (lf 123159866671256)) (node (lf 1148555360443678910) (lf 1130512368188047382) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 86321998758028) (lf 1143997876692008984) (lf 11140382752) (lf 86321998758028)) (node (lf 1581121) (lf 7822239241346715402292) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 1026937269984591944) (lf 6913040483) (lf 6913040483)) (node (lf 3211569) (lf 1130514568553513002) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1630343) (lf 3375481) (lf 828753600028393480) (lf 1630343)) (node (lf 1368229) (lf 819740897981153308) (lf 7453340386469849055280) (lf 1368229)) (node (lf 120410282221763) (lf 8412580088802280210486) (lf 120410282221763) (lf 120410282221763)) (node (lf 1080994218402152652) (lf 1117012562409111638) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1204243) (lf 1116991672695062580) (lf 999900281742016524) (lf 1204243)) (node (lf 35737416622125) (lf 8855464061865049227292) (lf 35737416622125) (lf 35737416622125)) (node (lf 119311307530389) (lf 1116998268757737530) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007269) (lf 1130512367248523272) (lf 2007269) (lf 2007269))) (node (node (lf 13745439023113) (lf 8412417942723020161048) (lf 96767089967126) (lf 13745439023113)) (node (lf 16711622839) (lf 123151745351724) (lf 16711622839) (lf 16711622839)) (node (lf 9224362949183415074970) (lf 1116998268757803072) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3547567) (lf 1130514567479771162) (lf 3547567) (lf 3547567))) (node (node (lf 10671579287) (lf 1080947480969412632) (lf 13153894432) (lf 10671579287)) (node (lf 14161584323) (lf 1035926877187293236) (lf 14161584323) (lf 14161584323)) (node (lf 8634112179769926238370) (lf 1053962166686400584) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162439) (lf 138001998348358) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1130514570432561222) (lf 1106053)) (node (lf 2885984291) (lf 1143997876692238360) (lf 7453340379872779288612) (lf 2885984291)) (node (lf 117111747289221) (lf 1144013269854912564) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400238163494748198) (lf 1144050653250650184) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 42334217805837) (lf 702645106632753163) (lf 104462731952136) (lf 42334217805837)) (node (lf 58827831877675) (lf 1035913683047759900) (lf 999906881764573252) (lf 58827831877675)) (node (lf 130305886871749) (lf 954863182332723254) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773485287) (lf 8486511200076538052698) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 46732801155093) (lf 116557292929096) (lf 7969687075554907602964) (lf 46732801155093)) (node (lf 12148170915) (lf 1080962874132037676) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 116554004594746) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1144050661371723958) (lf 1103500665357533196) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 972878684850667668) (lf 810731500642664472) (lf 8191327228716233981974) (lf 972878684850667668)) (node (lf 483373) (lf 123151745466412) (lf 483373) (lf 483373)) (node (lf 69825364451407) (lf 8412697187890150195264) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 1130500274499485732) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1089541) (lf 3514795) (lf 7453115184498247565320) (lf 1089541)) (node (lf 55528894341157) (lf 9150666008041444212760) (lf 7453340380972290916390) (lf 55528894341157)) (node (lf 56630687948871) (lf 1035926877187522612) (lf 56630687948871) (lf 56630687948871)) (node (lf 1974501) (lf 1026937269984608340) (lf 1974501) (lf 1974501))) (node (node (lf 647199) (lf 85771235459100) (lf 81373255860236) (lf 647199)) (node (lf 24741897609229) (lf 1080949679992668188) (lf 1071978769453793374) (lf 24741897609229)) (node (lf 7449731143) (lf 9371927874227233570870) (lf 7449731143) (lf 7449731143)) (node (lf 202317723713584) (lf 9371972933313251541088) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 117108525670533) (lf 119855827861590) (lf 972878684514615316) (lf 117108525670533)) (node (lf 1098979476296204436) (lf 105557411708972) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 66526426865737) (lf 1080983764853276730) (lf 66526426865737) (lf 66526426865737)) (node (lf 1941725) (lf 1130525562193559572) (lf 1941725) (lf 1941725))) (node (node (lf 981871590588432522) (lf 8486322012608304431128) (lf 7453340374375221149722) (lf 981871590588432522)) (node (lf 106115691372719) (lf 1053968763756265516) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690018337) (lf 954875276826345544) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227941) (lf 1130514568285077542) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 3285391) (lf 7453178234893030866952) (lf 13221601413)) (node (lf 10847144907794593103878) (lf 810733698726395932) (lf 1071957877793341482) (lf 10847144907794593103878)) (node (lf 12101460469257547055112) (lf 100061329965110) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 131407411765419) (lf 8855473099850629562452) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 7600842271574581133446) (lf 126450682658827) (lf 7453232280287582666764) (lf 7600842271574581133446)) (node (lf 11879702699) (lf 981870486714236956) (lf 118760409858116) (lf 11879702699)) (node (lf 14698586323) (lf 9372026953419035902006) (lf 14698586323) (lf 14698586323)) (node (lf 2056439) (lf 9372063014101892137072) (lf 2056439) (lf 2056439))) (node (node (lf 84022336846697872777953286) (lf 1053968763756265483) (lf 10066591766) (lf 84022336846697872777953286)) (node (lf 9076653869361651925142) (lf 105558888153132) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1117015867454554264) (lf 1144042956669141050) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3162371) (lf 16845553686) (lf 3162371) (lf 3162371))) (node (node (lf 120956816359564) (lf 8412580072309605793816) (lf 909823886718533664) (lf 120956816359564)) (node (lf 106115691389105) (lf 8486322028001467220020) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181492323) (lf 1117009263874179144) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 1130534359763107882) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9739988966106397196292) (lf 3473785) (lf 7453250292487068925960) (lf 9739988966106397196292)) (node (lf 12416508041) (lf 819740899860201500) (lf 7969876242132420296752) (lf 12416508041)) (node (lf 129206509461699) (lf 9150449851752004452406) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129856929871) (lf 1053965465221333078) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3422740499) (lf 119855827861562) (lf 7969849200743446724620) (lf 3422740499)) (node (lf 62126769446929) (lf 9371999917527620468764) (lf 62126769446929) (lf 62126769446929)) (node (lf 119311307415701) (lf 5771952186) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523817079) (lf 1103500665089097736) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945346057) (lf 9371648634557661675544) (lf 909828289865531414) (lf 48929945346057)) (node (lf 136902151184565) (lf 131948912115756) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832853149) (lf 8855355995265201438784) (lf 14832853149) (lf 14832853149)) (node (lf 3227913) (lf 1130534358689366042) (lf 3227913) (lf 3227913))) (node (node (lf 14966579351) (lf 8855355973274968883224) (lf 13556596768) (lf 14966579351)) (node (lf 15235342531) (lf 1144013269854797876) (lf 15235342531) (lf 15235342531)) (node (lf 1603336999258325028) (lf 1026943867054456904) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408201) (lf 134704671424600) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1597573) (lf 3359067) (lf 1130525565549002822) (lf 1597573)) (node (lf 11208532131) (lf 9371927857734559154200) (lf 7453376408669798318116) (lf 11208532131)) (node (lf 1026932878448541828) (lf 9371864822732938641460) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16040911047) (lf 1008918473160179788) (lf 16040911047) (lf 16040911047))) (node (node (lf 81000834017453136398098442) (lf 83571944112152) (lf 108860778528776) (lf 81000834017453136398098442)) (node (lf 90068884532267570048622602) (lf 1144000075715264540) (lf 972886383511928902) (lf 90068884532267570048622602)) (node (lf 130305886822541) (lf 9150539923744552026166) (lf 130305886822541) (lf 130305886822541)) (node (lf 140203773485231) (lf 9371954915616207143002) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 86321931657363) (lf 126452897726536) (lf 972858889278324756) (lf 86321931657363)) (node (lf 819754100241744018) (lf 864791188308672556) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48934106603593) (lf 1080980466318344250) (lf 48934106603593) (lf 48934106603593)) (node (lf 206716307161176) (lf 1130488178797658132) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 50031738724379) (lf 8264952076524132401176) (lf 972862187813208090) (lf 50031738724379)) (node (lf 532509) (lf 136347495612460) (lf 532509) (lf 532509)) (node (lf 123710025195679) (lf 8412724209487914467392) (lf 123710025195679) (lf 123710025195679)) (node (lf 3424537) (lf 1130512369127571492) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4630585349) (lf 3457381) (lf 7453151213295266594824) (lf 4630585349)) (node (lf 12148056227) (lf 819740897712635932) (lf 108862791794726) (lf 12148056227)) (node (lf 98531217821735768159698950) (lf 8265123228703135580212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 1117009263874195540) (lf 1925227) (lf 1925227))) (node (node (lf 1302673) (lf 98959536521227) (lf 7969669056758351577100) (lf 1302673)) (node (lf 3020201997) (lf 918820091662532636) (lf 7453376422963449479230) (lf 3020201997)) (node (lf 16040714443) (lf 9371954895824997842998) (lf 16040714443) (lf 16040714443)) (node (lf 16175177905) (lf 9371999954911015813216) (lf 16175177905) (lf 16175177905))) (node (node (lf 7822122132367603810436) (lf 1008926172627337306) (lf 107762072190996) (lf 7822122132367603810436)) (node (lf 65425170161703) (lf 5771837484) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287234073) (lf 1053965465221333050) (lf 53332287234073) (lf 53332287234073)) (node (lf 1720444884563640414) (lf 1130493676490096662) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2214830107) (lf 864774695634288664) (lf 122056126218266) (lf 2214830107)) (node (lf 140200686117023) (lf 1117021358502264876) (lf 140200686117023) (lf 140200686117023)) (node (lf 193520556769312) (lf 1026932871938015304) (lf 193520556769312) (lf 193520556769312)) (node (lf 3260711) (lf 1130522264866586662) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1105927) (lf 3457393) (lf 909801896485847048) (lf 1105927)) (node (lf 12282290339) (lf 810733700605444124) (lf 7453376411968333201450) (lf 12282290339)) (node (lf 58829979623499) (lf 1053942375476838454) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224435015574619766954) (lf 9371999948313946046548) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 3288473613) (lf 136348770959404) (lf 7453277316283856453644) (lf 3288473613)) (node (lf 11745452199) (lf 1080949679992782876) (lf 122059079008326) (lf 11745452199)) (node (lf 14698569875) (lf 954868679756480570) (lf 14698569875) (lf 14698569875)) (node (lf 2056419) (lf 1130488177992351752) (lf 2056419) (lf 2056419))) (node (node (lf 100615582834835) (lf 1144050654123114616) (lf 7453223278585886048278) (lf 100615582834835)) (node (lf 106115288719541) (lf 1053947873035026476) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224275482) (lf 954868679756546112) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3227907) (lf 1130493676758532122) (lf 3227907) (lf 3227907))) (node (node (lf 4228128799) (lf 9371810764144247308312) (lf 108863999754272) (lf 4228128799)) (node (lf 12953567408) (lf 864790088797077556) (lf 12953567408) (lf 12953567408)) (node (lf 15772459235) (lf 125351037157448) (lf 15772459235) (lf 15772459235)) (node (lf 3522871) (lf 1130514568956166192) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10268844169) (lf 3219847) (lf 7969786148149640167432) (lf 10268844169)) (node (lf 11879620745) (lf 8486322014807327686684) (lf 111062486171696) (lf 11879620745)) (node (lf 8634004080183119200394) (lf 981884780365283382) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574799) (lf 1080989262411497558) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12013707411) (lf 128649974464519) (lf 122055186694156) (lf 12013707411)) (node (lf 11216124835161333678096) (lf 819754091852234796) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9002984002601856041108) (lf 126450682888250) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800679) (lf 1130485979237498892) (lf 8523800679) (lf 8523800679))) (node (node (lf 10330573011789929414664) (lf 83567715909656) (lf 1071957876451164182) (lf 10330573011789929414664)) (node (lf 12953526425) (lf 112155958018092) (lf 12953526425) (lf 12953526425)) (node (lf 14832804045) (lf 8486457142587358347328) (lf 14832804045) (lf 14832804045)) (node (lf 3178765) (lf 138000520839200) (lf 3178765) (lf 3178765))) (node (node (lf 53328528777241) (lf 8265096191712208519192) (lf 7453232293481722200100) (lf 53328528777241)) (node (lf 1613893) (lf 8043645206227906461748) (lf 1613893) (lf 1613893)) (node (lf 130307497681061) (lf 1117015860944044104) (lf 130307497681061) (lf 130307497681061)) (node (lf 3162443) (lf 1130511271360757822) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 155653) (lf 3440973) (lf 1130522266477199422) (lf 155653)) (node (lf 87046200935750735069642768) (lf 9150539907251877609496) (lf 96768029491236) (lf 87046200935750735069642768)) (node (lf 55531042054213) (lf 918833285130944564) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074083391570215076) (lf 1053968763756265544) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 352267) (lf 3441023) (lf 12349145096) (lf 352267)) (node (lf 12416589961) (lf 864776894657544220) (lf 972881985465417790) (lf 12416589961)) (node (lf 42336231399437) (lf 1080963973643829302) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438324271) (lf 1144040757645852758) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 12013756563) (lf 105562176553024) (lf 828744804740546580) (lf 12013756563)) (node (lf 1080969475564880016) (lf 954862082686615596) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48934106488855) (lf 954875276826345530) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986667575) (lf 1130496974353940492) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715094462601) (lf 1035911484024389656) (lf 108861718052886) (lf 101715094462601)) (node (lf 4228341803) (lf 1008922871206674476) (lf 4228341803) (lf 4228341803)) (node (lf 53332690034767) (lf 1008911876090413120) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211535) (lf 138002265882656) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204363) (lf 3277151) (lf 1130525565817438282) (lf 1204363)) (node (lf 12013854883) (lf 8486529178191163850776) (lf 7453250308979743342630) (lf 12013854883)) (node (lf 47833655337027) (lf 8634031088580233429044) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870067985174806694) (lf 9150593979034708475980) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 918813498284261508) (lf 1035911486239457304) (lf 118756383326216) (lf 918813498284261508)) (node (lf 128654538793098) (lf 918820090991411228) (lf 999910180299456586) (lf 128654538793098)) (node (lf 8707854107422429315212) (lf 1035927976699150390) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855513644349823500462) (lf 8855491117547673960538) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 86321931657349) (lf 1008918476045942860) (lf 91269397528596) (lf 86321931657349)) (node (lf 101716973740181) (lf 981884780365135916) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348761) (lf 126450683002938) (lf 53332287348761) (lf 53332287348761)) (node (lf 2089211) (lf 1130500273425743892) (lf 2089211) (lf 2089211))) (node (node (lf 85232590957989897410068490) (lf 9371756720948718764056) (lf 855785094605422618) (lf 85232590957989897410068490)) (node (lf 35738356244535) (lf 1026943867054456876) (lf 35738356244535) (lf 35738356244535)) (node (lf 1144037465621479630) (lf 8486529200181396406336) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3277083) (lf 1130525563267301412) (lf 3277083) (lf 3277083)))) (node (node (node (lf 4630814725) (lf 3457383) (lf 828744803935240200) (lf 4630814725)) (node (lf 15369281669) (lf 85767678689308) (lf 7453277332776530870314) (lf 15369281669)) (node (lf 126457663250566) (lf 9371954894725486215220) (lf 126457663250566) (lf 126457663250566)) (node (lf 1630363545429098570) (lf 8855446078252865290324) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695883) (lf 9328607276) (lf 101164465258508) (lf 1695883)) (node (lf 7449485359) (lf 954848888681562140) (lf 118760007204926) (lf 7449485359)) (node (lf 1728595) (lf 9371972910223507357750) (lf 1728595) (lf 1728595)) (node (lf 811059) (lf 9372026978707803340900) (lf 811059) (lf 811059))) (node (node (lf 1237015) (lf 1035951068658057312) (lf 118757188632596) (lf 1237015)) (node (lf 105015777091751) (lf 128649974464556) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762026649) (lf 1080989262411497530) (lf 136903762026649) (lf 136903762026649)) (node (lf 140204310257855) (lf 1130507970141470742) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214830093) (lf 1053925882802421784) (lf 101166210138144) (lf 2214830093)) (node (lf 1144019871287591070) (lf 7084369478396991160372) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15101313240) (lf 116554004594760) (lf 15101313240) (lf 15101313240)) (node (lf 3260715) (lf 1130507971483648042) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122439) (lf 3473779) (lf 7453223270889304653832) (lf 1122439)) (node (lf 11879637157) (lf 8855247889082935050268) (lf 12349472816) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 7822284278442500816950) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175177957) (lf 1035947767908483158) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 98965375107124) (lf 909828289194442764) (lf 11879456909)) (node (lf 16040583343) (lf 8486511165991677591580) (lf 130856782774366) (lf 16040583343)) (node (lf 12544182333624451366932) (lf 1035933474257109050) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1728691) (lf 1130500272620437512) (lf 1728691) (lf 1728691))) (node (node (lf 819742003734659206) (lf 7822122132363240767512) (lf 828755799991205910) (lf 819742003734659206)) (node (lf 106115288719513) (lf 116553870278700) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029675210) (lf 1035933474257174592) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3449251) (lf 1130507970409906202) (lf 3449251) (lf 3449251))) (node (node (lf 4228112407) (lf 1008889885857742872) (lf 130854232637472) (lf 4228112407)) (node (lf 5033746499) (lf 981883680853540916) (lf 5033746499) (lf 5033746499)) (node (lf 15504007331) (lf 139646433149000) (lf 15504007331) (lf 15504007331)) (node (lf 3309887) (lf 1130534360165761072) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 16845930564) (lf 286739)) (node (lf 87046201075363972785569808) (lf 1026904284635775000) (lf 972878685588357156) (lf 87046201075363972785569808)) (node (lf 117111747289283) (lf 1008905279020531764) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 1117021358502264904) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1400971) (lf 85770966892555) (lf 7231979435594699227144) (lf 1400971)) (node (lf 828759099600830600) (lf 981870486714007580) (lf 909834889216999492) (lf 828759099600830600)) (node (lf 1495237412451287052) (lf 8265060179407863906358) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 140203907735787) (lf 1144046255204073558) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 29139004497941) (lf 981890277923356679) (lf 828747003763834900) (lf 29139004497941)) (node (lf 3959873587) (lf 1026919677798285356) (lf 3959873587) (lf 3959873587)) (node (lf 65426780905495) (lf 1053954470104891450) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783975) (lf 1130514566540247052) (lf 17114783975) (lf 17114783975))) (node (node (lf 119309428007061) (lf 1143997876691894296) (lf 8781559988681230073878) (lf 119309428007061)) (node (lf 11584834533905444192282) (lf 1117009263874179116) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 53332690001951) (lf 1080969471202082880) (lf 53332690001951) (lf 53332690001951)) (node (lf 3178773) (lf 138004682096672) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3440993) (lf 16846143582) (lf 1597587)) (node (lf 8338730055520019054755) (lf 8855473066865280729112) (lf 12349390886) (lf 8338730055520019054755)) (node (lf 56630687899719) (lf 981883680853770292) (lf 56630687899719) (lf 56630687899719)) (node (lf 16712081639) (lf 9150639015030982262860) (lf 16712081639) (lf 16712081639))) (node (node (lf 647185) (lf 1116976279532273688) (lf 5534689831825006821388) (lf 647185)) (node (lf 3288703019) (lf 1026906483658915868) (lf 15973417070) (lf 3288703019)) (node (lf 6375989323) (lf 8265123229802647207990) (lf 6375989323) (lf 6375989323)) (node (lf 1974385) (lf 9372026973210245202010) (lf 1974385) (lf 1974385))) (node (node (lf 117108257235077) (lf 1008922873824018516) (lf 855785094202769428) (lf 117108257235077)) (node (lf 1098979476296319124) (lf 1053942375476805676) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287332425) (lf 1008926169741606970) (lf 53332287332425) (lf 53332287332425)) (node (lf 2056413) (lf 1130514567077117972) (lf 2056413) (lf 2056413))) (node (node (lf 8043492070650799079562) (lf 819738700836945944) (lf 12349292570) (lf 8043492070650799079562)) (node (lf 96111964126363120197550110) (lf 1035953265466703916) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1144037465621381278) (lf 9371981922920320254016) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244321) (lf 138001058676774) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221568645) (lf 3457387) (lf 7969669054559328321544) (lf 13221568645)) (node (lf 30239724199971) (lf 1080949679992438812) (lf 12349423658) (lf 30239724199971)) (node (lf 48933166964745) (lf 864791188308705334) (lf 48933166964745) (lf 48933166964745)) (node (lf 131407546245323) (lf 9150611997831264501844) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1433759) (lf 9328836652) (lf 7453223273088327909388) (lf 1433759)) (node (lf 4228243495) (lf 8634031075386093895708) (lf 8781650082664010203198) (lf 4228243495)) (node (lf 6107619411) (lf 9150639002936354357302) (lf 6107619411) (lf 6107619411)) (node (lf 2007267) (lf 9150666053121420951658) (lf 2007267) (lf 2007267))) (node (node (lf 47832447000599) (lf 1144037459983581280) (lf 7453178242589612261398) (lf 47832447000599)) (node (lf 135802505322647) (lf 105557948629036) (lf 135802505322647) (lf 135802505322647)) (node (lf 1117015867454554264) (lf 1080990361923141690) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 1148555360443547838) (lf 1103492969447112726) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 120956816408724) (lf 864774696171208728) (lf 891806189405683744) (lf 120956816408724)) (node (lf 4362592289) (lf 819754093999734836) (lf 4362592289) (lf 4362592289)) (node (lf 7181475939) (lf 1035944469373550664) (lf 7181475939) (lf 7181475939)) (node (lf 3244337) (lf 16443064362) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1122313) (lf 3408249) (lf 7453232278088559411208) (lf 1122313)) (node (lf 12416589991) (lf 7084369465202851627036) (lf 7969849220534656024624) (lf 12416589991)) (node (lf 129206375243971) (lf 8486367065097252634678) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 1144034160575987798) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 1116992772475125814) (lf 1071957875780075532) (lf 1543675923)) (node (lf 35737416605713) (lf 9371972895929856196636) (lf 35737416605713) (lf 35737416605713)) (node (lf 117112149942421) (lf 1144019866924613690) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007253) (lf 1130514566271811592) (lf 2007253) (lf 2007253))) (node (node (lf 48929945346069) (lf 8486204919017992585240) (lf 855785094336987158) (lf 48929945346069)) (node (lf 136901614297241) (lf 125351037042732) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101305051) (lf 1144019866924679232) (lf 15101305051) (lf 15101305051)) (node (lf 3383707) (lf 16845586458) (lf 3383707) (lf 3383707))) (node (node (lf 12819095707) (lf 1116976278525247512) (lf 999906875724562464) (lf 12819095707)) (node (lf 15235326147) (lf 1053941275965210676) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 1080983764853276744) (lf 1876069) (lf 1876069)) (node (lf 3211591) (lf 138002266783818) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138821) (lf 3408215) (lf 16443293766) (lf 1138821)) (node (lf 2886000675) (lf 8265123213309972791320) (lf 7969849213937586257956) (lf 2886000675)) (node (lf 125908377182341) (lf 7822338320538517733428) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911075) (lf 8634031101774372962380) (lf 16040911075) (lf 16040911075))) (node (node (lf 80999653353768227677749252) (lf 83572212203544) (lf 7969849198544423469064) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 1053928081825677340) (lf 1071964475802632260) (lf 58827831894059)) (node (lf 112713566560397) (lf 8265096208204882935862) (lf 112713566560397) (lf 112713566560397)) (node (lf 131407411994831) (lf 8634085152666482901082) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 46732801187861) (lf 9060401224) (lf 101165002129428) (lf 46732801187861)) (node (lf 12148170899) (lf 1116991671687872556) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215052822) (lf 1008922871206674490) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2039929) (lf 1130525561656688652) (lf 2039929) (lf 2039929))) (node (node (lf 972878684850667656) (lf 7527082313574408159256) (lf 101165404782618) (lf 972878684850667656)) (node (lf 483357) (lf 125351037157420) (lf 483357) (lf 483357)) (node (lf 105785658228184424664121374) (lf 8634058116775067467840) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227927) (lf 138001058660388) (lf 3227927) (lf 3227927)))) (node (node (node (lf 872488965) (lf 3375461) (lf 76974940848136) (lf 872488965)) (node (lf 55528357404677) (lf 9372026936926361485336) (lf 7969849215037097885734) (lf 55528357404677)) (node (lf 98530627489893313900199942) (lf 1080962874132316212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040037) (lf 1035944469373567060) (lf 2040037) (lf 2040037))) (node (node (lf 81605370723245044590002182) (lf 918820094950866972) (lf 7969660049559096819724) (lf 81605370723245044590002182)) (node (lf 3288703013) (lf 1116978477548503068) (lf 7305793463174249873470) (lf 3288703013)) (node (lf 7449862223) (lf 8412724203990356328502) (lf 7449862223) (lf 7449862223)) (node (lf 24696987696) (lf 8855473106447699329120) (lf 24696987696) (lf 24696987696))) (node (node (lf 117110136348821) (lf 123154362794070) (lf 7453340371076686266388) (lf 117110136348821)) (node (lf 1499191) (lf 4832313388) (lf 1499191) (lf 1499191)) (node (lf 48933972287513) (lf 1117012562409111610) (lf 48933972287513) (lf 48933972287513)) (node (lf 137455329968348) (lf 1130534358286712852) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 1286173) (lf 8855256894083166552088) (lf 107762474844186) (lf 1286173)) (node (lf 106115691372703) (lf 1080990361923141676) (lf 106115691372703) (lf 106115691372703)) (node (lf 193520556818520) (lf 112155958018120) (lf 193520556818520) (lf 193520556818520)) (node (lf 3162407) (lf 16443031590) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3375473) (lf 84671522357256) (lf 11074183301)) (node (lf 10847144912192639614982) (lf 7084360458003596869660) (lf 7453340383171314171946) (lf 10847144912192639614982)) (node (lf 1477229061188665352) (lf 981884780365168694) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 9224444023324234498250) (lf 9371981933915436531796) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1187857) (lf 126453166161964) (lf 91268860657676) (lf 1187857)) (node (lf 11879702695) (lf 1008892084881113116) (lf 122058944790596) (lf 11879702695)) (node (lf 14295916739) (lf 9372062982216054931510) (lf 14295916739) (lf 14295916739)) (node (lf 2023651) (lf 1130480481410842632) (lf 2023651) (lf 2023651))) (node (node (lf 84023517438318590189256710) (lf 1080992560946429959) (lf 972859988789952534) (lf 84023517438318590189256710)) (node (lf 9076626847213796245654) (lf 1008911876090232876) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1794139) (lf 1144046255204073530) (lf 1794139) (lf 1794139)) (node (lf 3187075) (lf 1130525562327777302) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 8486367048604578218008) (lf 11811553312) (lf 1302559)) (node (lf 106115624272048) (lf 8633895980591412068404) (lf 106115624272048) (lf 106115624272048)) (node (lf 6913024067) (lf 1144030862041055304) (lf 6913024067) (lf 6913024067)) (node (lf 3359031) (lf 138001058758704) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205138888510980100) (lf 3506553) (lf 93467615510536) (lf 9740205138888510980100)) (node (lf 1515687) (lf 8043600157037493141532) (lf 7453376415266868084784) (lf 1515687)) (node (lf 129207314800843) (lf 918834384642572342) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129856929839) (lf 1080987063388209238) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5570224147) (lf 119856096297018) (lf 7453367388276404027404) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 9150666010240467468316) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121510330671253) (lf 119852807815226) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147495) (lf 1130522262853320712) (lf 8121147495) (lf 8121147495))) (node (node (lf 18143619751945) (lf 810731499300421656) (lf 12349259798) (lf 18143619751945)) (node (lf 12416622745) (lf 136347495497772) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 954868679890862144) (lf 15101305045) (lf 15101305045)) (node (lf 3260681) (lf 137999715434528) (lf 3260681) (lf 3260681))) (node (node (lf 14966841503) (lf 9371864807339775852568) (lf 14496235552) (lf 14966841503)) (node (lf 14161633475) (lf 864790089333997620) (lf 14161633475) (lf 14161633475)) (node (lf 195719848296484) (lf 1035951066443415624) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424585) (lf 138003206307928) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3391835) (lf 1130534361642156102) (lf 1138823)) (node (lf 11476967587) (lf 8412724187497681911832) (lf 108862657576996) (lf 11476967587)) (node (lf 1026937276495052932) (lf 954862082821095476) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 1117004865827684428) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479126669) (lf 981868290710913048) (lf 7969885227341442498568) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 864776895194464284) (lf 999907981276201030) (lf 90068884532267569981440010)) (node (lf 1062970472097464516) (lf 9371900852629469298742) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 140203773452495) (lf 9371972930014716657754) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 117108257235091) (lf 136348502523976) (lf 999880487445200916) (lf 117108257235091)) (node (lf 1482805) (lf 100060390408236) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 1144030862041055290) (lf 66526426882133) (lf 66526426882133)) (node (lf 25233924184) (lf 137998641659924) (lf 25233924184) (lf 25233924184))) (node (node (lf 50031738740763) (lf 8412526029114077249560) (lf 7453223280784909303834) (lf 50031738740763)) (node (lf 434221) (lf 139646433148972) (lf 434221) (lf 434221)) (node (lf 140202833862863) (lf 8486511185782886891584) (lf 140202833862863) (lf 140202833862863)) (node (lf 3490073) (lf 1130514568150859812) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3506533) (lf 81372987424776) (lf 1409392645)) (node (lf 15369281699) (lf 85765799641116) (lf 7969885243834116915238) (lf 15369281699)) (node (lf 127007486173379) (lf 8855419039062914973748) (lf 127007486173379) (lf 127007486173379)) (node (lf 61030076801099) (lf 1144030862041071700) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433745) (lf 98965375057964) (lf 828747003226963980) (lf 1433745)) (node (lf 1433647) (lf 8043699236229295472668) (lf 108864402407486) (lf 1433647)) (node (lf 14966972615) (lf 8486529194683838267446) (lf 14966972615) (lf 14966972615)) (node (lf 132507124990128) (lf 9372026976508780085344) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7822230220957885309074) (lf 1053962166686400519) (lf 108861583835156) (lf 7822230220957885309074)) (node (lf 11437512784544503578662) (lf 119852807700524) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769369) (lf 1080987063388209210) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884563640382) (lf 1130494776001740822) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 15944730714125) (lf 83567716024344) (lf 8191327230915257237530) (lf 15944730714125)) (node (lf 140200551833759) (lf 1144042956669141036) (lf 140200551833759) (lf 140200551833759)) (node (lf 123710025212121) (lf 1035940071326974024) (lf 123710025212121) (lf 123710025212121)) (node (lf 3309863) (lf 1130525563401519142) (lf 3309863) (lf 3309863)))) (node (node (node (lf 73735) (lf 3482023) (lf 9127067656) (lf 73735)) (node (lf 15503515811) (lf 8264952078723155656732) (lf 111062083518506) (lf 15503515811)) (node (lf 58829979639883) (lf 1080963973643714614) (lf 58829979639883) (lf 58829979639883)) (node (lf 9224444022773874507946) (lf 9372026969911710318676) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 2214731785) (lf 139647305891884) (lf 96766418878476) (lf 2214731785)) (node (lf 12819226795) (lf 1116978477548617756) (lf 8191327255104513048646) (lf 12819226795)) (node (lf 981901281160872082) (lf 105558888153146) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2056403) (lf 137997836353544) (lf 2056403) (lf 2056403))) (node (node (lf 6715326495144419672198) (lf 702645107706527768) (lf 90170020102166) (lf 6715326495144419672198)) (node (lf 12416639157) (lf 1080969471201902636) (lf 12416639157) (lf 12416639157)) (node (lf 1558295504352788506) (lf 105558888218688) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3252619) (lf 1130494776270176282) (lf 3252619) (lf 3252619))) (node (node (lf 6375612447) (lf 918817891968155672) (lf 111063023042592) (lf 6375612447)) (node (lf 12953518256) (lf 98960878813236) (lf 12953518256) (lf 12953518256)) (node (lf 15369789635) (lf 126450683002952) (lf 15369789635) (lf 15369789635)) (node (lf 3391803) (lf 16443113520) (lf 3391803) (lf 3391803)))) (node (node (node (lf 684626317392527492) (lf 3416479) (lf 855785093397463048) (lf 684626317392527492)) (node (lf 1450149) (lf 8633895967397272535068) (lf 118759067680816) (lf 1450149)) (node (lf 8634058124478226456714) (lf 1008906378532159542) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 69826572574767) (lf 1117018059967332438) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14161191059) (lf 128649974464523) (lf 130851279847436) (lf 14161191059)) (node (lf 12953460911) (lf 98959939239980) (lf 12953460911) (lf 12953460911)) (node (lf 9003002017000365523092) (lf 128649974579258) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800663) (lf 1130488178260787212) (lf 8523800663) (lf 8523800663))) (node (node (lf 10330573015638421438472) (lf 954846689523761176) (lf 7453340372176197894166) (lf 10330573015638421438472)) (node (lf 16711688377) (lf 981896874993221676) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 8634031095177303195712) (lf 14832803997) (lf 14832803997)) (node (lf 3195149) (lf 16845832224) (lf 3195149) (lf 3195149))) (node (node (lf 53330676293661) (lf 8412670144302153367576) (lf 828755800930730020) (lf 53330676293661)) (node (lf 55530236715075) (lf 8265006135112823734324) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906676933) (lf 1144037459110920264) (lf 15906676933) (lf 15906676933)) (node (lf 3195211) (lf 1130512370872401982) (lf 3195211) (lf 3195211)))))) (node (node (node (node (node (lf 286725) (lf 3457357) (lf 1130525565012131902) (lf 286725)) (node (lf 87046201075363972919820312) (lf 9371900836136794882072) (lf 7969786163542802956324) (lf 87046201075363972919820312)) (node (lf 55531042086981) (lf 954862082686779444) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 1080990361923141704) (lf 1892455) (lf 1892455))) (node (node (lf 614411) (lf 3473791) (lf 972878683709308936) (lf 614411)) (node (lf 1515697) (lf 85766739279900) (lf 999903583229689918) (lf 1515697)) (node (lf 182524098199620) (lf 1116992771199664182) (lf 182524098199620) (lf 182524098199620)) (node (lf 110620845065368920025317422) (lf 1080992560946430038) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14161240211) (lf 105557948629003) (lf 7453160227091591118868) (lf 14161240211)) (node (lf 1466419) (lf 98961818288172) (lf 1466419) (lf 1466419)) (node (lf 52232641470487) (lf 112155958018106) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114800375) (lf 1130500272888872972) (lf 17114800375) (lf 17114800375))) (node (node (lf 119309428007063) (lf 1053925882802307096) (lf 7969885235038023893014) (lf 119309428007063)) (node (lf 4228341787) (lf 1026937269984591916) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701915) (lf 1026926274868330560) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244303) (lf 2007072) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335435) (lf 3318163) (lf 1130534361910591562) (lf 1335435)) (node (lf 15235080355) (lf 8855464059666025971736) (lf 7453277330577507614758) (lf 15235080355)) (node (lf 56629748359235) (lf 8855392017465150701620) (lf 56629748359235) (lf 56629748359235)) (node (lf 16175128805) (lf 9371954907919625748556) (lf 16175128805) (lf 16175128805))) (node (node (lf 918820095555379338) (lf 1035911486507892760) (lf 122054918258696) (lf 918820095555379338)) (node (lf 128654337392778) (lf 954848888547246108) (lf 1071967774337515594) (lf 128654337392778)) (node (lf 1062970472097415308) (lf 1053942375477067830) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 9372026984762365821102) (lf 9150639022727563657306) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 99516339658901) (lf 1026932874287022156) (lf 7453250299084138692628) (lf 99516339658901)) (node (lf 99517816152213) (lf 1008906378532012076) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882121) (lf 128649974693946) (lf 66526426882121) (lf 66526426882121)) (node (lf 2056427) (lf 1130507970007253012) (lf 2056427) (lf 2056427))) (node (node (lf 120407194837147) (lf 819738698957897752) (lf 882806692369694746) (lf 120407194837147)) (node (lf 69823350956091) (lf 1080987063388209196) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708908190) (lf 8855464081656258527296) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293467) (lf 1130534359360454692) (lf 3293467) (lf 3293467)))) (node (node (node (lf 9463472261) (lf 3359083) (lf 7305586267904576503816) (lf 9463472261)) (node (lf 125906229436549) (lf 1026906483658686492) (lf 7969786166841337839658) (lf 125906229436549)) (node (lf 1035941177349128326) (lf 9371972909123995729972) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098538) (lf 9150593983432754987092) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302663) (lf 9060286508) (lf 909804095509102604) (lf 1302663)) (node (lf 3154468903) (lf 8265096193911231774748) (lf 130854635290686) (lf 3154468903)) (node (lf 5839167571) (lf 8634112154473037873206) (lf 5839167571) (lf 5839167571)) (node (lf 679987) (lf 9150639029324633423974) (lf 679987) (lf 679987))) (node (node (lf 30238247673875) (lf 1080987064931844192) (lf 122055723565076) (lf 30238247673875)) (node (lf 105015777091735) (lf 131948912001068) (lf 105015777091735) (lf 105015777091735)) (node (lf 136904298930329) (lf 1117018059967332410) (lf 136904298930329) (lf 136904298930329)) (node (lf 140203773386943) (lf 1103489670912180246) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 86322065875085) (lf 1080947480969297944) (lf 891803990382395424) (lf 86322065875085)) (node (lf 9371810785588483047582) (lf 819754093060210740) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15101296856) (lf 981901273039798344) (lf 15101296856) (lf 15101296856)) (node (lf 3309867) (lf 1130511270018580522) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1237127) (lf 3506547) (lf 90169080578056) (lf 1237127)) (node (lf 12416508069) (lf 9150395794262824747036) (lf 972878686393663536) (lf 12416508069)) (node (lf 113813212455107) (lf 864791189785149494) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175177933) (lf 1053962166686400598) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456905) (lf 918833289090400308) (lf 12349177868) (lf 11879456905)) (node (lf 8781505959783715651750) (lf 8855446047466539712540) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531272257522401300) (lf 1053947873035026490) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 9224480056518695862450) (lf 138001058430984) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1253401) (lf 702645110525100056) (lf 7453250300183650320406) (lf 1253401)) (node (lf 136902151184567) (lf 5771952172) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 1053947873035092032) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3482023) (lf 1130511268944838682) (lf 3482023) (lf 3482023))) (node (node (lf 6375596055) (lf 1026904284635660312) (lf 909831583300042784) (lf 6375596055)) (node (lf 13356277955) (lf 1008905279020417076) (lf 13356277955) (lf 13356277955)) (node (lf 15772442819) (lf 1008926169741606984) (lf 15772442819) (lf 15772442819)) (node (lf 3350935) (lf 138001461477438) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548899) (lf 3473749) (lf 1103500669115629636) (lf 548899)) (node (lf 1335331) (lf 1080947480969527320) (lf 999900283352629284) (lf 1335331)) (node (lf 125908377182403) (lf 1026919677798449204) (lf 125908377182403) (lf 125908377182403)) (node (lf 65427854647335) (lf 1144042956669141064) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1663115) (lf 105562176487435) (lf 7305766411889671651336) (lf 1663115)) (node (lf 1400875) (lf 1008892084880883740) (lf 13154844740) (lf 1400875)) (node (lf 182524098150412) (lf 9150503894947532996662) (lf 182524098150412) (lf 182524098150412)) (node (lf 132507192090799) (lf 1144050653250650198) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 46731190542357) (lf 1053947873035026439) (lf 7453178241490100633620) (lf 46731190542357)) (node (lf 3959840787) (lf 1035926877187244076) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151174) (lf 1080976068271767610) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783927) (lf 16442818572) (lf 17114783927) (lf 17114783927))) (node (node (lf 828746454143238280) (lf 810731499703140376) (lf 118757322850326) (lf 828746454143238280)) (node (lf 532539) (lf 1144030862041055276) (lf 532539) (lf 532539)) (node (lf 69825498701903) (lf 1144019866924793920) (lf 69825498701903) (lf 69825498701903)) (node (lf 3195157) (lf 1130494776941264932) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597603) (lf 3473761) (lf 16846274670) (lf 1597603)) (node (lf 1351717) (lf 9371981900930087698456) (lf 972878685722574886) (lf 1351717)) (node (lf 56630151012419) (lf 1008905279020646452) (lf 56630151012419) (lf 56630151012419)) (node (lf 1974503) (lf 9372062994310682837068) (lf 1974503) (lf 1974503))) (node (node (lf 647179) (lf 1143997877296545816) (lf 828743704692031500) (lf 647179)) (node (lf 26941055131661) (lf 1035913683047874588) (lf 999917876880851032) (lf 26941055131661)) (node (lf 7449731147) (lf 8634058111277509328950) (lf 7449731147) (lf 7449731147)) (node (lf 24696987758) (lf 9372063002007264231514) (lf 24696987758) (lf 24696987758))) (node (node (lf 117110136316053) (lf 1117009264881107028) (lf 909828289731313684) (lf 117110136316053)) (node (lf 9002839869819446395028) (lf 1080963973643681836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 1035947767908483130) (lf 66526963769429) (lf 66526963769429)) (node (lf 2007277) (lf 16442884116) (lf 2007277) (lf 2007277))) (node (node (lf 981871590655615114) (lf 8264961083723387158552) (lf 972878684917268506) (lf 981871590655615114)) (node (lf 96114251527134608856825886) (lf 1053967664244621356) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1144036915530023070) (lf 9371999937318829768768) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3277089) (lf 1130507971215212582) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10000375941) (lf 3162479) (lf 8191029983444245594120) (lf 10000375941)) (node (lf 56628540137507) (lf 1116978477548273692) (lf 972878685991010346) (lf 56628540137507)) (node (lf 48933166948361) (lf 100060390441014) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407546245291) (lf 9371972926716181774420) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695903) (lf 119856096297004) (lf 90169349013516) (lf 1695903)) (node (lf 7449468967) (lf 8855392004271011168284) (lf 108864805060676) (lf 7449468967)) (node (lf 5839151171) (lf 9371999931821271629878) (lf 5839151171) (lf 5839151171)) (node (lf 2007251) (lf 9372026982006338224234) (lf 2007251) (lf 2007251))) (node (node (lf 47832446984211) (lf 1117018060974129252) (lf 101165136347158) (lf 47832446984211)) (node (lf 7010591510958326464662) (lf 918839882200645676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354006204568) (lf 1144040757645852730) (lf 136354006204568) (lf 136354006204568)) (node (lf 1148555359906676926) (lf 1130514567211335702) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 120956816408716) (lf 7822284261949826400280) (lf 909820588183601184) (lf 120956816408716)) (node (lf 35738356162593) (lf 8264961099116549947444) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806339) (lf 1053958868151468104) (lf 6778806339) (lf 6778806339)) (node (lf 3260721) (lf 16845717546) (lf 3260721) (lf 3260721)))) (node (node (node (lf 40133852209157) (lf 3424633) (lf 91268592222216) (lf 40133852209157)) (node (lf 11879637129) (lf 819740898920677404) (lf 7305793455477668479024) (lf 11879637129)) (node (lf 129207314784459) (lf 8633941017687197483062) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856929895) (lf 1026943867054456918) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 9060286522) (lf 7453340366678639755276) (lf 1812111379)) (node (lf 62126769446957) (lf 8855473069064303984668) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237829) (lf 112155286896698) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007221) (lf 16442785800) (lf 2007221) (lf 2007221))) (node (node (lf 18143619768329) (lf 8633778871607937433624) (lf 882806692101259286) (lf 18143619768329)) (node (lf 12953526453) (lf 126450682888236) (lf 12953526453) (lf 12953526453)) (node (lf 14832853205) (lf 918839882871832640) (lf 14832853205) (lf 14832853205)) (node (lf 3178761) (lf 1130522264061280282) (lf 3178761) (lf 3178761))) (node (node (lf 14966579355) (lf 1143997876692123672) (lf 909835981346619424) (lf 14966579355)) (node (lf 13624729795) (lf 1080962874132086836) (lf 13624729795) (lf 13624729795)) (node (lf 195719848542276) (lf 1117012562409111624) (lf 195719848542276) (lf 195719848542276)) (node (lf 3227975) (lf 2007224) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1204357) (lf 3424599) (lf 16845946950) (lf 1204357)) (node (lf 3422871587) (lf 8412697165899917639704) (lf 7453367401470543560740) (lf 3422871587)) (node (lf 1026937276964839618) (lf 918833285802065972) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15504007367) (lf 9150539935839179931724) (lf 15504007367) (lf 15504007367))) (node (node (lf 81000833945388945089052676) (lf 83571943997464) (lf 7453367386077380771848) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 1080949679992553500) (lf 909835988728627270) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 8486457137089800208438) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407411994799) (lf 8855446081551400173658) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 83417800140907063963435012) (lf 123154362794056) (lf 909808493555613716) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 1144013269854748716) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 1026937269984591930) (lf 1777753) (lf 1777753)) (node (lf 206716307161176) (lf 1130534357749841932) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 972878684850651272) (lf 7822230218754297856024) (lf 909811792090497050) (lf 972878684850651272)) (node (lf 532533) (lf 128649974693932) (lf 532533) (lf 532533)) (node (lf 123710025195727) (lf 8855419045659984740416) (lf 123710025195727) (lf 123710025195727)) (node (lf 3277079) (lf 1130507971080994852) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409359877) (lf 3391845) (lf 7969624018563054534664) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 9372062965723380514840) (lf 107763280150566) (lf 10773132750418740527108)) (node (lf 98531217785703672605851654) (lf 1116991671688151092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040049) (lf 1053958868151484500) (lf 2040049) (lf 2040049))) (node (node (lf 1187979) (lf 1008892087498440732) (lf 7453160222693544607756) (lf 1187979)) (node (lf 26941055082509) (lf 1144000075715379228) (lf 107764890763326) (lf 26941055082509)) (node (lf 13893198023) (lf 8634085132875273601078) (lf 13893198023) (lf 13893198023)) (node (lf 16175194349) (lf 9371981940512506298464) (lf 16175194349) (lf 16175194349))) (node (node (lf 117110136283269) (lf 126450683002891) (lf 104463537258516) (lf 117110136283269)) (node (lf 30239992635415) (lf 112155286781996) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426865689) (lf 1144034160575987770) (lf 66526426865689) (lf 66526426865689)) (node (lf 2089087) (lf 1130488178931875862) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236565) (lf 9150404799263056248856) (lf 108861986488346) (lf 18143888236565)) (node (lf 140200686117047) (lf 1144040757645852716) (lf 140200686117047) (lf 140200686117047)) (node (lf 1585320401457315872) (lf 981896874993221704) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3211559) (lf 16845684774) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3408241) (lf 101164196823048) (lf 13221666949)) (node (lf 10847144912193109417990) (lf 810733699665920028) (lf 7969849217236121141290) (lf 10847144912193109417990)) (node (lf 1477229061188648968) (lf 1026920777309962294) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 9224444023324234498218) (lf 8855491114249139077204) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1140957193) (lf 128652189450284) (lf 7453250294686092181516) (lf 1140957193)) (node (lf 12819243183) (lf 1026906483659030556) (lf 130855037943876) (lf 12819243183)) (node (lf 14295916691) (lf 105557948629050) (lf 14295916691) (lf 14295916691)) (node (lf 2023635) (lf 1130484879457419272) (lf 2023635) (lf 2023635))) (node (node (lf 84023517546408279848181766) (lf 1117021359777448042) (lf 999881586956828694) (lf 84023517546408279848181766)) (node (lf 9076653869361651826838) (lf 1026926274868150316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232909840411) (lf 1144050653250650170) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 1130534358420930582) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 8633941001194523066392) (lf 104465953177632) (lf 2214846491)) (node (lf 106115624272048) (lf 8855256909476329340980) (lf 106115624272048) (lf 106115624272048)) (node (lf 7181459523) (lf 119852807929928) (lf 7181459523) (lf 7181459523)) (node (lf 3408183) (lf 1130507971886301232) (lf 3408183) (lf 3408183)))) (node (node (node (lf 9740205143287027277830) (lf 3539321) (lf 7453277314084833198088) (lf 9740205143287027277830)) (node (lf 1368201) (lf 8264961085922410414108) (lf 108863462883376) (lf 1368201)) (node (lf 129207314768067) (lf 954863182198407222) (lf 129207314768067) (lf 129207314768067)) (node (lf 69826572574823) (lf 1117015860944044118) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10134659219) (lf 123154631229498) (lf 7453376395475658784780) (lf 10134659219)) (node (lf 11216124835161333678124) (lf 9372026939125384740892) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9003002018649834406084) (lf 123151745351738) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147479) (lf 1130525561388253192) (lf 8121147479) (lf 8121147479))) (node (node (lf 48929945329673) (lf 83566776385560) (lf 972878684648833046) (lf 48929945329673)) (node (lf 16711622837) (lf 139646433034284) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 8265096213702441074752) (lf 15101305037) (lf 15101305037)) (node (lf 3293449) (lf 137999849668640) (lf 3293449) (lf 3293449))) (node (node (lf 999903581552459926) (lf 954846689658306584) (lf 15972810784) (lf 999903581552459926)) (node (lf 15235375299) (lf 7822284277342989189172) (lf 15235375299) (lf 15235375299)) (node (lf 15906676963) (lf 1053965465221333064) (lf 15906676963) (lf 15906676963)) (node (lf 3457353) (lf 138003608961118) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3440987) (lf 16443326538) (lf 1204359)) (node (lf 12013838499) (lf 8855446045267516456984) (lf 111061680865316) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 8265096207105371308084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577781959) (lf 1144026463994560588) (lf 16577781959) (lf 16577781959))) (node (node (lf 112710479093893) (lf 1008889888475185176) (lf 111059801817096) (lf 112710479093893)) (node (lf 129204361715875) (lf 8043645193033766928412) (lf 1071965575314260038) (lf 129204361715875)) (node (lf 990904631520952460) (lf 981884780365398070) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140203773452463) (lf 8634112174264247173210) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 99516339626131) (lf 139647037456456) (lf 7453223277486374420500) (lf 99516339626131)) (node (lf 29140480991253) (lf 918834384642424876) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106603545) (lf 119852807929914) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130777) (lf 1130493676355878932) (lf 16712130777) (lf 16712130777))) (node (node (lf 85231410240267290920763402) (lf 8486313005409049673752) (lf 7453232287984164061210) (lf 85231410240267290920763402)) (node (lf 434205) (lf 1053962166686400556) (lf 434205) (lf 434205)) (node (lf 140202833862815) (lf 8634085138372831739968) (lf 140202833862815) (lf 140202833862815)) (node (lf 3162395) (lf 16443015204) (lf 3162395) (lf 3162395)))) (node (node (node (lf 2483134469) (lf 3359079) (lf 7969660047360073564168) (lf 2483134469)) (node (lf 125906229436579) (lf 864776894657429532) (lf 111061815083046) (lf 125906229436579)) (node (lf 113263053914246) (lf 9150566944242804670516) (lf 113263053914246) (lf 113263053914246)) (node (lf 61030076801067) (lf 8855419056655101018196) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1695889) (lf 100064886702124) (lf 7453178237092054122508) (lf 1695889)) (node (lf 3288719403) (lf 8265060165114212745244) (lf 7969885257028256448574) (lf 3288719403)) (node (lf 16040714439) (lf 8634103147273783115830) (lf 16040714439) (lf 16040714439)) (node (lf 974947) (lf 9372063005305799114848) (lf 974947) (lf 974947))) (node (node (lf 7822230218758660702340) (lf 1117012563684425818) (lf 7969885233938512265236) (lf 7822230218758660702340)) (node (lf 11437512784544503578646) (lf 123151745237036) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426767385) (lf 1144037459110920250) (lf 66526426767385) (lf 66526426767385)) (node (lf 1720444884563509310) (lf 1130496975025029142) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1946378253) (lf 954846689523875864) (lf 101166075904032) (lf 1946378253)) (node (lf 864796144030826654) (lf 1144046255204073516) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095064) (lf 1053954470104891464) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162411) (lf 1130534359494672422) (lf 3162411) (lf 3162411)))) (node (node (node (lf 188423) (lf 3359091) (lf 972852292208558088) (lf 188423)) (node (lf 12282355879) (lf 8412526031313100505116) (lf 122057199960106) (lf 12282355879)) (node (lf 58829979607107) (lf 1116992771199549494) (lf 58829979607107) (lf 58829979607107)) (node (lf 16175177963) (lf 9372062998708729348180) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473609) (lf 819754091852234759) (lf 7969786150348663422988) (lf 3288473609)) (node (lf 16040452267) (lf 1144000075715493916) (lf 122059347443786) (lf 16040452267)) (node (lf 1744981) (lf 981890277923356730) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 1130493675550572552) (lf 2056371) (lf 2056371))) (node (node (lf 711652314142883974) (lf 702645108646051864) (lf 828753600967917590) (lf 711652314142883974)) (node (lf 101717107974297) (lf 1116998268757737516) (lf 101717107974297) (lf 101717107974297)) (node (lf 122610245066955) (lf 981890277923422272) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 1130496975293464602) (lf 3293443) (lf 3293443))) (node (node (lf 2080595991) (lf 954846689523990552) (lf 1507360) (lf 2080595991)) (node (lf 1597507) (lf 918833285130829876) (lf 1597507) (lf 1597507)) (node (lf 15369789603) (lf 128649974693960) (lf 15369789603) (lf 15369789603)) (node (lf 3211583) (lf 16845766704) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1138699) (lf 3359103) (lf 882806691161735176) (lf 1138699)) (node (lf 12416491657) (lf 8855256896282189807644) (lf 891817192172601406) (lf 12416491657)) (node (lf 8634058123378647646346) (lf 1026920777310076982) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69826438324327) (lf 1144039658134208598) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 10403111059) (lf 128652189450298) (lf 8191327223218675843084) (lf 10403111059)) (node (lf 16174686383) (lf 864790088797028396) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834291348) (lf 131948912115770) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800631) (lf 137998104789004) (lf 8523800631) (lf 8523800631))) (node (node (lf 84122774184073) (lf 83568655433752) (lf 7969849206241004863510) (lf 84122774184073)) (node (lf 136902151184537) (lf 1053954470104891436) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832738461) (lf 8855392024062220468288) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 138001460477984) (lf 3244301) (lf 3244301))) (node (node (lf 35736342700049) (lf 8486457120597125791768) (lf 7453250307880231714852) (lf 35736342700049)) (node (lf 55531042021443) (lf 8486367063997741006900) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906676901) (lf 1080989262411497544) (lf 15906676901) (lf 15906676901)) (node (lf 3342667) (lf 1130514569895690302) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 548869) (lf 3375445) (lf 1130534361105285182) (lf 548869)) (node (lf 87046201075363972919820304) (lf 981868287690981400) (lf 909828290805055524) (lf 87046201075363972919820304)) (node (lf 55531042021381) (lf 98961818452020) (lf 55531042021381) (lf 55531042021381)) (node (lf 61029808365607) (lf 1144040757645852744) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1155211) (lf 3506559) (lf 999900281473581064) (lf 1155211)) (node (lf 1450121) (lf 954848888547131420) (lf 1071961177267748926) (lf 1450121)) (node (lf 1495237412451287052) (lf 1144014369366540342) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 110621361574202983892762670) (lf 1117021358502264918) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1220629) (lf 918839882200645639) (lf 82473304375316) (lf 1220629)) (node (lf 3691421747) (lf 981883680853491756) (lf 3691421747) (lf 3691421747)) (node (lf 47834326425623) (lf 981896874993221690) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 138001058463756) (lf 16712130791) (lf 16712130791))) (node (node (lf 101715094446217) (lf 1080947480969183256) (lf 111060741341206) (lf 101715094446217)) (node (lf 3959775259) (lf 1035944469373550636) (lf 3959775259) (lf 3959775259)) (node (lf 53332690001999) (lf 1035933474257289280) (lf 53332690001999) (lf 53332690001999)) (node (lf 3260687) (lf 2056224) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597579) (lf 3375457) (lf 16443441240) (lf 1597579)) (node (lf 12013887651) (lf 9371972893730832941080) (lf 891813892429758502) (lf 12013887651)) (node (lf 47834058006599) (lf 9150539922645040398388) (lf 47834058006599) (lf 47834058006599)) (node (lf 16711999717) (lf 9150611993433217990732) (lf 16711999717) (lf 16711999717))) (node (node (lf 918820095354028164) (lf 1080947482513244184) (lf 130851011411976) (lf 918820095354028164)) (node (lf 1053937981793255562) (lf 85767678918684) (lf 14497022040) (lf 1053937981793255562)) (node (lf 1695823) (lf 1116992771199778870) (lf 1695823) (lf 1695823)) (node (lf 9372026984762097385646) (lf 9371999951612480929882) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108525703317) (lf 1117004867103031372) (lf 7453277320681902964756) (lf 117108525703317)) (node (lf 101716973625493) (lf 1026920777309929516) (lf 101716973625493) (lf 101716973625493)) (node (lf 48934106505241) (lf 136347495612474) (lf 48934106505241) (lf 48934106505241)) (node (lf 2056411) (lf 1103489670777962516) (lf 2056411) (lf 2056411))) (node (node (lf 120407060603027) (lf 7084369463003828371480) (lf 891813891624452122) (lf 120407060603027)) (node (lf 69823350956087) (lf 1117015860944044076) (lf 69823350956087) (lf 69823350956087)) (node (lf 1144037465621479582) (lf 9371972915721065496640) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3178785) (lf 1130496976098770982) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10000343173) (lf 3391851) (lf 7453160220494521352200) (lf 10000343173)) (node (lf 1026919682161262724) (lf 1035913683047645212) (lf 891813892698193962) (lf 1026919682161262724)) (node (lf 48933166964805) (lf 9371981916323250487348) (lf 48933166964805) (lf 48933166964805)) (node (lf 1630361895557480490) (lf 9371954912317672259668) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1433735) (lf 116557561364524) (lf 9395503116) (lf 1433735)) (node (lf 4228243499) (lf 8412670146501176623132) (lf 8191327250706466537534) (lf 4228243499)) (node (lf 6107603027) (lf 8855473083357955145782) (lf 6107603027) (lf 6107603027)) (node (lf 1666396739890462770) (lf 9150666050922397696102) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 47830433718291) (lf 1117015861950873696) (lf 130851816718356) (lf 47830433718291)) (node (lf 105015642841239) (lf 136347495383084) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007636) (lf 1144039658134208570) (lf 136354476007636) (lf 136354476007636)) (node (lf 1148555360443678942) (lf 1130511268676403222) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 121506572181645) (lf 1116976278525132824) (lf 909818389160312864) (lf 121506572181645)) (node (lf 1144019320927797406) (lf 7527091336166825705524) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1859683) (lf 1008922871206674504) (lf 1859683) (lf 1859683)) (node (lf 3178801) (lf 1130512369530224682) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1368199) (lf 3252619) (lf 7969732104954111623176) (lf 1368199)) (node (lf 11208532105) (lf 9371756723147742019612) (lf 1071957878195994672) (lf 11208532105)) (node (lf 120410416455883) (lf 8043645207327418089526) (lf 120410416455883) (lf 120410416455883)) (node (lf 15906676941) (lf 1080983764853276758) (lf 15906676941) (lf 15906676941))) (node (node (lf 96766755176584) (lf 1008905281637974068) (lf 972878683977744396) (lf 96766755176584)) (node (lf 1450033) (lf 9371954881531346681884) (lf 1450033) (lf 1450033)) (node (lf 119311307530437) (lf 1080969471201902650) (lf 119311307530437) (lf 119311307530437)) (node (lf 2040053) (lf 1130507969201946632) (lf 2040053) (lf 2040053))) (node (node (lf 18143619768341) (lf 8264843990133075312664) (lf 7453277321781414592534) (lf 18143619768341)) (node (lf 12416639129) (lf 119852807815212) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029609626) (lf 1080969471201968192) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3514795) (lf 1130512368456482842) (lf 3514795) (lf 3514795))) (node (node (lf 6375858207) (lf 1035911484024619032) (lf 972881979022753824) (lf 6375858207)) (node (lf 13624713411) (lf 1026919677798334516) (lf 13624713411) (lf 13624713411)) (node (lf 15772442787) (lf 1035947767908483144) (lf 15772442787) (lf 15772442787)) (node (lf 3342661) (lf 134703463465030) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 1130525565414785092) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 1116976278525362200) (lf 1071957877390688292) (lf 2617548835)) (node (lf 125908377247941) (lf 1116991671688036404) (lf 125908377247941) (lf 125908377247941)) (node (lf 13208400242012121219142) (lf 1144046255204073544) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1155085) (lf 9060401163) (lf 7453340364479616499720) (lf 1155085)) (node (lf 58827026571307) (lf 1026906483658801180) (lf 972885284000301124) (lf 58827026571307)) (node (lf 121509793849541) (lf 9371864823832450269238) (lf 121509793849541) (lf 121509793849541)) (node (lf 140203907735783) (lf 8412724223781565628506) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 46730922074117) (lf 112159246352456) (lf 84672327663636) (lf 46730922074117)) (node (lf 12282405043) (lf 1053941275965161516) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 1144026463994478650) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 16845471756) (lf 16577781943) (lf 16577781943))) (node (node (lf 972861642219094152) (lf 7084360455804573614104) (lf 122055857782806) (lf 972861642219094152)) (node (lf 483381) (lf 119852807929900) (lf 483381) (lf 483381)) (node (lf 69825364451415) (lf 8265123235300205346880) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 1130496975964553252) (lf 3227925) (lf 3227925)))) (node (node (node (lf 7158066364012550996100) (lf 3490145) (lf 1130534363252768862) (lf 7158066364012550996100)) (node (lf 55528357404707) (lf 9371999915328597213208) (lf 999900283486847014) (lf 55528357404707)) (node (lf 56630687883331) (lf 1026919677798563892) (lf 56630687883331) (lf 56630687883331)) (node (lf 2040039) (lf 1008922871206690900) (lf 2040039) (lf 2040039))) (node (node (lf 385055) (lf 1143997877564981272) (lf 7453151215494289850380) (lf 385055)) (node (lf 3020251173) (lf 1053928081825792028) (lf 1071975470918910040) (lf 3020251173)) (node (lf 6375989319) (lf 8855419040162426601526) (lf 6375989319) (lf 6375989319)) (node (lf 202317723713584) (lf 9150612004428334268512) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 99516339626117) (lf 1117009265149542484) (lf 12349243412) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 1144014369366392876) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332287332377) (lf 1053962166686400570) (lf 53332287332377) (lf 53332287332377)) (node (lf 2007261) (lf 16845537300) (lf 2007261) (lf 2007261))) (node (node (lf 981870491076804746) (lf 8412535036313332006936) (lf 999900282681540634) (lf 981870491076804746)) (node (lf 96114251527134608588390430) (lf 1117018059967332396) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1843297) (lf 9372062987713613070400) (lf 1843297) (lf 1843297)) (node (lf 3195173) (lf 1130512369261789222) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 3244399) (lf 8781325793804024987656) (lf 11074117765)) (node (lf 10846928735012479320070) (lf 1144000075715149852) (lf 999900283755282474) (lf 10846928735012479320070)) (node (lf 1477229061188665412) (lf 954863182198292534) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 130307900137643) (lf 8634112170965712289876) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1695919) (lf 123154631229484) (lf 7969732107153134878732) (lf 1695919)) (node (lf 7449600047) (lf 9371900838335818137628) (lf 111063828348996) (lf 7449600047)) (node (lf 5839151123) (lf 9150666024534118629430) (lf 5839151123) (lf 5839151123)) (node (lf 2007219) (lf 9372063010803357253738) (lf 2007219) (lf 2007219))) (node (node (lf 47832447049751) (lf 1053968763756265479) (lf 909809593067241494) (lf 47832447049751)) (node (lf 9076653869361651925158) (lf 954868679756480556) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354476007576) (lf 1080992560946430010) (lf 136354476007576) (lf 136354476007576)) (node (lf 9408965512754617893054) (lf 16442900502) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 990878240020267148) (lf 864774697110732824) (lf 11408850976) (lf 990878240020267148)) (node (lf 4362477601) (lf 8412535051706494795828) (lf 4362477601) (lf 4362477601)) (node (lf 6778806307) (lf 1080980466318344264) (lf 6778806307) (lf 6778806307)) (node (lf 3309873) (lf 1130525563669954602) (lf 3309873) (lf 3309873)))) (node (node (node (lf 40133852274697) (lf 3449251) (lf 7969741112153366380552) (lf 40133852274697)) (node (lf 1450151) (lf 7822239228152575868956) (lf 107763951239216) (lf 1450151)) (node (lf 120410416439491) (lf 8855301946572114755638) (lf 120410416439491) (lf 120410416439491)) (node (lf 69826572574827) (lf 1035951066443415638) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812127763) (lf 112159246352442) (lf 104463000387596) (lf 1812127763)) (node (lf 62125695672337) (lf 9371981903129110954012) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510599237781) (lf 116553870278714) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023543) (lf 16845438984) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233367) (lf 8855139800492854706200) (lf 891813891356016662) (lf 48930482233367)) (node (lf 106115288703129) (lf 128649974579244) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832853197) (lf 8265060184905422045248) (lf 14832853197) (lf 14832853197)) (node (lf 3211529) (lf 1130525562596212762) (lf 3211529) (lf 3211529))) (node (node (lf 12819095703) (lf 7822338305145354944536) (lf 13288128544) (lf 12819095703)) (node (lf 14161600707) (lf 1116991671687921716) (lf 14161600707) (lf 14161600707)) (node (lf 195719848542244) (lf 1144034160575987784) (lf 195719848542244) (lf 195719848542244)) (node (lf 3293511) (lf 2056376) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 1103500669249847366) (lf 1335429)) (node (lf 6644097059) (lf 8486484142194890063896) (lf 107763145932836) (lf 6644097059)) (node (lf 954875284410613892) (lf 8043699249423435006004) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16577847527) (lf 981896874993303628) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017446539126980612) (lf 918817895927611416) (lf 107761266884616) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 1116978477548388380) (lf 13289062470) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 8855392018564662329398) (lf 121509793800333) (lf 121509793800333)) (node (lf 140203773485263) (lf 9150593986731289870426) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 83418980732527781374738436) (lf 125353386082376) (lf 9932374036) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 100059450884140) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 1053958868151468090) (lf 53332287348821) (lf 53332287348821)) (node (lf 25233924214) (lf 1130485979774369812) (lf 25233924214) (lf 25233924214))) (node (node (lf 1269787) (lf 810731501582188568) (lf 10335027226) (lf 1269787)) (node (lf 532525) (lf 131948912230444) (lf 532525) (lf 532525)) (node (lf 140202833862875) (lf 9371927879724791709760) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293463) (lf 1130511269615927332) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483101701) (lf 3424613) (lf 828743704423596040) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 810733698323677212) (lf 7969876236634862157862) (lf 10773348923200854310916)) (node (lf 98531217821732469624815622) (lf 1144013269855027252) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136355549855972) (lf 1080980466318360660) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1187975) (lf 1116978478555529244) (lf 82472767504396) (lf 1187975)) (node (lf 3288702989) (lf 7822338307344378200092) (lf 7969876249829001691198) (lf 3288702989)) (node (lf 14966972619) (lf 9150593966940080570422) (lf 14966972619) (lf 14966972619)) (node (lf 16175194289) (lf 9150639026026098540640) (lf 16175194289) (lf 16175194289))) (node (node (lf 6641530511650192507012) (lf 136348502523990) (lf 7969849205141493235732) (lf 6641530511650192507012)) (node (lf 34638307581975) (lf 116553870164012) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769417) (lf 1026943867054456890) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826438225983) (lf 137998775877654) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236557) (lf 9371765728147973521432) (lf 111061009776666) (lf 18143888236557)) (node (lf 140200686117039) (lf 1080992560946429996) (lf 140200686117039) (lf 140200686117039)) (node (lf 1585320401457315872) (lf 1008918473160097864) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3227943) (lf 1103500667102363686) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221798021) (lf 3441009) (lf 891787497707929608) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 7822230220953321111580) (lf 8781505956480817807402) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 1035927976698921014) (lf 1663051) (lf 1663051)) (node (lf 9224444023324234301610) (lf 9150639019429028773972) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 2214731789) (lf 136348502523948) (lf 7969759128750899150860) (lf 2214731789)) (node (lf 16040468655) (lf 1035913683047989276) (lf 118760544075846) (lf 16040468655)) (node (lf 14698569923) (lf 918839882200645690) (lf 14698569923) (lf 14698569923)) (node (lf 2023603) (lf 1130485978969063432) (lf 2023603) (lf 2023603))) (node (node (lf 84023517546408279781031942) (lf 1117024658312331376) (lf 6272631657866327261206) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 1035933474257109036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 918839882200711232) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3219847) (lf 137999044313114) (lf 3219847) (lf 3219847))) (node (node (lf 2214846487) (lf 9150449835259330035736) (lf 107764488110112) (lf 2214846487)) (node (lf 12953567416) (lf 9371765743541136310324) (lf 12953567416) (lf 12953567416)) (node (lf 15504023779) (lf 123151745466440) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 1130512369932877872) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9731907717) (lf 3187075) (lf 96766150443016) (lf 9731907717)) (node (lf 12416589989) (lf 8412535038512355262492) (lf 7969885249331675054128) (lf 12416589989)) (node (lf 8043708269824413548682) (lf 100061330079798) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129856897103) (lf 1144037459110920278) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10403094675) (lf 126450682773515) (lf 118756651761676) (lf 10403094675)) (node (lf 11216124826914795126800) (lf 9372062967922403770396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9003002018649834406036) (lf 125351037042746) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8121147447) (lf 1130534357481406472) (lf 8121147447) (lf 8121147447))) (node (node (lf 48930482233353) (lf 864774695634173976) (lf 999900282413105174) (lf 48930482233353)) (node (lf 136901614280857) (lf 954875276826345516) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101304989) (lf 8412670166292385923136) (lf 15101304989) (lf 15101304989)) (node (lf 3326217) (lf 138000118136864) (lf 3326217) (lf 3326217))) (node (node (lf 35736342732825) (lf 8043735262827291246616) (lf 6272640672762163413028) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 864790090273521716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789637) (lf 1080987063388209224) (lf 15369789637) (lf 15369789637)) (node (lf 3490121) (lf 138004682702958) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1335431) (lf 3473755) (lf 16845979722) (lf 1335431)) (node (lf 15235063971) (lf 9150593950447406153752) (lf 118758262374436) (lf 15235063971)) (node (lf 1026937276964839556) (lf 8412670159695316156468) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15503777959) (lf 8265123241897275113548) (lf 15503777959) (lf 15503777959))) (node (node (lf 702640716170477700) (lf 1026904286984699928) (lf 7969903241739952013320) (lf 702640716170477700)) (node (lf 95668988559498) (lf 8633941003393546321948) (lf 13557497930) (lf 95668988559498)) (node (lf 1062962225558880396) (lf 1008906378532274230) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 9372026984762366017742) (lf 8855473103149164445786) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 117108525670547) (lf 112159246434380) (lf 90169885884436) (lf 117108525670547)) (node (lf 3557072917) (lf 954863182198259756) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348809) (lf 123151745466426) (lf 53332287348809) (lf 53332287348809)) (node (lf 16711884985) (lf 1130494775867523092) (lf 16711884985) (lf 16711884985))) (node (node (lf 85232590831888008332066826) (lf 8633886957998994522136) (lf 7453250302382673575962) (lf 85232590831888008332066826)) (node (lf 368669) (lf 1080983764853276716) (lf 368669) (lf 368669)) (node (lf 140202699612367) (lf 8855446067257749012544) (lf 140202699612367) (lf 140202699612367)) (node (lf 3195163) (lf 16845668388) (lf 3195163) (lf 3195163)))) (node (node (node (lf 4630618117) (lf 3408231) (lf 6051207670890045292552) (lf 4630618117)) (node (lf 12148056197) (lf 85766739165212) (lf 118758396592166) (lf 12148056197)) (node (lf 1035941177349128326) (lf 9371927873127721943092) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 9371927890719907987540) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1302667) (lf 3892674567) (lf 84671790792716) (lf 1302667)) (node (lf 3288719399) (lf 8855355975473992138780) (lf 111063425695806) (lf 3288719399)) (node (lf 16040845519) (lf 8855464076158700388406) (lf 16040845519) (lf 16040845519)) (node (lf 974931) (lf 8855473108646722584676) (lf 974931) (lf 974931))) (node (node (lf 7822230220957683957892) (lf 1144034161448697946) (lf 111060607123476) (lf 7822230220957683957892)) (node (lf 11437512780695877238806) (lf 125351036928044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930389) (lf 1035953265466703930) (lf 136904298930389) (lf 136904298930389)) (node (lf 1720444884026638398) (lf 1130500273559961622) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 18143888187405) (lf 1008889885857628184) (lf 909817289648668704) (lf 18143888187405)) (node (lf 1144019871287656622) (lf 1144050653250650156) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 123709958095064) (lf 1080976068271767624) (lf 123709958095064) (lf 123709958095064)) (node (lf 3195179) (lf 1130500274902138922) (lf 3195179) (lf 3195179)))) (node (node (node (lf 319495) (lf 3391859) (lf 828752500516749320) (lf 319495)) (node (lf 15503646887) (lf 8486313007608072929308) (lf 8781650071668893925418) (lf 15503646887)) (node (lf 99739700883462732043010058) (lf 1144014369366425654) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15906726117) (lf 1008926169741606998) (lf 15906726117) (lf 15906726117))) (node (node (lf 3288604689) (lf 819754091852234763) (lf 882806691430170636) (lf 3288604689)) (node (lf 12819226791) (lf 9371927859933582409756) (lf 122060286967896) (lf 12819226791)) (node (lf 1531272257522516036) (lf 1008911876090232890) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1859795) (lf 1130494775062216712) (lf 1859795) (lf 1859795))) (node (node (lf 819738705199775878) (lf 7084252369413516525592) (lf 7453232285785140805654) (lf 819738705199775878)) (node (lf 136901614297269) (lf 1144019866924613676) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610245066907) (lf 1008911876090298432) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 1130500273828397082) (lf 3318163) (lf 3318163))) (node (node (lf 4228112411) (lf 83568655663128) (lf 118759604551712) (lf 4228112411)) (node (lf 4765294659) (lf 954862082686664756) (lf 4765294659) (lf 4765294659)) (node (lf 15772475619) (lf 131948912230472) (lf 15772475619) (lf 15772475619)) (node (lf 3244351) (lf 1103500667773452336) (lf 3244351) (lf 3244351)))) (node (node (node (lf 106507) (lf 3383707) (lf 891813890416492552) (lf 106507)) (node (lf 1515685) (lf 9150404801462079504412) (lf 909831590682116158) (lf 1515685)) (node (lf 8634058124478159274122) (lf 1035927976699035702) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 61030076833839) (lf 1053968763756265558) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013723795) (lf 136348770959418) (lf 5682272796012252938260) (lf 12013723795)) (node (lf 12953460881) (lf 98960878764076) (lf 12953460881) (lf 12953460881)) (node (lf 52232775721031) (lf 136347495497786) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 1130493675819008012) (lf 7986798679) (lf 7986798679))) (node (node (lf 101715094462613) (lf 1008889885857513496) (lf 107762206408726) (lf 101715094462613)) (node (lf 16711622809) (lf 1144026463994478636) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 9371900858127027437632) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 138001997414432) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293657) (lf 8634031073187070640152) (lf 7969759141945038684196) (lf 53330676293657)) (node (lf 46734412161093) (lf 8633941016587685855284) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 1117018059967332424) (lf 15369543845) (lf 15369543845)) (node (lf 3375437) (lf 16443228222) (lf 3375437) (lf 3375437)))))))
set_option maxRecDepth 524288 in
private def p35293 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83415353f3842609420cdc19b27e63b8ca0ec0db1ef14fce1448fd29a970a446a553e38e461b74368835327430f6c1df539187c6142421c419ba05a50a49fc8fa9059a066c0e981ef03d63d7c040941c8337508404393f91f5240b4a1793e31f7e066c06380cf27224e84a155391842650a4166805f0e4e1c94a128f5f27220944302860b1fae4cc4a188fd9016618fc3c187570ff6508c7f0855508c60f7421f5391a84a3d7ca1482cd00be1edc3ad878501660784a118fe083374fe47d4902d28424f8c7df8213010e50bca1482cd00be1c9c39287230dba1b6436883c3078e0d84199939127e60d4c12780d1284a1edc7af875b0f0a02cc0f08fe1097612dc3118fd71fb2182c31f8d4903363a729f1c72305b64f8aa17c7250102020c7af8fbf27060b6ca16c029054d50aea1482cd283b3f4c13f828928394e8604393a0a84340b4a1493f91f520b3402f87231e0a4ed403f8fbf284250aca17942d01660f1c06093a19ef207540eb8f5f27423cfaa18c7270e4650947af81e10b5a3f82a17c21300fe0b3402f87270e4a1e0c3c287570eb61efc3db82510c163f5c9988fd90c7e0a5c1588f9104fe3f4aa15d42b1e0950869fc8fa9276a3efc1098f05205a50a4166805f0666093c3db875b0f0a5084a16c07f03a650b2a10cfa9276a3efc10982cd00be0ccc12787b70eb61e14782807f28525084a16c0b32857035c7bc54298e4e1c9425684b1284f3f649988fd6a8435084a128f5f03aa3de2a12c0892741508e39387230b59508679f81d71ef1507e392872317662edc33e8bbca83b3de47c88ee327f63cfaa0dd331203150667b393311ed1505e038800302a1505631f8feaa827024c179877b282321e43e4540fa81602caa06c8670f25502e3c9940990ce1e123e7c75f0f9d001e0038434a80f02040418f5ca80b037477754038cfa2c32a00cf5d03ba3cf29ffcf9305523f029fec8770f214fee02e803701b605b49ccc07101664e643b653f984e63fba9fbc2731f814fd642887a2a7e71c8c05c938a9f2f3e5c76e84491f314fc63928221054d4fbe3028438a7db1c8c1e88343077d4fae15f805f0e4602cc9cf878507921d6c1df87b70666093a9f4d3a507920ccc1df53bda77a1eca9f3c1dd02a14f9643b87b2a7c70f1c9db83c2a7c3086c15353df896e16b29eec8770fd14f6e43c8782a7b31e9c10153cb81de01749e553d581be4f529ebc723078603441e484a727ab08049e9c0b327321e9a9e8c727035b02240d653cf878e0b541ed53918dba1b44032806706a64e429e6c7530eda01c29e5c7810f061e143a987570eb61e9c3cf87930406067c2c08152a79307ac9c153c780be05b40a893c5849e4f0e3ca88510f714f060a88071277f1e449dec8770ed91e3643c878ca77709bc1ed53b990fe21729dbc36107b54ed639293a981164ea29d9c0cf0b594c860469320a7631e5c109824f275f1d7c3dd53ad9102211e43d8846a7571eec059875f0f114e8639393a0a7530b6c15153a781124e829d2c213049d4e8e2d6902ea74303f40d8539f85e64e76059939b8f8e4e6643b8780a72f09ec1ed5395809a027a9c9c7270e4a12bc255901b266240929c8c723018a031c1e3538f8e464e3605c80bb078d216644286af0ecb1d9442c538b87b60f0a9c4c0e100f54e1e378936f0e754e16120932ea7071c9c9c0c08903614dfe25d85aca5f71bc497d43c18de21c5a1dfc3c101960efa408c7250e460b8c35480cd07851f6629b93408ed31da43ec422584460894372476b90221dac41385b2a6fb0e4c522537b89c21d9e40787190ece21ca9bcd36726df4dbc43e537783f216d29bac09b09494dce3798714a6e31bc439e47d190f61f429b5c6ed26d54dbe3b588690e314db637f842b0a194dae187832a96ab2d541c68b3e86cb1c2437383650e414da63788718a6cf1bf439e47d390fe1f4a9b2c12703954d8e0a5833ca6c31b9c1bd872090c32184363480b90de202a9afc7230e0a1d223cdc7670f35206640387d790fe20623b1c7630fae0cf29aec50d26b7201c9acc87f10214d5e014802b0bd14d562be809b03994d4e381852326a3052c287534f8db21b2c984534d85b60a7a9a5c2d905414d262bc8667081e126a9a3c6610ade11b424d53458e724d0e356887d10fe214a9a0c715267f16cc99ec86d10de20aa99dc5192673131426f5337802a00ac20b53358116086c999c2db05414c3e1f6930ea663023425a83ed08fd4cbe376836d06514cb63d9932b90ee1f1a994c0b9017a1692993c7230e654c96034843c8c2b185430e86e4843f030c064802e843b087410f86e4a64701a425a843ca64312dc23f531f897e034298ec57509414c6e07a8138a63315d425253178dce1c1439053158e461c946a853138e0a1c2c31b531185ae1a9a987c08d096a11da986ceeb0aaa3bd22d3c06907ca10fa2d1c5a7019a168a985c245047a00ba984c57d0e654c1e16e82a2a60b088414f53038e2e17bc980c86b106b21ec41a52ff88b2156a97ec0fb020a072a97dc7170e7621a497cc87f10f94bde37a85290e31390e97b8e430a3639ca97bc5210a5a38da97ac6f70e314bce26984d5005d4bc617686b2a5df1604976c4cb0aad4bae28f92e4a5d34ba429085251abd4ba66ad85371b054b9e9738c770a6e327a973c5210a4a31ea972c42b089d) (ReplayFast.packedGroup 6 0x1c9439393311f5e12c479d82c3129e3dd2178c0d327f24f8c13f82f08ea7023439387250e460b6c153802d08fe0334342c3c306c20f1a178c05f05e23b34069902d03360b0c393872505121a149988f4d1f363bac10780dd006e213c3ab82f70cda1d4a3abc05f0f961d6c3b88756909f0aa4a29468585121a147cf475384a21ecc3a9876d0eaf01c40b68f828d0b40b40698f5128ae0bc439486850c1619b433e8ee90d761c8c3ab8a328d0b066ca02820f00be40b4161868504a11d5e0b68f7e8d0b3bbc3d987530eda00dc038816d1f0d0bc69fc86d103363b343918cc5077e1b7406983530eae1c949f5941100ba1c8c1df8333205a0b0c39387250db21b4404693310c4650dc06782db08fe3e9c7e3802b0962182c9e48da912a20954a0087b70eb61e1442780b305e21a12a1bc7250e4e4cc40468723078603340f9847f005a0a9ca2a8fa6a7d71c9c39287231e9a3cf404682db054e0f0c01680cd08fd331676680d327f21c9c392872327d633147a68f3d011a50da662d3eb1d9a034c0cd93f9205a1c9c39287230db21b44a29808d2662188c6628fa7286f0b6c153802d27c611fc1b0942f819a0f1a662c6dd0da233141a9942f28b1331639287272662023402e82c328ae0d84a2c80cf05b611fc7e38f7700560f74258860b01be075c9e48cc51452052c21c87ed280e50daa2cc7250e4e4cc40468723078e03340f9847f005a0a9ca2acfc71f9e182c2848e7ea8a71c94a08d3a91f914fae9fc80d30eae4f8a9f4c7270e4a4e7699890148eaf020c76680d3205a066c16193f90e4e1c943ab8fb11e763dd4998894f09623eba3abc19b0512501413f80831d9a034c81682c30e4e1c943ab82a91e723e6c9f4933103ae3e6425893ea9d9b066c9ce9453205a515431f9411273a3b34256808503360b0c9f581d70eae0aa49f4c27f1ee51d5e109805f0e460a5c3de87bf0ea61d5c3e387b527d20bcaa2bc72306f20d9c1df53eb84260aac9f55455a8224e7481684ad010a066c16193b51eee51541448ee0a8ab075c9fd827f1f1d514e06f80dd05123b6aa28c1d703ba3d5aa08d39d1d9a40b4069819b0e4a50449d48f3ca823021416187250e4618fc109828904fe3b5c79c80dd0552512414b8bbb0cea1efca0882f6a73b4fe406993e2a0230aa477f4ecda7f23b347d54f8d806a01c2766d3f91eea40b49fc819b01a63cec25680850586253e0eb828904fe3b7c9fd8f8c81a74ed406942f59f62182c80840d381a60bd23bdc8790ef524ee9ce82f685eb4fe47da40d3a05a4fe406982f5129e066c39387251d9a4cc449d82a91f3609fc7f54ecda05a182c80a4ea386664e92742c7270e4a3d6c7b4860b26623d9a17ac94f03de5094a0380d303364fe481687290e4e1c94391863f28a23d6c3058f67288a3dbc17a82a91eb209fca2986bb1d463b342c78e84a8a71c94391867505da0f6c6d642f58426017c17a5451a05a253c0cd863f0e4a0aac1c38b42a89f4be4419544ba02a511481542f585861c9439182970f7a1efc3a987570f8e1ed49d28333077e0f2417a867517754ee636393b91065507e1c38d2e929f07bca12940701a640b40cd82c327f21c9c39287231f4e3d7402f860b1f8e4cc4a22894f1f923f3c25681e10aaa02cc3c087830f0a1d4c3ab875b0f8e1fec3db941f049e0ccc1df83c905f219d43368ea6a83f1c94393860b1f8e4cc47e484ad0e521c8c00684630cda19f435d8eaa85df013c04f40d383de5094816819b05864fe43938725283e4cc4a2282ef276a3e9c7e78f5d1f9212cc042894f00be07bca228fcf0e46078406980b3273e1e141e4875b077e1edc1998254929f037c7bb40d383de51147e7855503c2021402f9425129e02cc06980dd01b23b84781943da87a50fa4a7c08500be1c8c3c187850eae1d6c3cf87fb0f6e09541288333001600349c783c7033e117c06081b3090202440528f0285df07bca0f9445284a40b40cd82c327f20bbc49d863f28923d6c4a78fbaa893020c02f821327e6502614b87b5173b21e43df494fa05a4fe40cd941f03de0bbc49d863f0e4e1c942aa8b9c9277020c0f794450e4a1c9c99894251ed23ec481181e1042612cca2542ef8106511439287272662509416182a9129e0bb4177893b1ed23ec481181e100be4fcc25993aa9b2750243db493b8e4e1c9431f902b1b26017ca27893a9b2712b431f902b01061c9c39294490eb61edc9f98f5b1f1a155413f83db1b2551263c280b303c2076c7ab494fa88a50941619449095a18fc342884f0eb61edc4a78fbb12a7017c9f9494f8e4e1c944a9862d129e514474e49538e4e1c944a98ea328a34fcca27c5551eb5512604194450e4a1c9c998942505863da47d8902300be4fcc25981e10f6e1d6c3c294490165511625d9422a83f066ca2282ab283d51363378ea0a83f4fe436886d90c4640b4394941ea8974faca24c0df1f05507e35d941ea88f12c480a541f8e4a1c8c5d88bb50cde507aa22d3b51f99510e0ea81b701660254a20c78110ee1de2a1fc087008a027a577c66f15dd50f6032872b287601ec0be81caa8771caca1cc045008e073a3afc4ad09624042003c7b30f761d4c3af876d0fde001aa1bc75b286b1e14059543381661e043c287530eb61db43f68007800e01caa18c8670fd950be16d8fc0a8571eec41287eea843)) (q (ReplayFast.packedGroup 6 0x2fc02d872702da054410080e929793c2678494251ea14f369e687809df3020c03f8f3d29563be2a5fc7270e4a12ac2578f4d26623d22784c1eb00b60cdca3b8f7d01b605b4038876d10ee1e043c88f09058a51f47e154bd836606ba784c1eb1efa05b406d81ed200a074c02d87270e4a3c2479280eb02a614247fd93311ffa0214a5dc4ab01653c260f58f7d01b607b480281d300b651d4784807f0166521e25584af290d52e67ea83371e7d52de39194b585aa51faa59d40d0f4123f647e8ce4a7b7003c05993db0ea952c641287c4a7c31c947c88fbf01164f82a4ec21b293952be03281f102b91f8e0ef80810fc552b607a9452a957021ca0054a985ae529e35b86a48fc70eac0ce87e3104a1e92a20d441016552963c180b2a947036c7ba54a19f7e0e247ea549f81160882783c1b3036e0bbc783549d8e4a526e04582a494c305a4530549994660802a4bc9510ef952560778150a927132c2c08558a9231c8c0f582d50785523e1c68bea84431c94110548da84a1b74368818d28ba0d42a44c789016612ac25793e91f051f6e43d87daa697016c06d81d704020544a0687aa984721443e14acba70603dca1294631e2e29860b98f3693ff024c4cfc7c5104a1dfa177c08701c60bba110c221269525b64b6899f18460434530496d92da042c0888aca92db27fc089896ca90720943ae53d3a7a6081aa3cc8510f0d51be39183d1077d206e43d881a90db21bc4364bbb8f1202ca404cf63284a3d0a342d4251ec10bae40b8831110d0ba643d880884c70ba413182eb0d0a2eec800546d84e63f92a30cfe526570a247735315854e3f0a5ddd425262a518436e86d106a20d845dd531587922eea47ec3c90e4a520c47e93148f7b1ef499582f2a8c30f645dbc725176d2eee391872516862eec1d28b58a813084c9f8d40927491a16175826305d23d8c39187250d0a2d0c5dd83a516b20d841ea46858d0a3d8a5dbd48319c91a16391872529122d0a175c26328da4e847af426385d21b7436887230e4a0baca39946104c65094a4081eb0d0a0f0c1a9830104be2edc350946f1761098e17482eb0e46098c1df881187a23d82131c2e928c20baca39872504c60c049da8bb71eba09bc39187251eb60b14a24860528f1098e17482eb28e61b743688723078607bc131828506a5098ea398723078607cc7b781ef1e6a074c05f8f5704c609b440893f11eb23b648168f5d280e12cc16493faa8c31c8c3928bba85d751847b182eb0dba1b44391872517760e941d48b5916560d84137834ea9132eec1d48b2aa9071c8c392948307460ea46d654838e461c9466683a518d95186142942505d61b7436887230e4a0d445dd8b2b07523f92175c72516850ba636e86d10e461c941c8931505d20baca399461284a52040f5868507860d4c180825f1a9e3524a3cc6a128dd518617582e907223d847ab94730e4a515c1419461291a270a175c2e907220bac1428f6091fb0e9c62c48fb84c60d3a175d3150dba1b443929425050a0d4462c83d729063392174c391262a1b74368872528f223f4a12948f05d23f541ec82eb19c90ba6a47872505d233941b6839b17d50ba6a479425262a1b74368872505d20bae1d38c5904e60d5a174c2eb05d251f4a12872511f623e47a18fc329120aa41568fad1f2a3c24109827d28ea0a6c7738f250f8251dc0b488670ee201c2a47d425262a1b74368872507aa0d446728c5929070e9c7f248fd9ec23d7c1c894790e4a523c47e8f5905523d7416e94831a9e0bb41ec8ce4a9071ca435d48fd872251e47af948f0e4a23f4132827d1db20374a418f5b019e3d8c7af82c10e4a23ec47c93150e463d74172821305361f043df886710f21edc3e493a527e60e9c30282f90d561a7aa47c725072223f41518f5d055209fc7ac54798e4a4ed4a39946d1eba3d84a2b946128f2270c7ab948d9e6a05b476c546da8e607aca3686851fa5522e37d85890e795226132826b1f2a0aa47ea5487a7d23ff2a42cffd095a401aa3ec0890e4a51f2a41c21b05495206391947328ff07ac1e3547d854a0a8c01480cb270551ee10682a4a8f30a0c13e8f5f05523d62a12c1e9284951d6044872728e951de0448727006600d47848f2528eb03dc0e281aea8e70b8ca38c2d501a551be33a902ca8db07ac39182e701a60b8c9c5c6852715518e0b681691e3521f643f887d26e1516e7ae863f1ed14c369868ed8a743516c17387232742516ca3182e701a60b8c36e86d10e460d4c0f7938aa8d7186435454698e461c94a2c5467857a0afc7d35465897e16a2a31c2e701a60f6c408c723077e097c40842f1895e12ac17854618e4607bc1a283c6a8bf0384a1f545d81ee4f229cac0b9017e4e5278ecf1d02ce3ce2a2dd45505c61c8c3928685019a5166354862d0d491a163918684a8a701940f79452a8ab0b9c0695453868a056aa28d4511e6a075479b501190ee1ef2662ccc520223c0aa1bc16d00e1504639387251f924cc47e354018e4a0a8a9f5c2130c16095a9f1c8670f6d3e3679e8f211dc23b360b48150998b0ad41568f8e94671eac4a8c8670ee1253e02f8f8c909f16bc103475b8c7e3ec23abc16d04011d4e3938725095a12c4178cfb126623eba0abc05d0166502c0ab419b8e4e1c8c28485ad1f75034e17893f91d9a3ec4816819b01a64f8c3a98fa70106) (q (ReplayFast.packedGroup 6 0x3eac7ad8fad037209929c9c9510f9509960aa8f5b02da036c0e980cb017e1c94132531582aa3d6c0b680db03a6032c05f8725036e099613283891eff0a8c7d3426581de02047bf819c84331c8c1e4821906660efc7d582649f73032c05f8725041a084c98a4fab866e400203ac05b00e93dfe39387230f3e21e43d482030b5e168a132c3c90e46086419983bf02da036c0aa81d300b61cac7ad8fad010203bc1d183a71f56272413281b303960674093818b0f421e7c68d8fb910ce21e43c987a902a6145c101426582aa3d6c3958723153206d40fd8f1f1a7a062c2e2421982da05540e9805b0432094c7ad94950f2221dc3b682648ef300dc038426581b602e405f805b00e200c4019809f1e01094e0b680db02aa074c3bc82531eb252741328f5c84a705b406d815503a60334065805b0e461c9410793c10f2e0b344128f710f76094a784c16d01b60afc9e0477980b605b40e994950f2a21443dc879110ee1db406d80cd01961c8c3928779278201c41668005006e2984129c2530c0a1aa2530cfd1293a3e923bcc16d03a6036c132c2c5278108667da872b02aa073402d816d03a60864a4a879110ee1db43ca88510f7205b406d81d3019a032c02d87230e4a4f0403882c5059a001412994ab0c0a1aa47e8421982da036c0aa81d301964f0416294ab1eb905560f6815504323dfc7dd4219a93e09941d78f0904310ebe0418fcc84330864135d49f1f9908661d781eb284a074c05f805b0e4e10dc10c8a6102da3dec7be87e91e360b1c01980f7016606bc3c081b310ee1de404982ad04d5086621b8219075e07ac0e9805b2726000ca3b8151058e503a9e6c05b27314f0e16382bd1fa94e4e0f581d300b610dc7d180b3058e40027d1c05b27991fa677e94751e3510de06d8f8684cb07b48154219875e05540f681eb03a6033406580c5017e016c3938725066608647dd90051f12527c06d816d1f9e3fd404182c704ca3e8c01b821127f601c43b688770fd21d449c99023266211fc80c802d07ba0f9c130800f201e18140a68449086d4e4e06680cb0e461c9425484ad203240bc7cbc6210d513e5631f90228433055410c8f7f9efe51f47d34f7f82aa3d0c17883af1eea05b40f58fad2946074c02d8083058e4e627a1c033006a3c04a3a8f1e85e31c9c39282f084330864784c4b31e124e4a10cc3af03d6016c10c87e910ee1db47a180371efe3e547be4f7f9e8600dc10c87e910ee1db4a4f83af00b63dfc7bb8f9581b650da7c7c2cf1fa13dfe10c87ed10ce1e140e9805b00d6020c1638f8f0166036ca02826b84d63de27a1c2190fda219c3c281eb03a6016c7cb82651efe3e547b98083058e3d0a7cbc2190fda219c3c2949f03d6074c7e0826901063e547c7c05b058e3dec7a1c0db016510ce1e682f884330ebc10c8f4304d2033405f805b00d61c9c3928f9b266211fc7cc83dd07ce14247cb84329eff527c7e082651f1d3d0e1d7805b03d60ccc10c8f7f293e3d0c9fb4f7f819a032c06280bf0e4e1c947fe933108fe3fec01683dd0a124fbc1304f4381060ebc0e982c727f609cc7bd4219a93e0ebc0cb826303d6074c04282190c7e3f0c7bb82cf1f8209949fd8f8e84330ccc1d7805b1e86086430293911efe18847cc82651fd13dfe7d282651fed086606680cb018a1c8c39282610d5208647d24f43810a527c1d781eb03a6033406587230e4a4f0c3548085293e016c30293910c423fec7bf8f431f8d4f0e8038f8b1fa23d0e16393fa875f05540cb826303da07aca1281d300b63cec79b8f431ea6527c06d94bf1e7a020c16380b30f0a219c3f683af06664f0c7a6863f1e123d529e1c0cd0196031405f805b0e4e1c94998847f1e9200b41ee83e704c23d1c3028f41889210d21d7d42503da3d4ca5f81eb1e86055479d949f1e7a0b1c79b80db03a6016c04180b30f0e21443f08f091eaa1cdc1d783cd1e8209ac79f4f09819a032c39187251df3186c354415583da07aca1281d30196016c78481551e6e3d0c7a980db059652fc77c80b30f0a219c3db80cb017e1c949d2824f28423cf20aac06b2786055406d94051ef1055678481ed284a074c02d815505964f04530816d1e363e24a3a8efd00fe505c3dd88252911505e06580bf0e4a4e9412794211eed4f0602d8797104a1eec127800b000a4f029e1cf0903da074c06580bf00b61c940aa82cb278652f47c4816d0f2e20943dd93a5049e50847e7479780b61dd43cb9416a78705541658f0903a6032c02d80db01aa3bf4a3a94ab1e363ddc0b480eb274a4f0c0a854bd82aa0b2c78481d3019a032c02d87230e4a52f442887870f72093c12a80090c0a02cc35494c589664e4aa5ec1551e1250940f586dd0da209241ab819704c652f4a6394c52991364e6c98254a9931c8c62f947d165e0a447bb54c5819a032c39187250e6e3e2ca6486a4a97b1eb43ca81551e1250940f586dd0da209241ab80cd01961c9c39187251962314c39b8c67297a0c043528f8a82ab3c24a1281eb0dba1b44124835703da074c05f805b0e4e1c8ca3b8f7d200a036c0b680710eda1dc43b9887710ce21443c887ab298e05440aa8cb101d21624a6254c98d6e3e2a629c7270e4632c41d28c52a98f1eb43ca81d3017e016c393816d02a205540748581298b06bc0d98202a98721443f054c19eee52747b954bd83a6) (ReplayFast.packedGroup 6 0x3d5480380ef0712068a7cac7371f29506e7a985551e99501e7c79406a8331c9c3928ffb200a4cc42aa8ffca81f50442aa8fcea80f3f0c1649006a7ef02cc3c088770eda01ca9f7cf77036a3c829f0c16902a54f2e02d816d02a54eae131945b1ee14e6e39387230e6e155456f4f8f858e3e3a9a5c0b30f0221dc3b6805b0072112403953158c7e0a6c14c800b073e06727cbc7230e4a3e5a7bfc05b28653db615482f29e0f4cc48114f018e461c9433886791b59314e0b6934a8ebf1d7c80d84a920490f2e3c080b283a70f341c48b3080034fe40004155a7860b047e1400182aa074c06680cb00b61c8c3928f011e0e07bc1e586a50d563db40008f5b1eea3eb47dd82f10102036c059878110ee1f1c62984331f51314e63383ca8003032c39283cb1e0202fc02d80011efe3e2406d8c671fc20f34629820d04260a9c7e74f7f9eda033406587230e4a0f2c354860502aa074c05f805b0e4e3dfc7ab80db1fea4c54153802d041a11fc78a80851ed14c56a038f5d201f084c78a4ff58e4e1c9425584af28313dfe7bf8f868ef3032c05f8725041a084c3bc4f7f81b602040008f6d019a1c9439180cb07961a9435581d300b6319c7fa8f7f01660f349cd82f89feb033406587230e4a1aa405f84ab095e3ee41e68c53041a084c15394109f7318647eb4f7f8796319c7ee40019eda033406587230e4a0f2c35486051e0e07bc780800103a6016c4048f7d1f72401404080db290e3c527b6c72501963c1c0f780bf1eda0b2c1628ff49edb1c940658f0703de02fc7d682c71efd0f2e78381ef07963d067a082cd059e3eb27a0cfbd0596401a1e5c3cb20593bee1518fd09d0b0c041ec43cb886e3c1c0f78f0102aa1c9c39283cb1f7640147b78e851f9e0e2477d84ad09623bfea0d90229df73a147e7821302aa3dbc04081d3019a02fc02d87270e4a02cc3c1878510f2219c3df87ed053618fc811933108fe40641ee83e70c163d048074e8582aa3dbc04081d3019a032c06280bf00b61c9c39282a7005a083423f9023095a3c54302860b087e40621e5c4b3086e05540e980cd017e016c39387250796098c7ad8efb280e3d74a2d80b30c7e4cc423f87851d0a3d9c1ee83e710ce3d943f68f409df705540e980cd0196031405f805b0e4a0a9ca55802d041a3bec03f8f150c0a182c21f8f66879712cc21b8f0703a6032c06280bf00b61c9404080b30f021e1443b88670eda1edc1e58eff1eea3ddca6082a704ca00a4a0b81650666057a77fc4b3086e074c02d808101661e1443387ed07963db43c3885110461e0443b876d1e0e07bc06580bf0e4a4c5439b8eff0aaa4cb61518fc8a62b032c05f87251feb0a8c7e14eff886e074c2c98fcd02aa032c39587270e4652aca4e81cd15be07e40db82651dfd3db606680cb017e016c393872508ae11fc01683dd07ce0a9c7e28fa71f2650421e5c4b3086e074c02d808101661e1c42887e11e0e07bc39386d90da21c941e593310c463db27c9c60b1e813db678381ef0966074c02d808101661e1c42887e107961c8c8008737071235349f48f478c163ed21e5c1d30e4e1c947a383cb1eda3ff21e5c73707120f2c1d64f478e4e1c947be8f83071218fc2aa8d2e9e0f000405f872501963c1c1518f3c9e2b4eac1284f0780023c047a994bf1e763c1c0aa8f350102074c06680cb00b61c8c39282c51e8e3d54354860504a21eec41287891e293d1e0008f3b058a3c047a994bf02aa3cd439387251e8e3d347b6c5550c7e507a7a3c1551e6a02040e980cd017e016c3938725266211fc7a483dd07ce182c7a38449086a1fb443387851e2b02cc06d8f369e0f032c05f8725041a084c1538f3c9e0300040f88f5090bf217c12a4c67819a1c9439180cb294d314e15f80cd01961c8c39286a90d4a1814355825110bf4cb417c4779854e3dda21ec87b10be1b1a000c0011f0d094e393872318a60e8c1d38d3484331c9c3918c671b2e0ea466e41f58b1e336a000c1f504323ed40f9816d01b6016c21e8f0704a61eac3d6886710a21dc43c987b70f0e1f34038816d03a6016c0018153019a032c062805b00024f847f082c527e6142430284431fad0006002800101b6074c06680cb00b61c8c39282bf05f202cc12886ab0cee1a948164253887a05b406d81d300b608040d982530f221e5443b88510eda1f1c3c387b900e200c4000800500663f740e980cd0172032c05f87230e4a0afc17c80b304a21aac33b809f0d4a3c52129c1d301b605b410081b304123c1c391825306660efc21e83db03e6055402d8f011eb23dbc2d887791eda054c07480eb1e32014c193818b026d3c1e391825306660efc21e83db02da036c0aa81d3019602fc02d872504ca1db43b8887710ce1e443d587cb041208047808f5f057e0bcc15482a31eb93c060d981f303a603bc0da81b702a61de478993951e611de639387230b021624a2b8a18887b094c19981f302da036c0aa81d3019a031402d946f1ec23fd404080ef0ef23e4c01b820f04ca1db443b87510f22003c0a983dd0a1210f47f4477982aa3d84040816d01b6074c02d949d1e0e3f049e582c5016612ac25793e91fd5099602d877883eb40040e9826503ea05b406d82cb278107d6132814302aa07d410c816d1eb63eb4077931526963c040d981b5272a3c7a7d5c389075509960a1815503ea)))) (q (q (ReplayFast.packedGroup 6 0x519c1628fa88443000411082d305fa129c9cd941f298a40b42569018a737129c25484af20331c9c391902b203e521c2d442fd84420b4c000901905f93e56393872307121cdc69a42fd84420bf47ca5029897e40aa7cac221293e0a3402d808120023e547e6501983be5142732cea71d2616247324fef8e4e1c8c69a8d2b0b1234727cac389058e02cc3c188790f3e1efc0d081a300165062110c22105aa00043918fee9e0f00140384d939b2602ca6a9c2c527490886800828d00021c9c3918221094e16b439387251aa6531481784b1095a3c1c80c4d53894e51aa110c22127ee0a3439386d90da21c9406180cf097612fc25b940f29563ed480f86230c163a7431f93ee84433ed40ef808100b640a4a358f4101660a3439387230e4a0884998902d1aa60e246978f951a69354e3928727266210840ef80812056354ca0882d12911354e034828d00021c9c3918737127e354c06882d11f99354e0cb872b01c6528c7c381cd1a5b06dc9cd42219e820a3439386d90da21c8c31190190442182c6968ea107121cdc6a98fce84431e0c43c87bf0f3e077c1468081044140a614687270e461c9406180cf205240ac81687371a6a0e249f7c2a31f9908861108389042650640d05029819e077c14680810002016c25c84bd203e40ac7da901507c60b2c05987830f0a21e4433879f0fda53249c884351ea2112c9f79028a9931c8c39294c8a99b1fac3fdc8790ff5532e046847aa0331c9c391901920361cdc69a83891aa63f1aa64c6050d6e1a829f7c0c90dba1b449f7816302ba06141a753ef83be033c06180810e4a00a407480f5054e068c0cf838927dd4e2e8168fb98e460b8c000938a94c302cca05815290bf000402d87230e4a0b8c1e183c70d4a1aa41e483330d56181430c8fb910be3eba146c28d0e4e1c8c0008a610b5951460cb872303aa51447be8349078d531e39387252983023423f4a6194c20a3425f900101a6000439180cf14c240047f7c3c307a23fbaa5fc337297b18fc62c54ab89764052530c43714c152a603382d301a13e4e80f902d0c7e3e4aa53cf771e8e3bf2a51cf0f1e8e3f3298ac79f0f7e4c527c9c4210db21b443928f931f69402e04687270e4a12dc23f83e707ba00ac01082c70102000402d8fb52016084c01c844900e61db443b87510f66003c9d280ed01de0ccc7978f5102b605fc7f74a618e4e0a34391800127be2982a43c08d0e4e1c9423f83e7004211ec39482d301a2038c98c4a61851a0004393872314c2129c2d64f9785c23e5aa38c3cd19c951ae391872529513be639187251df1508602d9420a8330e7c14a4a6194c20b1c04081df00b602cc3c188790f3e1efca0c9315203d403e17a900ea62b0e2416381df01024c5277cc2e11df1506614680010e4e1c8c2d6940f897e40b29fbc001284529867e68a6105193e66045878510ce1edc3c088770eda0b3c000805b0e4a0a94014820d0436093c7cc8333066e09947a4816502b54fb611a839505e54ece39387232766515a530c08b00021c9c39187250b5a033c15142218f0a219c3db878110ee1db47e8808b04423ef41d08f410002016c3928a6105a2083c13282a7049e059400f802906660cdc0ad8f54a6970cdc9e04ff985820b2c7d44fe98e461c9416e946a9f8b12fc2d64f938c463dfe3058d489e8f0b44a554efb8536002c0ce428d851a40aa6a9c08b0e4a1a0e16882a2851b4fe414642fda7da3fba146c683290e4d2c7a3828d05fa037480082d51fb90bf69a594870d063d1c146808d0e4e1c94067847f07ce0f7415d94c503c2020402d80b30f0a219c3f69471269640b402d94191f5a3e4c7fc428d8e4e1c94998828d07420e2417286d10db2188c39187251df61cdc6a68d510cda0bf46a94f47886e4d2ca62808103c21a0c7a3902d0592016c059878510ce1edc3928727290e4cc480a82c90002016c3918fb52002084c30583c70666095a7a3d34b290e1a0c1c4902d0e6e1c8c3928d510da21c9c99886d90c4635343368d530e523d1c35d44a587ce038c2524f478e6e1c8c39286d10e4e4cc436c86231a9a3d1c1428fe89df70a147fb46838e4a4d2ca6281e1010200043918efb205a3dfca4f940f1f860b7c1e383c3294e0ccc1a483c91e7a3ddc077850918a6055c0cc8d250d0634a27bfd34b1df640b4a43808d298a078404087270e4a3f347e280cf05760b6c168847f28323eb47ea83e70c1603747bf8ff89f8b3f34a438725011a0a8a77dd487011a4d2ca6281e10102016c39387251df6033c15d847f07ce528ca4f82d3281e3f147df8039089203749fb54a3a90e023439387251df6033c23f802d054a528aa0ec0dd2839528e9a594a31fa13bee1358efaa94f03547e694ab1e1d3bee9a58725290e023477d82a329471cdc9a586d10e4a1c9ca4393310db2188c391940f1f4e182c1c28d4c9df702343928efaa913016c392808b04420a9c7d8801f005a08341668f150c0a10fc17a545b92a21f029a5d34b205524ee34f86ab055624ea9a5d45b05ae0aec06780c10aaa0784040805b0e4e1c9480f933108fe0f9c7ee901520160374257934a9eff11247bf53c780021c8c1e383331fb2186c15e8fb104264f1c7c141d3855a074aa2dd45b290f155480f546f82ca0572a2dc4b928d1515e392943381160a8aa10c6051e29507e7cb9014a00f) (ReplayFast.packedGroup 6 0xb4c74e902d0106403a49dc725019e0a9c76642f188421d7c1108f711ed23d6c17881d91ead0bc6305808504423d7c06e805b1e2a083c7ac827f1ec10a5614a8ef9052a129414a80010e4e1c8c2d68253052a3cbc49d8089284a0004a0e8727036203dc79482dd1ff2016c7878fa71e863cec78f8fbb010605a417893989e1f094c14a8f2f12760224a128001283a1c9c0d8801d01ee3ca416e802b1ff23dbc478843f1e1e084c041805b0c0a50849f984ab0f763d4c7988825066e05a43cb4f299ff21c8c39286a90c323ebc25288f19e9223c47944f6f9e4223c479e493b9ff2088400087270e463da47ad85ad04423d9c7f48f5d042602147af80dd00b61c8c39281e71ede3fd4a10893a9e5f0a5477c8295200e50942528253283a1c9c0448001036203dc7fc946905ba0b4c78bcfb11e1f3d3479588f1866e05a49e044a58442000439387230b5a079a169c3e3095202147fc8727011200040d880f701d2509402d80b30f021e0c3c2887710f2219c3b687550f261edc16984a503373cec78f819b27c112963938089000206c407b80e9284a016c109800f006a3c5c23dc33727490b4e3938089000206c407b94251e423cf41698fa6852b033c06187270002401c0d88029284a032414a861b08f505569e181551f7d11ee36e86d104c209cc1a84295819e1c9406187270002094c80381b100520a9c07b80e9284a088425f81e7086e129c02d8ff9052a020c059878110ee1db421b8fb51ea23cbc169c169129d094e800825300021cac39387290e4a3f1c478949f05a61fb480d808d08f611fc25294a891e33f1c11080010e4e1c9478788f1011a4cc423f8f67005606c2478cf0f04a63d047e380010e4e1b743688723260e50943f683570b5a23c262fc05b1eaa3f447de81e3066e4ec47c648f185a2509411082630e46079c8169391282223c47d88f4d0e6e0cdc62f8291165d4e463938089000206c407b80e9284a0884131805b010a12b431f8fa71e423cf40b4833702a21e5442887870166036c7bb53078e4a406c341c08b0d053c3e7e380010e4e1c8c2d68f0e8fdb1cac39387eca03708849d54fc784de3f1a805cf3d18a63dda803c2211ed53f1e1108fb903ce033c061825300021c9c3928f411e1e3daca1281b1005203a407b82a7273a10dc7664fb9819e030c110826300021c9c392940f096e3dac80f81b10c7e00a41538fcc9e1f1b4412986d90842188c1108723205a3dac7da902b0c16509439b8f510a123a0a74ec6d10db210843118fcf1e1e3a72766c4a70442098c02d8295010602cc3c288670f263e3431f8fb11e9a3b347954f8d80b63d547998ecd1f790a5625380cf0186016c03582951f4e3cf404283370166502c7c64f9f83c63d547a68f998c7e3cf2766c3371d993c3e7e8860b1f4d3a763918fd11f4e3cf439b83371991094e12990008fdb02249e881b1003a03dc3f680d084a710dca358221097e079c25e84a70186094c16380830002016c39380b30f021e1443b88670eda1e4c74e8f6b205250940d88f5101d203dc77fc50927c23cba74ec2210002016c3938f67284a06c47a480f71e5209ae01a816900e1094e13582528fdb038c0e8475ba7ba1db2146c22100021c9c3928f631f8602241464253a8d6094c16b8221018612e425f84bd0eb63a7414a81e70596021425382d70442016c059878510ce1fb47b59029299250949c88f509d3b088400087270e4a3d9c1468fc68eb7088400087270e4a3d6c1468fa6852b088400087270e4a3da47e4828da85a06c20f3c1e303ce3d4ca128f6e84a7035406d94a6844310dc110825301a60a5412987250e46129c171945884a70a54110828d0e4e1c8c392875b04a60a9474e83891a5e34d434083d91f163a7e1e68cdc9d3b0a5412987270e4a52148169331288d34c62d6900484a71d6c14a80010e4e1c948008253202a4cc480f84ab2895094e14a84a71df212a4257901f201640aa10cc25304311d6e983875a91e70f3410c48f18e4e1c9477f475b852a1c9c392902d096212b480a9331203d0a96a148fe2852b088414a80d3052a08847dc4295a0020a9414a8221051a0e2439187271a6a1c9469787290d7634c481642a584d60a9214ad4270102016ca0f8221054a527c0aa80b30f0621e43df879f04d6400414680810e4e0e2447981a30342002c07681b3052a0ab41548f2f1e1e3e7c77c8053017a027a152d427283e020402d93ef1e8202cc3c087830f0a21dc43c88670eda1f1c3cf87b71d3a0a94800828d1e821c9c39283891a5e4fa4478875b1f7923c6a138081051a0e240d1800301d21c9c47887231a6a000402d93a527e601c419993f702ca056c80342a5a0023ed474e94270102016c9f78f4101661c947e6808b28ae3a7c06380cf0c0a406c7cc843f005a0a929fbc7270e4a19f433a93f71a5d406e221901a9d3f022c39294009d3b4fbc110828d0da21b6421086230e4e1c8c39487251f6a1aec816860b1d3a3a7aa13c1df03aa3df29f7d30704424f0ca0f828d0e4e1b743688fb52002084c0ef838927de0aa47cf827f069e0f541298cdca60f1c947e6808b260d507e1108fdca8331c9c3929426a80351ec78a53f7874a0be29f7c08100b602cc3c288670f6e0a349cf824f0666094a9cdc60f087a20fa74ed44d1d3934c63378d30a033033c061940085fb)) (q (ReplayFast.packedGroup 6 0x1e0c43c879f287e079c0d981a1033a03bca0d41fb9fba3e1c81580df2975079e070943c8123066c1ec872b0e4e1c8c39484a1039a3f1439587270b823f341c4902b0aaa2a2c6838d2b19ba2cec04881fb1df9066e7b5819b03ce000477582831fd5079e1538f410e561b7436881e706ae09aca4e8f47039a0a1c04080010e4e1c9476f8ed71dee3b6c76e8ed300be0cdc256803d036e035c53d944308b229ca135c6dd0da2079c1ab82a704d5079e15381e703e20a1c000872b1dee4c3477a8edb1f2a3b847a381cd1a5a3b4a15dc5551f2a40b2153cc6703cd066e000819a84d70a1c1354295871252f2135c0011dc20e2413541e78e4a1a0c0f34293a882025a147ca69074e2a0a135c0010e4a3b7c76b94bf1ded094e107824e83cf079c129826b27550a3617d80d084d70a1c00087270db21b443928edf1dce3bac77b83890c7e34bc98694450c463dfc77442539ed651ac0f384bf2002407c81483890e5617042aa8fee8443000477741e780023b841418fc083370a1c7734001a7f2401c0f3819b01a6066c00087270e460b8c1e183c707920ccc7e28727011200040d880e927a206cca12822104a6314c0f28f8884a73cdc0ed8f5284434fe411081e7033609ac0694221886e066c12980010e460b7c1e383490686527c1468727200e022400081b101d24f440d9819b0e460f1c19983c307920884131806b159652348058293051e25d2146c19b04a6000439182df078e0d0c1e1828d07b61c9c0448001036203a49e881b30336517439182df078e0d2419983c30792527c033805b0fda2b2c80580bd094e020c9eb80b31e3600d47d1428d8336094c000872305be0f1c1a182211ec1094e0cd86dd0da2094c1469425283a5244a5b83d106a50a3606d82211ead094e0cd80010e4e1b7436887230e4a094c15d83c3078e0f24199828d011250949e881b106a606cc01480e907a20a9c17e900a851b066c000872305760f0c1108f5b057e20447af425383360004393872504a602240d880292666079c0cd80d3051a129c3938253011200040d880e927a206cc0cd942503ce1c8c39282e30d520f0c1e383c90666402c42f84a9278e3d32146c19b04a651cc3938089000206c4074802927a206cca12819b00b61c8c39283c3078e0a9c1e483331596402c04180b30f021e1443b88670f4e1e4c10081511e6d094e0f3819b04423da47ad8253095a4e2a129c2211ed202140cd800100b61c8c05993b50f0a406c7ae886705c61edc75183c683cf066c11080010dba1b4439182d507860f1c1e8868506a5066e110800100b61c9c392825303363d8c4048089284a06c4a0e8029005603a407b81e71ffa4cc423f8ffb019e129c25c84b7051a0a9ca0390050106079425280b283cf08840cd88091ec61c9c0448001036203dc792816904a65074a3b8263010a079c7d6949f1f86055431f902d052a4f340f2900505eb12fc77c4295894e12a47cb8ffa83cf08840cd880903ce075c7be41e784a6066c7ea822110123d8c3938089000206c407b8f2502d250744a7876d10ee1e0415f808500b61c8c05984a7095634c20cdc25304420004393872303360a54a4f815503ce1c943939331202a1c94393808d0002016c17a90070362507401580e901ee11fc25384b7094a0ebc05944a580b61e1443387931ea23bfc81542f5a84a401a14ac727033608840008723052a079e9ef81e6852b094c7fc87250e4e066c998808d08ae0884000829528323d9c7d780dd284a06c407b88f0852b066c13587250e4e023400086dd0da21c8c803942503620d5c015847f096e3d447da902d20560cdc39b8509195109ae11080010972531c01593831ed5066e1108263052a066ca4f901b284a3e7c14a819b293e406c3938089000206c407b8253283a50947c7805b0e4609ac7a68f2b1f9200d40b480831f4602cc25394c50b5a408a135c2950336527c80d8727011200040d880f704a65074a128f8f00b61c8c042826b0166129c25584ad274509ae1108263293e0bc402d878110ee1db417a863f04d63c8217ac78110ee1db402d826b1e65066e0cd829504a6088400087270e463d0417a9425094a078c0f3937f1e911296129829503363d0417a8727011200040d880f7283a509478b82951e82094c0cd82f528fa1c9c0448001036203dc07494252722317a17ac22100023dc480d8f5f1ed23d9c7ad8085095a0bd4a2281e685eb0374045822100b61c9405987810f0a21dc433876d0f6e0bd479a833728f6093a17ac0dd04420bd407a8f19129e05cc7ab42f580d2022c110805b05ea09940388f59006200e410d802f07ca3d9217ac00100d251ba0cdc29504a60884131819b293e406ca12941d05a63e7c80d84210ebe407c7c7805b010a02cc3c088770f4e0884131942505e21c9c0448001036203dc9e881b31f9a18fca318f8b079a0802178cf991ea90b4e7ec8fbf0c7e3f8a0cdc2210336079c7dc84a48337094c14a8f4105e21c9c0448001036203dc0748029284a5074391893b0b5a0a547a0825305e20224a12941d0e4e00040d8802901d203dc49d84210ebe016c17a80b30f0a219c3c9819b052a094c7a082f1284a1b74368835728fa0b4a17ac6d108421b643118085204a3d3481182f50a1224d2169c2f101125094a0e8727000206c401480e901ee24ec210875f00b6) (q (ReplayFast.packedGroup 6 0xbf60ef808100be0b2c17e90752486459c86c8389042603bc06a803305361f043df886710f21d643db8783001e095c05983af87ba10b430284a724e60e16034844485fb0b2c02f808105fa0e0e1c4821306af0a6c3e088670f6e4e9217ec1df04e34594138907085eb46748d090bd233e017c165807f055a5022178c26b05350a8e38f854e84e33c248e6426b98461e8a133c08100be0b2c19b9167208e459485a80dd0712084c01982ad05361f043df87c510ce21e441287710f921dfc03882f3012607dc8a742198596017c0ef8fab274a1edc43387de83cf48a419b917083a716245c741b18fca1ff20aac8770f3902460f38feb03ce3f9404881f503ce07f404281970dba1b44a12835104c60f5410c845b0362527c133815503a605547e98f7b03c6017406f83cd27fe4e7a0e9c085284a3cdc79f82f5079a074a0d8c09103ce07d40fe82810361079e04881f503ce000477582711f6209f47cd820f1ffa3fe4a128f4d00ba0cdc12787b310ee1f1c36e86d106ae3f640cb826307b23e0c06f83cd18960bcc148947d1f91079e14482f083630f64a1281e70dba1b441ab82f1010a065c1318ff90432116c22e845905ea078c0d880cb017209ac7bc8f751ee60cdc3bc94170f7620943c4875d016603643f480eb054509ae0f18ff9284a079c135947505fa037c1e680b3273e1e0443b947d287e1e9c0d9838284d709aca2b8385079a33149cf43859e0a3e447df82b1007a0a4a0d8d42503ce3fe417a80890e4e06c407480f7070a3dd47b98f1b066e083c020824f001e520c3dd43858e4e02240d880f727a206cc0f18ff9284a079c17e80df079a02cc9cf878110ee51f43d383838402059c78e82a91e410bf60f38fa91e463e44a5c820f278a0b4a17ad4251e6e3cfc79c81d901be0f349cf82a928fa3cf2178c0011dce3b8c16083d928fa0bd20e9d49f0e4a01844868f4903a60bc217ac085284a000477194051dae3b6c02e81e3079a0bd476a80eb02ce0bf40f68ef5095602cc3c0878510ee219c3d38793041205440a983330b02086217ec001284a3b5c02e80850e4e1c8c9e881b304021eb442887870166129c25585ad1de90bd60008ee11dc651d476982ad07062cc2169c0eb02ce0542152c02b08390a8e020800e852b00ac00a841a83fb000477241f5850e08820f3c05d00be3cea048c0010122079c76c82711ec1079e0f3946d0121079e0fe83d90122527c391872503ce3f647c18fc9079a0e246758ce503ea0bd4812866f0cfa339c3168ce284d7037c06b8f0483cf02440fe83d904ea527c0008ee304d60bd40f341fd812209b411041d3897a3e5a048c0911ec200041448ed8812302440e941fb80024caa0e9c00128c1066e25d8622812302440cd8ff90dba1b4439283d903a602fc06581fb1f623f647c1805f079a037c21b902303e20d5c7a6833718960e2499641fb83a6032c05f819b01221c940fd81f105461b74368835707b23fe439281fd054a3dd47bb8f8b1e6e0cdc14a42a58432077c04083cd01be2edc22d82f100ba02cc3c388510fc20a9431f83851f4d0a960ef8fbd1fa20cdc7d541fd8e4a0b4ca5088fc83f7066c1ec8091000207ec7718fa91ef20a947f18fe100be07f20e9c19b07b202447fc81df01020004393872303a63bac7d88fd9204a3e0c02f83cd01be0ebc21b902308fe40642d482fd0f5a21443c387cd01663c04219447f9fb23e0c06f80810e561c9c39187251e160734a2b81b7019e2a8454f85a90d0216bc9e9443780023bac0318f83204a077c040872b0e4e1c8ca6287370166365c6758781033221dc55087a72876073410080e105c90ebe7ec8f83079a40941ec87230e521c947e4838919ca33ac33786bb19cd074e0cd81d31fba4ecc0fd4385866e0e1462542fd8b5e0384022806304120b960b2807a83f7066c1ec80910e4e0b9417e83cd03f63ef43a98fbb0aaa242c0fe42fd85fa3e220fdc3d903f6017c25683d903fa40aa0fdc0df00be3fe40ef8081205e53142aa80b303f623cc3c2833310ce1edc13e824f041e3e92172c0010e4e1c8c77b8edb261a3bd41e687371b2d0aee02f825083fb3fe40ef80810e4e1b7436887230aaa1cdc0fd82191b2e0d5c0c18a1903fe07f42c980b328f2208a0e9c19b07b2024417283af03a6079c03182bb010e038406884bb1f9a0e2421b42bb833602441ec83af0e56073415d81d30e4e1c8c2d68389097610de7c9901485773ddc78183cd036e28f41c88a8283cf00043928ef71dc23b6c31f838928e1074e0cd809107b23f340e9826b1ff2079c15d8fba875f3fe4391872505a63ea47df94a11fc623e46a88ce50e6e0e9c98a8fe110f21ed4a2293eb1fad024604882dd28ad0bf62aa828903f5024604880cd0e461c9406594588123066c04882fc8687018c03d42fd9f920e247ec87270e460f647c183cd1f8a07d63938cdd0e4633ac0fa9022854f060c03d41d38e560734153838905fa0d0c2aa8f8903a63c4a1a1c72719ba2cec1e682ad1df90bf63938f791e0a3f840db855515150a9e3938fbf1e063ddc7e781b7079a155454e426b80021c9c7708ee31db64c341c48e9e812302447d3838903363ea4393872307b23dd41e68cdd0aaa3f147dd41fb8dba1b441a783d5043102460cd82211ff21c9c39180911f8a079e070805f03be02047e6838903f6) (ReplayFast.packedGroup 6 0xbd40bf927e83071ef414b417d83aa0f3c104407b80f6060c93f407b808a0384032807a81d3199c39940b3834605f40748339058202cc8ce90bd233e465403f82ad0426081a059c1df03ee017c059907121aa473406e8033079a06dc104912502be059417a415fa93201c2059c2c100ca084c059843102bd07de04082c1244641ac8e390d1071203740db8033055a07da074c1a301d20ce68d09225248602040ef83890596084c14d87c5104a1e9493091d10672449c0bf833905ea449a19cc08101da06d40ce40e982fa068c074919f244641c40ef91cd079a082489282f502fe492217ec5e5005d0bd607a821980ca057a104c0dd02e606d4a4c894e81d305f40d180e905ea46dc059c21300be059404182c100ca077c1c4843705361f043df886710f21edc3c187a90f921f7417e818102fe4a848ed908101b60f34104843304324fcc05983ad0b620ce433b934485fb0e240ef805f02ca020c1609039222a03741e68209086602cc10c93f3075a0ce433b858d26890bd6160906b233a471c06e81df07120f34172912102fe48a2074c2fd236e019421b82f501d110de160808304260e2414d87bf10f21e0c3e088670f6e1dc43ac81df00be03b417881b520b2037401a80b327e6003c03984a70c0a0f74212843f23d903a6160808304260e2414d87bf10f21f743e487830f82219c3db81df00be019481c911501ba0f3405993f308660eb425386050d5619dc39a91410d4e02ec06580e902b50bf6160806520d646748e380dd03be0e241e682e522420bd607a815e85cb05cc0da82e504010a9e06e894e82c301940b040e981d20054160808705e206cc04f417d834605f48d0922524860b2c10982a721b2474406b81b705fa0ac4900827d24c10a9e153926082fb068c16082f502fa467c04091cd01be0f3421b90d5036e116c222924888b700c402491fd056a504a222c18300ca111407a815b017201ea222d0d5224a00ec8e6919f036e037c0409413056a09f48fe4437854e49220d0c57d039505f61608083042605f40d090bd232a0ab4103c2970f7e21e43e482068343084c16081a121c6476c06c82ad036e0bf2218c0e901ea0bc41c1c383036e06d48574383a18a06ec88a41a18426068415682a906af09f486541a183060b04041838905361efc43c87c90f82219c3d88207218a036417e81bb0342011c88a42fd81060e2414d87c5104a1dfc17880030125081e16082fc834306cc86281bb222a03d409b831b064e46fc01e823482fb05f415391a882fb084c041805f0582077c1c4829b0f7e1f1443c88250f061ea43d2835705e2068407480ed054e0b04032912d23b605f406f83cd040e056c05981f10b064a8a1abc0e107050bf606f83cd05e50a9e02280e100ca0a9a178c08303be0e24178819c85eb488c8ce8267a38e0f3406f83890582099c91442e581061eb43d4885110f21f0c3cf8efa84cf020c13e91f904220aa43de829a83ef27fc14c41a3834607dc91892692362494c8bd82bf0102084c8f280df04ce43b415681b7052e1f14412877f012600f41294267a4fe46c48f280ef03ba020417a804501c2037c03182e504cd0bd6154827d2421099e10982bf00be018c14b94490f821efc302886710f21e4c3c18153016610c4253826684a7484413e927e83ef094c8d092252486459c04081df071203bc1658213066e0a6c3e087bf0f8a219c43c88250f261f743d284371f5606740fb91d084a7094c17a925b05fa0a248b842fd866e084c041805f05820bf485e82ad27e10bf619b82130106017c160838906ad0bd61609223233a457c868808303be0e2407782ad05321f1441287a505fa0672129c06301c2011417a8445233e45941728337086e1e5442887b90582492402f827d04a647f2222c2c1088a452c19b82130106017c9d287b710ce1f0414b82a9233609f48d444458426020c02f82c107120a6c3e087bf10ce21e43db87c9088a037c23d914e888b017c16093a503ce0cdc13e914f22b20f347b6443783be017c19b949485eb467417a8165085b0114031938885eb488c07082f5070706cca1f42f5a2be03bc02e81df0712020c160819d0f421e8c43388510f261f0ca4a829b03ce084413e91f88347068c95f4271805a00ac1239349027d099e22192b88347068c912922320d646748af80830712077c0778267033a06e48e3426781ba016c1c4808305821e843d1886710a21dc43e1829b000a50dc8e34251885a077c06e805b07120b04a4a879110ee1db402d80830f2e20943e28f070535068e133808700be0b2c13881e7066e452c8b3904722ca02040ef80dd0712084c14d87c10f7e1f144338879104a1dc43d887b70f061ea43e487dd0f4a09440598605094e068c2a982f52312453c1e68433075a0bcc35586790e6a0aa48c591590d4e013c05d80cb013e16a40d9884e85eb03740598591075a0f348a741a381ba02040d181a101d2000c07681b300e244140b2804d026e0c6c1939159055208d2138c27120a246848a581e31e124652138c2cb00be02041c181df04e2490a133d2bf05ea099c912922320d6467486882c101060e2406e8033055a0a643e288250efe024c17ec1b7238d099e19b826722950bd695f82f5257e02040ef82fd244a488c835915f21a20b041c4805b055a0a643e088670f265254216c16d238d))))) (q (q (q (ReplayFast.packedGroup 6 0x10615f87f30fea0104408d031208e00ec0bf90388083037c020817f216a0ab40db87bf04fa4562020c0df00811fce10982bf00be0a24077808101be40c415681b70fe60a5a020c383008244fc01d835680830aa43df8041215d1fd610982bf0f920a2481847c981be06dc3dec2ad0f7910be20d86672639061e0c39278875f03bc162821300be01c43b693e50796196c1d78952875705cc0b6912702fe459a0c3c28900f6061c911919f20e20afc04080dd0f9244940bf916503ba03bc8e683ab02da017c1078265006e1ea43b6876f0cee129c9fe93e507ba054c15d842f0c0a0e1492c47c9a33e1f248e6458787ca4c92172c02d0831061e8db82e5030e05942c342e5a47a0a2403d91f105ca41443fa910d02fe452c0b687f704fe466a3fac213057a05cc153876d20222042172d1f1247a01ec0c382e502fe161c2e9c16d230d161e13f87f724390b96172827f0fee1fd40da911c89931b9c39942e582e605b44049104846f0f2c9ec41a185c61a9a0c3c4c900f648f48f881a1213a01340c383428343132417281650ba640e40da80ed046e06822c1c5870b0620560a994b3033d1fce0ea87c3173a4fd43a494a5033e080c25385530b0616bc85081f30b490b9617284c981c24272172c213057a1fcc1728297055213240d0d063009e068404f47e98fd20ef2264c04509910b9610982bd0f824f8c127833305ca40e40b38805208d204615582968fe70b9481c81b501da08dc3f9480f86660ef2404c345100b07bc0b0426b833a09ac14d48018af21cca3fec21d048d1fe625e85a68fef037415e82a90f991fd610982bd0fea0aa488e80ed054e00d41aac76d0ede40443c6835505351fd606e8213057a1f3414b911d0f82254415347f384fe418a024c04906851fb63a283c28fd30b8c2b247e782ca0b92340c0f502b508de10982bd05521e7c11b82968ba7011407084c9a8be06860d080a287fb198439943c58e8a0b8c1e2423784260af43e093e3049e1c043c487872962017c0418236863b00a407f832b048d08de0208681046a08dc08b85d3063a0ff42f684c927711f962ff841a8fc31dc436347df8fae155a3eec3e508351f361088037052e516c03847c983aa06d40b980350f8b0f3c0af47bf807a08443dec093133e0a5a0c1c083055208440c147bb87d60fa4372465580e24efc32a47b7827a0d362bd81cc85330afc106c0d9007a0ad43d9407b841a01ec1998299069a496a1d5c27f23f90d561c78114869b083403d92bf04260afc19986570f6a2e7414d8389236d0b960228342853349a48d0924304e30b1c1c4821305361f049f1824e84cf0d3436b835484a350ac21a420d80f60ccc8ce9231244648941c482c7041a434415682990f86530c32c83cd238d08368ce923103be488c1638389244a01ec199808704ce41ac06e825122be01948e383cd07560b943ee9121173a013407a829b041a002c108802f0fc647e40d980a704e20c9c9144267a33a48c4911826724490b960ea82e483070af40c14271803209c23d9c07f28250a4e03f82928f63017c78a47af80be364a3d6c0470685001e03080068f53075c9fd42f1858e0bc2219c2c108650b4e0eb82d28f4b075c9e547a383ae3c223cfc2c5289101ce02d807280e3016c038419d81020672127c05f049d025e03f8096852f020c14b419f8102067a21ac0610869024e03f809288c30214230443980c210e212bc05f04ad095602f825482a701740a9415180ba054222fc08508bd025603f8094813301fc04c429b81060a6a231c08508c50a6604182988f3b21bc430479990de21023cbc86f10291e5643787f28f2721bc3cc479190de20da3c7c87b100119e643386788f13219c3d8478790ce1e3a1e5c8770795196e43b865a8f0b21dc426478390ee1fe23c0c831105d1de641888208ee320c440b47619062203a3afc8310fed1d7642d884a8eb3216c421475590b620123a9c85b0fe91d4642d88388d0b21fc342474f90fe21123a6c87f10791d2e3f287e68e9321443d6467790f219da3a3c8790f5d1b1e43286c68e43218c363468590ba1b1a007c761001d1a063ae800e8cf31d6400746778eaa003a32dc751001d057e06d805b02bd19661c481df058e0eaa32bc05f1aa51956077805d27cd194e2bd93648c07022c9a64477811a11da053c087014d028e04380a2865b1bb4196432f8dda0cba23cc08d08f111f6046847c8b271c9432a426180ce098214fc08b053d0a8604582a08b23022c982458d8e461d3a2b4c7230e99159e39187488acb1c8c3a345638e461d2a27bc6eb09ed13f6393856489f71c9432c44f98e4e159a27ac7270ad112b6393856282b701940ad416380ca058a050c0870141027e043809e814b021c052415d80ca0572252c6e90c0511fe37584fc88f71bac27c445d8dd613d222dc6eb09f51116392865688871c9432d44418e4a194a195c6ed06550cc6376833086531bb4194443f8dce1c820d5c089035506a604481a8835f02240d7443780d21102218c069088505fe0bf94ac875b0fb4991433980023bca129c0011dd108260008ee2840f000476f41f780023b5a0d1c0011da902ce0008ee680f7068c059923124d246c492982bf0102084c8f280df00f643b415681b7052e1f14412877f012600cc01e8253211d01ee93491e5236201ec847817d2266) (ReplayFast.packedGroup 6 0xe7c52883d707b6364ea5a81ca9aa72edc36b83771aa60e5c1ca8afa998b15ec6628bde9aa71b5c5db837717b20e6c5984cc58a2e16ca1bbc37706552fde6838589100e4be439c4bb7998a2edc5fb8d5317b20e5c57d4d53976e2fdc1cd83951661308e5f8839b169130065f2839b16792fde1be83d70e121c141ed82d5078e07bc38e828703252ede6628393071e0e445db8127146d2f0e2b985c4976f33141c8838f072628dc6628bc306fa0e441c781070e121c141eb83db07420b541e381f3176e2c245828b0318462c525fac8590e752f0e1c78393071a041c38487051786294c6008bf70752049c5fa8c2317f634c62a28b8e998b1b5c5658cc5147b34c41c68393072228f2698cd3115060e5c51d4d3187320e7c5984d2d8b9217ba683c4c50a2e1382662c6d706ee4e5c1944c678e9a20ca611c4c51845317e44085c9106a17ba629c781110d308e28b948b09c2202c4414bb78a8a2e762bb85be971f15dc2e24acb86ee2a7e092832a953b04941b9832a951715cc3994a7b8ae611720a0c0f7035104ee0a08015027529ce337873a94670e841eb49ff89a211724cfc65d0e65254e1be843e929f0fb41c2493b8bda107e3c88848882b105400c841e926b124c20f490d8dc21292485c7250e6523f62b684d109ed23e6389863691ef0ba441a85ed0d82137a479c4c505d2137a478c6e90e652346268845a90ff0dbc198487b86020f4a43cc241066121de20784a490df1bb439948678bb21102432c56f08da12b2431c8290b65218699e871890bf21cc38c485d86020f6a42dc86b0e31214637480e8909f04c422d484d89a212b2425c133065d211609384f690870904194484186f20f6a41ec18b039520e63aa881e906f021403f8488905f0214041864690470db4198481191ee0e44468480fa92620743fac86d0e31191e2e586468fcf0b6ca3f4009a86a002415d47c98afa4d5406887c3810e07323adc56f09e91966a6594c107ce4c622e9c4350eb601ca1c4c5df08810e0e2bb81d085fb0bf493b844d24d90bf6224844b24e10bc6044859b0b2e034400e81aa84fb040c0d441e3879a07640af415183c60cdc0a842718cbe09f2072c1a9035a041425640418082208c40780e5236d06760f7815c81cb01040ce87f504e2039214dc5e705f909c61388383053605fc94f429b8ba647c2138c383053603d495f81650f9209c214dc7e70ba6084c162838905361f0ca61914f01de0cdc17883990cb11f9e8f2816d22f50e0e142912d02e6476a0bec5790dd61cca072c04101ca05f2141c57b0e6505f6142908081cb01040ce87f502ca20bc408827901ca0b1414187e70706438c0be920690630fc41f786e4905f03943d64823850a492240bd3bd0575079e0f3927e833b0674407c8170082036c14291da8f9b0d9c1de47c9866608622c1c28721010c0ea618658833b06743e4924884d7083c13293bd049d071e1878328833b1fd40208817033a46dc0e381d523e1071e0e38213058a1f341c3829a838f0b1402f8083101e1db41e587730e924f94000865706660a148ed81c704d644b20e3c2d5010e038c2538203009a027c0d9820107920c0c1de81f3038d080e03281ef01a1071e0269395038e028c0d986650e663e047a59021040603bc2c1480f84ca0a1413d9206833b067402082852351067640787f5102e0b14109819d0f9a0a6c1c492be8f9b0b14041805f0f822e744a893e3294a01c403a8953094e00e401984290c0a43cc2d390f4833b01043fa8817033a49fc0ce87cd1045209633084fa8f9b0b1415787cc84d70b1410980ed036a09aa0cec2c50426020c02f8389033a0a6c0d987c1173a0bbc4a893e3294a0994038807512a6129c01c84290c0a48542d39218904709dc9084817902e0102410c6970ac9205e143909c90230a0c8d4480f83be07548f2480981aa00cc03842c783e60ef20cec19d0eda01c4001800505e106761c482c702aa40440ce800b05351fde3328732833b0e240ef819c8feb48a43e4c28500810d5e0f983568f8b04e40a080f906511efe35386a50bbe13ea3dec0f502c51dfe3dd841a875f00cc0db815e80f712fc03d43ab86960d1c372435785c64c7a1aac4bb086109f62ec84fa8083010494f418781ea05720c1ca330405026625d932480f71d140d0404180f6061c02092252342490c86c808123a2075406b818320ea0eac0198099224e05fc1d7916681330eac04c4183a1b2489416291a123a206dc06b817d04fa48020bec2b10f7d02660dd80ed0066035410982c506aa01c2020c18700f648f415f91f101be01048cf90bd04260ab414b87c112a20264886817f22960a24828803302da01c204cc0df037e00ec3de40418082026486a817d02e605b4892817f22c905f601981b703aa1f1204cc2bf0426026401987c8813305f4857817f216a05b43fb827f21950106020828920e101060ea82bf042601041ab8031000602640c1881081330d5c01881650426037c15f816702de1fd48189039213e0ab40db87bf007e0a5c831909529620c9c278877f027a02640158481082d1fd600180310426075415f8183830606dc135c38704d50d5e0b28213057e1f248188357101242d21abc2bf04261f240b390af008e060e1ab81650426037c15f82a903060a5c1e487c106864f8c05d80b9101e195a3f9c57909ed)) (q (ReplayFast.packedGroup 6 0x45bc83f816d23b13dce451889508562262486c90d06512466032806322e62446841816d23b9243e2a1837f2552032406285a5004200447b98635121e18cc20d490f80c6420c03492970192031c9468449122218bc3198919121e182c9a386a325553dce033922a9ee3248c43147e18dfe1f849b64f6f857e1ec2003c00705753db636f86e30455040e08180f903953dae2b881d09ed32b542908ae09ecf083c7b2c2cd05753d8e09e81370af611727b0c4bd07093d7e1f384769ebb03b40dd819e8cf31c342b342c9807a0b2410882b10cf21f0414b4f5b8abe4e027acc2ad054241ca7abc3f50dc9095e16282569eab04040b1481583ba03bc0da816710293d4e0e683831ea303dc9c0481f8eba207a563c3b513f70d841eb499b933627ec4b48111158d27ee085811313f5266e4cd8a5d021a307a7a6c86b106a17b27a5c68f1e8f1c2c2b24f3989a610621b4c70906d210fa79bc4031e63172c2f64f258aee170278ec35d26d5354e38683b50ac5252e20085ec9273161449c86c10d7e190c9d6873892771c8c392902d05c61a8249cc5851aa6231a491c52b1243100c47b48db8e6223560e681cb009a028a469c46d094523362e5893b0c85232e1898121065d231e2c28556854b005415248bd8a8223f2458c051014d224e0838330902f0f543c8c2e70d5d1ade3c888568c93150c21f45f587f211ea26dc81700e5006e00d8f371186021c04590e524960ab4158926304f648221d7c67d22f1006e79b8f09117a006c78583af0722232c324843f09b617d446a46499162021c0118013011214fc2a28139118e224c086814b1e4917d631c80c3018202fc383870511a61aa41e388db0cfa0ea4943442f811a021c0138013085e127226dc0c30182023404586d30e0e1c1446744ab821a3c821d7c8cd1e39006e466801b1e3901f6148924a8083041c270401b80360e44465401b9e6e22f479c83af0afe006c02089390e0a159421f85f50a91010604680890ae213e200dc57f03663cdc7a386e707923cc478480c3018202fc00d808d010e009c011801301160094044816503920f5c0e687c907b6049409383c70ae20c6426d87050aca1b9421f86b70c2606241c286a3082e18e402084ab12421924284807d21c1192632490b69243248c2c089208c93120c8bf407d80fa022c02e814f0a1241fc06a803300e2057c3b691cb238a0b141e543af9e723cdc45e83c91e12030c05f8087011224fc382843f1296169487491af0aca17d42a4816503920624324814f23c20ebc8524649a2aa41340ea83ae8beb1b9c798808d010e008c01280890af6073c39984e909e204cc35a849d06321b9432485f50cd1252e04380890ae2073249fcf37018202fc1e383d69273252c49c8589127d252e2c0858f12953d260a591769e8f0304012862f04c13ce61c88f38917b0e4445e48cd872223327a1c6c71e831d8426f4f3f8ec21b1a79ec6630e653cee2be84a0919f13ec221865d0d4d233645e88cd118e233c79c4f33a226442c0db90ac9e3315ac79948cf8dee3c2c467852d0e3221ac1748f3a919b22f479b8f091e7e3d0478c88cd0112224c79e88b1033245240a588ca9e7b021c04481cf02663cf27a0cf3f010e02241c988b1024e073a79fc57b1e730e4c4584f379e6e3ce41b68f3d871e22ea79dc087011207340e48571020e3ca44664f3991863cde1c8836d0736238a79ac3a925f53cce04680890b2e13e2798c0c1017e023439183c701213cbe8ab833723ed3cae22c85569e53131c2704f19811a02242b68f189e4b43fc85581b722013c8e38193629e43131428e84e09e3f1c0c0a5851d021a143c9ad84e09e370a4422c8f1b24a53c761c888d89e37459419b92228f6f021c011801301121edc0e44f1989a213d278bc73103993c5630986e49e27172c2f748758dee21d23b1c76311051da63b4833c90eb0cf438c87698ed221d2787c27907b53c2e04380890aee0732784c023017e058a783c1bf036a42fa782c1bb21913c0e02880a29e03089c11486e49dff206c41485b49dfb12a41f18439299a118a77dc05f041e196a77cc5b121493bde10782349deb0dbc779c12906613bbe0f581a89dd71be439d4ee98aea12443994ee7897a10c2772c21b053d2eae1cb8baa90fb21f44344ee38b964c0a770cd69072e2dca76fc5f3124b4c0438b49178b9617c2487c917121e100c4924917880a0ffc48b4b899af60e5c5c44edd8d5e3b6e3b2887097a72f4c1ca8c6c8363110c3308476801f06c40074ed980a604f2310c62104c13b5e33085929dab040c9c04ed38cee1dba530c05d14c13a8e0f480fd02c5253e25a894e9d3f1c241af843e9aa71de4443881f0eba19bc32186bd0e71331607180a297e30a443379256976f0ea49bc43778e0a1c245db86d706ee2fc41c6838f07222bf41c8838f07260df474f8a3697e31c145f8839b1d4633145a44bf18e0a1c245db8d531da61b5c1bb8bf1198a2f92769c37d0a8a06441eb83db03de3b3616a83c69d471b5c5db837707360e746008d31147533166a9837d176e1c243828cc5073a0e6c51d8e9f87ae0f6c16a83c7017207ac0f781cb039206342be804501453a7625f9310998b354c1be8bb70dae0ddc5f08e9d198a29441cf8afa998b16241eb83a12916221c3c08cc49d3b1b5c5db83771aa60df4384870515f6) (q (ReplayFast.packedGroup 6 0x112410b85410a7e4b6491c918323de036c0b681d71156226437a871510d24be49ac850d0996226c2cb88ad1f5e1cf210bc44907f201a4032801d00223e8c8c1818b027a04e48f783270366036c0b681d711ae486a10ac00102f60f14040802100221f942dd821503161504946841b114623c210ac3c50002008400882150c1a4a3210ac3c502f602043f2892b0b7622740008515128a1bac29f84f111321ccc45586f51112036c034806700ca4b348bf92350856109c283871510e221a43b28215042e0b3415f92d50d621ad4453494580020074008813d02721bb419381b30e66228c06d806522fe485c0eb88d692570004010801123d223a48ee47e58002008400887e523d624ac306c4f10836183420b492b83164782474c4f10836105c0c5860d8cce18323f2c89d0fc9239e00088518042004420d8851082d1f9606d8065003a004496992a9231e13c40c581d70fca04e491081b311af060c132489d8002008400e801102ca2274278841b082e04e437488b58cce4c2244ec06522fe05b48f4417b810222d40bd892b128505ee04083c5116a05ec44e8063210605ec0ff8f8b078922760108011113a13c4474489d889201a40328fa322fe062c44e816d1f5905ee45a808103fe251c06480c500d2019c46b844b177624ac4a189330dea1c544358871106a1d940bd8f870b561c2c311866b0d1e1ab44a248d791ae239c3d1492b885624ca46bc08103fe251c031892b0a62428c04081ff128e24ac29888b5089224ac46b871a9777112496848b5810207fc4a38069116a24ac2988f8f25ad22d65dd83c5010222d444e806900ca460c0b691ee97770f145dd81ff00d2018c7c5907e977701a496b88e7810207fc4a383c50a7a227445ac127025a22d41ce88e6878b01a41e2913a92831c7c2a348d790d60ba427243c586ce020446b914500ca441c89783c5113a05b488b43c5929a0de414283c52251235e1b384491e4e112c03181a300ca4514897913922861c7c2dd911701b63ddc46b85411f2d235e033912300ca441c44c8889115610ac283850b084e1c544348215042e0b341659147226a4e1c46b48e98c52106a10bc1d70f61085610b82150d0922de38a888b8d0a21a23c9c16f0a0622621b3c063207505ee1fc85c70bee17b44a0408180c616bc1b3903b0b5e0d9c0348063213207fc45b817b06ce0204031827f20c905ee0bd81ff06ce018c2a7908482f70d9c0319083031602041b3806304fe419a040c36703fe020445b85b710561e4c0bd886d00c6222c38d88ab03164152445c36703fe22dc3d1c063214502061b380808c1b0074008813d02721826376930881e71c6c22a80ad8ebe21ca040c1ff00c602047c890a28103018c852908303fe14547c6818b212e0f7c0218081015a0a1483b40ad80ca018c82481d700ce41b410780df015a03c2040c06300fe0204444903320a607e40e2888a81e30afc02c94a517763dbc33b93af0c1a182407880f3049e1a140a288690e2a22aa056c06700c641b415f80652092031402c801d015a10a425482bb213a1ed433b80ef20a615849c043679eea1e8c47483669f5b07fc7c691e891d307fc7c5436791d2112c7d683669f5f0b2c9a547a9850a49ea1b3c8e908963dd40ff80671f0e48fc13f921f006e083c142927b01ba0afc49688ab00e209ac1bc83670eda1ea49f282ba925b01948c6816d23e523a63d181ff1f4e22de29b852b0a7224b4455812d024e23a41ce88b69f4f01a496b48d78e8a22b23d1c06922763dd4224844b22723e9c46b87a3129b09fc88f47a39f5e45140ff83c51f5a0db44a643c580ce448c15f80dd041e019488380c5222e3ddc0eb87a304ca4d2c199876d226a4f941e282bb0c16451a46bc1ff081e17fc88f80b70022028c85888d7056a3ebe142912891af235c7d6d33f0e353e9e2258f8f22853c9e01080110dd61ba420d8f269eeb44bc0ff80651f4e059429c8f7508923ea42a884f11f5745b40b691d69f5345d40b691de9f4f07fc03280631f4e064c4558537254d3e9e0ff854709e23e960348fa3a52e3e7e224928c8fcb008400887e49f37045c26e85469f3312643994f9791461cca7cac6f10e713e4e23684409f2314dc28f89369f1f07fc2a34f8d831613c42a84f8b8316153a7c4c0c5003a4c240d54f838ada1cca4a6c8d711d208c44a64f7d846217ca2e9c7810b69003600680050ba5244e2e485ec920715bc437414980ca018c7be4145829205149ed48a3804200442fd841a912b225428b852b1225225648a8519126507fe7c1837f03fd1ea6062806900ca463496b83370c164b0c1e292e083ff240c7c48f8300d2019c0328063050a09fc31788952146463491f92d7243e47cc93d816d03fe0afc44488a308521ea244ac8951f1624cc29c89129f17148c2938914912b227444a851f11313e261bd8f839206018c7c1908712063e0c7c44f8780ca01a496f918f1f0e4b627c4c06500d24ab494d91771f0f112c28189129f070324062843f0e0a16aa7c0d08502de410a7becf7b1efa40dc03280631eff059c8214f7d80ca3dec03190549ef73dec0b6817322053dee889816922993de682481672075243e0b691e092071c7c48741ff922a22540ff89029eef05b40b991069003199440049198ae21cca487c90f00d218bc94b89191ee53dd6034806500c6) (ReplayFast.packedGroup 6 0x1db49f293fd01d6019c4738449246a47a490b82bf0f4a083c21582ba85470a8c00783c50896112416492d086ff06fc0da90c0854700041e28169001e020415184390a120dfa21cc2a3078a00040b4810700ca018c0ff818f11550a8e00783c5089611249688001020e0324062802100220a8c21585090a164b7c38a85a510e623f43c0841b0b6618a44a142a380020f140b482a288531e042dc437f926e0dfc44c43c580021e8c007816b0a060a8e083806500c60a8a164c1a30b89052614280818002041c0a48080841b150444c4081859202040348fa3041a0354872824b1fda018c0fe8f9905a702dc00880a284970084008849707890836000803500e2018c000810700ca0634444876d27fa1dbc007803500ce01648ee917324560b4c0eb80eb02a6108c213820d0ced085e0f2850902a5083612583ca814302dc01080110142105c0d984ae822f0ad410782bf041a024c1e4877d0f124f8c77b824f06360ccc1c04093856a024a007c00f00d247ba007c06900ca10a421c800f03ae460a007c217000205cc06d803500d2019c03292972472460c93a80eb054e1db43b7818327fa1e342d787a5022e003c26e894125ad12be26e8116887301a41429296885300040628069003a06cc0da81a923690f16276841686cf14343b8885e85e3525c1534095837e035c04a42a3831e226201dc03b0376045a126c7870f41068e01080110ae60bc20c5c5750fed055e36f845a801f140428f852503fe251a000c00100c6420c000800e803f018c82d400f86ce007c0c582a30002018c841801f001e15fc00085c1003a00442b9857706ce062c09c406d80ca018c82440039db61ab2000c06d0006000400f8069252e44ec809818b0e3e055c399418382da060c0384157803a004427781390aee1542036c00300da055c034913a82af007c38f818b001e1cc42bf85c10a9d03c63a988ab10e21c6a04bc5091131002e142926e80071124005800f00ca025c00188990a1245fa001c00b089201948bf806f003e01b438f8449001e12bc005851500ce0794284888f04fe0a1491a921724de083c0014097803e002c2249139031601b60058fa48007000c2128f6e80170044010800b083217ec00f8063082e13c40d184ed0851002e1e2801f001613c4306400b801e16c400f83c5001614241fc85150e3e01b422a875310e21c6c49b406d803e0f1438f800f0b62002c28481e5095e1454033828500da42c42499123225244fc04283e3000501b6240800b03ca0a1404b9128801701948834003857e037402c8003286a0594036943101e210e4005824d02ad025e06a803300ce448c02c8097129916c6034913b00d2018c12983c5003e008400888e889ff19d4307448f815a113a1e2c01f078a13c489743c5878a018c0fe8850885303bc39943c580d24a5c03181fd0e620084008801f09da105c077856f1f12123c007806522e64a7c8d585090aaa24c2149c29320fe113494442938896111c83e417b8dea1c6200fc17b001e15fc0348081078a170c149801f25ae01a40328895089a4b348c184f30a0224a2149c57f0b86018c1498895089613fc223892909e6425a149c06700ca1e8c91f918d23e605b421487a882f7003c0bd85b10f46085c2bf806309fe16f414989328b6302042bf806900ca16c47d3918302e2140444c837f126e170c29b89328b63019c032844b247e463493d892d085312bc02c81e50a12223c001c0dd057e0f2c530876d000601c21e2c06906ce44ec2259142852716c482d417b801e01a40328063050a0a4c034806500c605ec94c916f0a0205c40c9889882f70194031844b22ea14240c98fa91131020603482c9252e112c953401f8afe01a4032806320ae426c77c90450a0224ca007c3c502f6003c00f80810892112c327842925a1193e0bd800f0b89141e10987b081030f140bd800f003e01a47d3844d01024b32110c0330ca9007e007817b078a01a4031909900c6007c85140818852171200fc2c900c602041108065088e412484b8503003d120e43e83c0803f10a40318eed018e0084008801f0e6617ec142841920ee126433088c91eb240ca214c021002213cc178c575082d0b260319082852741fc821908520aa064c3c94097857e083c15a8293012e10a43be93e30575088606480c52845051e348856681df008400886eb0dd2106a040c0632149003e0408063214a05ec2dd808100c6088477687330a0e020403183c521061834278909707be0194824905b03ae1c7c0c5806720da1454063801f001e1984150828504fe41cc83b90650106084c15480df008603c421388c8801f141c0408063078a420c30684f1212e0f7c0c580652092019c83680c9016e0164010801105e2154c3288133064e028483290330086083c03f800f213a158423c90530c72192c32780ef214e0b24839400f80fe0f7c02c84a90906225c48f845f028e003a328c063003a004409b86510d6215840e2909d090640ca358c0b711b50bc60408063078a05ec841860d09e2425c82d80c9018a00842d68477213a0bc4099865100c603240108477213a02dc0088483014640ca328c8e5071e23ba178c0c7018a02dc031801105e202848299033036e120c459460d8e3e062c2a645078102085e03480632131085632882a0810314540bd83c5010201a40338065042a)))) (q (q (ReplayFast.packedGroup 6 0x500c58a49158e0a1592478c51b14851e261f98f56846b1e2411a48ef87362d62474c76109c9239e202933891cb000448a48e190d6206c97748d78e0e188a469c6db0e6523261c98a5490c321842da48c18b123982257c8c1095d213e2bc8411109d1fd637887f4918f0d8413348c1872a0e3c66a48b98002246a431c81b10c522ce0158019027922b61c68be891572f941c68bfa914f0e3c66f48a3871e34d244fc029270122762c78c2c91371af438a400b8ba21bcc00548998e16175c31148978ec220ea44ac70b0c45223e2c48ad08cb7196c441488d8a5a14c46fa488b89721a92444c86b0e2d21f6435871a90f3215435648678df219d439c485f873a2ad2428ce550cea393a413c66f0cfa381240ac37d07ad1f96337867d1d651f36337867d1ca11ece089811112e1192629786488f63148429b8dc28f57131c46347a98b1e39ba3d3c3a109051e969b984030f4723dc43547a180ae106a3c9c7d7104d003600681928f1b523c5ff47878b724cf438d477d8cda394a3bdc87d0e311dbe215860e8d6319bc03646a188064cea34fd3250c4502de05b8e088d1f19bc9c346798b9610f232dc86d0781164633a8eea883f107c2f744ff8b2213fa32acbed0726298a328c7050ac5193e295852d0a2e3782324c52b0a2e277a310c621073a0e3c546462197ca0e4c52d460d871e0e7454345b194ae0e4c5ef4591872a0e741c78a828a171bc437b8bd689ff13fc1cc838d14a11406295852d181d13fe529839317b112be5f9838d17b5125e2bb8f5288bf1bf45db443983e2058a18ec0f5063910ce06c87b2885f1be427f41498df62fda076c6f5029100ee076803a884f19bc49c44258aea10ba211c56f11a50f162628f1e86ff037c21942f186fa192216cc2e10c410b4e1d3936685930db443c42a78cbe219a057c1ed015d0a8e0928f1c84af0b642c8424b809e091a003c60b000d085e25f82dd01a1084e0d8838f07362302106c1111e4107fe35982e707b507de36a843e836322e41c888e083570ed433c41a38362164a006c1610f7a0652003c00d000d060e25f81f30e8a16a20a9c21304ad054656e83931a51052628d84c50a2104161bf8f05233103ce2b984f681df1bfc37a86fb1d91031605b8e070cda383205bc6750cde380a057c1051eb5025626884fc812707b40a040818bc600ba036c6f10189019e30c8f6080cb03f4a2940638cc21794235844080b31a7c06786a08043014404f401d8a3a148c2948e448023012c1a1400f8de617247a687168017222c38b40098c163d92000c065001e0024000806d08964632000c009000201948a8400180ca0024040800f0002019c049803502e60044240800b22c242dc142809505e245a2005c011003a092c005401d88920074032806303ee3e64005401182e6036c01a8065016e0084008800b083217fc142915b22d209943b7877b00b2028c85b40978afa0742049c063001201948244059837e024a00ec06501de3d12005c06500da11248bf4009801e02bc00e844923d20204007801d089202bc0339235000205a402c80090015007e2bc845a803b000400e8167003d007600e82a3001e03cc04b854e81e70074151808101e61c7c45540f3803a02bc1518515001e0004083806900ce1c4c44c8f730a9a1424285857308b61c5436a86df10e221a4311876525f219ac39c88ad0d1e1ab445340f18cce1ba4063c575264d02be00e82a30a2a020400083f90e3e02bc0b388ab01e60a8c040871f003a153c05780db000200d415180810e3e00740b388ab11120fe428a80eb001e0164063820d1ee6108c285871510d620d403886290eda227c32d85cf0bd9031e15180810e3e00742a640af8546020438f801d0002031c1fc8515015e03c422a40af8002003c04080c7015d032626384de818f018c0b4905a812f025c0ff40c5a6de1ce2050c6e70a8d007600780a100c6052483b80810002031c06482bf003e037c0eb816501d60314031801d02a60544a0687ab040206cc0da81a920a5054e031801f02ca42441bc81d701d60164446815303060802063c0630142052483b8081003e0f3403180c72121060e031801d036606d47779052818f0f2406380c50f99054e3d587a7281a0f2c21381528193019c031906c8143003c0008035054602040b28183015e036c0d181ab00e211240339235006a03ac06480c50eda1dbc9fe87830f1a085c3d280a12482108c21384810926169491e855308bd06ae06d8449006a0164004827f00e2002c02c8009006a03ac3b6876f27fa1e343d280a10846124c14292792406021477d400983ae036c07582a7057e1db44a893fd27ca1e9421584270011068e13f80eb0346036c06480c500ce434c86682650eda4ff49f282170f4a054487c842b21de16ac7b3874521f5068e38f80db006a03ac0df80710ede1e347cd40af889200d4075806700b247a48e481a3218e01fc06a827f2382083c057826508463b4a0d1c1a304fe47020d1c067239200d402c820f05a6124c14291f123a602141f18ed3054d02be107807f01aa09943b693fd27ca3bec0a98425015e0aea0c1c44901920314010801d030615ac2ba81a30aee16ec0d5847723d24b4c8d992cf0a12155440a41838b5e0b241428035016e00448e980db03ae060c0d981bf013e436a164c1650a8209fc06e803500e2) (ReplayFast.packedGroup 6 0x436605d80b907851a3627d868d053d434e08e802ea1a30c44189802ea17f103485f50cb862a432a866cb73174e14ac5c550cb862e00ba862d0c513ba14ec6e350c58a6a14b44f150bf826642fa638cce9075231c2860c5891cd142fe465832f062200ba72ec133066139160d281ca8cb715fc32d4a139cba284c72250bd824a0cc27e9c58f19e13e661d283a718a135d66ba8c98984f309c298852d1abd39767088e5d0a563af2509c5310a5a37ea1e6d28324ca0f348ef49c987462722504cfd31426163c50446498c923e6285bca190b02284285ac3190dc942be66c83a918c531761d383a518b9429e38490a6a15b15dc26440f981f203ec3724ca78de2329a855c57b03a1429e18b834ea14315c4256509f81ee073284ec71f2519426e26c84fca12b1bcc741465b8cb63e52847c725210315dc3995075a10241d429985191421420671d8a050a4e374a83bd08120ee14cc28c89cea10335cc6ac85271399416682c851b20b214d44e75077939614746ad50759bc614744f6506389ae11e21b4c51506d141666b985291399196683190590a6614746f04465a63a19642329320a0e7265429e8c04a0e314c429e89f4a0db41b45b2853d12f941b6292852912f141ae835851b0a6a25f2835cb810a5225ea71ace350a62146c6ee4e359b9a149471a50659ab214946b9418f9d46063a831ce391406149c6e8505993d614645074c6d98da27540a58d88a0af172c4a54179889205e2829cea3039541468fd920f0c7e481a826c3e5086d190e2e58642a077116470d501f8b1e407a81ccf5b0e2940ce1b6885ca063052c8ba502fa0020ca2815c66f1dba4da280fc4cb26a13f1e202901e8edf19b43b747398df60bac39c4041898a1c0c0a58fc70a1e065c40981cb05d20102653c6fb0dfa329a814c37107ad40961bd83daa04702f42d65021a77234b280fc4031b81406e20284031b69406633682aaa02b15ec27b497f92fe14f45b440818bc20202807c80709c1402e2928dfaa00f102c22d42eb85d6143a802c66f0555220e33585648ef71bc43bd47f5a9161fd4441480f8a42203a800c239047e00ba7fec57f08ae155a7fdc37910b90abe11f832e85570aac42a8835108e3c4c1578fd096430e6c59048b78dee22da7fcc71526023c4a7f1c83505d23c4c7f184e09f8f1c0c7e34ff58cd21cca7f7c39713093f3e37e87031ced3f1e0a58fc70ab120e641c84848fbf1f7c4194f8f8ca23f3c2d24e53813a025a455ce5311551f963f28f8f1d753fae0cb81ca9ee314ac7b8475f8ebe20ea7f4d44f1e253f961cd8bb29dff148c77f92ee9fc7041c7f0c22d065d3f7613483529fb3065c2ac441f845a0ca2155c5cb0d5e0aac159841f1fa13f5e1fc85f09ccf16142c48e6683a716140e94fd5824e150c27b4fd38b0a16245034fd18b9619127dfc4c51f7d248e49188789f9f4d7c25f86509f9b167c23384f89f9304cc0e84fc79c0e143a7e2c4b70b493f0e1cb8b92903f207c32148ef82961f4c19e478d91de1e325d6c39717593efe2958a528b6b16042da4fbd872e26027ddc4050192225c2f94a5b880a296a7dcc1cb039a013409e4f999f32370c29189dc9f373e6c6eb851d13c53cf679e84f49f6b36241cb8b94901f1bd44074fb18cd615fc48a4faf819e0b742d285689f5b381c9774fa986de2a7a7d3c4b729953e9676d93689f4719bc7594f9b8a3214cc5044f998a3e14e44fa480b903a202c0644f978a2e14ac6ef4f9185da1aba3a6c74d10a53e3e3368eb49f1712dc23c47e387fe4cea167c2cf0fc53e261bc81949f0f0de41eb4f75898e116429583ff09be12143aa880c8ecf1bdc3b380c89ee719bc3564f6f802e00b420b4f658a5a14c429a89e29c8b391c29b8dd29aeb32dc2958c84988319bc97d4c279c8a35d2280c501181e31042958c268a033d94280853718093d9660585311839391629b8d588f63324c2988c7a8c9f391432787b11ec90076722864f1e3a280c00e8e389c8b39147b98f6e9c8b38bc72285251b8d3dce28d85311bad3dbe6fc85191ce93d9671c851f1ba13d6e37886f70de633227acc15d04cd3d5e2908c069ea712dc25c89149e9b09041974f458ba219b43224f418dee1bd45e54f3d896e16aa793c45925b930ae6158c3f0b0230da615c5890b0a30aa78fcf1f133214a4616427787ae09dc1ec4f1f8a7614844cb4b999312148c5cc4f1d8a76148429b89de9e0b3c14294853d1bad3c164f185251411073e0448087039d3bee37b86f518c92fde2bd8bf708b93be622c88629def1bd437b8c9e9ddf0fdc0174eeb819e1692769c6e91e79109e22c842690c7160443192ee9d673b741e04e6f8cea1ab2729c39b072a2d4a728c50d1c0f1e5c40e48ef872a23ba69ac40125a523062c288c097ff0e9ca454bfd8b1e161473a4bf788b6049c2a74bf3838a116a5ddc39b16ad2ede29b8dd897374c0438a45e384b6178c1154a8380ae014c22d4a61a67e4da2492c9251e61296e4b88f3094af1314529c4031e6e25c67a0883a929b15f49ba48e191c21c52456c8ad17f9251e1cd8a66928b19f437c8738916f0c1c45b4943880a23da4a0cb2f1736052c4c54939821a268a474c8e9107524de2c48738926710ac292871910e21d643074931860e1c04342492d8ba219f43b7492b8e1e0d4a494c11112c1247e18086ba9237)) (q (ReplayFast.packedGroup 6 0xe8c6c652a1872e0e6451f432da0020cb2944c1330af6073a93cc4c50a361382471c66711c542ce1ad936a820b0414859434d810e02241a648e38af2103c25148c38aee4c9a45dc8c311760e4447148c3871e0e6c4615277a0d60e5c82c481f88b2207c2ab511d818602fc0468089223949d60139324a3ab47540b6916aa25705a489548ef8e0623ba939c0c1017e006c1de43c3818202fc1e148cf81860304046808b119d49c6278841a8943253c250526f805a00ac18c4fd789861b047eb920e82af15e4207815710ed49b637a926997363cc2931c08b011a09c2930c5950b81496e0ed815ea4b3101479846c98dd21b2c36486e70c6e09bc31152578c4618da929c0dd1fb549269c982f8a48b14c429a8990a4874ee42f6510da21a065291fc28707b548f62269008a473083c85bc2bf057527d637386eb0c9d1f7637486eb0fb9265e4cb8965022627d2504ca09216e28827f4cfe914e548d62bc919aa46319b43565225871e2662141c6eb05050eee1dd815ca4470bfc1ed52218dd643861a7835303de43840ae40938eb6024c256509da13a4b4290fc8f710b5487631c845908fa4b3a172c01705c9486e06e8264a4331a4448a5217897e12dc1c4521596ae36a41488ce280bb016c02e8061208947de8fb82649f071bac3938f82a4231bd42c0934085d71bec175873c81c3131437d948b0b12145c1754045808a03823efc4c70b9610142f684590fbd481679b85311735464e99c84c526b93cae2658f2a9f0312fc7c050bba40a464c85d47478f6a4f8c3a387cb27d903ee07b80fb09f9483e2bd845aa4170d6c0e352078cea1be49a246898d120e22902c1bf2175480e16582549b5736ac67183a918d5001e2588006a233016435184bf0ac5444689d8562a18715e423f46c58d8a1442859d0b3222206dc88c50bba18606d485d51938376464a76dcedb0d653e0617186a482ef3e040bb816d22e90a7634a829d0b254806780829ea3ff15cc2e051fd850a0f628fdc2ad057a0bca8fccf010c0547de9c982f2a3e70f8c2548434a3db1bdc37a8c76a3d700548e851e9962247961c78b44a3a707c40b051d1805610628e6c02d00560c643dd510d850e210207ec0fd2219472e023813ca38f058410c80b9002a0d0a259c4b30b6545a632f916880bf017402f833ea38b11b43ad51c18ad6165c27e51bf944e39342a08eb0841b0ba410651b7873a2c028dac38f166946ce02b82468feb14843fa435d86ba46c61da83d6a34304cc9b5519f826623f28cec6751e69466e39286610991205e33a8816a333100435bc6ad0d6e17b28cad14f14e5463e1d983d2910b1d64442518b891e1c528c4c591229e1aba8c3c24122f5453e1d0914ea30711d425648179a5a317c41a83a110aa205a62fcc5f0b2145fe1ac936aa2f70d640e34eb38cde444c1ec82e71d65240e3938902a2e3015c86b48f38a3623cc9b44229a8660a7c1148440a2d317642c951678d16164a04ac56d0129459691683372505458606e80728ec71bec3b1948a8443035411040eb81d6133c287490fa2ee243c84340098962083c00448458af621128afc37903251e463b287909db73b6c38b515b8dc21b4c1a95159860a1a12479c8f310d5453e17383d4a1373c041504fcd8ade3f327eac57b1fa927fe3918ed290ef199c43b44238cc2108a24fc571213512762b689fe86d71c241b5914e822f035408b414580ba0512128c49f0e621272004c60b04a200228abc7b90ee60016038800505752b2e8688acaa2ab31641c88b2a9c8315ac72051538e0a159417186508d3b1c2c34e8566a29f151421f514b80aa105a8a3c3130655450611685f2a27f0f5c89dc3b9076e034289cc3b70ace0b5c1ec4e418b2e1702446c88d1b9a14dc7205133a26242140b49174a25b16149b35129817602f43525127819603343525125a4ca482c873829924591f0e04487c28947021c04684a282b305641a940e181c2028a86ec1c921833a8c0c64d758dc21b4c1a849a5874a26923d8c7b11ae942fe20990bea12b134426a93809db307440e680f71db136be02a813c9aab0c5c9c04bfd97fa430474b4c719aaa36ba077c0ef2129202e1228c708f57202c3d5506583a2073408e90dc9eff0e3457d4ba7a0ca146c2988d5a97332e645d34f7b9ef641547bf9036a20f1034269845aa1bb0224017489f913e0a7a86bc08d220d433e867924521ba0ac490250cfa19e0aa415a90d6a19f433c15691fea2470e9c1d28b16a24308249d08090a23f0e345a0509b834e426a88ec5ab09f10b4616882d70b254456168829ea2270e8497d510d83d20572885c38d1691086e10d949aa21307ac9c0503b9cd240ec743510787ce00ba876d0ed19ea14c468950ed8a5a43b2882c39b071e2cf2880c391071e2c52825c0cf053d40f68259119207a05b4884505d8a5a26f2825d05d209605cc8a9505d82ce05a482e50ff875233ba1f9c3f308ed43d61a9819d069d1ec63d8853721e9408e05c90229f170b8c3544d559aaa0e8c66944798ae213640d384791f1613d223cc571214213f423c81a7043d43ee0d284fca1eb31d463d852d19091da6378876926d143ce1c8839719d531c698590d121e5317662e8c70a1e7047419550ef874a313221cc43903193c1678e8f04a1db14dc67750e3a4d6484c1549254a1c30d4c86dc1010dc9) (q (ReplayFast.packedGroup 6 0x1ffc1b883991b2d1ffe1959173062608623ccc793073a30fa3c9c35f26d5156e22c84cb0f26160475a87990ab6066469e47d7906210da3ccc6ff0ba220743cc876f0c6a3aea3c9c4cb1e56207440d879710524db49bb8eb48b6f145421485b70a863ab476484590b02132c7d6936c8b6f28645048a2d09963cac703936c838706f40dc856d0ae614540e184290b6e150c3138a191412289c20081768b6f3be475644299d7a150c51041c382ca18bc2a741bd8372218c2b685730a2a3ae47538ecf0a8628bc74481f90b0216dc414881b292606646a841b9837215b475385731d7214549088e888373218c0dc8579037a11640e141b990c606e42bc81bd8726343a0dcc1bd0372070e2b6839f174106f62b9839f175106e628a81b9091206f435f871510e6070c21441bd838606f42dc879325fd06e640187ff0eaa21b43eb882d0e2a16e40dc86bf25fd218e5788579158215cc573856d15be116428a886315b93006311866b00d92e8e7cc8c6497372ff475e4a678b32299a592c6611f25267e5cd85f28ba700b414f949b05ba018a0b3c3732179052637d89370e72052444381670ba523ee345856691eb1c944cf44118822007a451c8a311e71bc437a8e6a91cb0c3c8bd835911f60f52451c8a30dea360437a86f7193a0ed41eb86f50dee0d8464e48a38dea0e3468e4839871a35723cfc79f021a0444531479f959a042c612478ba602310a0a6c14d1a3d1da62c08e8a8d6f228c61f463d9cc6162474845079d2a399c755450583da3f120bac1ed270105ae899816b220605d4821416b82e205ac81b44db852210ac92344878bbe176431b42c584de0f5214ec7251f0240b20bdc5c90d6d05de22c88391e5505561628506829f05dc638411587f249a2075c1150e0e1b5c36a80eb1a3e15ec1c78c2d026613dc805854e81d70454075817b0e0e1bbc0a78155137e14a497b886926b2407c695854f233e30020cfc03709b505560a781150af605ec38386d5108a049c5fb851507f24da4438876502aa067c2bf849f095a299c14e8d3924da34dc3188f731a750a7636a8707022a2fdc1f381270af63ac4239829d080f1064169c05103a10a76684845702f61b5408a88450a2a4da443887650ea621ac3c7870717ee0fe467a88f511ca1b4c31884130cbe34ec86b829d0d66115424380d105ce01ac04780e6833f05ec0758115029e1b54422851526d221a497c86d705a6337c7d48c0082ab4da4435881b1a56132c2c78fd90395053e08a80eb02f61c2c36a83a9179a053c0aa88450a2a1dec2c78c93071e30e20aac3a90af628243bd851509ee04cc912414f81d605ec1d481150daa053c0aa877a829f045436a814f02ab1454422919f071e3c7a0a7c1150afe02540cb817b01d60ea418586ef0c0a4da443a938710d621a428287db087a1f4c1c8838b067618f43cf4115822a18a469b8391174505361c78c2c822b1bbc44480eb02f606cc37787db05d22c9464f8cb506160ea4829851b098a2f349b487690ef64e1c21e8869029e05342c785cb0b9e1f4c19d82cd071e49e44798407022a1e2c8088155052e067c1c55053964a2e42805c38d071e360c7d48c2c996b2c9459e4c9f9c5e344c5e689f919260e3c60e4c938dae2a725e6c3a90616052c2948768964b2c941c88d12964b0e6c7a682e9164a0e441cb92790dae041c195836d19bd2c961c88d1e81d705ec3878c9f078221ac41a82e90c5232cc592839b179a322c64980eb1957146c4734c8b8dae1b5498342cf87f24502075c70f191618a4659817b164a0e6c5e683c110d24d6497c886b193e06cc37786d71926146c26280eb1d6232d2075cc93098a146c40d82e91956163c79485591f2a4dc40758391072e0b3a65acfe319693ac6330870b0daa471443281a51d613d361c88be49c8f414c0c6417b8e164c14621817b1cee402c37786d70e3221ac1748f4d020e04cc93c8e469d63485c2d5417b8e1639dc805870f19724bd43858eb102f639dc805886b0e1639dc72384c526123ac42018dfaa6130ba426f8e4682f71c2c73b817b10d620d4984417ba01605ea984c70b0daa1b5c9808c43260f04cc197822d241e0fe42f953058e164c061c78d3c939307cc2d54939927227241d383a913714b860f581c8a5ab016435384b909f5436e330838885ef186477342bd857a0bda3c2c7850f8d12962ec84a48b4f18642d380670d4618dc1f8865f0949085616e8214886b12c43058434a18b15cc22d4f1583de058a1e5c0ff21b50b060ec82c107950bde15482f68a0f020c28346178c2e3c5285dc4f7108a0502851d2d10892428a7b2d0c51eca14f429b89f89e670ca49b5805302712d765ae838d168d2f664d28391072e2f626d5d0bb1e6535366d58d4d07463322967ccc31b4e0e8c6a3514da29a31a41d48ce0a29b0e9c1d28c54a24736ac1d383a518ad415682a8b1916620ea45af5055a2462cbc1d18b48939324e44e489d8927324e44db4c71a3be41540b8914c98bb3174638475781b61d5a95fc38d166d4ae63d98a04a1f743ec95c8a41022228da95cc10b021a2c0a87dc97b12b6044c4b94a678ae243ea4d2c39507360e3c598493580a21ba43758934827f015409f47dd80a21f724b5c96b1592044452f4939934a269a3d9c7b31272299a877c3a721dd346e64d8d1b074635fa951cd291952) (ReplayFast.packedGroup 6 0x230403493250186046c1d684bb109a10dc03385430a8214542108e170076397c74b88a3014a436c1538e1f2315029642686e31d26029431286b11d290296747926d07f2007c70f403b875a4c9425d884d00d214542a0854300ce030c08d88c1086e385c74c86891cd623cc06680bd0dc61084247884d0236150c2a085150dc613740b291451daa46e405290f90076077c3bd40a59e062fdc0524e6b909a033c75292e31cd64b7274cc3ad264a12ec42680cf00ce3a6c74c8ea51d5219bc9714e99875a4c9425d884d11e61f62247c48f003d39ae31f82a124b9385e7358ead1d321bd43ec48c180d24c94061811b075a12ec42680bd019e10dc03385430a821b5c2108faf1c2e163474d8e61049a1b8c73288f31f5a141c28a8fd926d221c43a9844f0c4a23027ecc51503723f1622d848f8e2a0fe42474fad8a2a1c548c5887107f21d9422d86ad0cde06e274dc6e10dae1b7437186eb1cd348042214e6197fa3ab270bc069264a030c08d8067075a1b8470b86030885385e1d08069075a019c21b9325018602f425d8faf109a150c2a085150dc604ac7328e691d36116c0dc8bfd1c2e189434785069c2f093473088c19c3e23042c484011c2d387e74784011c3d3a6e1fc84131cc139a606680cf0186432c1e34e619cca3eb474d8e6b1cd23984378926882574c9425d843700ce3d1a08dc11b025600ba7d7c84d0a86150428a86d70dc64d2486d8f9b003e10441fc90cb0aca39947d68e9b1cd632747348e610dfa49a274dc5891d3649b47564fad9d1e2e6c72f926d1d253e6e278812b024e027c12844238bbe108a0dcc57b037124de37d893681b303648fd475783ae1d5a23cc02908f127e606589f89c4315cc71046d98d961b6214ec72305393e4e2bc90069f031d147c04f5d8cba459a7a2c363231d03be38980ee909b15b442646898cba1a220f4c1e9274d010628e80408d1b19743464eff8dea24ca34fc7070d3d3be62a08bc288f3005423c4eef824e42aa722c6fb203d27e61db8fae863b005418e40ef8de203ba32cc9f90cb137962b88e44849b37546f785891bc900ee7ae824d007514162b085049dbb04dc09d805509393b462ba85c49d970a1c9324ec980a20f9c2498418853341bc8339035053241e2763cec72146112c22390969d8f4b5c966844d21311b6636986e10db21f5a762c131023e020269dc5c90a3634ea75ecfe10be5226e202852d243d1e1e44d894a879f0f3c3c349198e4e24623d1c7a30e351d7e3af92ea9d630e8c7124eab9ea61a8a3b1c14b0ec53a4639182829a7734ec99c4e8b8dea14b49a04e638cca3e0a717c71f23b91d8e1d4830b0ec5298629b8a609c4b0c2c7914e218a7e13da708c15d06d6058a350cd3b0d41381e2a088449b8f3b7438b4d8d898e3ca42ac81071fd5231e12f88c69b031c1c4a94d3d8a5240c269dc8970bd92fae2ba85c0961f2c3c1c88bea9a73105420d805126390ab692890eb055a499a69bcd371d8e19f47654d378cde19d47624d1f9d923b443368ece8e8f475483d42b5a3c645e40b69088807b083c15a80d9007a1d1a072c0e509f1343e68780d10b424442687c59f1041108e348825708850eee386834f07760d4a049c46d0126136409c8055009a108a684ce3b0a6a284265ac5c910ce22142174c9f89f6110416e86a682f719d40bd49f993f2149483849f993f214a429a8dc293f3277428d89de8c9319247cd8dc713f2149c7174c938af2117240ec4f1103931c602a927098430fe470d840f1e6239ea5d0c38f15fd2d1e937883091df23bc57f838f16652bc68e1915d02da41a250cc28b05bf0b7c130435f86be071a477c8ef16960e3459948ef94320dc48bd8ac106522ccc18288ef12f242f456f48ef8a2a0dc45b28b1b16c6131408383d7074223bc8074adf872628fa560c371145f0ca436b843e943304cc51f839316650bc638282f093fb01140c6496b876a239248ec38f168d129632f84a490db21b44b5891c93e70c2c21e496b8a2e2d9248ecb6310db14ac28f8b8083ef3f542a181f690b338446fd85211bc51fb611283188307060c43687ed0e8a07cc17183c706c2488a39fc8590e7d22e609884f11ddd060e3a28183074219ac45c418383061b9c317896a8fdb0b8c0f987ec9173000445c92fb123925ae3a284bf00f623d47c5416f82da05bc81a41838ae215dc0c1486d8e8a07cc1ab8089039a3c2c2b8946490c71c2c2cd869b0ac920ae1cf8393168d06a60d481af03da12b240ec0551166106a01fc033007a00fc830480390624c923ffc017005204e2163c2df058d1fa6097811d01011e6602a877e8f2f25ac3cb810d022626723cbc9fd021630823c9c68b035516de1b783288b6b1c2c2b1455b8fd2158a196c3a3075235aa0fcc1cd009a072a0e1c2911e8906f61b98573025a13dc37184d309aa0cb20dcc1b9037a3a340de886309de150c0e187930ab5070e50881c303f2156e1ce8c3683f30dc41958331062608641408f7a83870e646c641bd8372218c27785790ada15cc28a85a3037a38847168e250996150c2c089f303f2070c64793530f2e20ac2da41c39c4a27cc0fc87931832042c88d41bd8ae615b40de81b910c6070c6f784591c22150c6fd89ed0b0207e477f41c3837a06e4431856d09de15cc28a81c30b6e05942a7855b0f3232c40a5839d187e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x212c37184f6841716146c642059a5e0cba054c20b01520812699c573264d01062bf80408d43100c2e486a0912708b44494d2f8dc603ca695c133241d23462b688d09a5319b47c84d278146072268fc8351e6134768b291749a0b04cc90786e3065532de2e484c50dfe100c921442f8b9210ac2f68c67085d32c637b8dc6995f1c2c24386911e8e02643114cad8e6230f2653c3792445329613c818c993b04b41b7939710fd3236134925695bf0e4456f4c898d3618da61fc39116d530f622084fb05ba480261cc2db029930d65428c2b873e2cca610cb3f073e2a3a5c1c39f150927f60e581d11d4627f2338c6710d5906ee2bd847e836b06d40dd81b7222d06d685881b5218d2276615889d18712da61c78b36910f221c866455d8aca0f1a042c55d096e0fca034c6f500d1020e041807f010a4352535d2f308b5299626c84d7005d16b62b385ac94c30dbc1e946458cde4b2214ec29d01210aa638b886b108e371c154864494b30e4c1c78a6493d744ac83d48f384ae4ea41a742178116085a147c1eb04f9088e14782231531227644e8c42918316142c08de29147433439ec73d110f14c42968b689027179423a844290030eb431147f18e6213ea3d9c79f12de044c4d0478b87260e7c59b4787873e25923b8c771039101c60e481d10ae2442201ac03501b605cc03847719ed607a23b5cf051bf2148c4f5473d90da2e0a39dcd371a3d1b3e1da835907ad1ade37184d309aa400442546b19e0a283c6f085391ce919e62e4894a8cab1c342cb856280f301e414546419006188a312c51f099616043f0450da1de34021d2c69107110d063d992b9159e042c614428f851e088e1118341154104fe99b813e86830ea45354223874a0e8c54041df86820efa0d4c3a50ef505de8a692ce829b1b5c36786dd0dc6426a08dc655071e0e7454a40ff81fe3c52052c1a909e900ee2a083ad264a12ec01d8311062a1b8403382270886088c05281df0a86046c3c585150a820eb499284bb109a00ec18883150dc2019c1138443044602940ef85430236053477b842126d221a49ac817718720e3c69541778996163c286411b886e0eb499284bb109a1454210811b269218940bb80690e2a21a497c8641193a32946548c890b0a3c9a320c84d06ce19041d48d1d1a4a16147938d048c831cf4896873b0a0e19bc7324367986e0e3c69441778dea0d9c38a886910e64be49ac878102ee1adc2c4948b0a260cdc9204177996216242d9411b875a4c9425d884d086e108408d86f506ce1c5443492f902ee190465885890d6218b465746418c822f8c1cd8b3a8c834be4247838f187d123e1d4948a82ef39947538cad1a5e0ea49b3411b80d205dc08d41df8dae15920bbc6e302ee30bc0dcc38f1a4105de93483f917ee04ae0958be107262962095c39d071e2a2208dcb0f071e3492052c3ad264a12ec42686e100ce00ec1138443086e0c5418880bd0a8614541828421014a046c0958e0b1bc2077c642412b875a019c21b9325017a12ec01d8311044e0c54370884d002e110c05284210a2a150c314811b060a04ac20c81770372386c64681df8e0619020dccf27243a16042008e7a82ef3a1c7158ec10b0234d2095c3ad00ce10dc99280bd097600ec1888227062a1b844268443014a108428a854302361b8c24085791f36116c1fc844f0fe21d4c41a882d0b6616046108e868237150c4268d33071e30f2052c5430a823a5c75b8e75196e132c38180a50c523aba052c5410a8637e418286e30b961c843a885ed12960fe47118f9b003d00ee1d69325019e019c37086d70dba1b8c3758e69007501a637b86f1195100ee095803b00d24c94061811b0976033c03383ad0a86150428a830502ca108405281df02ee1bd426581b9186a37ec247858f269214346f88679102506e601d85410a8601a499280c3023604ac0b280a502ee1bd428a81df0976033c0338305084223cc01d85410a8601a499280c3023604ac0b280a502ee132c37a851503be10dc18286e309ba10843b581b908b60fe43b891bf0b96490a3b8c6e3084218947d68eba8ed7132c37a858f0a1a204c3b8881b087a221c7ca863b25d905de28a81df086e1b8c21081771cee375c378876b1cda18947d68e728ed749a41fc8401003e38620bbd32501861454371842100d21dac37b86f1195206e46f190cb08b6104420983f91c3a05dc73e476b886e145437184210ed616140dc8fc51bc51dae3b587d91bc51dae3ec862d0d62377a214c6eb1001077e0ef8e711bba3a242c28a6083bf108437a84cb06ce1e1c75c40a58a2a10840528e871d6e3b3c26585810df61dac28640a5875a4c9425d884d01861454182842100d2228c26580a5173610a437d81df0a1a388c40993490cf23aba052c069075a4c9406184bb1146033c0338515186a1b8c37d88c10372432c22d841107f202947164c35860a1084479c2a10c81228e42686e3114610448688d27071e30d2460cca70e06334a320c4cb0b021434409881b087a4bbc31d864124bd0d9e37a84cb0b020d9a451d03b1d1a2ff496e47878b1e0d9a0efc4cb03bd123e6fc8dd71bf637d46db86f10996163c0efce511e5505de22787f10ea620d44388786814b16040bb403b8256230499283ad09762134067843700ce150c28a803b1bde37b4316884d1d3637ac3588de88077) (ReplayFast.packedGroup 6 0x3cac0e0836890331c543c8c8710f220f620e0c1c106111f7e2cb8bea838333bc0e084c519e10da67958cff19de33dc020841519da10141b48d530b2e43b42a392d08f3b250c42d47938a6a35721b4ccf7080a33fc7d78c4d0b2e1bdc007892519f2387c67d4041808218d41b445578aae2a123bccffb00391d9e36b86e1062223ec3018f5c8ebb0e4c5594755871e303a020ce9900821a7e7d68cfc810b15f48cd4041810a0da434f80410d8f0e445d04041810a0da47c8869f06e20f5c1dc804115be15f4363404186e21c144b5931707222b7c5b38b1b12f215242be804116c91a7e67b8b330d3e2e0a390c30506511b1e7d481251daa072a34fc57d23361a463488cfa80830104792469196664064323c62f19f1190e1c788c88aaf0e745ed43879c12486470243699d323e440428e9506d20e1c1d2c39116e50e1e0428f911d2a0da41c88b67071e0e440428aff0d9e131c1c8838716360c2c37b8b6f15be172c4f9868510d620cc38a8f1320d608b40b343878dda131c1c987230cc218240638a6d15521bdc296871510d6206c4f985c9155a0e947fe8e1e86d333fc67984c703820c265ed839b166507063678c4d0dee070467d8e2306da3fe4449937a83831b3c62686f70dda1c8c3308609018e2a148768cf526f61c54083810d038221ac4dd8861106a21fc2bf822d1c3e34b467c4085861218d40424309810a0da46da8ced1b620e1c6ab862d0612131c6dc8dc11b76172437985571b7a190c33581ab0d3e31ca184c30b061231cc3678c028c871e744248fd105222d822abcdc11b761bcc6dc85c9098e1e4c63989f310d636cc28d9372870f0e346764369810a0da42ab862d187e3bdc61f86cd0d2237346e88dcb0de6190c0d58c7506160e1a321cdcd0b96116433586431092191c390881e8d231b1c70585cb098e1014798869110661bbc386868506163212363c4c70eaa296c348851b0e1a1b1c6ed4755880a380c69d8ddc8d9b1974345891e8d8f10142e486f31a76490c1858c768aaf0da474780850c5a155c20286c71ad2358c69d8d5a8d8f0e341b445579ac20da60428cf719de33cc67f8405098e3cac1b48cfb08b21d5467c8f4b1c4615fc06488190aad0da667787931c461d9c62640859d6e02141b486cd0d8e3aa2390c79d0afe0c2c6a98c748d8f0da4390875d0d8e021474b86cc8ebb02141b486cd07222dba390c08506d230fc366ccfb19ee33bc67986c7880a11643ef8fb111990da604283691b6a37046768dbd1b6236e426385cb071a0e3c6ab8c030d9e31cc37b89f311111a7e185800a86d302141b48cef1b8a37346e48dd1071a35641c78c050d9e31d418586f7070f0e1c323c4cb1b850e1e2e584590e421b1c3ae87790c8e0e1c97f469188b210143484369810a0da461f84050d3e37b46f48f3110761d846558dd48d3f021431b8369187e0e44202870b16de1164348c7df110623321f9ccc507b10da667d8cf719e633fc2638e2314b50b1e1b88c0c810b1c8c16386cd0daa1b7c371808510420da490c86910846231441884bb0d3d0da675b808506d23a5c0428369058e130c1f9840510723e6c7ca8de70a2a25c448948399f3620e21f9c085187e0da667b836919dd021616386e30dbe1b5436687230c6e1a4404284230c4620c465740858dbe1b541f9930f010a033c06688950b1a097c2ae4d5d928621f2458c51b19e1208636a83f3010a20823aac4051d810b1e163862f1d6e3a641638e9506d210143aa8de712260e3441d8d5d0ec23e5428a93391ba91d561638f9b1d290da62028cf319f2244c41d8761019214547ca8f2a858f0b1c39886370bbe1a441d2930f112a09cc12f826f1e8d0b1e39188b1058e1b9c3828f5308ee0fd437283050c5e3adc74c8ead08ae0da461f84051f223e5428a80c9101a1d443aa89131cd11c062bf8f2486d3131c67b8cf9080a1724489924310761c043b08c4d06d20322163c8b10c6e177c9878691112a097c139870b011a387c25b85671e4e0b1a7d7ccf719fe313467a86f711353d1e3858f470ace0f6c1634ef79b8a37b46f3901b1a763752606c38f181922c64588ef71d6e3ab47678e951d323e6e2028f9a9f5b0e445b84f9b9f223e5428a80c9101a1d444898cf907222db27cac70526c13e467958f6b87220e345a54f2b96660e5c66a4f278002488c89f4ef7916218dc767c5df0d22110a760cd3b19e13a6e6b08cf691631c8c4588e9b0dce4d7c32687329d6f33b4757c39116c13a6e4588e9a9d5b33cc754c39116cd3a6e31b81478e16051a74cccef1d2f0e445b14e95987e33da749c3a50c6d3a3e1c68d589ac30e346b048b185b61c8c458872d26264802458c72309924c9c36584410d2218da053c0a71162013c2524dff9ba23f1c6ff4e71800229948c1802e9cd729541188aaa9cd312146dd429b80020a6a732c5970ac9397e000902e8ed715bc1fe46b18ed61ac2728c953137538b62cb85be9c4733c428d8cee9c3f1a447a34e1b800204bc86948d780061c521e5c3cb02b923162ef844304ae235a000c00111891dbe2e8876e91db33140e848c5918a0e4447643df87be102270cc3df0011385e1b783d69bf3065c41e4def8cce15d44374de186da0f6a6e3c57f173936de2d986ad110715fc4414d8d8a7628cc3bd4d37898a27ca69ac13310961b8c9074d2f8266)) (q (ReplayFast.packedGroup 6 0x125421683df295e16d41ed83d712d61d1425d826f0e9601cc0048af1056a41fc83e8e1920bd00260b68fab23b646f48ec91e315e20f84004407380e64114823904f207e41041f1800887bf010421184e90af60fcc3918f910dd61ccc24a808105e210b404d81330f6e04c438287fd11de13c424084dd122a19446a988c9100a12f41bd83df0e970e444dd43df92224124039cfab00720f7c3a5877700e6036c8a8442387e602043828723008215ec3758733039e025c0e5809d09321254000845b005210260578ba087bf10241ef83e123010fce7c880810e0a4d840208f9101020bc41f981330f6e04c408f87050af61c8c37587330a7e13a421181cd0b6a0f5c1db88c50a0a1d1433492010536110a462c705122a2e8432586688b6b3e441bd80808923039c462442380820fcc04081311f22331481243f381023e44020857b07e6134426a81cb015e442432843f38e0a1c8c2bd86eb241e07440288419198a1eec1ec83db076a0dc49374081808215ec1f98423023e300c04086d509a2303a040d3130e4601043758f9107e6108c09881330af6300c0e681270f6e047c2da873317ee102c248802f044a2e840f693810b3e4c94040856707b20b5c17f80d081031d1431b808111292e865d0856299130ed493988c4980701047c883f30846047c2da8131010e026c65286d50dbe20a46448c03195747f41eb4c039f22300c4624c898aca32244644ca58e4615ec375873318e712645fb45b58e4615ec37587330cc211fc0e68e4122124e04639859d0b6931ce884938101960334606c59d0d4615a25b9d109270216742b1447f9e16026c792859b0b3a034446282fb07b1108e391857b0dd61ccc211857b0daa134426a8c0d0395108e2bd920f093207421f9c0410e4615ec37587330cd20fcc26884d3104218dc2118cae87e70fcc0208f910e4615ec37587330cd211fc093854f026631cc9898b7298e72b1c7c8447f8af6101c2a781d108fe1b54369920f05ca01447648f03198a02ec1ec829f0e82110a23fc57b039611fc26884d5181911fe2bd81d1241e329c78144078af613dc23f84d3080d303e0e68c0da21202bc2b14c0389761d1431b825b11292e86426910887e73e44020931307e52a6e3918383241e3c0c72080b915350fce60187230af61bac39986691742047c0988c0f07e613a42e243f39e4a1674785829b0e4644e490086e5181a49bc76a83b507e5303e2cb8e650c962132606cf0b05363c942cd859d03463b543a283f387e60732601c13317431c8c79285970b3a2a6a4c8cc0f132214a460340578af604cc69781bb01e6015c79c4b83922a454c755884c96e715ec37584f708ba04c48e6841894d71c1448a915314d6156a5a5cf5718152bfe008828a95970a047234ab3a4de200a320c6df0dc6190254dc57b0dd61ccc54d909503952ab62168382954707ac0e54a9b8af6116c1c181cb093201448e8938094d7033435145bf8af6381c09385410b7e02bc0e549298c8e24a2532c4c5058d296e602839d15491ffe3ff832e851b0bfc14649719566146c5534001800229aa10bc001042d25ae000913e9207000453246b780021ada47dc0011d8923de0008d0e9173000445c41bd800206f2040c00101011fa600087e8919b00048b8428d80020a32464c00122212316000913a9137000456548938002435a444c00120c9202e000880a90c300048684849800242fa41fc001219520e600090008f9300043e4435780020d5a416c0012615034600080d0805f0004017482980024bca40fc847107d206613d86ba8c8f044c0868990880b10144ed452f9bfe4b420ffd2a115360e7c5a541c18b2e470483184f8808307fc31a80410c8e15bc0ff86650e4621bc36381c089c30de42a6438796e62d846558b6486fb165c79241ff83823a5c0e08adf03fe2064297808500821f7c0e08391187e1b1c5b783710d9e4c5c58d830b16ca172c26287030a921a1485e8833045a3c4a163c5c90dfe40820ffc1ff1d2e07020ffc8390a5e20640e083870afe07fc1bd93170a2a3abc20282c71bbe239c4068751122618bc70242c7928620a4202857f103e21244068751122618bc6f941ff9bfa37c46ec82c70a2e0df42d9882d0eca07fa1c3c8610a5e206432883b91aa6245441c870503820104444895306fa14541c38dbf09c20e4c55144e19b661314335849f02c60f6c17386af10aa0ba41c784e11806041c65290bc870f0e1c6ef881f1bad0e1e20284c511ce296c4068751070e244c40f8df3243237d2444c5491f29218661f81c0858f15241639316870f296c48983869093239c2d98dd6903307041d281c11f5a191c74a81c1008220e4297864f071e3a5c42483b5035619ac40c86f50d9e301a424d1ed07221c5443588f707f24d1c58d8b6f0b9627cc2628b6490733904020464783823a5c20a8647107237fc2a3864f25a120e63238e950382193c1c88d5d16c11a462b58e2c8c8f01042cb8e9503820e4c3238f251565191e2cb86470a2a146c5ce8aa68c8f165c6ae8f25154514be7b581c18a5e18d40e0452f838233dc0208cfd1e560c24677852f19da240c33086908a5f1c143238cf5103e14542978e50903f101447b882910aa16cc7d886ac8c8f10142b58e2d19e2145499c880d0ea2244c3234369880a226c35e86bf12e217b20e0ccff19ee) (q (ReplayFast.packedGroup 6 0x88687e90a9232208848dd49a98e26151a4b8d085226205cc8ef49178b023ad2488c395115923165ab839119c522c61cc83971489225e1cc8f68910f0e446704859854628f2411cd47071a369a402c9c1072625a22f8c8970be120068d08a3c8feb0e341cb8b408fb715ac39947c1802a028a3dbc571034a2352114c22908891ec6268856d014a03dc27a4779868a0d4a3bbc6eb0e4e1344372476b808e116a3aec39716790d16187834502ba03d419545c7826a171a3aac6f10b0a4d023a5c53d1bc51d1692290728e33342428d852914091c061a9831d1e650d661ac91a08d271624745461b828603822e3c121005d0bae2c784cb069e0d4c1d0814305d5056618b81588a1b1654792450187660572211c3b50845123e5f383911615117e1cd8500880f03dc09c43df8cd6444a04ac309012a33fc1de90330ea90ef61848ee0870f0c4c1de4309822a0f7c1c98115186908d68e99174822b3e4404a80090e0208d408a851510b24b9c1848f1d024e211420386db08510c2667a848f193a1daa08ac57b0dd623d41c3861b061230fc286864307524da443492f9225a117c2bf886b0f1e15ec37588f50266045439384d107222134214845b16c2115c1fc8484822b1bc46f485cb022a27ca286d3690de221ac6fa85cb13e60454247c38f18150456261857b0266045422d4309870e33dc67a8309193a26ec2bd86eb11ea33ec9b4886b106a04cc2478cf309a2116c1fc850d122d123e2c2836d1b190e1e2bd86eb11ea00246808e01190e383437b85cb0e3221ac41a89f30e8a04cc2868fd6846b1c0404a8f910ef202547c887010b8e1d2c11a8ffb08be002434983870ae20e2a1c3c45f26d221a497c886b07161c9c1c3876b091e1d723b5c9e3179a375a1c3c2e910de19941c8838716c508d604a8f910e021d2c74283a104691c067c880950e96194632887010a2a1a523aec38f180d1c06380877a8e97002468090330e8b0e3c60845c79f2202542e38c4c8ca30e8474245c7871e40cc5e2443988ea11021dec5770706062c02284390b810e2e12685850b1e375a14bd2890d6d09260928373032108d667a87f519e108463328608812b02541d2419f8d6e13da04ac09515be30d404ac643033e15ec30d86f7026619443a282490722025428a83bc812b2dc41d4830b251204cc18d9369270e1dec347886b0cf615fc41a87db0b8e2d9c2688095109a483c0cb83e707f20e2c2f98ebd04220a5c43087c1006208d22e3c58f16c909260cf861b0ca21d1409986f700121d7428a93690e9621ac679883509a2322c90783f9122617cc2f68cf9045a171c361833104920db40204249a6d221a43e986f7270e1dec19d866b0afe0924400884c8ebb04cc2bd83bd9a5e06ec11683bc8e9700249b4886926b21d2c0208c9d13763914678474b9fa61dea3a2ccf71d363274349c9e5179a3762328c0090e963402286c22d1045067e321850d07c2002428686930ca2067c61a839307222a945588aab065a0ea437e879d0d1e1d74557450d8a1a0e92363c515171d14360cf80090d8e0e443a285150ed614341d48695110e2d8a3b5c515171e284a3a2c3910e8a2dac5b1839116362dc41d486f10f3a0e443478b6f0ebb1c9c376876b16c11d160048b748d8f1bb40048cf719de22c462686f71a0233f43ce8ced1f221c9c759876b19f5067e0cf8adf033e30d2349cd0107262ad2328c6511899143628a8b8f0f61067e1d2819f001214344358e950d260e843a2875d0d8e14d487f8dd28d8f0e8436383a91c2e26ea3aecc750a6a385c4d447458c361d141d4874b87222dd23a2ccef19fa34044a18ced0afa2ccc8028cfb0e4a198443746938012067c34987450afe120c6e985350d8d1d1628a8b9d0c9d1b1e28a89ed14260dbc09281e88d2b371c2414693833e0024286886925f23a54435861b0dee1a541c88b6716c60db41748943098e3ca44f981070b960cac5b78b610dba1a4a34accef19fa34044a18a7319da33ec39286938cc2182230dcc4d07222c6a0f4c577039607a40c8450d8e2e0f0437b8c86833f067c0ff432d92e22a920d4c6930d2a03420cfc19f06e600240d48167024a0dcc2bb81cb03d20a040c6419f801201041df86590a9a067c941404180820cb463041a98c9e151c1df81a9065a4a0a0cfc637050a09cc144827f0c0a49ac919909324260afc10780dd033d0cb6020832d19a906a66438c8518c2313463c8c770b1e06a2020c50d074643bc6434009801218d402045b59e02526a2d2c5a50ab50e961d28cfe87c31d7467f404187c2190c30d8f910012010464e85b507bd19461c98a6c8c37186c56f8c350c370104004861b0c871b1c184461b8e4615cc375818b06fa04cc54d81cb0daa13545b941bd8a8206f2309c38f189916d637587230af604cc39986650a9e101a2abc3a11c491416321855688470d8c1eb43f3a232159a004c00907c30e4c615400980120f7e56f8a84877b0fe476f42f1877a0bc49af43bd83e63bac1de42f18e0a1d1488c80cb1f1d020630d8613244101ce0288cc480133e440408f95010201042bd83f30a7e108c2788009039a01cc282825080e70104040857b0012073421183f3023e021432891090c5e2e0a004c0411f220204178842302661edc391857b07e61bac098870509d21ff447784f1023e120439984dd0136) (ReplayFast.packedGroup 6 0x37c160476fa12a42ea380c0dd23ed17369da91f8800f0b3400345018dfe1dba1fdc80b189508361ca8d7b13aa08346c4435d872a0e6c58c430982a226920b3c3fb0b9a17b20a8cb5906da010c64e81670e1e0c3c12f918724164dac151835d069e08b4083868f105e1a141d0885d1e26175441d876124f205443788fe882cf059c5ac8043193a1c4c18485010c9d0c260b38b590036010c64e87130c9e3fec6778d570ba9059e0218b59193a0db43898309153a04940b385010a8e06540c8827901fe2982280c1250036210470b857719de364a184c04316b23274534404380860c3c3878b5906da067612f835326d603d4280834e80872d64021851506da28ec45f8b8f1e09010e184819d00850c265ac836d0e021c4c51d854d130a25ec184862919da270c1c88d211a7a31524e1cb931a7a2c9a4bdc97b0722313c4de8d3d1a2125ee5c08b1f1a7a25ea4c2c9850722270c6928d3d18b126164c28b2b1a7a2e52380c04316b21c4c09992890af62da427b854f02660b24944836d169a40cc67f404396b20db40218629150e1c3c187825f0e02482a543c04314d318a4342868f061220ba3c5c0550f890c2638985eb0d7e0c22347c78b150e0e44520404396b20db4389868f0086153c45f8a3b85ea451c10c48bf917e0e7c1c8895d14d234f454448bf917e0e4c4ba8b391a7a2c5a45fca39148634f44ad404396b21a3c00d8cef00851a3e1b6870f061e097c9b5834f06a604842804043905e01a438a886b106a010c11682411e261a12021cb5906da0ca418280430c521a12021c069105e2d641b686051ff2010c1cf83910c5a2a6434785d4905f32bc1cf83911525010e034871510d6211c4348caf24d2172c4178043087a22fc58b8393147122fe51d8393117e25d46108b38947728ec521895b179a293a657cb43072629225acc713110232bc28a8a3d18760a8c54e86e3108a2d646284caf910228f43cc8c3b0546059c4438afd045a1bdc7fc46bfa40a1afc5294c51995e0e5c95f4b598a620452440ca3d0f320674440851524ee1ade1a681330d6e40524dcc5cb16b1257e4af839313712cc66ce8d7b1a0e36220cec70f061e097c1ad936b069e0d4c08e819c91032204314888690934a24424488198a21c5443487d310d62bf451e92691ff2172c1fc822d1a6a3394440839119b22d6466d488191022d4469b8b3099cb28f4628926907f23fe41168d350b961c5443487d310d62bf41cb838d11022ce45acc4c522b23f8a3ccc79916b20e446724799872e0e345a141ff9a0607fc29e87989a070e5c1cc895b0a52290a628c6f50dee3bec1c68c508c831b543204ca58dc60c8c68449ef880610044f744eb8dca1eec275914a969b1adc7c98b5e939f100c2008d028f3314944e7477f994a2d321d3cd1b215e0e9c1c68c4e855f1bb43cc82af0efd0b3e1678d049aaf35846ab8de30a36374a6b0ceb31c69355e29285311c751a3e347914f205535367b6802e9a8f08fc02a83309a77026c04b4d0f8dc634267c98b4e9843133c1654bbb89320e0a0cfd289033d20e62e3883906612d3e18885c708222182440cb4f166e2e04758897a8d5f19bc42a8881232a1aba362c14b0d8a3c8a5b4c36d0dc613542698e5e922322b4581839117bd22b61cd8b68867f24445dd88ac848b0cfc2be82448d0b30841c8937c8bab175454a8391149517561c9839f16891336385856507ae0f6c34d82ff19110cfe1bc8e4685971f4c0a58f23067e083c16582bb0f6a19dc2ea84cd0d091ede05c87b6848b437465380a2847b04cc69a920f048a08f267fc57706da0f6c1eb8b5f05fe00ac00c8669014621bc9e481cc99f3013c6624cef86da218e4318f268327064c6778f1499470dcc70b800d03de457a528c23f1de928de6518a51146d33de1ce8a7c99e70e7453b4cef832a03d40c948c5a24635323fac7f51189322e3798c8a8f5304444db463d8c7a16143d44ced93820e444c04a919522291c1c98b4095230e7c1c88a9099cf29e41c98c5699c307cc1eb428f851e07ac0a0832a833f04cc0cf4cdf8722337a611d10118452dbe5b78391071e2be25afcc4b047e08e45af4cd7872e1cf2625c329066204bc4304b5f9c3621841954b3fa1e6442c5af448f967e123a57ecafd072e0e3458b4afd98960e4458c49a5934a2f647bf8afc995f2d3c1c88cd8994b0e4466b47ff86221ffa528c39114a1328e1cf839315f5322e37a86f7194532165578b0a847b08f44144c7984b620a263bc57b0266441c69784f709aa20b24fec37913f931365cb839f15b130fe81185c09743038c5d04c3b8482059a61ac40d0622171a4fec57b024e27f23c3c78712f930ae1cd8b2e981f07b42d5455b96e606942cb855a96b72d6c1c6839716892d6e5ad839119cd302e89383c6980715fc2e14be7819230ea052c56b01492e861e383d8973b2e741c88393071e28da5cecb8315f60e7451d4b83873e0e6c5284b6f97820e6c58b4b558e260c221c3c3730dda2a7409286dd070d221e5aa8397110d2dae1cb8b26967f0e3c1cd8b3e96cf0fdc41f4b61a2d209c434b847696af03e409c404f809e014c0e849bb871e26ea599ce0717ed2c2e586839117d12abe1cd8a9b871e2d022eec5dd14e72c441c88bec8bbb0e6c8f245db8bb617742e345998b321702110c14f141208824f1c2412415)))) (q (q (ReplayFast.packedGroup 6 0x1140c7408f81da00ec4d28395147a04b437b871710e21d94435878f25120ce411e88b9109215ec41e83f9081a103c4168631034e07441c6808f0912122c1cb845916750e561ca8a3c899f2d2c29b852518590cb63898ac30a4a0cb2257cac3159210ac55244899a1a4bc459a447987f2249420f43cf879e3b6a20fc41f176e39b220fc5251be22ffc2b741ff8b9620d421e8f13037b0c1420f403b807628f20ddc1bb045a0c1419741bb8b9620d421e8f31098617d208acf0b037900ee07681ff0dee1c5c435881b106a00ec07681bb08f22e9c08a86bf110d11e6076803b0dee1c5c4358835103631440ddc5771c0e049c2a088bd0986072c0dd819707f23cc46c88c030ab100ee01d81ff01d90fee66f8b5283ff30ec4d2403b8dee00ec613871510d221ac4d2888718a226e466d839116a100ee974803a81d722fc195403b81da049c01d81bb01d622e4318840f07f6229c5fd40eb81da1bdc093803b03760fe493484891b3100ee07686f70912360c0ff80eb0c6200ec6cf88d70cde3682075c40f047a22aa01dcd5f0e2a21c43ac857b13fe367c2808d9b01d6049c883886b10360d346b788d70cd600ec6c7847d0996116497f8df9253d00ee2eb87230af6049c88386eb09a211e44688777082600ec0178225113107fe0ff8d98891315ec37580ed0e260e5431883fb081e199c4698b32822b1c4c08a43fb8dee1c54439878110e21d94435878f036605942578489121235b44838d710ce21f6435686b30b72162c1fd44898af6049c37b871303a2023c246848907f21164599823d11a22fe42618d95116e18ec46b44af920224146b385b90d5a16cc35981db09660fee33993d4872b221c0ffc6f71ff2249411683f91a6a2692076c1ff24ee03b20ffc0ed03fe12bc1fd80ed0a2a1adc1cb839512e512be1fd897701da14541cd898f0d6e257a1fdc0ed0a2a0fec35b81fe87f703b429e85290e262d941cd899087032594292896086bb26542968998859f0b3c72e43399a0a4a2420683fa849f393c70986791b9908be6a0879d1a1508363d9879f1401043e02c92ae82131dfc1c68397166903b657e81091f6a043c4408c8b02121c544349359045e2e241068fef19161c5443493590fa6052c75880ed19f610ac2ed420d910231b46d480ed08563592087c1090e3621ac587822f0419042657e8109049e269444092f510e21d641c68397021e08cc5ad85011681043e5b6810f16e1093e318824f0dee2d549028886866b48145aa42cb8c8e24a452a424f845e3142119c397071a2ce20bcc399072e2902087d2f510e21d9491841099df608bc38a886b106a04246318c611e6e31a43148c6118ca3bec38a88710eb2093c6354109845e1c4c77d871510d6153441a810916b20e043148b55021e0d746b98f371b09043e4e68f3713a104261178efb0e2a21ac4388765106a04246ad8d731b0e3cdc6c286312462362a084c22f1df61c54434935910e21d6408489cd13a6272c26285d1001610ac308833501d904261178efb0e2a21a443582330dda1c4c2a688730f364d643e988710eb20ba40a5835d04e609fc1448339095e133c26280ed00c214444088d6302f2041c084810f065e338c90a86e3060a1b5c1898e25059616d410c8f2e82f305e427145119df61c5443585d1085627cc66a44cf9af235f42808d58895f18c40a5871510d24d643e9886b106a12bc07684cf1ac63cdc6d144cf88562d52257c14b1aee35e46ac85cb085624cc36285130cd619f41d0857f0ad235fa119c7130a9a0e041ae89cd13a6263c262823286bb0d748e38d3c82c3058475182f50172349a1aecd3d05ea25c219fc6ed21010c361fc8309852e34aa119c5d1126108be1848c8b0e2a21c43b2833f045e318463f8c8116aa2c6c6948631190508be19f830919161c544388759095e144439b822f04663194127c5010c6231ba119c33f0a221cdc1848c8b0e2a21c43ac84af045e0e545e585010c622f52117cc8b0e2a0d742e888710eb221ac41a8bcb11be23745e78af908563bfc7898167045e08cc308867f1782093c3da8677099e0c3421e4737867e12bc5e94511867e12bc1848bd1072a31aa257ca3d0612322c38a886b106a0a5c0998877241e0fe48aa8f3116d631a219fca3d067e12bc43b8b54867f28f41848c8b067e14444d2871510d24d643e9886b106a0a5c0998877241e0fe479889d11b4636140a585d1085624cc28986c50cd619f42bf83a10ad2369a19fc9a50e6e0cfc2e88a3d0612322c38a886b106a21a414b813310ee483c1fc8f311f8610ac77f866b0cfa3ef49ac87d302961b1428983a10afe15a4411433f8e6e28f41848c8b0e2a0cfc4358835052e04cc43b920f07f23cc45d54737947a0c24645871510d21f4c3c682970266483c1fc85db0e6e21de12088488e6f003c5d6451199161c5443493590fa627546368d891b5210ac36285110a260e84360857f126619ac39b85691b59176e73f8a291d6235220abc87711c6176c0ab497b997e32ec65e8501194122fe3718b4e8b3315ac2cc438785460e1a1b4c52d06d12126424823da51208f245cd28918ed20ee1c88b82901715ec6974479805611e22b7c0091c0103fe1a380fe89a7134c7c9411789d222e201ec2bf007900ce0198116812715bc04945a7897a169a160c30f1e65078e01b81e281bf) (ReplayFast.packedGroup 6 0x43c4139179253a4224281817113bd043e08782ad2111043e33787cd0cfa146474040e586d603941f0836d03820dac072854d021e18a40cc830f0e1e06720ccca3b22ea06641028e39029632620ccc199140507061b681c0840b08cc0a58204846729fc1198cc0840b2b6c1198e7a83830dac07281c119de1b3c00d41c18a9a18dc12082c90f8a006402a8047086e03ee207928e81cb18bc07d81c101ca0dc41248a3b00b203148bc80c50c660814147814b05572b7c678428f96360aac63e420593ce25e480c89e481f7070407d80e483331e1c2628a53100903ee317863301f606641708633098a294c3424199840a1e1a07dc3710c5e092451d80fb03320cf40a5828e833301640cc877d22f107060ff868f01ca18bc31981c10f0e0b863428f3710661d3c1198ad71486070c5444233821a0b820e0c70506e209241eb83a1275218cc317868f0e46039451d84c5040a08cc529897b18aa32ec0e08b26846713140a5870322c60ebc11984ab151e0a445224233901a201c3ac87d31c4a08ca1d7c5cb080645b49218305055d08162628a53040a260451181c113810cf6688839315850c2e68a829117090a3e64a8c4f163e14040e0c81f038503ee4de839312c503961b88249147603940e08e0f13d22ac46418ddf1b9e12ac086814b078a201c881857f0b1e1f4c6f5856b01f640a409c83a100a61c8479141c181ca09240e0828f15b2283408686331cf20b8620188e91e6d0a3e12481c106e228ec14782e114fa052c3178af500b20ebc57642e18492070414784ab101a1d643178633098a294c7618ebf0df624b2147c4c50c66294c51240e581ca07fe3198008838338dc72d8a0106e228ec64b814b0c5e066602c87cd22f103960728c4d06e209242628199038229f454a814b0e060f5c18583a1067a1f5417481ff0fc62ba40788abe8383131412484ab14a6201c3e983710c66350c65f855707ad066626289c513660c2c3818a53144a189c0788a2b05c227c2072c371049228ec5668a01192e38dc68c814b07ae0ee41479149033238f42b585970fbe03947a981c086d70db41b5448b904e383a1b5c54902531924953407d8252385c1b781b7275220ac54b807d14990b862e883ff1e8506de1b783db06d615145178279194504a6094836f0a8e193c953412986de06dc56093171b02016478781290fca4abc84482ad09662aa2156c44d08964a4c826929c82530dbc0db8ac112a61b5c19593171b020164170848b018a4abc094836f194e09ec04f886d07b24cd4156448ba54e14ac28f8e3308f319b495542e186de2b044a986d706563c3c0948d81262e0b847078dcf104e3e5c95742e186de059423c8ca704f609a404f82e088f314ac28f8e3685c34abc8429265245a439c16680dd249220220dbc36f036e4e5c8bd41b78a2a0dbc17081b70916189c23c851314ea2b145698ae715c23f3c26281ff0d5d144e1b7852d0a2619bc356885325f224dc561892315a914b65368aa7154a2a1455a8aab0dfa13142e589f30d5d144e5678add1f7e2baa23cc4791561122e0db82e106de1bb402c848b15522b8c5628ad315ca1f9457385d10dfe13142158ff70d5e10f494e871d060a1f5a245c2e100b206dc28a836f09164aac3368aee89172b64245858915e9141e7398ebb0b1e141a288ce670ed2141a259c39319e912be067942e891307cc4e480cf078d0b861b782e103020f5c07f832a85c318bc0db82e115522b8c53a8ac515a62b9454685d10cda1bfc18584c508564e6a170c36f0e0a145424485651dce18cc0048479252e4aa48b984af0a120b8456a448b94fa2ac456c8aed152a2b3418584c50ba21f82244c36f0036329c1eb93a912d60d5c955924b1ea618fc94f41b786de294465383d7013e0a3c0db8e2e88f32ba456c8a57159906de8d581b721c9107e194832b00a64c6a087c73b021d0bbe198828f05de36aa207d08508924a62204d39706610fee384830f22f60dc447283b304d21de21cac35507ed0ce63c5833085c3248c4418f70816f02dc70642c186e210fc36b832b0daa2b041b2857314f6048443785ff003608e441c840b0cd109261b8917b22fe0c3c38482c101ea3f7211ec4d5081108ce6a185011a7d08165128501144506ee0d3802e831f0024608417985c2159a01dcafd00761e62096c6ad0b7216cc35984b30586076c9ea41158dee1e72076cc510a5a023e1fd838d0eb9015e3748918807703b401d89a5011e145402b8115037630ec0bc411581da00ec4d2808f00ae04540bc80ed007626940478057031e15d428a812503963a8c1244115831e145437b812d022a430a0c7c5150e26063c32781bb825a103c861418f99ae145437b871710d24be409684792185015e01d808f01da269428a8057031e06ea0bcc399072e23c40bc41bb87320e5c95085251485015e047803b19ae015c0478515134a22e451e4057811e14544d286f700761c5c43580ed0376015c0c78179106a0e64102418f8aee04941c1818f039506ee66b85150dee1c5c435812d0466225c2e581bb260508ce28a86f704660ce440542058a3608f455c4057825a081402b8339845a3b8a11ed25915a908ce37b871710d24be420f408f947a26940768c3b0076269404786f70e2e21a44358c51110e26e4119411587f2249408a88b080af22c42a08056831f)) (q (ReplayFast.packedGroup 6 0x3b3c2e281b7029e168c50492de80cf014c021813505620b242438d470e4a327437682410472031400d810f16d20f9c033832b09ee1b5c6564067826a351c02980430562327412080c5003608e408783e716d218dc13d84870e4a1bb4192861700cd0ce64cf877b144d0b262788408856304d4029840f066213c4560429383fe4a9a09ac04300a60a4c243939722f60ca425286e3012a18dc09a845d0e623b1c1d68619071104d61948311066204d48bd801b021e1b5c371872509de21bc9dd828b222a0b241fb864b0c450a4e02180530c5e18cc91a840f22f60ca41988ac100361b8c3708311026a14fc08784ab198a44540b883f7051e11d44778009049a168c1584171875a122a0abc3ad1dce0a9a021c053008615cc9cb917b06520cc400d86dd062204d4437810f02ae102c61a836b0cd1055e02180530ae64e5c19486dd10de45ec00d93bb0516488c35c82fb02e2055c25c896b1115055e021939722f6006c0298331026a0ca4188810f24464eec14582fb02e20a4c1d685730dba21bc35c86e314f614fc37086d70c4618dc0ab8fa70b810a4e2cc846f01a105c69dd939705160bec02180530ae60ca436e886f0d720cc409a86e314f614fc8bd801b0622043ca4d86e107ee169c102882e818b18dc134833c8087010c062817100a60cc419486dd193a153c27784c90d720dba119c28f0011031602180c502e32b040298c9d00fb06dc9534043a066010c03e81a28087014c64e80430c5e0f840298c9d0c5e06dc0218170836f06dc35840c580a632742a7807d80a601f441740b7818a02da087c861021d06de782823282e30f240b8882e80a7014c1b6923e8347090431b40fb852603ea033c4430c060f52029cde106da06dc029830105fe0bec13d917b0ffe0ce41948331094a1b5c37091150f8a006403383af0c6e2b042a490290346322434b83b90b3615721d7c62f0a9a3b1c04a4067875a019c22141a3a22a12bc1e381a10b32068a0dbc36d08f245ec2db831106d606dc1d744ab8c5e0aaa0dbc47922f606dc65142c9875a186422141b780a6294423c85b706260c4488a8471036e18dc37086d70dc645ec2a382c91c2d11c6252889304e10b2688a801b06da1c94376862910c602542598ecd03e617043988c3d075a0a3a0dbc47910fe294417f809f06da16dc188911522f6006c43083130dc21b8c029862f0c6606dc81482c9095612cc1fb828f08e200240d044b3882a224c41244ab80c6110c409841508e225ac4e4828f11de0934158d0e9241a0ac4927448b9dce110a23cc36d272d103e13d836e878b4b542c942dd85ba0a7a1c5c593088a023414d436f86e20f6a1b5c3010c5a0aaa02ac05508350cde4f289dd13b63eec4f040ff86de03fc1eb4053a066014a164c0e5095e10c2156c3c520dd071e9429177066e48ba0a8ce5707fe38aa029c82f0dda071c029836d05024cbc19886dd0dae1b840238b5680a7014c38981c70a9a0e2c0a8836d04820b241b587c50032015421b8ec7029e0ab21e2d237089248ea0e3c1c706de48fa1d7c36f07b5071e029838b06de0ebc198810706521b740e3840f07b6385c6518def05aa30e428a922308f232242cd85c10e6224341fc83c488f30f1c16084af0b32532c10243c5878a1c6a207c36f038e1c4c2a383fb83260f5a1e2c86b05d2139434743af84820e2c029400581ba0afc17987cb12a24f8c002438b8e26054431b40538792014a1b5ca3b061e107a19ec30f0e1e0d3c1d9830f0e1e1de2177c831043e200a170c9c707222622160c2e3181509361c5824d118237ea07fc32b01fe0632156c961073e25e2062c0c509150aae50c83d482e3014c03e836d02e10a460248343026a0cc20b8d23f254e05c42b981fd10de1bb4148828f075a0aac128866905924e1431484e90dae3b9c2da8204855715cc0438b6908b604d4911809e852313c42fd936b0cd2006c124428fa52e3e7c841424989e203ae20580ea82e332740b88233846614e428f8a0e8467287c2938e74840b4aac94f863f249507fe841844b252d0706107803d216d05c61b68c9d0273153c953407d86e201f428a9397158101f603e81390c5e07fc02c8c9d07f605c406282ab06e228ec8bc9029091212bc95884310a124a720b8cdf71c1e27a46418ddf0ec633f209cc3710a7e3fcc160407d86e24a9c09c807d027218bc0b8805906e211e41024171993a0fec814862f095e10c41b8862f02e24a5a0ccc5110a0d01f66269029193a18bc1b883fb2752327451d84af086201f44b78393138904e62ea8c9d06e21b3c51d862f003603941eb8b69076e4ea409c8199040a19b411986a31ea60f6c143827b03823dea119d2510466290c1488a8884670e4c1cf8b38840b2b5c1c98d2283330f5c9d4862f033245cc0a582051f020f6c143890f23ba14240b6907e840b4a74928842b18ae0a4459441998c5e19b48b9814b19cd04e631780e5193a17543c38139033225741c8895a83330dc4367801b07ae0edc5b4862f03321a8c7a983db05de09ec0e0c13509e20ca4430819d8dc20fda0ccd29d02e310ac54841398cda2a42087c5c7065501f6087814b22c645bc215807c821f316c66384db165903961aa8ee7122901f66a58bb280a701f407285150cb23a7c5608371147610fc98b86d70e0e41d4195805900a604e401584370502) (q (ReplayFast.packedGroup 6 0x231213ac3e707da01dc25582750c6d0b6681c886b110e31444a1810884eb0f9c2f282119a0a010c31483bd0422323431190bd04ea154476342118dae0ca42a384fc80ef010c1df84ab00ee058404882d90afa1f0c5af83e51a0a17c4108804300760fbc1df80590c5e175a16cc4ab00ee058402183bf07d62d7c012808b0026008c78482d90f8615c4235803b0b4e18bc4aa893d124e236447f8f1b11d511ae3e1808b018212f439887bf0d120e121f5c4ab00ee058401683e507e234141f584db0c6a010c01d8c5d07de0efc23543eb80ee0fac25e862f08610fae255807707ca34141f7816100860efc1f5803b0baf3174235c5d700910fae03b83e507d60fb612084a487d701dc30c863682c302341f68b5e80ef010c1df84ab00ee0584048821102c201dc255846b07d618bc02c43eb8c6617c46a380eb083600b41f585588be319842be84a30b8f2d7c296c5e507ab174c1ea446b80860efc0b08091095601dc2be86ed07fa182401d912718ba11ac24c84ab00ee05842be87c316be073401583e90bae4e02235c4ab08d62a7c09286e30dc2073c1fb8b5e88d712ac682854b0a59058603b81610c6a12ac0468b5f00ee0584021846b00760efc3768c5d0be22a7c61d90bd0dba171a2f8c4ab008601dc0468b5f08d600ec1f38d0518ba058433283bf0aa20074801860882c312ac021808d16be11ac01d84690056016489385f10c5e010c1df8c5d02c218222f8d381092a3c5a0b0c6dd01660a04194407780ee18d40b045d78ae2428427a84bf181d138e0bb83a7118a166426285c90be2138a2d3cb5f043e0304354416180ee18cc0b084ab0b4e157454f81250dc61b8418883131faa10541fb889b043e022c06081cf0fe21a922d3c0770c5e175c31984ab0b4e10540628f031f91169e03b862f0bae011c02184ab0b4e176e7638f908baf02ec05e86a682b71b8c370815a8b8f0ef435a85db018a1cca27ec043033e171a0adc3f7119e2d7a03bc4ab00ee42f414081251876056c20a90c10ca5056e02185d680ef010c255854f077e0584048815b00ed12ce2f284da82b7010c35b86ed0c62007420a83bd1d8e171c0238331065202ec05c811d0dc61b5c900815b079901de02184ab0a9e1adc1df816101221bb400e84fd0bea0a040238331065202d405d80772252047437186d70dc20c445af829f0a8212cc1fb45f580860efc3768ec72586105499b8d470bee105c7b783e918ba090401d83290dae15020b0c1610956010c85e808d16be0f9c1df82810bea17fe1488f908beb010c14780408bb70a0414845d7877a1746140828e8b33166495145c7877a16de1408ec682c312ac0468b5f003216dc0b0802d042a0f9c6828043077e19241e684fd877e13f21e6c0431d8e10b4143827505020f3468e90cf163116de255808d16be0f9c2d3cd050a9116665d183a91f32336a1c4ce5b0efa39621b8c38906e1162e23a83f68093151c32785a300924b1a2abc17718ba0e9c2b7840309ca20343b0875110e61c5435e85ec87ff155c1ff8e4a8adf317429883a68abb08fc77940b7849a02dc965430b88ea135c1fb4151a56e49540a8855707fe0c2a2acc661104a0b7422043ff87fe100c71345578802100c70a4541894a197c4498c3c8a67260c4c3898118be262a296c01d2505144e05b92868a0726cc4d889af18be26da0b5c3bf043219640b585028a234b0492a863f25910ff639283fc8a131c9c3ed450798ba1cec943450392724b0a243c8610ba6121a27ec041250513be1c28f61129e033c114431d863a08620bec72502f9136e32e868d088112e61e68d1d134d12d68498449257912ae0218a3c891710c48258170890f1b841ea886088f30a7c1e240a588ea0292237c4b5088507960f291ae881f0f5c1ed84098aee3b340f985c087c305ac4da407b902601ec73843d588d620921d7c5e508850e5679e84fc871318f475085811d050dc631e8eb480932ff45cd8e610b023a32023c0490686011c198436f975e0e446a2436d93d645aa1b5c40108062dda19ec61f05150826391872507b20824160945485df3e342a88ca5065d0ac6512840314010a4695a822ba122112495d407d9ebe327a029d06b171614cc4c4404380860db4204404386da014c0218125025e488c1a14053808601f4115829100a60dc41248549272e0ac2164c1f31e490ac61b883d707b63c2c2be917b18960ca437186dd0dc242b415881cd0932125431783950b810ac60f58ed50fbe3b32124d28904923412148c04304560dc414882b107b615dc1988cf907050ac6115837107b60ac413d917a8563010c097822b05220dc49cb837107ae0f6c19486dd215a331478b81eb1daa0df47664291808608ac029807d0a9215ec1b881331a0a351c476836e845701f4021836d04563c2c2bb83db00a615340998d0503a2351c1248cc48457151c64e854e80fb01f42078ac081d74a2409980ea81ff0fac015802d0ba612ca03ec04306da03fc5c7807c833f03140cf841482df42e40b790c8826b199c304410f8dda0474097832310060bbc0679433045503fe0928f88818b15ec2be841480a7049407f404386da014c64e804324460a42021d0330085019e6a3808d07ce043a021c04300a6327409a8d4705620b2403388cb22f60ca41988a3b00360c442798c3511261ec41ed8637222a) (ReplayFast.packedGroup 6 0x1045af80250026021c4444041808e01dc01184ab0dda02d4319815b09ae14240b08041065619a42348bbb033905860b08355214101060218077016a18cc08384ab024a04cc2138211037a01020adc0b5004612ac0ad81250a8a07a20adc023016a18cc015804700860efc03b84ab0aee08640ad83310656074411686e30dba0c142168e21215a09a43348041092a12640ce843106aa03349c0836d0a06468c0f381c70aaa281c50a8a1714ca27da0adc043077e008c2558577016a0dbc03b863302b6041c0998329045a084405986ed03460d54418871d0b79068e2558023016a056c02183bf0aee0dbc03b80470c66041c0998329045a0844134802b04321d1c2998503034634741cb9076834718cc2bb836f016604cc38e82af00b20a44289415b895602d4099863300ee011c02c8043077e0c1426d8041874e05dc4628599196e010205ac077008e0164021803b077e141a023c043077e01dc255815b06522a7c195822d0482041c08e8133043208441768b5f016a068c023874685db12ac0ad832b0266008c176832904821c948568661082a08e403b85e509160c2c02183bf0956056c195813300460bb419482410e4a42b403b82390bca122c54f822d020e0844376811d043217943308415045a0a0419283f70daa10fc28a874705220cda192c7250aee1e2438e85c484230e9c0bb804108060842176c15b0652090417641a3915222bc4528c5f1141056e01184ab01d612ac03b86e1119e2d7c00c83110dc6008c2bb833904820c94115848708ea068c710848b082a056a0d1c07703460ce625580770dc2233c5af801906220c14011857700860cc472e8107067218cc243848b082a056c23a84fd067a0dbe61f8046867b10541df85fe867312ac18980770dc2233c5af801906221b5c37187250dda1504176c0770c6d08ae192819f8626074424381cb02d7028c05c9380816f0e441cb8ce880ef12ac02183bf016e2a7c1948843063a09ec14082690c5e0cac09986590a9a01da05bc4ab0046010c314862f077a03ac05b8b5f002602d40619289008e4c942a6841b1d8d0126352804881d715dc0928acb217902de317831300860efc2558219016e05841f2861f0c32341432c854d1a3a067c0758325050205aa0cfc3bf007631746658ccf0c8a334a075c311075e0a7c88a80bb008e0cf205bc3130432009c31786290dc21b5c02183bf004612ac05b8331050209a464680eb0076449c0cf822b169a19642a68d1d07c108ae37686690a11067e2558313004615dc9c081ca81d719ac198822d0626086400c8027077a1b8c1df8577090e072c1c18f7b014624e4147822b01720f9c0cf9381214214542bf80eb131228c44eb8a3505da1cfa075c069067102de255862f0c52010c0998107077e153432c83bd0aae4a0a03bc14f0971012604583bf12aa236447f895912ae31745f84023895601245af8043069a1f0c2b8857d0e62022c009802300ee0e2c01d80eb0186105c31a862f07e20e1405b40eb92aa24f44938949125e3dd41d240c5808a0742024c4ab0092010c03b80eb0076031431a862d077e4b143fa87990cfa43cc5df40eb803200ac016865d0716445435d40c5808618c431a83bd0c5a31744628177007619742f2844107ce34142b787a5074d018e2e4860f18ce17ba024c077018a018c02480eb00860efc21d928684eb0e243e68850816f01dc02183bf0956168c05b8d0505220a0419890bd05ea152432483cc81d7010c03b80c500c600ec62e8633009205dc462905516b640643cc4049818a18a4255804300ee018c01d83bf0c5e0ef462e804902c20f94682864f0a8e174c1b78511256e100c72b4049808612ac03b80c500c600ec3178c5d077e0124075864f0a8e4b0a024c62f0bc20064013802d1a0a09d41fb8903009109d63178469009103162558077018a05841f28d0504ea010c1f783f50c6619a4376891907e2109a26dd2c508772d6c3cc866d0fe9109e1df928087e341548798391072e2d6c04787990212109c66e43ef87e200b4245427587e2010c1df843b0c5e193c2a3827507d700ec62e92c284eb00640158027005a11041d78731053e02ec06585d684230e9c2cc89390a3a138a062c043077e0fbc048827500ee12ac376821107ea18cc1f580c51fe90fae1f78043033a0ca41f5846b8502176a0cec6e303390fae255807704ea08441fa8d050c66010c1df83eb08d50fd6021803b077e317431b873b10ee30ec2a8801d2591084631785e1042218a420a85a704d239721f7c4ab07ce341413a802d00860efca4d83ef07ea3e441488281066242f426d82f507990fd62558d05008641540208ec7050e0a0402284db219d0fbe1fa863304ea19a425583e71a0a115c02183bf0dda145448c83ef08d711ac2ff43f589560f9c1fa827500ee010c01d8c5d077e084439d92c484eb00640158027005a01dc25585e504ea11041d78731053e02ec06580cf0baf028c2eb85ab1ce1175e9c081cc8b4f0844311819f0dae2a7c2a744fd82ee0e9c46285991272172426286ff1e7e3c821f7c177074e4154020840307220e5c879808f0f56337213ac27507ce0fbc27e8281145d13f602185da89b742f432443ef87ce12ac68283ef08d712ac14090bd0a910fbe1f383ed04ea18bc2558d0500860efc2ff83eb82ee0e9c02085990d42))))) (q (q (q (ReplayFast.packedGroup 6 0x90443b8f6f0cbe1764931832f0dae014c2c986030acd014e376832f0dae1c8c3718c3d07ce085434b891900a5023e2388893053e1a641534025811e18b40218151004a2004084871301261454768864e8127042438981c70a9a3b440498151004a010c07f90b3020e0c3c194822d110e03bc38a886b05d220d47898d2d16620e346a4410982a20094021880101fe05dc116809302a21c4c02184ab0546196407788870e2a21ac17488351ff234b473f8e2911ce393a07fc1770126054418780250dda09a4087870d0e460eec9ab90e0812703fc0e38177047e08e40be8151004a010c049810902424daa084c0ed0315024e0be80ff038e05dc11f8151061e009438980430cb2153476881710212024c203841f066609a414082670346436404f40ff81fe071c389808f02ee08e411f81bd0a9a19740b5804308d503fe07f815083cf10648f588930965077e481858a838f043c0a841bd854a107446684b28347168c1104027804e106c251418b85360f54017408b8716022c14d8439005d05f6047865d0d1620640bbd20b02a3010c01d808f001e1a2c32e8819011e003c021803b004a1d9c194407980f2034207fc02501fd03b605f83c3119e05746ba408f811e009407f815101da010c93b4171804a4daa0a8c08f021f010c42c40ffa34212aa076c08f061e009425582a301da1c3c12f892b069e07bc1a240ed811e0c3c0128329045a010c43e8835110e34b43fa40eb897e327a047c00f011e010c01d80250dda12ac2bb80eb016603fc07640b38aee165c78c849f16be00b400c8e70811f0094021803b095602cc04781098afa1f0c2e340b3808600ec01280b3095615ec07fc1331cba0c24944832b1a8e08aa059c0430e2600ec00780b30cc211b474940b38ada1c4c01284ab0266467c0e580c51d4606342a740778b9a159a012c0b306e61c4c07f80b30ae60d6c0078025008600ec51e813306124a2417291eb0396156c36b884b047e01dc2cb8e70804b02cc1b98713004a03fe0c584aa804b010c1ad803b001e1bb401240b386b6010c007837301661bb4076c03b110e3144012810924ee3572059c35b0086221c62880ed0f46100c5aa408f811e221c6288369021102561398894804b1984063400f801e18c4012400f804a008c1ba8043001e025462e803b0e4a197419f8a3c812b003c02183bf004a008c1ba80b7147a00ec32e81fb067d003e0118375008602540118375008602dc255804301fe02cc25580250c5a010c44387f5001e0c3416c40ff8a2a1adc07640b3804a12ac32e87250c11017e0648b7a804b010c0118375012a010c5ad804300460dd405b8043167e017c02180250c523d6c38b886925f20e5c82a8591223d017e0218023004a18a47ad871710d60ba41f6865f07f20dcc37680b319d635ac4ec853d00be21dc6bf80c91232365a059c043004a18a47ad871710e21d9473787f4812b00ec05b405f87262a82029c03d08ee1fc2028ca6701a101264a787f9088100960118375004a18da023c6d902e10106330817c804b008c1448041004a12ac2bb802306e60dd402186ed050a09fc1398047039e0cbc36e80490d6e343c7fa85770a2a0c4c18886e10dae0c1437181cf07f21bb401e805f037a19ac1c180511ce215fc05b80690e3630044358869106a4d64029893902ee16642f686c10a1e052c46b8cd080a743cc597894110e901261df8577082a012401d8c5d02a1012618886e1039e1564236803c808f1bb41918133025e015420a83e907ce448407f86170a9a196401d83bf0ba6317428890e31771010625580250082014c184802306e60dd413f86ed065e1b742bb80471fe9010625580230086014c01d837506120dcc1398095077e012462e87e90a9a02cc19380410c3a043a029c4ab0612008c1b9837500860ef42a68ec70c320eb486d83bf00a631741ff92b480a70efc029856f0345014e9619059072e014a0dec5df0c46017e2ef87250c320eb42c38443019e4802012c02306ea18dc0118289004900f6169819e804b1814011837500860dcc142827f04e6017c0de801d0aa21bb41df83bd004a15f41fe83ea804b0efc012923324d6479c9099093057e083c15d93e5007a1db48788035243644dc0b693950d0245f20dec579147a34d435b86ed07fa0124177405f8046010c1ba837300be00742a88415012a068e1df92c3074e05dc20192d0833b0ffc968418b8a9e1ada02fc02304fe010c1ba8a3d0266212c35b830503be14540c5805f016f02dc5ae405f83661c6c435887110d221cc3c787650fa61e045ad8afd011e042437b805f079e20dc2dc812d212205cc89a418b8d6e145469a83f920aa31740bb871b10d620d43c785f302120ae4246416b929e13bc01684b28183277420289e48083030402084b482c3282c2158a2282b710ac293929881834acc845844b256d012601d80c1018601220a8c54d0cb24b0a020c44d088e4232012c223074e155c0868938804712ac01186ed004a0e1c020818b0dba18d41958133008f15347684041804612ac2bb86ed004a23d40238241070e0c7410d80430c6a0efc01d8c5d008204cc556836d05c102d60e5807782d60742023c043077e12ac01185770dda009447a803b070e0ca472e86e30dba1b5c0c58ed30c6a16d462e8041882a0ef42a6865902a1009625580230aee) (ReplayFast.packedGroup 6 0xa2c0ca8257219e43ec8a140a58cbe029437485731215029632f87250dd242042ec84a524c601243188629014a0ed432a8016814b3dbc1b0818b033a11e405282fb00960a2a0a8c6d504790126024800f16dd012637b800f009218c431481218bba1c5c4388765021304241c7839b155e48c45a14109961e48c45854077801e2692024c65f0e4a0124374807712320a0c00b4077809218c425285d90cbe1c940bc8629033a0a0c7b7405f90d60ba403b81090736017a084c39b02a101de43582e900ee042409041798092015e32f8056825b0e6c096417787222f8a0b5c4d10f6e483c1c18f0301762e820b0c6e90cbe423a0a8cba5173e1d545de4133871e2cea02fc10900be2dda096c38f168504865f38c2482372c041c88bdc821f30947598c28821321c43b2886b0f1e0422082cf4d161101de60980c9182d0126318804900ee003c0828505073a0e6c2988a40820b012403b800f0a0a14c42d840778c620124007812d00ee141477c853d070101de1cf8ef920d90126007811b0c5201240078c8b0e2a21c43ac87650a0a01dc082839b1486291c2808a48820b2c3c9188a5e80ef0e7c03b40ff873e46da03bc39d161e48c4586405d88be228a024c5d9094a18a43188725001e1ba438980ff0e220414024805d0c9e40e443582e9266e3dbc1fc83190dca130c26f868e80bb197c2ec87250dd213442b6877700ba032c90083c480bb09f41ca40498c6203fc08286290cbe17642528a3d001e01247b7819c809318a432f85d90dd204b4389903910e61e04438876500fa033c1e280cd0e220124392810f240213ac2738f55079201741bc92a680bb02f40088121207a017403b41058cbe1ba428486310cbe176407f84a5020a3dbc314819c820b1ba4392865f151503fe38980ff0a2a04143278691002d041607f8105025f003c096c6210a6e190a082c65f0dd234ca07fc105025a390425286290e26151c64583f9014e28f40078715254e0de414280ff21ee0adc93d40ff90e21d4c43582e921f6139407f412d820a049632f8f82820b005c25287250dd2197c51e873309da13cc0b08d3313f218c431485d90092029c14f8029254e06bc645871510e61e04438876507920de4144821900ba041481e807780ee259a090c39d146d047655d8ab925de2af2052d3371ede105c48180a4821f01f40ce80cf044e0f1207fcb8116c64b945c340178cbe12942ec8f6f266e03fc34c8017053e11c2084c4850d5a115c33582a681ff45a4153829f019e3d7a049c093293503b60338b98818b1c8c3fb40b7816e1c2c062869b01da34ec46440ed8b42157c9aa80d0818b15942b3859f0abe4d5464440b98a76417205bc3b70d3902ce29a89be811f08bc68b407b8b023a2a03bc96f112204b2033c97f0a7614844be405389220f6201ec0cb019a0ee4606402393f23b92007c00f0c5e014a007c05306ea12ac007830f0e120a8c859835f023a01da007c023095615f402983750c66010c0078723262e1c1407280090492182401e8125025e04742a4855b26aa07341a18499051d00f60218053001e18d43768023095615f41fe8375262e0924382833106560a04189810f0a9200f46f28163031900f61788a6a804b240c234875b038a3cea011c4ab011e0094011830f054642cc905811d00f6014a012c723007a12ac04780250dda014c31986350cd2230c399857b016e014c31984ab0dda1c8c01e86350cd21ccc2bd891911861c1404793170086152405c90bd024a1574051828121b900f6255808f004a010c01e80670166008c18789e3054642cc905812f023a08e4076829b082a19242a4848b0b6e01ec29740b38166019c01e84ab011e009406280b7854602da062c4ab011e031454f83110dc21b5c2ae8125217a02cc033803d004a010c20a817909160a0407f85710172028c86e40ff86221b8409287c30212077c44d40c58166019c01e808f004a02de0b581788167019c01e84ab011e18cc61d801d0271019e255808f004a010c0338023061e0a8c859920b023a02dc03dc70900ef09a487a4067895615dc04780b300ce047403b8125061e0eec134920a80ef12ac047857701661bb44618067023a04bc32f88f5007a01dc19486d706222dcc09081cd008a33141454077811e1054004863701ca1742033c32b066208fc084403d8e4a12ac04780430dda468472e81331a0a4a2414b88770af613dc0078239047e0cac03391eb02ee002420c81e70a2a031401e86d7187a01dc409807b0cd603fc0fb91a10af604cc68281cb1d460fe472e822d02a20b3c41a88550d5a2d6a0a8c151033e0db4512419f82a2350c65f83a31b4905467bd81510d5903fe07f84aa80c710ac031419d88f2033c03e418b84b2097423c417d83be00ba0bcc4150012193c2a3819c82ef1b7c2f2841908b505c627d84410d323b920b5c549262d05865b083e704e102e605c80bd0b49054642a8857106a1e542f98161089d04d67bb8f788243098416f8178821f156c0e54093853e180c06580cf0d32024a084c1cf033d03fe43b8636812716b42c640538086014a03bc64d00ed023e021837500a7009405b40178032005c34c8697053e11dc27d403b835a07ac0f68562804b00944f180250076003c3918135095500ee0128241008600ec1f6800f095621dc7b7933700a604bc047405387da)) (q (ReplayFast.packedGroup 6 0x9fc13982891f423edc778803700660afc06e8f1105f202743e5895122c2198429684ef083604fc80b407d801201f40368f250b2e166c2ce81ad07b2322404d849680fb022c048807d07360e3c5a181f1169101f604885eb0116142c587833500f9024603680090cc24d3c0488cab016707cc1e382db05c63b5a048cf2500d9022e036800900df2fac3328f0b0602247c1ec83570136060a022c0b90166344a004c04500da002428a8b8f0e260e6c03789fd01d901be28a8b8f0e790126335812e808b01b40048515171e133a004c08b012201142f5806d0092022c07f8e910cd227f45b780090dee18e438d886b073621a43e988710eca1d4c41a87350792100433c899f02121ab48c58edb08aa12c4161870100de1a1c3c282f282130c1c4c38b971fca051c79140ff8e3621ac4a188ac8117046c02280490e3629cc7a085eb036221a43e988710eca1d4c435883507922dbc00481670802252c33c86ad089e11544cf86c30b9e3b6c25880dd006e0b9c1ec83a110ea0cec15982c3028a0012024cc230092022a05ec38f12e9022e2f58b55078221cc3c088710ea621ac3c78835020a043c0458091873646d2045c3c110e61e04438875310d61e3c41a810907222c02032c17f00ca072a024c0450bd60124334806d01160a0c7c18f251f4e02440f9938f0179022e0368f250afe03fc17f82fb011605ac0578051014d03fe42083d90f4e03fa024c06d1e161c4c08a82ff05f62e3c045816b1d9a034405383d7009213820b5c1ed1e4904762688050814f022c0539380822b01b4785884107b20e84792857f03e6120c1e380ff01760b6c171808b017a15840b58813034e110c09885e7005d03fe07f81bc808b17ac08e86eb00da01142bd88f5022a3fec004862d1e0a2dbc37b871510d620d40bc839b0422415c8da4179961e415c08d411d8bd61c4c02281150d9a3fec004801d0c5a2dbc37b871510d620d408e839b06d63cc4108411d906a2c3c08e8921182504560368ffb0602011438985eb0aee0f641be83a10012045437588f5171e18b428a8c8b0e2a21ac43488350fa605e40ef8307073608442e5905703ce10f2108cbb10cf22df20efcb0f20ae2f744c98e25182905e68aa90571e262c741188bc6822b3fec047c54d171d011661185eb00da023c2bd86eb11ea01145aa811516de18b479a838f161e0e4448d4115878221cc3c088710ea621ac3c7883502120e6c08a9057166904265f2810f17b901160848ffb0bd601a4022871510d618b40bc41098ca201b2047c2111ff6077c08485eb16aa1c4c00e83c116de21ac0478f350c5a0852047c6f10bd6023c4e78924842b20d44908c850cfa093a0efcffb03be18b47ad821483bf01b418083d907423fec389854d0d29042608481de84233fec180862d1eb608541ec83df042108562f581790e32216a108c65d0d75083e65c8537190d07ee1ce8a6e83ef0e7454041478742051a0f8c3c110e21d947b98b4483df0f04435883507362c3c2e58f1314e61bc433782a883d3134459288650cd6196a0f3cb7b09962de2033c06707363c7a0efcc4318520da460c40c193de03020e3ce2517d906f64d18c290f26306207fc39b01fd06b617f82fb003603420d5d06b07361d12082d1050209067e1bc824481031c3c0404117823e045a0cec00f14e5062e00787fc80af015c7384179906a062c1cd8178831730646238679031d05e65da8b750cf22dfa09fc449201904be5b78cb10bb904b65848b05101e2c1a028cf0b0a1a0142092c38f1a25047682b9259180904261cd8108822b15ec37588f51685043e33c85370b66100482b85850b12121477e844e82132ea45bf8369171903fe4c58b2f16fe2e3429a811480bb1c4c02e40bd817a022a02fd26f0f11015e044808d09f101262ca84731099005e00b8076808b0114294852513d901163a58a10802f012402281ab0e1a0ed400b80ff00ad011602f851500da18c45c78017009204240228f0482131c4c721888d1d66284a022c363024e3bbc022819480bf005c024805700be0ed438681ab01ff0b5c1808629223103be2bd813103a102f688480a78f82125a02fc62900bd02960968b0e80bf18c400b800f00bd022e2bb88d480bf308c7d2805e80fb043c587406d801e2e7202fc1090bb9015e9db804880970d8c1ed401780ae0a1c00b80a500963c1428a805f024e3e2202bc0490bb2029400b84a5081a104c931883f009614547828f4500ae017c2bd8845024e135405a405f814a04bc025405789a21ddc2b6870d0ede0e52025c6290096012400b8725094a10349318413107e029432f863106c2017c02b82e7050603bc38a88710eca1acc2ea405f876a1c340d58d5316c20d4499481f1042d015e02483610096005c02b865f0c621764252807d019e0f1406680bd113e062c3298afe80af129431880a500960fe4007805f08ae0a9c33580571845017e077871510d6206c3c7848501fe047202bc0ef0e2a21c43b2806d0d5a0662025c125002f0294389864f094a012400b8ac70c62015c05283f9001e017c38d40178cbe12942ec86291ede18c49318049002e012c16882ff01161c3447b408b8cbe17641688478802f18a431884a51ede176432f80170339012e25293371ede197c053804b08e20b7404540a7814e1c4c0528049094a151c007813f06c2) (q (ReplayFast.packedGroup 6 0x1cca069d0a71eb10276384862f0dce0f6c1eb9223004e09bc1468497014e027479284b7097607d4840802f0932034c8ad8b6706a5034e3738e1126ae0eaa065c3db004e0316930828c81730ecc1d0825f0e1e003c173828d0b8a170428a857f0976188c37080b90e7e19bc74382eb1d4902f62698411043d02e657b839d1891029642e83db07ae488c01382fb023a125c14680a51e4a3e0425d86370e1e097c31186df269e23ec24c90c4804b1344013884f004a0e5420581ba816f0f6c911802705f609bc053802f00a102ce29f836480830104052402787660f5a00fc01f0f6e0d542d584bf00fa033c0138418814b0f6c1eb922305f60ecc08e80a680c708c40314095942227b450286a1145900be38486e70dbe1b8c870402591a213442b6884f023e00bc234802509ea03fc128407d91a204c408f829b02f901be200875f0cf1012618b80f5009101a62b5926080cf29645f7839d152d01960328b1307222fba032c39b1239015e02b923080bb14ac37c842b0b12464a02bc74d0a0100ce330886508da00ca024c25f1255009e14f88128027004c013402980520c5412c90f4806703ac2204001801e000200fc571093e015a004c57d012e073408c9108800b4f3c1eb400180920014375806d001215f42f5805d00de00041fc840b171e145463880690706072c38a8499032e21ac8408d1f04c50006002805d00da1bac00485bf0082019c1a680490afa00cc03e809509a6431400f8001014a1b5436f912700c901f6840807d03fa0a14104409580660124002805d00da0024033834d0129029699284bb1e4902563758729081e0104139828504fe0f649d484af05820b243208a7b012a18549379324812b23ec08f86230dae178c0178117092a11a424b407d929a0d0a033c1311ca50176004805d0082001202ec0671d0a012402e8067014a308c0f791e90cde1e42033c0b300fa0e84024800500da0d3437580090afa1c4c257938d0912025447d806711ea02e46118483113a0e6c1c781d31679019e389806d0012001403e8067012b15f40e58aa3212a153c3f9406780921c4c034807d00ce1c54435883501660014036834d014a3fe4798822d07f2025447d8131023e4ea437580b727f231e43f686e4816f2fdc7b688288167001403686eb001215f41fe8049095e00140048f8b016610a418080d281670e8403e804900d2019c38a80b300d2019c05b8714803f15f400f81ca80fb012403680090afa001409381cb0fce2a8c7778069078e00c484a876f05c6116c28a83f90926111493480a480930024036804908fe3c94720859d092d019612d8622809301b400286eb001201941ec82e70afa031403e870b0092159a03ec06d000a1bac004804100ca006c2be80c51d221c4c03e80cb019a0fcc35186d50ad207b463981cc80fb0f6402086eb0afa0314748828d05f601f41f98499012b1b545fb406580da00240028e91077200c403380bd0e16002403680051d220ee40188067017a01941ed83b900363a4404a909501fe01f4144805281ff15f424c8bf2812b0ee41db857d03961f2447d869b0aca12ec04a40bd800a1bac03680090afa031438d8e91077200c41d08041016602de4388765014a48c443487d310d647a41cd80b717aa071c61940b390d21f4c557899d17a230c47128be880cb01b400480051d220ee42f581ad07a201f424c8065099a12ec143823280cb01b40048065000901f62be8097039a047c84a93810b3e119c85040658dd615f406280338e2617ac31b40318afa049c77781cb0932007e84a801e803b00740f29148803b07740f09176800b32ac03e800507a200744d4828707f500761e887130a9606ac9534005806632ac03e806d001215f438985eb07b62104059872d0cc21994002809b093212546448031003a01b438985eb00ca072c7dc88b300524bf4081854b01fe1c8c2f585e90dca1d0c3a084370981019603680650e2617ac0cb81c50a9602f407fc70b0d36159425d82891d8e2d5205ec7130a961c6c43580bd051240f205ec0b7017a04b205bc84707362c3c4c689a103862672018c09b191249cc7e6859f038a428405b88f8800b19849d486650afa21041ed806507720f240d98713012e073476c88b301ee472c6d7813d270200c407f8b550aa23d94867932504e618dc14c82ad0c0a0bf415f8005086605ba07fc46704a102ce03e8713003a01b400480330afa01f439187330e26152c813405d87821c6c38b86f7041d00ce01980b3014a177402e83a11882308a02ec07d00ba00cc05985dd014a1c6c3c880ed8cde308a059c62d00121994019830107b212bc7c5891e8123048c729403786ba14d429d8c1c806724fc03e803300121984036857d195612bc9c680370dbe1b2c36985df0b9a3d6c0d08717088a21ac2368090806f02cc257806d006e02e6330846d164a03fc0d48c9e8123017405c403780ba01b42be871b10d60ba440d80370e3621ac40d82e900da15f4048839101d903fe2be846d034a13e205cc06d01fe02e458a8b1115f22bec8ce8b0c81ff206c1748037873600da076cb09162a2c0c1058b068173206c174806d07220246611810517be082c5f1408b82ee2c1a019c00900fa00cc0364037871e2cec59e8b4904162cda019c57d11ea1aac1e481b30e2617ac1808ffb0c5a01742a88ff11fbe) (ReplayFast.packedGroup 6 0x44bc38f914281730e3c05840b3814e0e6c4ba40b1801e029a055c0250f2e10ac4cb4095812a289a017c42d005d00c6268803103d2213c14d40a98cca1aea053c97307222632046ca7d0cea29e2043ccd1199219b46664083801e049460e407f8de6048203ac37f01be1f1a035c573082901463178354808f517c1284031834e13648e2402585962774552810b180900562788dae801310dc01582192319001e1bc91dd050e0bfc7c380a7000e12ec93a8074800f0de418082ff000e0a4c0fe828f0d9200247818eef00d50026003837906020bec17f826f24564aac16686c91f0e00542118333051e0fe413d829303fe07f40f983a1011a0594007857d07fa22d43998683093200c4041809721ca073400481070302035c04480af00a20a342a384a70c5e09d4272880d0ea6011c13590510049011e22880b32086075c3d74015800e0de418082ff04de48ac149804703fa0a3c7c381f302ca06cc00783c9003600541468357031a129c95586c90232049c166806b0afa22d43998c71093200b4872807f01ae0c643dd93130e3a1c442a386050b5e02a411b874903ae455c821406b882a18cc2fd90810a8d001e003837900d60a1c83f84bb00ea022404380bf1e16006c0e684230ae216a2035c06b000e0de417f80ab01620a1c059d0890c1609bc83440b1a3e61fbc9d79083255609b413c922b1ece4822055c3d7014f0d5c043818280eb0de425d80a680d7001c04683790b05001e046837902ca06cc17f82fb079201ac05c80ab016601d43b98749017a08040ec81d5016246a493f808904060d5c25d92a5252a001c00a8349245102c60b28379011a02e405980750ee61d241e481b3017a02a42d78201016207540ec876d0f064f949ee80ab00d60bec18080c507c647cc30280150846168c74e855308c618e4a198204818b16bc0358379002a0ccc21185ab097649f48d38fe706920d2c05785cd244e195c923401582c61ef400a819e817b0de48ee40ab817201ac046837905fe063409180bd0156036c06a91f1218e021c051828d090212ec25f91ef23ea0f8c06287eb0ff6118431c863f0d06473a062c43504de472205ec37923ba059403a87730e9206cc1e4875706f245ca05cc37919c102ce06d91dc811b0de404684b7014f33841464079851a01e2025c00f0e4a012c00e800f1175012e0258f0b00d9012e1b083db13f60ecc146804b0762003c0538229097e02ca053c9fb07660bfc00787310cc203140538b9c8097012c4fd83b3001e0a3425b80b39e4a2e72052c6e90e4622d204fc633031d0206040800f180d02061c78cf080fb0e3c680402f805e0742038c52111c101a628b8589098a0522030cab32649016612881cb013d013616a935e8093445c82d816922a1011e02d806120fd00d64f68a2d08562842017d09f2395007600e8633008e00bc2a68040805f011c00e802f009215cc01a404986c24e5a01ac6e90069011e1b0801d0c6606dc09c403581d2005a017c0a5003900a61ce80b2803b0d848d889fb06c200d4387802f04be0ecc00e93b7051a00a48ad80470b8647fc2a64047897e066a014c02f276e00a4020cb8f173900a64fd83b302ba00d412f8361005e040414680fd00d2061c1a3862d07621c3c014860305fe040c17383a1003a14542a686eb0ae602048628733039647ac24c85c11b5615fc02080470ef6251a023c36101722bca020ca4b149e29347d18a48806b00741b08040805f00741b083c90a9e06dc01a81b3005e0ecc02386370c0a1c3c12f8029009210b407f892b062e01c48e5813106860bfc140912480930d848ef8049245a42141ed80db222a0a3492684a702a901260eb81d522ea03f48d6404786c22172017c361005d00d600e81b70a9e0d8401a842d21ce011c1d880410c0a1c3c12f8029245a0d841e48333053e49340a993e30f960364765404786c206dc2a7802f805e21ec31b4035803a06dc2a78361006a010642e8636806b0d843878029005e00d4301924c806b00bc1d9836104be48b484283330cae4f943b691df006a44c40248187028204dc76e804d034500be1b0825f245a1c3c014860507920ccc94188c707a6480c07e91150f7246b4181924c803b0d8400e80411739007e10683410cea1e5a00ec3610e1218bc1b286e70a92034c1d883b3023a00bc5ce82830af6488c068811f003e01f400e4025961e0e3c6a08d491a9e317c6a8401d86c21c241a98317060a18d4317805906ca15242bd9223023e06cc01486e70792009433485a31daa02f400e881d008e28241b8824d03320ad457886070cea19b40848eb8808f421c94891e1121e00e200fc3b306ca15241b08709005218bc04280ef0c060a2c023801e823f0d0c008876a823b09bc9db40d386c2034a05bc1b5232e06d4783910e81671614447409d8b120472020cb8f008202742a640a58c66019204ec0b70139010605980410149047637d8945110a24b201cc03902bd045e2c481158b66314c43340ef8e1200a4123824b01dd042675386251d1100962bd91b11232009433441038bbe06a4068846f0c4503fe0c3877081d708c440b40cb9a5a19d441a8878813b15dc065809c816f1c9404280b680fb0f2c9ab815c803f15ec563872500521bac075826f01fa0d4c6aa801f00fa04c416940d3804e0b1406940f58f1211f2075c2ff11b6)))) (q (q (ReplayFast.packedGroup 6 0x362ef8619261e1102004c635001e00341b28009021200cc006931706ca00245eb805d0cea2f2c2e48025020a2f142159199196a2f1c2bf8028804b003498b836517ae01745e580d917890026006800900ae029a004c00d00ba0094317931706ca00d461b8009182100d61b2862f004a01740198035029600241b2806900c60412034c1650b1201a2031cb8f0a0900d602e800d017e0ea45f0400982ca052c0044033801e03fc019800d00ba0094317836517aa029c0a5869f001310ac2938009230a0bd489e4033801a003c619400d8736003418d863523d1003602e800d07f200cc33a803501fe00343198e950c5e41341499223002100d64898833106a4be442a9188806700cc006805d004a18bc98b8365209a00d407f806300de39dc0ad8a2080df0d9498b862f004a00cc006904d006a03fc031805d00de284429c92a680df10ac28f929880c702040588dfb0296148c8ba82f5226100d691f80630c5e00348268025262e0d9407f913105ea4a640a7803480c703fc98b8bc320e900ce1b293171855003602e843f0daa4c5c1b2800d006632a40318cc3190e01bc65c8a7b0d42326a037c06f191e1a846498c9a80c7003498b8365006632a4355805d087e1b5431786130856018c28f8519197229ec64d4063a5323b9c0ab8087255d00ce319800d06ca2c841b2805d001a018c019807d18f62e3c062407d811a0172031c0d3194203646598b8f19e500ce02e842b0cea003421f86ef06ca10bc0318cb50806163c591849d163d003602e807d0c66003404a80d9037201f4006805d087e1b5404a80d90d560c6c98b8083240e0e74019858508ba12742bd8ad0812b0204046c589240d01f698b807d0c660034355831b011a147c953408d80ba10fc36a93171cfa020c0198c931c3a100494640838a56040a006c62f247e003404180fb1dce4a9c844844d2525020e3198307220a020418d805d087e1b545c78a7b14b63a5418d84c5073a0b1c7358a3e801b48fc02e831b262e19d40068dfb171e217a006c025087e1b54317836501f610dc218802b003244bc066800d1ec50176007862f1909009621f86d70c5e041c19580251909015e1bb843e804b18d4012805d087e1b5c083832b0daa4c5c0199015025500ce60d8e3b0c6638dc71880eb1701009602e843f0dae041c19586350c660094019809f180a1a7c47e80d5181100ce21f86d706561b543179317085600cc71088fd08f604142d1889d209a147c96d4033885630a46128c1f0cea03642e48cb5233204142bf8c13005315d42de40258c6618d402e8029020e10fc36986d50c5e4c5c1838025011a1fcc0418095013a396c72680570b92396431280331c7d027606c809d1caa392401985c90c4a38f204acdd30d3e3a5418f80ca811b00943198029087e041c36a862f262e0d9407f812911fa11ec82691eb0432023421585a325324a6c2938a08811b168c058824d1e9100963198635087e1b5c083832b0daa4c5c5c780f31da24434106802513360304217834080d3148c074405d89ba01a4088805d0c5e4c5c31980ff012901a602e843f0dae041c1959317186e18cc04f86a118890176055806900ba2e3c21f86d7020e0cac1b286350c66038408680a7032a0644751808c81c3298c52a8a5d080610ba055c069098a01745c784dd005210fc36b810706561bbc3179317060e044c08886350c6644344b4801f015617249cd406980ba2e3c21f86d7020e0cac095405d887e1b5c083832b00ba038431a8633186602040348c2e81c3017408886350c66020407f8a0b141a01a6201817a80bb01a4070811101fe137405886350c662874158805c81c300a421f86d7020e0cac1b281050a2e162407080a7029603a611a92ac81c3041c0748a3301c10236a2f8daa80d3131421f86d7020e0cac33a808d020a145c0348589014e1ce4074c1430321023608880ff0c6602c435080d9143500a6080863506ca03bc0858029022629c4317808d022a10fc36b81070656045c31980e8822f1bbc5368063147100a6077802902160d940fd40ef822a00a431a810106ca2e3c0778c91192e020c06c8c7481df2e3c31a80ff022a042c0808365022226ac07789ac822b00a4085862f06ca325408880ff136100a60858107087e1b543178365202a00a41ce8a78805310fc36a810706ca23f47109015021618d408086ef220a33dc33a80292689042e31a8101087e1b5c083832b0dde1b54317931706ca2f445ea86750216388447e889d2689042e1b2843f0dae041c1958bc906ca18bc21f86d706562f445e58bc50d4204263198bce8207100c9474101a62e10fc36b810706560d945eb81f7262e10fc36b810706560d945eb86d5202a03fc3d48c9a81ff0d9440a923f032503be088810706ca03bc4d988150742186c0c840ef8b12145c08a40e9979e044c53b40db850a0a3a020c04101d23be406d40e981de149428d80e9065a03fc0218a5a81df03a40778ac301fe010c3068c1a81ff0e645d340ef8a620202074c6c701b5037e337929281b7003c06d85210209036e00781050a6e0202020cf050a2a003c020404d85ae013206cc51f022d035e56380008167003c05940bf817e1642058c9bb016103064cd84010806030455b810b182503562c7920680e31bd403840d38636190a062c39d14d902fe33a9342817b) (ReplayFast.packedGroup 6 0xccc1e48b1500ea2c34387825f24560094587804b0bbe041435686b30cd619ec311825508424f8c00b87cb0a6e0bcc06e803c800701dc000800b00620e6c0018033001e012c0768b0e80670e6c0ce4003873606740018034801b002400b87310e5201a46988033005e0032015c57706f615342e240218dba1c944798fc0801b01bc38f80210b8215ac2ba872b0e623c942a2871d0a7e005400782f7075a04ec00682a70c4e10c403f80cf225e0534102896c801b0bdc1d6802b086e0034315803a805704ec00e802b035e44bc0609291251615548d2403b827644bc1a0896d0182037c106402180a201ba00ac06b002e0084049863300d6151438f8021002a01842dd80170a7e1454007803b225e00bc060909c807700bc09d402180d614fc00a86330829005603580610b3614fc2a28e410e0a003c212801501760134027813b008e0fe4010801100aa4c743338053052a00eca5780b70e3e3dec041895a80ab011c391805a808f013c00a806b0a7e01842dd859b002e151472080472632126ca2f8054808f02ec00b87050cc200ec02383ad298200641a1806e808f003c09d8017008e016400c932500dd013e035853f00c216ec00b8545001e013c017809280ab0eb4037404f80d601842dd8545001e010403d401580d614fc21280610b76166c2ce85451c821c14007872301a201b404d808f00823cec23283e7002a07240438ed5015e1764027401580aa00542ec8062811f026c1288097129a22cc330932080c318cc035853f012a01845f5841480c3003c3918705122a023c030837b002e02641ed4095801e3c9427f4061897a0182047c7050ac6003c1da89a48107003c0358545014e1454720801d012a032440687511efa020a035c06b013e023c04e409f85124c5a04ecec7002d026614380da812b14fc628409380de023e31780e48117005c00c809900dd01ae319806a810f07240ba80af1c420a52041c39713a101ae768806b0b89004e0098b4680c3004c030407f80261f5a03dc013018d01c600991cc80c7004c07c405f8026420202ec0130449016e0098ee880af004c399404f80261b92022cc230bba39bc642403780262a0c0c5403380260104840402d851e005a012c3c110e21d947b9401d801e018a009cfed0512007400980171dda112c80940139dda004c00ec025003a1cb417b86ba8027005c009802d0dd21bac20a90088027005c0099009005b11248094013a0261ba437582950e5a1cbc0098037004a007402280a91f0a013c69c901d005a0f7425480571f3a00cc0b2816d295e3d3a02bc02d0dd21bb48d940339f0a00747ed92530902016c01286ab243600cc3b687751ffe1e0c3e782e308c20af431c82a11f95013e7c2801d1fb600dc37486eb07ce24d402a87a11e1a039c7968f9d06ae05cc0df81e31ffd011637580a1204d00f601a80ad08a500de01b90270e5e1b9c37585c10a8d00de39785150b7a27d2012c0171dda00f401b801d0dd21b9c9298fb3008a48f481386370c0a3fb413f80251f3a3d3c91c93e50eda09940b68f84808b0114809844b204e013c13f8fec809f1ba437386370c0a00dc7d9801d24a600f43758f9d24724f943b6826502ca1532022c6e90dd6105401b8fb3007a1cbc39683e50fba1e842508f0d1f3a18140e0403d803a3f6a01bc2731fd9009637386eb030a1532011c449002d00761428fec8037003c00e4017801e190a005c095001e002c0528b9c8017002c04a86e90116003c3918017158e006c32f85d902e2208402f821d01262d8200dcac70036008c04a801700161ba40458723006e15cc03688c3009e015c10e8024806f008c389806d006e023a011c00f173a008c01bc095002e09ec42040238016025400b823b048600dc1da9273004a08b43188022804b1ba400787231d2215ec41486010bf2116c07c90b48047003c011871b10d621c443987650f0200940418a72804b1f44012830716dd00de04a8277002d008e01b838f0089002e03680950046005c00586310e16022c0b08577009e00f404e8cc51e4a1d0c1ec4023812a03c4005c00f173a025405280170016022c01191690e8209da005c06d012a01fc043870d0e16022c00780a516de3214082891100162c3c08d805d07222f8403d8be280bb2c1c582845900e1002e02e838f060e0e6c263800b168501fe385800f00fe321204ec1cd1ea20742045c08b012b003c5638001091d001e0038840811b003c247408b8dd2022c48c806c8117199c2fe80168103003c0408c3080eb1cd403a88710eca39ba043c6631d2201b2041cdb7020902061c78d2280eb003c1e087170dea0d9a019c03300e901f67bd818d009101be38f828e80d314fc0044063811601761cd813280af1ca42bb86d50dc603d402b815103f1015e26a8577171e13a405a4049817202ca020c4991e2e074407b8014806b010438d4033801e084a018c00f006200d46114031809201b4019800106b2041401883c110e61e04438875310d61e3c41a839b0722046c0878bda8063003c41d803300020e6c0248359020a00c41c88be30b0a0d6437887d917b500c60198001073601241ac8579006a4474731803114e640145874049801e01241cd8105072224443498be0809300d40078c22806b035c019c00f17b100a609a8048804b0e3c1908911022202ca004c37b0011)) (q (ReplayFast.packedGroup 5 0x5c07180a31e06006431780288003005c000800707ae00140f5857d039a00341ed826f001100362be8035002a125400e4009802e00242be83d7000a2a8c0c481eb039a18bc0668431077200840088007001a124c24a801f00ae009449d82070c16094a006c3d7000a07ac003800c800b005c00986330c5e0f6c0488003000a1c140728031050e00b200dc1db0071004e00b800707ae0f6c16a8085286602442be8709004e09ec137828702b207f426480130036011c78b84950019006e0618045006600f46a6401387b609bc13d802707ae0b543e4808900f100467fd800b802e0006001800900021522001c00300862e72001c01700121c7c2bd85432446000c216811f050e0d0c3d6800b212a50e2001c01700360024008871f0c5e1c740018043005a004c21b401b802e002438f80030a860d3400d401fa14a4b4c01192d88007005c008857b0012150c36d845b2446000a008c0170af600242a1801f09921c7c911801103f9007e00b862f00121c7438f87290af613c40e784e70086150c911801b002200ac00f81d1008201ca015c01700121ca42bd85fb0e3a139c01b401f803e0aaa014c43700590096040858f122d007e02e828a802b00ec02b400d80964a7a001c7ad03f90006007800100d200541bd800f000615dc785802f07b60f5c0fe801b0811000e034800f0276000c00485150179000e006802900060dec31780150042003c1a087970df221741ed83d7003e083417383a117e9000e006800280431514004400d8aee170401281070aee072c0cb802903da001c010800d00560f5a010c0071e160d841ed828d096e006c3688263053a5054010400d820e15dc0e59481020e017c00b8007001e0e0c1bd80092446003421680a31e06022a014c10700d200a40018573070616fc21681cb01fa01f2014c5730b820de4014836123a500a6083837900920a240144003801e000a025d2a90aaa46aa023c5532701007627c801c808b119c00e403d89ae007201dc571003900d6393801c8063003c39180710835009631a8017801e0002005d2e107b1000600080648007019c000c07700020234005803510e21d943188629001e0112000c00300ee0c049db80008007000c00b800f23d1005e0018017004a00ec5a1402580ee002c001803510e21d9435680250cde00c201dc38f004900ce256801c802f009400b80770016000c03a8031871e2d2200bc03510e21d94356866b00061acc1618025153601dc000804b06c2000c01a88710ea60ccc1e4870f04be177c915862304aa108400b93e30f960bcc06e84530a6e14945c8402580ee00041b0800f0016000c01a88710eca) (q (ReplayFast.packedGroup 1 0xdec0078b9d07b609ec1ed8287002e18cc005800702ca00041ed80050366000c1e484152106002486f91d7252200fc92d4009a1064aa400d91dc800b) (ReplayFast.packedGroup 0 0x789a5002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35293 : (runProg 6 (evenMask 217) (s35293,get4 s35293 0) p35293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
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
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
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
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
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
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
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
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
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
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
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
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h80 h84 h86 h93 h100 h104 h107 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s35293 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R (R Z6584 u40 40) u104 104),(R u1 Z4 1)⟩,⟨Z779,Z4865,Z7516,Z779⟩,⟨Z1724,Z5351,Z1724,Z1724⟩,⟨Z2605,(R Z5697 u100 100),Z2605,Z2605⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,(R Z6842 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4965,(R (R (R Z7736 u28 28) u40 40) u104 104),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1924,(R Z5450 u100 100),Z1924,Z1924⟩,⟨Z2839,(R Z5808 u107 107),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z428 65),(R Z4421 u100 100),(R Z7038 u80 80),(R u65 Z428 65)⟩,⟨(R u84 Z1226 84),(R Z5197 u86 86),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2196,(R (R Z5531 u93 93) u100 100),Z2196,Z2196⟩,⟨(R u57 Z3033 57),Z6052,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z576,(R Z4778 u86 86),Z7272,Z576⟩,⟨Z1443,(R (R Z5268 u86 86) u107 107),Z1443,Z1443⟩,⟨Z2402,(R Z5617 u107 107),Z2402,Z2402⟩,⟨Z3382,(R Z6326 u80 80),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3739,Z6662,(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z4888,(R (R Z7558 u40 40) u104 104),(R u65 Z849 65)⟩,⟨Z1765,Z5377,Z1765,Z1765⟩,⟨Z2658,Z5731,Z2658,Z2658⟩⟩,⟨⟨Z295,Z4028,Z6871,Z295⟩,⟨(R Z1072 u86 86),Z4990,(R Z7755 u28 28),(R Z1072 u86 86)⟩,⟨(R Z1974 u104 104),(R Z5475 u107 107),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2873,Z5831,Z2873,Z2873⟩⟩,⟨⟨Z476,Z4524,Z7101,Z476⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5213 u86 86) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2248,(R (R Z5553 u93 93) u107 107),Z2248,Z2248⟩,⟨(R Z3120 u128 128),Z6124,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z623,Z4796,Z7347,Z623⟩,⟨Z1553,(R Z5291 u86 86),Z1553,Z1553⟩,⟨Z2443,Z5637,Z2443,Z2443⟩,⟨Z3445,Z6386,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3787,Z6751,(R u1 Z43 1)⟩,⟨(R u84 Z905 84),(R Z4927 u86 86),(R (R Z7624 u40 40) u104 104),(R u84 Z905 84)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5401,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2738,Z5770,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4199 u86 86) u93 93),Z6928,(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),Z5011,Z7783,(R u7 Z1137 7)⟩,⟨(R Z2024 u104 104),Z5497,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z2945 57),Z5858,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z492,Z4650,Z7162,Z492⟩,⟨Z1368,(R (R Z5230 u86 86) u93 93),Z1368,Z1368⟩,⟨Z2281,(R Z5573 u93 93),Z2281,Z2281⟩,⟨Z3255,(R Z6196 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u30 Z664 30),(R Z4820 u93 93),(R (R (R Z7406 u40 40) u80 80) u104 104),(R u30 Z664 30)⟩,⟨(R Z1602 u93 93),(R Z5313 u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z5661 u100 100),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3521,(R Z6456 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3837,Z6798,(R u7 (R u1 Z101 1) 7)⟩,⟨Z969,Z4948,(R Z7691 u28 28),Z969⟩,⟨Z1894,(R Z5431 u100 100),Z1894,Z1894⟩,⟨(R u126 Z2806 126),(R Z5790 u107 107),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4259 u93 93),(R Z6994 u28 28),(R u71 Z361 71)⟩,⟨(R u71 Z1174 71),Z5036,(R (R Z7845 u40 40) u104 104),(R u71 Z1174 71)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5515 u93 93),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z5984,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4739 u100 100),(R (R Z7222 u40 40) u104 104),(R Z544 u107 107)⟩,⟨(R u84 Z1425 84),(R (R Z5247 u86 86) u100 100),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2336,(R Z5592 u100 100),Z2336,Z2336⟩,⟨Z3327,(R Z6256 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z720 7),(R Z4841 u100 100),(R (R Z7450 u28 28) u80 80),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R (R Z5331 u93 93) u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2547 121),(R (R Z5678 u100 100) u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3610,Z6524,Z3610,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3708,(R (R Z6610 u40 40) u104 104),(R u1 Z13 1)⟩,⟨Z783,(R Z4869 u107 107),(R (R (R Z7526 u28 28) u40 40) u104 104),Z783⟩,⟨Z1734,(R Z5355 u100 100),Z1734,Z1734⟩,⟨Z2629,(R Z5702 u100 100),Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3895,(R Z6847 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z4970 u93 93) u107 107),(R Z7741 u28 28),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5455 u107 107),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2852,(R Z5813 u107 107),Z2852,Z2852⟩⟩,⟨⟨Z444,Z4427,Z7049,Z444⟩,⟨(R u57 Z1242 57),(R Z5201 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z5535 u93 93),Z2207,Z2207⟩,⟨(R u121 Z3048 121),Z6068,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z587,(R Z4782 u86 86),Z7280,Z587⟩,⟨Z1461,(R Z5273 u86 86),Z1461,Z1461⟩,⟨Z2407,(R Z5621 u107 107),Z2407,Z2407⟩,⟨Z3388,(R Z6340 u80 80),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3759,(R (R Z6676 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R u65 Z856 65),Z4894,(R Z7591 u28 28),(R u65 Z856 65)⟩,⟨Z1771,Z5381,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2696 84) 116),Z5743,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4040,Z6878,(R u7 Z304 7)⟩,⟨Z1077,(R Z4995 u100 100),(R (R (R Z7760 u28 28) u40 40) u104 104),Z1077⟩,⟨(R u7 Z1990 7),(R Z5480 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2877,Z5835,Z2877,Z2877⟩⟩,⟨⟨Z480,(R Z4554 u107 107),(R (R Z7123 u40 40) u104 104),Z480⟩,⟨(R Z1336 u94 94),(R Z5217 u86 86),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2252,(R (R Z5558 u93 93) u107 107),Z2252,Z2252⟩,⟨(R u126 Z3197 126),Z6144,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4801 u100 100),(R Z7356 u28 28),(R Z646 u93 93)⟩,⟨Z1566,(R Z5297 u86 86),Z1566,Z1566⟩,⟨Z2451,Z5643,Z2451,Z2451⟩,⟨Z3470,Z6408,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3805,(R (R Z6759 u40 40) u104 104),(R u65 Z64 65)⟩,⟨Z917,(R Z4933 u86 86),(R Z7646 u28 28),Z917⟩,⟨Z1822,Z5417,Z1822,Z1822⟩,⟨Z2746,Z5776,Z2746,Z2746⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4218 u86 86) u107 107),(R Z6942 u80 80),(R u71 Z329 71)⟩,⟨(R u7 Z1145 7),Z5016,Z7793,(R u7 Z1145 7)⟩,⟨(R u57 Z2091 57),Z5502,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2949 121),Z5868,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z499,Z4668,(R Z7178 u28 28),Z499⟩,⟨Z1384,(R (R Z5234 u86 86) u93 93),Z1384,Z1384⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z5577 u93 93),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨(R Z3259 u128 128),Z6208,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4825 u93 93),(R (R (R Z7418 u40 40) u80 80) u104 104),(R (R Z699 u80 80) u94 94)⟩,⟨Z1606,Z5317,Z1606,Z1606⟩,⟨(R u57 Z2509 57),(R Z5666 u100 100),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3546,Z6472,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3858,(R Z6808 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z4952 u93 93),Z7699,(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1902,Z5437,Z1902,Z1902⟩,⟨(R Z2821 u86 86),(R Z5794 u107 107),(R Z2821 u86 86),(R Z2821 u86 86)⟩⟩,⟨⟨Z387,Z4306,(R Z6998 u28 28),Z387⟩,⟨Z1184,Z5044,Z1184,Z1184⟩,⟨Z2166,(R Z5519 u93 93),Z2166,Z2166⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6004,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z548,Z4745,(R (R Z7243 u40 40) u104 104),Z548⟩,⟨(R u84 Z1429 84),(R (R Z5251 u86 86) u100 100),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2346,(R Z5596 u100 100),Z2346,Z2346⟩,⟨Z3339,Z6272,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z742 71),(R Z4846 u100 100),(R (R (R Z7463 u40 40) u80 80) u104 104),(R u71 Z742 71)⟩,⟨(R u65 Z1694 65),(R Z5335 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2556,(R Z5683 u100 100),Z2556,Z2556⟩,⟨Z3642,(R Z6544 u28 28),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,Z6632,(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z4875 u107 107),Z7533,(R u1 Z817 1)⟩,⟨Z1756,(R Z5362 u100 100),Z1756,Z1756⟩,⟨(R Z2637 u52 52),(R Z5707 u100 100),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z267,Z3975,(R (R Z6851 u40 40) u104 104),Z267⟩,⟨Z1032,(R Z4974 u93 93),(R Z7745 u28 28),Z1032⟩,⟨Z1956,(R Z5464 u107 107),Z1956,Z1956⟩,⟨Z2862,Z5818,Z2862,Z2862⟩⟩,⟨⟨Z456,(R Z4474 u100 100),Z7064,Z456⟩,⟨(R u121 Z1270 121),(R Z5205 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,(R (R Z5542 u93 93) u107 107),Z2213,Z2213⟩,⟨(R Z3069 u107 107),Z6086,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4787 u100 100),Z7287,(R Z595 u80 80)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5278 u86 86) u107 107),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2415,Z5626,Z2415,Z2415⟩,⟨Z3422,Z6360,Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z35,Z3763,Z6725,Z35⟩,⟨Z882,Z4901,Z7599,Z882⟩,⟨Z1782,(R Z5385 u107 107),Z1782,Z1782⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z5755 u107 107),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4056 u86 86),(R (R Z6896 u40 40) u104 104),(R u7 Z315 7)⟩,⟨Z1082,(R Z4999 u100 100),(R Z7767 u28 28),Z1082⟩,⟨(R u7 Z1996 7),Z5487,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2901 u40 40) u52 52) u54 54),Z5842,(R (R (R Z2901 u40 40) u52 52) u54 54),(R (R (R Z2901 u40 40) u52 52) u54 54)⟩⟩,⟨⟨Z484,(R Z4590 u107 107),(R Z7133 u28 28),Z484⟩,⟨(R Z1340 u94 94),(R (R Z5222 u86 86) u93 93),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2256,(R Z5563 u93 93),Z2256,Z2256⟩,⟨(R u126 Z3207 126),Z6160,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4808,Z7364,(R Z651 u93 93)⟩,⟨Z1584,(R Z5303 u86 86),Z1584,Z1584⟩,⟨Z2461,(R Z5653 u100 100),Z2461,Z2461⟩,⟨Z3491,Z6428,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3823,Z6773,(R u65 Z68 65)⟩,⟨(R Z940 u20 20),(R Z4938 u93 93),(R Z7651 u28 28),(R Z940 u20 20)⟩,⟨(R Z1842 u52 52),(R (R Z5422 u93 93) u107 107),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2761,Z5780,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z333 71),(R Z4235 u86 86),Z6965,(R u71 Z333 71)⟩,⟨(R u71 Z1158 71),(R Z5021 u107 107),(R (R Z7808 u40 40) u104 104),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z5507,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2954 121),Z5872,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z514,Z4695,(R (R (R Z7197 u40 40) u80 80) u104 104),Z514⟩,⟨Z1390,(R (R Z5238 u86 86) u107 107),Z1390,Z1390⟩,⟨(R Z2294 u100 100),(R Z5583 u93 93),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3317,(R (R Z6216 u40 40) u104 104),Z3317,Z3317⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z4832,(R Z7438 u80 80),(R (R Z704 u80 80) u94 94)⟩,⟨Z1637,Z5322,Z1637,Z1637⟩,⟨(R u57 Z2518 57),(R Z5670 u100 100),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,Z6492,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3862,Z6823,(R Z162 u20 20)⟩,⟨(R u84 Z1004 84),(R Z4957 u107 107),Z7708,(R u84 Z1004 84)⟩,⟨Z1909,Z5441,Z1909,Z1909⟩,⟨Z2828,(R Z5798 u107 107),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z401 1),(R Z4390 u93 93),Z7005,(R u1 Z401 1)⟩,⟨Z1202,Z5053,Z1202,Z1202⟩,⟨Z2177,(R (R (R Z5523 u93 93) u100 100) u107 107),Z2177,Z2177⟩,⟨(R u57 Z3019 57),Z6014,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z555,Z4750,(R Z7251 u28 28),Z555⟩,⟨Z1433,(R (R Z5255 u86 86) u100 100),Z1433,Z1433⟩,⟨(R u126 Z2384 126),Z5605,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3353,Z6292,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z749 71),Z4856,(R (R (R Z7474 u40 40) u80 80) u104 104),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),(R Z5339 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5687 u100 100),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3653,(R Z6554 u28 28),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3733,Z6644,(R u65 Z23 65)⟩,⟨(R u65 Z840 65),Z4882,Z7546,(R u65 Z840 65)⟩,⟨(R Z1761 u100 100),Z5372,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2645 116),(R Z5718 u107 107),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z271,(R Z4014 u107 107),(R (R Z6864 u40 40) u104 104),Z271⟩,⟨Z1047,(R Z4978 u93 93),(R Z7750 u28 28),Z1047⟩,⟨Z1969,Z5471,Z1969,Z1969⟩,⟨Z2866,Z5822,Z2866,Z2866⟩⟩,⟨⟨Z467,(R Z4494 u100 100),(R Z7078 u80 80),Z467⟩,⟨(R Z1282 u93 93),(R Z5209 u86 86),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2244,(R Z5548 u93 93),Z2244,Z2244⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6108,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z609,Z4792,(R Z7303 u80 80),Z609⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5283 u86 86) u107 107),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2431,Z5632,Z2431,Z2431⟩,⟨Z3434,Z6376,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3780,Z6742,(R u1 Z39 1)⟩,⟨(R u84 Z892 84),(R Z4922 u86 86),(R (R Z7613 u40 40) u104 104),(R u84 Z892 84)⟩,⟨Z1791,Z5390,Z1791,Z1791⟩,⟨Z2719,(R Z5759 u107 107),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z320 71),(R Z4191 u86 86),Z6913,(R u71 Z320 71)⟩,⟨(R u30 Z1093 30),(R Z5003 u107 107),Z7776,(R u30 Z1093 30)⟩,⟨(R u71 Z2019 71),Z5493,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u116 Z2917 116),Z5849,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z488,Z4624,(R (R Z7147 u40 40) u104 104),Z488⟩,⟨Z1359,(R (R (R Z5226 u86 86) u93 93) u107 107),Z1359,Z1359⟩,⟨Z2260,(R Z5568 u93 93),Z2260,Z2260⟩,⟨(R (R Z3232 u61 61) u64 64),Z6180,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4813 u93 93),(R (R Z7389 u40 40) u104 104),(R u30 Z655 30)⟩,⟨Z1589,(R Z5308 u86 86),Z1589,Z1589⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z5657 u100 100),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3503,Z6436,Z3503,Z3503⟩⟩⟩,⟨⟨⟨Z88,Z3829,(R Z6787 u80 80),Z88⟩,⟨(R u84 Z945 84),(R Z4943 u107 107),Z7667,(R u84 Z945 84)⟩,⟨Z1879,(R Z5427 u93 93),Z1879,Z1879⟩,⟨Z2770,Z5785,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z337 7),(R Z4248 u86 86),Z6986,(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5026 u107 107),(R (R Z7824 u40 40) u104 104),(R u71 Z1167 71)⟩,⟨(R u121 Z2128 121),(R Z5511 u93 93),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2958 121),Z5968,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z522,Z4732,Z7209,Z522⟩,⟨Z1421,(R Z5243 u86 86),Z1421,Z1421⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5588 u100 100),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3321,Z6240,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z713 7),Z4837,(R (R Z7446 u28 28) u80 80),(R u7 Z713 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5327 u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2538 121),(R (R Z5674 u100 100) u107 107),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3579,Z6512,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3868,Z6835,(R u84 Z184 84)⟩,⟨(R u84 Z1008 84),Z4961,(R (R Z7718 u40 40) u104 104),(R u84 Z1008 84)⟩,⟨Z1920,(R Z5446 u100 100),Z1920,Z1920⟩,⟨Z2833,(R Z5804 u107 107),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z421 65),(R Z4405 u93 93),(R (R Z7028 u40 40) u104 104),(R u65 Z421 65)⟩,⟨(R Z1207 u20 20),(R Z5193 u86 86),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2186,(R (R Z5527 u93 93) u100 100),Z2186,Z2186⟩,⟨(R u57 Z3029 57),Z6036,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4772 u86 86) u100 100),(R Z7256 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1437 84),(R (R Z5259 u86 86) u107 107),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2391 126),Z5612,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3372,(R Z6308 u80 80),Z3372,Z3372⟩⟩,⟨⟨Z771,Z4861,Z7495,Z771⟩,⟨Z1712,Z5344,Z1712,Z1712⟩,⟨Z2593,(R Z5691 u100 100),Z2593,Z2593⟩,⟨Z3661,Z6572,Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3674,Z6588,(R u1 Z5 1)⟩,⟨Z780,Z4866,(R (R Z7517 u40 40) u104 104),Z780⟩,⟨Z1726,(R Z5352 u100 100),Z1726,Z1726⟩,⟨Z2611,(R Z5698 u100 100),Z2611,Z2611⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,(R (R (R Z6843 u28 28) u40 40) u104 104),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1013 84),(R Z4966 u93 93),(R Z7737 u28 28),(R u84 Z1013 84)⟩,⟨Z1931,(R Z5451 u100 100),Z1931,Z1931⟩,⟨Z2840,(R Z5810 u107 107),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z430 65),(R Z4422 u100 100),(R Z7043 u28 28),(R u65 Z430 65)⟩,⟨(R Z1232 u86 86),(R Z5198 u86 86),(R Z1232 u86 86),(R Z1232 u86 86)⟩,⟨Z2198,(R Z5532 u93 93),Z2198,Z2198⟩,⟨(R u57 Z3034 57),Z6056,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z580,(R Z4779 u86 86),(R (R Z7273 u40 40) u104 104),Z580⟩,⟨(R u30 Z1449 30),(R Z5270 u86 86),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2403,(R Z5618 u107 107),Z2403,Z2403⟩,⟨Z3384,(R Z6328 u80 80),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3754,Z6664,(R u65 Z28 65)⟩,⟨(R u65 Z851 65),Z4889,Z7572,(R u65 Z851 65)⟩,⟨Z1767,Z5378,Z1767,Z1767⟩,⟨Z2665,Z5736,Z2665,Z2665⟩⟩,⟨⟨(R Z296 u86 86),Z4030,(R (R Z6874 u40 40) u104 104),(R Z296 u86 86)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z4991 u100 100),(R Z7756 u28 28),(R (R Z1073 u86 86) u93 93)⟩,⟨Z1975,(R Z5476 u107 107),Z1975,Z1975⟩,⟨Z2874,Z5832,Z2874,Z2874⟩⟩,⟨⟨Z477,Z4528,(R (R Z7102 u40 40) u104 104),Z477⟩,⟨Z1317,(R Z5214 u86 86),Z1317,Z1317⟩,⟨Z2249,(R (R Z5554 u93 93) u107 107),Z2249,Z2249⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6128,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z625,Z4798,(R Z7353 u28 28),Z625⟩,⟨Z1554,(R Z5292 u86 86),Z1554,Z1554⟩,⟨(R Z2448 u107 107),Z5638,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3446,Z6392,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3789,(R Z6754 u28 28),(R u1 Z45 1)⟩,⟨(R u84 Z906 84),(R (R Z4928 u86 86) u107 107),Z7637,(R u84 Z906 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5402,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z5771,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4200 u86 86) u93 93),(R (R Z6936 u28 28) u80 80),(R u71 Z326 71)⟩,⟨(R u7 Z1139 7),(R Z5012 u107 107),(R (R Z7787 u40 40) u104 104),(R u7 Z1139 7)⟩,⟨Z2083,Z5498,Z2083,Z2083⟩,⟨(R u57 Z2946 57),Z5861,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z493,Z4654,(R (R Z7163 u40 40) u104 104),Z493⟩,⟨Z1372,(R (R Z5231 u86 86) u93 93),Z1372,Z1372⟩,⟨Z2284,(R Z5574 u93 93),Z2284,Z2284⟩,⟨Z3256,Z6200,Z3256,Z3256⟩⟩,⟨⟨(R u30 Z666 30),(R Z4822 u93 93),(R (R Z7413 u28 28) u80 80),(R u30 Z666 30)⟩,⟨(R Z1603 u93 93),Z5314,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z5663 u100 100) u107 107),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3522,Z6460,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3839,Z6800,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z997 84),Z4949,(R (R (R Z7692 u28 28) u40 40) u104 104),(R u84 Z997 84)⟩,⟨Z1897,Z5433,Z1897,Z1897⟩,⟨(R u126 Z2809 126),(R Z5791 u107 107),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4260 u93 93),(R Z6995 u28 28),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z5037,(R (R Z7847 u40 40) u104 104),(R u71 Z1175 71)⟩,⟨(R Z2160 u58 58),(R Z5516 u93 93),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2963 121),Z5988,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4741,(R Z7228 u28 28),(R Z545 u107 107)⟩,⟨Z1426,(R (R Z5248 u86 86) u100 100),Z1426,Z1426⟩,⟨Z2342,(R Z5593 u100 100),Z2342,Z2342⟩,⟨Z3333,Z6260,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z722 7),(R Z4842 u100 100),(R (R Z7452 u28 28) u80 80),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z5332 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2548 121),(R (R Z5679 u100 100) u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3611,Z6532,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,(R (R Z6612 u40 40) u104 104),(R u1 Z15 1)⟩,⟨Z784,(R Z4870 u107 107),(R Z7527 u28 28),Z784⟩,⟨Z1743,(R Z5356 u100 100),Z1743,Z1743⟩,⟨Z2632,(R Z5703 u100 100),Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3899,Z6848,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1017 84),(R Z4971 u93 93),(R Z7742 u28 28),(R u84 Z1017 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5457,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2853,(R Z5815 u107 107),Z2853,Z2853⟩⟩,⟨⟨Z452,Z4437,(R Z7058 u28 28),Z452⟩,⟨(R u57 Z1248 57),(R Z5202 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2209,(R Z5538 u93 93),Z2209,Z2209⟩,⟨(R u121 Z3055 121),Z6080,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z588,(R Z4783 u86 86),Z7282,Z588⟩,⟨(R Z1473 u61 61),(R Z5275 u86 86),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2408,(R Z5622 u107 107),Z2408,Z2408⟩,⟨Z3412,(R Z6348 u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3760,(R (R Z6680 u40 40) u104 104),(R u65 Z32 65)⟩,⟨Z859,Z4895,(R (R (R Z7592 u28 28) u40 40) u104 104),Z859⟩,⟨Z1773,(R Z5382 u107 107),Z1773,Z1773⟩,⟨(R u116 Z2697 116),Z5748,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u7 Z306 7),Z4042,Z6884,(R u7 Z306 7)⟩,⟨(R u30 Z1078 30),(R Z4996 u100 100),(R (R (R Z7762 u28 28) u40 40) u104 104),(R u30 Z1078 30)⟩,⟨(R u7 Z1992 7),Z5481,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2878,Z5836,Z2878,Z2878⟩⟩,⟨⟨Z481,Z4562,(R Z7128 u28 28),Z481⟩,⟨(R Z1337 u94 94),(R Z5218 u86 86),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2253,(R Z5559 u93 93),Z2253,Z2253⟩,⟨(R u126 Z3198 126),Z6148,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z647,(R Z4804 u107 107),(R (R (R Z7357 u28 28) u40 40) u104 104),Z647⟩,⟨Z1574,(R Z5298 u86 86),Z1574,Z1574⟩,⟨(R Z2452 u107 107),Z5646,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3471,(R Z6412 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3806,Z6760,(R u65 Z65 65)⟩,⟨Z928,(R Z4934 u86 86),(R (R (R Z7647 u28 28) u40 40) u104 104),Z928⟩,⟨Z1827,(R Z5418 u93 93),Z1827,Z1827⟩,⟨Z2748,Z5777,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4220 u86 86) u107 107),Z6953,(R u71 Z330 71)⟩,⟨(R u7 Z1146 7),Z5017,Z7795,(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),Z5504,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2951 121),Z5869,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z503,Z4672,Z7182,Z503⟩,⟨Z1386,(R (R Z5235 u86 86) u100 100),Z1386,Z1386⟩,⟨(R Z2291 u107 107),(R Z5578 u93 93),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨(R Z3260 u128 128),Z6210,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4826 u100 100),(R Z7427 u80 80),(R (R Z701 u80 80) u94 94)⟩,⟨(R u30 Z1609 30),(R Z5318 u107 107),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u57 Z2512 57),(R Z5667 u100 100),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3547,(R (R Z6474 u40 40) u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z141,Z3859,Z6812,Z141⟩,⟨(R u84 Z1001 84),Z4953,Z7701,(R u84 Z1001 84)⟩,⟨Z1903,Z5438,Z1903,Z1903⟩,⟨Z2825,(R Z5795 u107 107),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),Z4364,(R Z7000 u28 28),(R u1 Z389 1)⟩,⟨Z1196,Z5046,Z1196,Z1196⟩,⟨Z2171,(R Z5520 u93 93),Z2171,Z2171⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6008,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z550,Z4746,(R Z7248 u28 28),Z550⟩,⟨Z1430,(R (R Z5252 u86 86) u100 100),Z1430,Z1430⟩,⟨(R u126 Z2377 126),(R Z5597 u100 100),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3341,(R (R Z6276 u40 40) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z745 71),(R Z4847 u100 100),(R Z7465 u80 80),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),(R Z5336 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z5684 u100 100),Z2560,Z2560⟩,⟨Z3644,(R Z6548 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3718,(R (R Z6634 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),Z4876,Z7535,(R u1 Z823 1)⟩,⟨Z1758,Z5363,Z1758,Z1758⟩,⟨(R u116 Z2640 116),Z5713,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z268,(R Z3984 u86 86),Z6852,Z268⟩,⟨Z1038,(R Z4975 u93 93),(R Z7747 u28 28),Z1038⟩,⟨Z1957,Z5466,Z1957,Z1957⟩,⟨Z2863,Z5819,Z2863,Z2863⟩⟩,⟨⟨Z459,(R (R Z4478 u100 100) u107 107),(R (R Z7072 u28 28) u80 80),Z459⟩,⟨(R u121 Z1271 121),(R Z5206 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2214,(R Z5544 u93 93),Z2214,Z2214⟩,⟨Z3071,Z6092,Z3071,Z3071⟩⟩,⟨⟨(R Z597 u80 80),Z4788,(R (R Z7297 u28 28) u80 80),(R Z597 u80 80)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5279 u86 86) u107 107),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2425,Z5628,Z2425,Z2425⟩,⟨Z3425,(R Z6364 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3775,(R (R Z6726 u40 40) u104 104),(R u1 Z36 1)⟩,⟨Z883,Z4902,Z7601,Z883⟩,⟨Z1787,(R Z5387 u107 107),Z1787,Z1787⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z5756 u107 107),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4078,Z6897,(R u7 Z317 7)⟩,⟨(R u30 Z1087 30),(R Z5000 u100 100),Z7769,(R u30 Z1087 30)⟩,⟨(R u7 Z1997 7),Z5488,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z5844,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z485,(R Z4594 u107 107),Z7139,Z485⟩,⟨Z1341,(R (R (R Z5223 u86 86) u93 93) u100 100),Z1341,Z1341⟩,⟨Z2257,(R Z5564 u93 93),Z2257,Z2257⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6168,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z652,Z4810,(R (R Z7372 u40 40) u104 104),Z652⟩,⟨Z1585,(R Z5304 u86 86),Z1585,Z1585⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z5654 u100 100) u107 107),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3498,(R (R Z6430 u40 40) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3826,(R (R Z6774 u40 40) u104 104),(R u65 Z69 65)⟩,⟨(R Z941 u20 20),Z4939,Z7654,(R Z941 u20 20)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5423 u93 93),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z2766,Z5782,Z2766,Z2766⟩⟩,⟨⟨Z334,(R Z4236 u86 86),(R (R Z6966 u40 40) u104 104),Z334⟩,⟨(R u71 Z1161 71),(R Z5022 u107 107),(R (R Z7809 u40 40) u104 104),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z5508,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2955 121),Z5956,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z515,Z4709,(R Z7198 u80 80),Z515⟩,⟨Z1391,(R Z5240 u86 86),Z1391,Z1391⟩,⟨Z2295,(R Z5585 u93 93),Z2295,Z2295⟩,⟨Z3318,Z6224,Z3318,Z3318⟩⟩,⟨⟨Z705,Z4833,(R (R (R Z7439 u40 40) u80 80) u104 104),Z705⟩,⟨(R (R Z1653 u80 80) u94 94),Z5323,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u57 Z2521 57),(R Z5671 u100 100),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3572,(R Z6496 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3863,(R (R Z6824 u40 40) u104 104),(R Z164 u20 20)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z4958,Z7712,(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1911,(R Z5443 u100 100),Z1911,Z1911⟩,⟨Z2829,(R Z5799 u107 107),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z402 1),(R Z4392 u93 93),Z7010,(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),Z5054,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2180,(R (R Z5524 u93 93) u100 100),Z2180,Z2180⟩,⟨(R u57 Z3020 57),Z6016,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z557,(R Z4768 u86 86),(R (R (R Z7252 u28 28) u40 40) u104 104),Z557⟩,⟨(R u84 Z1434 84),(R (R Z5256 u86 86) u100 100),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2386 126),(R Z5608 u107 107),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3355,(R Z6296 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z751 71),Z4858,(R (R (R Z7479 u40 40) u80 80) u104 104),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z5340 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5688 u100 100),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3654,(R Z6556 u28 28),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3735,Z6652,(R u65 Z24 65)⟩,⟨(R u65 Z843 65),Z4883,(R (R Z7547 u40 40) u104 104),(R u65 Z843 65)⟩,⟨(R Z1762 u100 100),(R Z5373 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2646 116),(R Z5723 u107 107),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z288,Z4018,Z6865,Z288⟩,⟨Z1049,(R Z4979 u100 100),(R Z7751 u28 28),Z1049⟩,⟨(R Z1971 u104 104),Z5472,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2868,Z5827,Z2868,Z2868⟩⟩,⟨⟨Z470,(R Z4506 u100 100),(R Z7079 u80 80),Z470⟩,⟨Z1288,(R (R Z5210 u86 86) u100 100),Z1288,Z1288⟩,⟨Z2245,(R Z5550 u93 93),Z2245,Z2245⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6112 u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z615,Z4793,Z7314,Z615⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5284 u86 86) u107 107),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2435,Z5633,Z2435,Z2435⟩,⟨Z3437,Z6380,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3782,(R (R Z6743 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),(R (R Z4923 u86 86) u93 93),Z7614,(R u84 Z894 84)⟩,⟨Z1803,Z5394,Z1803,Z1803⟩,⟨Z2731,(R Z5760 u107 107),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z321 71),(R Z4192 u86 86),(R Z6922 u28 28),(R u71 Z321 71)⟩,⟨Z1129,Z5004,(R (R Z7777 u40 40) u104 104),Z1129⟩,⟨(R u71 Z2021 71),Z5494,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2928 u104 104) u128 128),Z5851,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z489,Z4633,(R (R Z7153 u40 40) u104 104),Z489⟩,⟨(R Z1363 u28 28),(R (R Z5227 u86 86) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2261,(R Z5569 u93 93),Z2261,Z2261⟩,⟨(R (R Z3233 u61 61) u64 64),Z6184,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4814 u93 93) u100 100),Z7392,Z657⟩,⟨Z1598,(R Z5309 u86 86),Z1598,Z1598⟩,⟨Z2481,(R Z5658 u100 100),Z2481,Z2481⟩,⟨Z3505,Z6440,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3830,(R (R (R Z6788 u40 40) u80 80) u104 104),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z947 84),Z4945,(R (R Z7673 u40 40) u104 104),(R u84 Z947 84)⟩,⟨Z1885,(R Z5428 u93 93),Z1885,Z1885⟩,⟨Z2771,Z5787,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z339 7),(R Z4252 u86 86),(R (R Z6987 u40 40) u104 104),(R u7 Z339 7)⟩,⟨(R u71 Z1169 71),(R Z5027 u107 107),Z7827,(R u71 Z1169 71)⟩,⟨(R Z2131 u107 107),(R (R Z5512 u93 93) u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u121 Z2959 121),(R Z5972 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z540,(R Z4734 u86 86),(R (R Z7210 u40 40) u104 104),Z540⟩,⟨(R u84 Z1422 84),(R Z5244 u86 86),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5589 u100 100) u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3322,Z6244,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z714 7),(R Z4838 u100 100),(R (R Z7447 u28 28) u80 80),(R u7 Z714 7)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R Z5328 u93 93) u100 100),(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2541 121),(R (R Z5675 u100 100) u107 107),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3591,(R (R Z6514 u40 40) u104 104),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3875,(R Z6839 u28 28),(R Z189 u100 100)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4962,(R (R Z7723 u40 40) u104 104),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1921,(R Z5447 u100 100),Z1921,Z1921⟩,⟨Z2834,(R Z5805 u107 107),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z422 65),(R Z4407 u93 93),(R (R Z7030 u40 40) u104 104),(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),(R (R Z5194 u86 86) u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2187,(R (R Z5528 u93 93) u100 100),Z2187,Z2187⟩,⟨(R u57 Z3030 57),Z6040,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4774 u86 86),Z7259,(R Z572 u28 28)⟩,⟨(R u84 Z1438 84),(R Z5260 u86 86),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2393 126),Z5613,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3373,(R (R Z6312 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨Z774,Z4862,(R Z7502 u28 28),Z774⟩,⟨Z1715,Z5345,Z1715,Z1715⟩,⟨(R u116 Z2598 116),(R Z5692 u100 100),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3663,Z6576,Z3663,Z3663⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3675,Z6592,(R u1 Z6 1)⟩,⟨Z781,Z4867,Z7518,Z781⟩,⟨Z1729,(R Z5353 u100 100),Z1729,Z1729⟩,⟨Z2613,(R Z5699 u100 100),Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3884,(R Z6844 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z4967 u93 93) u100 100),(R Z7738 u28 28),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5452 u100 100),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2848,(R Z5811 u107 107),Z2848,Z2848⟩⟩,⟨⟨(R u65 Z431 65),(R Z4423 u100 100),Z7047,(R u65 Z431 65)⟩,⟨Z1235,(R (R Z5199 u86 86) u107 107),Z1235,Z1235⟩,⟨Z2202,(R (R Z5533 u93 93) u107 107),Z2202,Z2202⟩,⟨(R u121 Z3045 121),Z6060,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z582,(R Z4780 u86 86),Z7274,Z582⟩,⟨(R u30 Z1450 30),(R Z5271 u86 86),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2404,(R Z5619 u107 107),Z2404,Z2404⟩,⟨Z3385,(R (R (R Z6330 u40 40) u80 80) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3756,Z6672,(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z4891,Z7582,(R u65 Z853 65)⟩,⟨Z1768,Z5379,Z1768,Z1768⟩,⟨(R u116 Z2693 116),Z5737,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R Z297 u86 86),Z4032,(R (R Z6875 u40 40) u104 104),(R Z297 u86 86)⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z4992 u100 100),(R Z7758 u28 28),(R (R Z1074 u86 86) u93 93)⟩,⟨(R Z1976 u104 104),(R Z5477 u107 107),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2875,Z5833,Z2875,Z2875⟩⟩,⟨⟨Z478,Z4530,Z7112,Z478⟩,⟨Z1322,(R Z5215 u86 86),Z1322,Z1322⟩,⟨Z2250,(R (R Z5555 u93 93) u107 107),Z2250,Z2250⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6136,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z629,(R Z4799 u93 93),(R Z7354 u28 28),Z629⟩,⟨Z1557,(R Z5295 u86 86),Z1557,Z1557⟩,⟨(R Z2449 u107 107),Z5640,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3447,Z6400,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3801,Z6757,(R u65 Z62 65)⟩,⟨Z910,(R Z4931 u86 86),Z7639,Z910⟩,⟨(R Z1817 u107 107),Z5407,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z5772,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4206 u86 86) u100 100),(R Z6940 u80 80),(R u71 Z327 71)⟩,⟨(R u7 Z1141 7),Z5014,(R (R Z7790 u40 40) u104 104),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),Z5499,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2947 57),Z5864,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z496,Z4662,(R (R Z7164 u40 40) u104 104),Z496⟩,⟨Z1373,(R (R Z5232 u86 86) u93 93),Z1373,Z1373⟩,⟨Z2287,(R Z5575 u93 93),Z2287,Z2287⟩,⟨Z3257,Z6202,Z3257,Z3257⟩⟩,⟨⟨Z683,(R Z4823 u93 93),(R Z7416 u80 80),Z683⟩,⟨Z1604,(R Z5315 u100 100),Z1604,Z1604⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R Z5664 u100 100),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3524,Z6464,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3840,(R (R Z6801 u40 40) u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z998 84),Z4950,(R Z7693 u28 28),(R u84 Z998 84)⟩,⟨Z1898,(R Z5434 u107 107),Z1898,Z1898⟩,⟨(R u126 Z2812 126),(R Z5792 u107 107),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4270,(R (R (R Z6996 u28 28) u40 40) u104 104),(R u71 Z366 71)⟩,⟨Z1177,Z5039,Z1177,Z1177⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5517 u93 93),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2964 121),(R Z5992 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z546,(R Z4742 u107 107),Z7232,Z546⟩,⟨Z1427,(R (R (R Z5249 u86 86) u100 100) u107 107),Z1427,Z1427⟩,⟨Z2344,(R Z5594 u100 100),Z2344,Z2344⟩,⟨Z3335,Z6264,Z3335,Z3335⟩⟩,⟨⟨(R u7 Z723 7),(R Z4843 u100 100),(R Z7455 u80 80),(R u7 Z723 7)⟩,⟨(R u65 Z1689 65),(R Z5333 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2550 121),(R Z5680 u100 100),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3613,(R Z6536 u28 28),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,Z6614,(R u1 Z17 1)⟩,⟨Z811,(R Z4873 u107 107),(R Z7528 u28 28),Z811⟩,⟨Z1746,(R Z5357 u100 100),Z1746,Z1746⟩,⟨Z2633,(R Z5704 u100 100),Z2633,Z2633⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3923,Z6849,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1023,(R Z4972 u93 93),(R (R (R Z7743 u28 28) u40 40) u104 104),Z1023⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5462,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2855,(R Z5816 u107 107),Z2855,Z2855⟩⟩,⟨⟨Z453,Z4453,Z7062,Z453⟩,⟨(R u57 Z1254 57),(R Z5203 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2210,(R Z5539 u93 93),Z2210,Z2210⟩,⟨(R u121 Z3057 121),(R (R Z6082 u40 40) u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z593 u80 80),(R Z4785 u93 93),(R (R Z7283 u40 40) u104 104),(R Z593 u80 80)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5276 u86 86),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2409,(R Z5624 u107 107),Z2409,Z2409⟩,⟨Z3413,Z6352,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3761,(R (R Z6688 u40 40) u104 104),(R u65 Z33 65)⟩,⟨Z864,Z4897,(R Z7593 u28 28),Z864⟩,⟨Z1777,(R Z5383 u107 107),Z1777,Z1777⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5752,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z310 7),Z4046,(R Z6891 u28 28),(R u7 Z310 7)⟩,⟨Z1079,(R Z4997 u100 100),(R Z7763 u28 28),Z1079⟩,⟨(R u7 Z1993 7),Z5484,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z5837,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z482,Z4582,(R Z7131 u28 28),Z482⟩,⟨Z1338,(R Z5219 u86 86),Z1338,Z1338⟩,⟨Z2254,(R Z5561 u93 93),Z2254,Z2254⟩,⟨(R u126 Z3204 126),(R (R Z6150 u40 40) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z649 u93 93),Z4806,(R Z7358 u28 28),(R Z649 u93 93)⟩,⟨Z1577,(R Z5299 u86 86),Z1577,Z1577⟩,⟨(R Z2453 u107 107),Z5649,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3472,Z6416,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3818,Z6761,(R u65 Z66 65)⟩,⟨Z932,(R Z4935 u86 86),(R Z7648 u28 28),Z932⟩,⟨Z1833,(R (R Z5419 u93 93) u100 100),Z1833,Z1833⟩,⟨Z2749,Z5778,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z331 71),(R Z4224 u86 86),(R (R Z6954 u40 40) u104 104),(R u71 Z331 71)⟩,⟨(R u7 Z1148 7),Z5018,(R (R Z7798 u40 40) u104 104),(R u7 Z1148 7)⟩,⟨(R u57 Z2097 57),Z5505,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2952 121),Z5870,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z509,Z4686,(R (R Z7192 u28 28) u80 80),Z509⟩,⟨Z1388,(R Z5236 u86 86),Z1388,Z1388⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5580 u93 93),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨(R Z3261 u128 128),Z6212,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z4828,(R Z7428 u80 80),(R (R Z702 u80 80) u94 94)⟩,⟨Z1614,Z5320,Z1614,Z1614⟩,⟨(R u57 Z2515 57),(R Z5668 u100 100),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3548,(R (R Z6476 u40 40) u104 104),Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z156,Z3860,(R (R Z6813 u40 40) u104 104),Z156⟩,⟨(R u84 Z1002 84),(R Z4954 u100 100),Z7705,(R u84 Z1002 84)⟩,⟨Z1905,Z5439,Z1905,Z1905⟩,⟨Z2826,(R Z5796 u107 107),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4374 u93 93) u100 100),Z7003,(R u1 Z392 1)⟩,⟨Z1197,Z5048,Z1197,Z1197⟩,⟨Z2173,(R (R Z5521 u93 93) u100 100),Z2173,Z2173⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6010 u40 40) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z551,Z4747,(R Z7249 u28 28),Z551⟩,⟨(R u84 Z1431 84),(R (R Z5253 u86 86) u100 100),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2380 126),(R Z5599 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3351,Z6280,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z746 71),(R Z4848 u100 100),(R Z7468 u80 80),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),(R Z5337 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5685 u100 100),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3645,(R (R (R Z6550 u28 28) u40 40) u104 104),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3719,(R (R Z6636 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u1 Z825 1),Z4877,Z7540,(R u1 Z825 1)⟩,⟨(R Z1759 u100 100),(R Z5364 u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 Z2642 116),Z5715,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z269,(R Z4002 u100 100),Z6857,Z269⟩,⟨Z1044,(R Z4976 u93 93),(R Z7748 u28 28),Z1044⟩,⟨Z1960,Z5468,Z1960,Z1960⟩,⟨Z2864,Z5820,Z2864,Z2864⟩⟩,⟨⟨Z461,(R Z4486 u100 100),(R Z7076 u80 80),Z461⟩,⟨(R u121 Z1276 121),(R Z5207 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R Z5545 u93 93),Z2242,Z2242⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6100,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z598 u80 80),Z4789,(R Z7301 u80 80),(R Z598 u80 80)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5281 u86 86) u107 107),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2429,Z5629,Z2429,Z2429⟩,⟨Z3427,Z6368,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3776,Z6727,(R u1 Z37 1)⟩,⟨(R Z885 u20 20),Z4903,(R (R Z7607 u40 40) u104 104),(R Z885 u20 20)⟩,⟨Z1788,(R Z5388 u107 107),Z1788,Z1788⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5757 u107 107),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4094,Z6911,(R u71 Z318 71)⟩,⟨Z1088,(R Z5001 u100 100),(R (R Z7771 u40 40) u104 104),Z1088⟩,⟨(R u71 Z2016 71),Z5490,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u116 Z2905 116),Z5846,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z486,(R Z4603 u107 107),(R (R Z7140 u40 40) u104 104),Z486⟩,⟨Z1355,(R (R Z5224 u86 86) u93 93),Z1355,Z1355⟩,⟨Z2258,(R Z5565 u93 93),Z2258,Z2258⟩,⟨Z3211,Z6172,Z3211,Z3211⟩⟩,⟨⟨Z653,Z4811,(R (R Z7378 u40 40) u104 104),Z653⟩,⟨Z1586,(R Z5306 u86 86),Z1586,Z1586⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5655 u100 100),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3500,(R (R Z6432 u40 40) u104 104),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3827,(R (R Z6783 u28 28) u80 80),(R u65 Z70 65)⟩,⟨(R Z942 u20 20),(R Z4940 u100 100),Z7656,(R Z942 u20 20)⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5425 u93 93),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z2767,Z5783,Z2767,Z2767⟩⟩,⟨⟨(R u7 Z335 7),(R Z4240 u86 86),Z6976,(R u7 Z335 7)⟩,⟨(R u71 Z1163 71),(R Z5023 u107 107),(R (R Z7811 u40 40) u104 104),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R (R Z5509 u93 93) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2956 121),Z5960,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z518,Z4716,(R Z7199 u80 80),Z518⟩,⟨Z1392,(R Z5241 u86 86),Z1392,Z1392⟩,⟨Z2310,(R Z5586 u93 93),Z2310,Z2310⟩,⟨Z3319,Z6232,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),Z4834,(R (R Z7444 u28 28) u80 80),(R u7 Z707 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5324,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u57 Z2524 57),(R (R Z5672 u100 100) u107 107),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3574,Z6500,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3864,Z6833,(R Z166 u20 20)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4959,(R (R Z7713 u40 40) u104 104),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1914,(R Z5444 u100 100),Z1914,Z1914⟩,⟨Z2830,(R Z5800 u107 107),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z415 65),(R Z4396 u93 93),Z7016,(R u65 Z415 65)⟩,⟨(R Z1204 u20 20),Z5055,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2183,(R (R Z5525 u93 93) u100 100),Z2183,Z2183⟩,⟨(R u57 Z3021 57),Z6020,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z561,(R (R Z4770 u86 86) u93 93),(R Z7253 u28 28),Z561⟩,⟨(R u84 Z1435 84),(R (R Z5257 u86 86) u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2388 126),Z5610,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3357,(R Z6300 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z754 u80 80),(R Z4859 u107 107),(R (R (R Z7482 u40 40) u80 80) u104 104),(R Z754 u80 80)⟩,⟨(R u65 Z1704 65),Z5342,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2587 116),(R Z5689 u100 100),(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3656,(R Z6560 u28 28),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3737,(R (R Z6654 u40 40) u104 104),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z4886,(R (R Z7552 u40 40) u104 104),(R u65 Z845 65)⟩,⟨Z1763,Z5375,Z1763,Z1763⟩,⟨(R u116 Z2647 116),(R Z5724 u107 107),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z291,Z4022,(R (R Z6869 u40 40) u104 104),Z291⟩,⟨Z1062,Z4983,(R Z7753 u28 28),Z1062⟩,⟨(R Z1972 u104 104),(R Z5473 u107 107),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2869,Z5828,Z2869,Z2869⟩⟩,⟨⟨Z472,(R Z4510 u100 100),Z7089,Z472⟩,⟨Z1296,(R Z5211 u86 86),Z1296,Z1296⟩,⟨Z2246,(R (R Z5551 u93 93) u107 107),Z2246,Z2246⟩,⟨(R u116 Z3105 116),Z6116,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z620,Z4794,Z7326,Z620⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5288 u86 86),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2437,Z5634,Z2437,Z2437⟩,⟨Z3441,(R (R Z6382 u40 40) u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3784,Z6744,(R u1 Z41 1)⟩,⟨Z899,(R Z4924 u86 86),(R (R Z7618 u40 40) u104 104),Z899⟩,⟨(R (R Z1813 u100 100) u107 107),Z5395,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2732,Z5765,Z2732,Z2732⟩⟩,⟨⟨(R u71 Z322 71),(R Z4196 u86 86),Z6926,(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),Z5005,Z7778,(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),Z5495,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2939 57),Z5852,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z490,Z4644,Z7154,Z490⟩,⟨(R Z1364 u28 28),(R (R Z5228 u86 86) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2262,(R Z5571 u93 93),Z2262,Z2262⟩,⟨(R (R Z3234 u61 61) u64 64),Z6188,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4816 u93 93),(R (R Z7401 u28 28) u80 80),(R u30 Z660 30)⟩,⟨(R Z1600 u93 93),(R Z5311 u86 86),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5659 u100 100),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3517,Z6448,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3833,(R Z6789 u80 80),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z948 84),Z4946,(R (R Z7679 u40 40) u104 104),(R u84 Z948 84)⟩,⟨Z1888,(R Z5429 u93 93),Z1888,Z1888⟩,⟨(R u126 Z2800 126),Z5788,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4253,Z6988,(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z5028 u107 107),(R (R Z7834 u40 40) u104 104),(R u71 Z1171 71)⟩,⟨Z2136,(R Z5513 u93 93),Z2136,Z2136⟩,⟨(R u121 Z2960 121),Z5976,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z541 u107 107),(R Z4737 u93 93),(R Z7217 u28 28),(R Z541 u107 107)⟩,⟨Z1423,(R Z5245 u86 86),Z1423,Z1423⟩,⟨Z2332,(R Z5590 u100 100),Z2332,Z2332⟩,⟨Z3325,Z6248,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z716 7),(R Z4839 u100 100),(R (R (R (R Z7448 u28 28) u40 40) u80 80) u104 104),(R u7 Z716 7)⟩,⟨Z1659,(R Z5329 u93 93),Z1659,Z1659⟩,⟨(R u121 Z2542 121),(R (R Z5676 u100 100) u107 107),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3608,(R (R Z6516 u40 40) u104 104),Z3608,Z3608⟩⟩⟩,⟨⟨⟨Z194,Z3880,(R Z6840 u28 28),Z194⟩,⟨(R u84 Z1010 84),Z4963,(R Z7734 u28 28),(R u84 Z1010 84)⟩,⟨Z1922,(R Z5448 u100 100),Z1922,Z1922⟩,⟨Z2836,(R Z5806 u107 107),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z424 65),(R Z4408 u93 93),Z7031,(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),(R Z5195 u86 86),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2188,(R (R Z5529 u93 93) u100 100),Z2188,Z2188⟩,⟨(R u57 Z3031 57),(R Z6044 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z574,(R (R Z4775 u86 86) u107 107),Z7261,Z574⟩,⟨Z1439,(R Z5264 u86 86),Z1439,Z1439⟩,⟨(R u126 Z2394 126),Z5614,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3375,(R Z6316 u80 80),Z3375,Z3375⟩⟩,⟨⟨Z775,Z4863,Z7506,Z775⟩,⟨Z1720,Z5347,Z1720,Z1720⟩,⟨(R u116 Z2599 116),(R Z5695 u100 100),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3670,Z6580,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3707,Z6600,(R u1 Z7 1)⟩,⟨Z782,(R Z4868 u107 107),(R Z7525 u28 28),Z782⟩,⟨Z1732,(R (R Z5354 u100 100) u107 107),Z1732,Z1732⟩,⟨Z2626,(R Z5701 u100 100),Z2626,Z2626⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3885,(R Z6845 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z4969 u93 93),(R Z7740 u28 28),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z1947 u40 40) u54 54),(R Z5453 u100 100),(R (R Z1947 u40 40) u54 54),(R (R Z1947 u40 40) u54 54)⟩,⟨Z2851,(R Z5812 u107 107),Z2851,Z2851⟩⟩,⟨⟨Z440,Z4425,(R (R Z7048 u40 40) u104 104),Z440⟩,⟨(R u57 Z1239 57),(R Z5200 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2204,(R Z5534 u93 93),Z2204,Z2204⟩,⟨(R u121 Z3046 121),(R Z6064 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z586,(R Z4781 u86 86),(R (R Z7278 u40 40) u104 104),Z586⟩,⟨(R u30 Z1455 30),(R Z5272 u86 86),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2406,(R Z5620 u107 107),Z2406,Z2406⟩,⟨Z3386,(R (R (R Z6332 u40 40) u80 80) u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3758,(R (R Z6674 u40 40) u104 104),(R u65 Z30 65)⟩,⟨(R u65 Z854 65),Z4893,(R Z7590 u28 28),(R u65 Z854 65)⟩,⟨Z1770,Z5380,Z1770,Z1770⟩,⟨(R u116 Z2694 116),Z5741,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z298 u86 86),Z4038,(R (R Z6877 u40 40) u104 104),(R Z298 u86 86)⟩,⟨(R Z1075 u93 93),(R (R Z4993 u100 100) u107 107),(R (R (R Z7759 u28 28) u40 40) u104 104),(R Z1075 u93 93)⟩,⟨Z1977,(R Z5479 u107 107),Z1977,Z1977⟩,⟨Z2876,Z5834,Z2876,Z2876⟩⟩,⟨⟨Z479,Z4548,Z7122,Z479⟩,⟨Z1328,(R Z5216 u86 86),Z1328,Z1328⟩,⟨Z2251,(R (R Z5557 u93 93) u107 107),Z2251,Z2251⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6138,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z632,Z4800,(R Z7355 u28 28),Z632⟩,⟨Z1560,(R Z5296 u86 86),Z1560,Z1560⟩,⟨(R Z2450 u107 107),Z5642,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3469,Z6404,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3803,Z6758,(R u65 Z63 65)⟩,⟨(R Z915 u86 86),(R Z4932 u86 86),(R Z7645 u28 28),(R Z915 u86 86)⟩,⟨Z1820,Z5411,Z1820,Z1820⟩,⟨(R (R Z2744 u54 54) u61 61),Z5773,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4216 u86 86),(R (R (R Z6941 u40 40) u80 80) u104 104),(R u71 Z328 71)⟩,⟨(R u7 Z1143 7),Z5015,Z7791,(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z5500,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z5866,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z497,Z4666,(R (R Z7166 u40 40) u104 104),Z497⟩,⟨Z1379,(R (R Z5233 u86 86) u93 93),Z1379,Z1379⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z5576 u93 93),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R Z3258 u128 128),Z6204,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨Z696,(R Z4824 u93 93),(R Z7417 u80 80),Z696⟩,⟨(R Z1605 u93 93),Z5316,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2507,(R Z5665 u100 100),Z2507,Z2507⟩,⟨Z3545,Z6468,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3854,Z6802,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z999 84),Z4951,(R Z7696 u28 28),(R u84 Z999 84)⟩,⟨Z1899,Z5435,Z1899,Z1899⟩,⟨(R u126 Z2815 126),(R Z5793 u107 107),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4286,(R Z6997 u28 28),(R (R Z386 u80 80) u104 104)⟩,⟨Z1182,Z5041,Z1182,Z1182⟩,⟨Z2164,(R Z5518 u93 93),Z2164,Z2164⟩,⟨(R u126 (R u121 Z2992 121) 126),Z5996,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z547,Z4744,Z7242,Z547⟩,⟨(R u84 Z1428 84),(R (R Z5250 u86 86) u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2345,(R Z5595 u100 100),Z2345,Z2345⟩,⟨Z3337,Z6268,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z725 7),(R Z4844 u100 100),(R Z7457 u80 80),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5334 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2551 121),(R Z5682 u100 100),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3641,(R Z6542 u28 28),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,Z6620,(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R Z4874 u107 107),(R Z7530 u28 28),(R u1 Z814 1)⟩,⟨Z1755,(R Z5361 u100 100),Z1755,Z1755⟩,⟨(R Z2634 u52 52),(R Z5706 u100 100),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z247,(R Z3939 u107 107),Z6850,Z247⟩,⟨Z1027,(R Z4973 u93 93),(R Z7744 u28 28),Z1027⟩,⟨Z1955,Z5463,Z1955,Z1955⟩,⟨Z2856,Z5817,Z2856,Z2856⟩⟩,⟨⟨Z455,(R Z4470 u100 100),(R (R Z7063 u40 40) u104 104),Z455⟩,⟨(R u121 Z1265 121),(R Z5204 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,(R Z5541 u93 93),Z2212,Z2212⟩,⟨(R u121 Z3059 121),(R (R Z6084 u40 40) u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z594 u80 80),Z4786,(R (R Z7284 u40 40) u104 104),(R Z594 u80 80)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5277 u86 86) u107 107),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2413,Z5625,Z2413,Z2413⟩,⟨Z3415,Z6356,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3762,Z6708,(R u65 Z34 65)⟩,⟨Z871,Z4900,(R Z7594 u28 28),Z871⟩,⟨Z1779,(R Z5384 u107 107),Z1779,Z1779⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z5754 u107 107),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4048,Z6895,(R u7 Z314 7)⟩,⟨(R u30 Z1081 30),(R Z4998 u100 100),(R Z7765 u28 28),(R u30 Z1081 30)⟩,⟨(R u7 Z1995 7),Z5485,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z5841,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z483,Z4584,(R (R (R Z7132 u28 28) u40 40) u104 104),Z483⟩,⟨(R Z1339 u94 94),(R Z5221 u86 86),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2255,(R Z5562 u93 93),Z2255,Z2255⟩,⟨(R u126 Z3205 126),(R (R Z6152 u40 40) u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z650 u93 93),Z4807,(R Z7359 u28 28),(R Z650 u93 93)⟩,⟨Z1578,(R Z5301 u86 86),Z1578,Z1578⟩,⟨Z2454,Z5652,Z2454,Z2454⟩,⟨Z3489,Z6424,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3821,Z6763,(R u65 Z67 65)⟩,⟨(R Z938 u20 20),(R Z4936 u86 86),(R Z7649 u28 28),(R Z938 u20 20)⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z5421 u93 93),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2755,Z5779,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z332 71),(R Z4228 u86 86),Z6955,(R u71 Z332 71)⟩,⟨(R u7 Z1149 7),Z5020,(R (R Z7803 u40 40) u104 104),(R u7 Z1149 7)⟩,⟨(R u57 Z2099 57),Z5506,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2953 121),Z5871,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z512,Z4693,(R Z7196 u80 80),Z512⟩,⟨Z1389,(R Z5237 u86 86),Z1389,Z1389⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5581 u93 93),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3263,(R (R Z6214 u40 40) u104 104),Z3263,Z3263⟩⟩,⟨⟨(R Z703 u94 94),(R Z4829 u107 107),(R (R (R Z7429 u40 40) u80 80) u104 104),(R Z703 u94 94)⟩,⟨(R u30 Z1620 30),Z5321,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u57 Z2516 57),(R Z5669 u100 100),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3550,Z6484,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z159,Z3861,Z6814,Z159⟩,⟨(R u116 (R u84 Z1003 84) 116),Z4956,(R (R Z7707 u40 40) u104 104),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1908,Z5440,Z1908,Z1908⟩,⟨Z2827,(R Z5797 u107 107),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z398 1),(R Z4378 u93 93),(R (R Z7004 u40 40) u104 104),(R u1 Z398 1)⟩,⟨Z1198,Z5050,Z1198,Z1198⟩,⟨Z2175,(R (R Z5522 u93 93) u100 100),Z2175,Z2175⟩,⟨Z3018,(R (R Z6012 u40 40) u104 104),Z3018,Z3018⟩⟩,⟨⟨Z553,Z4748,(R Z7250 u28 28),Z553⟩,⟨Z1432,(R (R Z5254 u86 86) u100 100),Z1432,Z1432⟩,⟨(R u126 Z2382 126),Z5601,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3352,Z6284,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z748 71),Z4849,(R (R (R Z7469 u40 40) u80 80) u104 104),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),(R Z5338 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5686 u100 100),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3649,(R (R (R Z6552 u28 28) u40 40) u104 104),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,Z6638,(R u65 Z22 65)⟩,⟨(R u1 Z827 1),Z4878,(R (R Z7541 u40 40) u104 104),(R u1 Z827 1)⟩,⟨(R Z1760 u100 100),Z5365,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 Z2644 116),(R Z5717 u107 107),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z270,Z4006,(R (R Z6858 u40 40) u104 104),Z270⟩,⟨Z1046,(R Z4977 u93 93),(R (R (R Z7749 u28 28) u40 40) u104 104),Z1046⟩,⟨Z1968,Z5470,Z1968,Z1968⟩,⟨Z2865,Z5821,Z2865,Z2865⟩⟩,⟨⟨Z462,(R Z4490 u100 100),(R (R (R Z7077 u40 40) u80 80) u104 104),Z462⟩,⟨(R u121 Z1277 121),(R (R Z5208 u86 86) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,(R Z5547 u93 93),Z2243,Z2243⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6104,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z599,(R Z4790 u107 107),(R (R (R Z7302 u40 40) u80 80) u104 104),Z599⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5282 u86 86) u107 107),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2430,Z5631,Z2430,Z2430⟩,⟨Z3428,Z6372,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3778,(R Z6738 u28 28),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),(R Z4921 u86 86),Z7608,(R Z887 u20 20)⟩,⟨Z1789,(R Z5389 u107 107),Z1789,Z1789⟩,⟨(R u116 (R Z2713 u100 100) 116),(R Z5758 u107 107),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4114,(R (R Z6912 u40 40) u104 104),(R u71 Z319 71)⟩,⟨(R u30 Z1090 30),Z5002,Z7772,(R u30 Z1090 30)⟩,⟨(R u71 Z2018 71),Z5492,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u116 Z2911 116),Z5848,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z487,(R Z4614 u107 107),Z7141,Z487⟩,⟨Z1358,(R (R Z5225 u86 86) u93 93),Z1358,Z1358⟩,⟨Z2259,(R Z5566 u93 93),Z2259,Z2259⟩,⟨Z3231,(R Z6176 u80 80),Z3231,Z3231⟩⟩,⟨⟨Z654,Z4812,(R (R Z7383 u40 40) u104 104),Z654⟩,⟨Z1588,(R Z5307 u86 86),Z1588,Z1588⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z5656 u100 100),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3501,Z6434,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3828,(R Z6786 u80 80),(R u65 Z71 65)⟩,⟨Z943,Z4942,Z7659,Z943⟩,⟨Z1871,(R Z5426 u93 93),Z1871,Z1871⟩,⟨Z2769,Z5784,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z336 7),(R Z4246 u86 86),Z6978,(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5024 u107 107),(R (R Z7823 u40 40) u104 104),(R u71 Z1165 71)⟩,⟨(R u121 Z2126 121),(R Z5510 u93 93),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2957 121),Z5964,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z519,Z4724,Z7203,Z519⟩,⟨Z1393,(R Z5242 u86 86),Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5587 u100 100),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3320,(R Z6236 u80 80),Z3320,Z3320⟩⟩,⟨⟨(R u7 Z710 7),Z4836,(R (R Z7445 u28 28) u80 80),(R u7 Z710 7)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z5326,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u121 Z2535 121),(R (R Z5673 u100 100) u107 107),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,Z6508,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3866,(R (R Z6834 u40 40) u104 104),(R u84 Z179 84)⟩,⟨(R u84 Z1007 84),Z4960,Z7714,(R u84 Z1007 84)⟩,⟨Z1919,(R (R Z5445 u100 100) u107 107),Z1919,Z1919⟩,⟨Z2831,(R Z5801 u107 107),Z2831,Z2831⟩⟩,⟨⟨(R u65 Z418 65),(R Z4403 u93 93),(R (R Z7027 u40 40) u104 104),(R u65 Z418 65)⟩,⟨(R Z1205 u20 20),Z5056,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2185,(R (R Z5526 u93 93) u100 100),Z2185,Z2185⟩,⟨(R u57 Z3022 57),Z6028,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z564,(R Z4771 u86 86),(R Z7254 u28 28),Z564⟩,⟨Z1436,(R Z5258 u86 86),Z1436,Z1436⟩,⟨(R u126 Z2390 126),Z5611,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3359,(R Z6304 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z770,Z4860,Z7489,Z770⟩,⟨Z1706,(R Z5343 u107 107),Z1706,Z1706⟩,⟨(R u116 Z2589 116),(R Z5690 u100 100),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3658,(R Z6568 u28 28),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3738,(R (R Z6656 u40 40) u104 104),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4887,(R (R Z7557 u40 40) u104 104),(R u65 Z847 65)⟩,⟨(R Z1764 u100 100),Z5376,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2649 116),Z5725,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R Z294 u86 86),Z4026,Z6870,(R Z294 u86 86)⟩,⟨(R (R Z1070 u86 86) u93 93),Z4987,(R (R (R Z7754 u28 28) u40 40) u104 104),(R (R Z1070 u86 86) u93 93)⟩,⟨(R Z1973 u104 104),(R Z5474 u107 107),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2872,Z5829,Z2872,Z2872⟩⟩,⟨⟨Z473,(R Z4518 u107 107),(R (R Z7090 u40 40) u104 104),Z473⟩,⟨(R u30 Z1305 30),(R Z5212 u86 86),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2247,(R (R Z5552 u93 93) u107 107),Z2247,Z2247⟩,⟨(R u116 Z3117 116),Z6120,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z621,Z4795,Z7337,Z621⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5289 u86 86),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2441,Z5635,Z2441,Z2441⟩,⟨Z3443,(R (R Z6384 u40 40) u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3786,Z6750,(R u1 Z42 1)⟩,⟨(R u84 Z904 84),(R (R Z4925 u86 86) u100 100),(R (R Z7623 u40 40) u104 104),(R u84 Z904 84)⟩,⟨(R Z1814 u100 100),Z5396,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2735,Z5767,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4197 u86 86) u93 93),(R (R Z6927 u40 40) u104 104),(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),Z5009,(R (R Z7782 u40 40) u104 104),(R u7 Z1135 7)⟩,⟨(R u71 Z2023 71),Z5496,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2940 57),Z5854,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z491,Z4648,(R (R Z7158 u40 40) u104 104),Z491⟩,⟨(R Z1365 u28 28),(R (R Z5229 u86 86) u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2280,(R Z5572 u93 93),Z2280,Z2280⟩,⟨(R (R Z3235 u61 61) u64 64),Z6192,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z663,(R Z4819 u93 93),(R Z7405 u80 80),Z663⟩,⟨(R Z1601 u93 93),(R Z5312 u86 86),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z5660 u100 100),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3519,Z6452,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3835,(R Z6796 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z952 84),Z4947,Z7686,(R u84 Z952 84)⟩,⟨Z1893,(R Z5430 u93 93),Z1893,Z1893⟩,⟨(R u126 Z2803 126),(R Z5789 u107 107),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4255,(R Z6993 u28 28),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),Z5035,(R (R Z7843 u40 40) u104 104),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5514 u93 93),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),Z5980,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z543 u107 107),Z4738,Z7221,(R Z543 u107 107)⟩,⟨Z1424,(R Z5246 u86 86),Z1424,Z1424⟩,⟨Z2334,(R Z5591 u100 100),Z2334,Z2334⟩,⟨Z3326,Z6252,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4840 u100 100) u107 107),(R (R Z7449 u28 28) u80 80),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R Z5330 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2544 121),(R (R Z5677 u100 100) u107 107),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3609,Z6518,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R Z6841 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4964,(R Z7735 u28 28),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1923,(R Z5449 u100 100),Z1923,Z1923⟩,⟨Z2838,(R Z5807 u107 107),Z2838,Z2838⟩⟩,⟨⟨(R u65 Z427 65),(R Z4416 u93 93),Z7037,(R u65 Z427 65)⟩,⟨(R u84 Z1225 84),(R (R Z5196 u86 86) u100 100),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2194,(R (R Z5530 u93 93) u100 100),Z2194,Z2194⟩,⟨(R u57 Z3032 57),Z6048,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z575,(R Z4777 u86 86),(R (R Z7267 u40 40) u104 104),Z575⟩,⟨(R u84 Z1440 84),(R Z5267 u86 86),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2401,Z5616,Z2401,Z2401⟩,⟨Z3378,(R Z6324 u80 80),Z3378,Z3378⟩⟩,⟨⟨Z777,Z4864,Z7508,Z777⟩,⟨Z1723,Z5348,Z1723,Z1723⟩,⟨(R u116 Z2602 116),(R Z5696 u100 100),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3671,(R (R Z6582 u40 40) u104 104),Z3671,Z3671⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35293 ok35293)
