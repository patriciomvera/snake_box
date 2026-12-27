import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s14525 : Store4 := (node (node (node (node (node (lf 155653) (lf 99517816152213) (lf 3244303) (lf 98964502839348)) (node (lf 85771571798154) (lf 13490503876) (lf 3359063) (lf 1008926176720978010)) (node (lf 84023517546404981246148614) (lf 122609976631447) (lf 13422911608) (lf 8053932132)) (node (lf 2886000675) (lf 1892455) (lf 83571340247064) (lf 8191093041535610290198))) (node (node (lf 1597603) (lf 1405154423445291032) (lf 3162407) (lf 1035926878395613236)) (node (lf 3288473609) (lf 44535388872717) (lf 3359083) (lf 123153758814284)) (node (lf 48929945346057) (lf 53332287348761) (lf 123154631426144) (lf 74772696662024)) (node (lf 15503515811) (lf 1892559) (lf 109961632792604) (lf 7231889380094826070054))) (node (node (lf 13221666949) (lf 15235326147) (lf 3522869) (lf 981884782781349942)) (node (lf 12013756563) (lf 1513262256791076880) (lf 3449251) (lf 1008922873220038740)) (node (lf 85232590957989897410068490) (lf 122060489179290) (lf 810731504266543128) (lf 666609717644263436)) (node (lf 12483649674) (lf 8121147479) (lf 85770363551772) (lf 909834881834975288))) (node (node (lf 10268844169) (lf 12027736546106338197510) (lf 3293511) (lf 1008908579568877626)) (node (lf 117108257235077) (lf 1531270608053633044) (lf 9328951340) (lf 1008926171754922074)) (node (lf 10537361549) (lf 1843297) (lf 83571340050456) (lf 76971719983116)) (node (lf 3959857203) (lf 66527500640313) (lf 123152416636972) (lf 3959857203)))) (node (node (node (lf 548899) (lf 12148048020) (lf 3227927) (lf 8043744285419708792884)) (node (lf 647199) (lf 13490503816) (lf 3473755) (lf 123158725116000)) (node (lf 118207768879251) (lf 135804653068439) (lf 9329115212) (lf 126452293894246)) (node (lf 15235063971) (lf 127008828350631) (lf 83571340410904) (lf 84668301377562))) (node (node (lf 1409359877) (lf 172627285393450) (lf 3244331) (lf 109963377573942)) (node (lf 1187981) (lf 5436465223) (lf 3506539) (lf 8053932108)) (node (lf 48932092846101) (lf 66526426865689) (lf 9329115242) (lf 5682263784414951669772)) (node (lf 11141415048) (lf 811091) (lf 954848890963263516) (lf 93465468076074))) (node (node (lf 319495) (lf 14161633475) (lf 3277113) (lf 100064014663734)) (node (lf 29139004497941) (lf 6107619411) (lf 3416479) (lf 116556286476372)) (node (lf 120409073868947) (lf 69825498701915) (lf 7896026202248525037592) (lf 738667308461096972)) (node (lf 24741897609229) (lf 7986798679) (lf 98964502642732) (lf 6979977272))) (node (node (lf 106507) (lf 118210990497987) (lf 3457357) (lf 102262635315258)) (node (lf 117110136348821) (lf 14295908500) (lf 98965375615028) (lf 119854821359706)) (node (lf 6375596059) (lf 6913040483) (lf 954846691940007960) (lf 76972793987084)) (node (lf 12148170915) (lf 991329) (lf 8456536108) (lf 12148170915)))) (node (node (node (lf 1597573) (lf 12282388647) (lf 3424537) (lf 8265123228703135580212)) (node (lf 1187975) (lf 120410416439491) (lf 3375461) (lf 13422755946)) (node (lf 963853893275631750) (lf 1108007568553951382) (lf 116557561659476) (lf 5534689829625983565832)) (node (lf 1351717) (lf 135805189808295) (lf 810733701544968220) (lf 765702100364902436))) (node (node (lf 9463472261) (lf 102816283967642) (lf 3211569) (lf 100064014467126)) (node (lf 1812127763) (lf 6375989319) (lf 3359091) (lf 8265105231896812109908)) (node (lf 10330573028832560988180) (lf 1558297154224275530) (lf 702645112806801432) (lf 666609713886167052)) (node (lf 1360008) (lf 2023651) (lf 981870489130188828) (lf 7453376411968333201450))) (node (node (lf 1368199) (lf 117111478853827) (lf 3473723) (lf 100064014827574)) (node (lf 99516071190675) (lf 14295916691) (lf 954846693215076376) (lf 1008923972329013334)) (node (lf 981886983751221386) (lf 123710025195727) (lf 7896044216647034552344) (lf 765688906225369100)) (node (lf 3288719399) (lf 16577781943) (lf 13422755884) (lf 999906875724726340))) (node (node (lf 1155211) (lf 118211393151171) (lf 3293521) (lf 963886881912307796)) (node (lf 7822230220957885309074) (lf 1761367) (lf 102263910498362) (lf 123153356193888)) (node (lf 15100780689) (lf 15504007331) (lf 963853891194765336) (lf 747678905762365460)) (node (lf 12282388627) (lf 3178761) (lf 8456699948) (lf 12282388627)))) (node (node (node (lf 1335435) (lf 31339772813337) (lf 3391773) (lf 1008905280631341108)) (node (lf 113259362467974) (lf 981897982089117834) (lf 3506533) (lf 117656200593484)) (node (lf 13745439023113) (lf 53332287348821) (lf 119856096591962) (lf 7305586267904576503816)) (node (lf 98967120789636) (lf 199018786078794) (lf 819740902141902876) (lf 909817289648767012))) (node (node (lf 10000375941) (lf 5033746499) (lf 3391797) (lf 8265105215404137693238)) (node (lf 14161191059) (lf 14966972615) (lf 3539315) (lf 981901275053113428)) (node (lf 10268876937) (lf 122610245066907) (lf 7896017195049270280216) (lf 7453151215494289850380)) (node (lf 58827831894059) (lf 1859763) (lf 85769960849436) (lf 5906038832))) (node (node (lf 1188959098322862084) (lf 116561454579844) (lf 3162439) (lf 8265105217603160948794)) (node (lf 117110136283283) (lf 14698569923) (lf 954848892238331932) (lf 1035945570093285462)) (node (lf 156132597514252) (lf 123160269373654) (lf 963880281621315608) (lf 76972793659404)) (node (lf 1369121227842879504) (lf 8121147449) (lf 117655797940268) (lf 1369121227842879504))) (node (node (lf 42334217805837) (lf 8486430125394151096454) (lf 3424597) (lf 981902379933450326)) (node (lf 1237015) (lf 52232641372183) (lf 119860190339162) (lf 123153356243040)) (node (lf 1843353) (lf 1603338648727339076) (lf 1008889886126374936) (lf 81369766494228)) (node (lf 1387139475112869924) (lf 3326217) (lf 837768495193604148) (lf 1387139475112869924))))) (node (node (node (node (lf 286725) (lf 12148162724) (lf 3260687) (lf 954862083760619572)) (node (lf 85771370446980) (lf 110514207752328) (lf 3408215) (lf 119860190183514)) (node (lf 84023517546408279848181766) (lf 118211661586583) (lf 13422878846) (lf 8456585316)) (node (lf 11208532131) (lf 57731273252903) (lf 1035911485232824344) (lf 82469278122006))) (node (node (lf 7158066364012550996100) (lf 1405189058262908980) (lf 3227943) (lf 98964100431924)) (node (lf 5435957257) (lf 1495237412451287052) (lf 3391851) (lf 8053882956)) (node (lf 48932092846103) (lf 66526426882073) (lf 123154631475296) (lf 74772696727560)) (node (lf 15503646887) (lf 1884366) (lf 85770363306012) (lf 7453250308979743342630))) (node (node (lf 13221798021) (lf 13624729795) (lf 3359031) (lf 1008906380142968886)) (node (lf 14161240211) (lf 1728595) (lf 3539321) (lf 116556286427220)) (node (lf 102814874558611) (lf 120410617757850) (lf 900819991233216536) (lf 6051207673089068548108)) (node (lf 102266058326154) (lf 8121147447) (lf 85770363666460) (lf 107757508788280))) (node (node (lf 13490069641) (lf 12027736550504384708614) (lf 3342663) (lf 102262635266106)) (node (lf 117110136316053) (lf 1531272257522401300) (lf 9329115180) (lf 119854821310554)) (node (lf 10537312397) (lf 53332690018385) (lf 7896161310237346398232) (lf 76972793724940)) (node (lf 3959873587) (lf 13872496543862660726840) (lf 123153356161068) (lf 3959873587)))) (node (node (node (lf 1138821) (lf 1499191) (lf 3277079) (lf 8265105214304626065460)) (node (lf 647215) (lf 13490487432) (lf 3490139) (lf 13422755940)) (node (lf 118209782161559) (lf 135804116066455) (lf 9329164364) (lf 8456700010)) (node (lf 11476983971) (lf 16577781959) (lf 85769960390684) (lf 999883785980543002))) (node (node (lf 2483101701) (lf 172627285393434) (lf 3440941) (lf 109963377623094)) (node (lf 1187977) (lf 6376005711) (lf 3539307) (lf 8456585292)) (node (lf 48932092846089) (lf 66526963769369) (lf 9329164394) (lf 6051198665889813790732)) (node (lf 1360036) (lf 811059) (lf 954848891365916700) (lf 93464394399786))) (node (node (lf 581639) (lf 15235375299) (lf 3359035) (lf 1035927977907241014)) (node (lf 46731190542357) (lf 14430150867) (lf 3383707) (lf 116556689129556)) (node (lf 837755303000948874) (lf 69825498701911) (lf 8264961083723387158552) (lf 7453223273088327909388)) (node (lf 26941055082509) (lf 7986798647) (lf 100063611633708) (lf 122052099637304))) (node (node (lf 221195) (lf 127007083520195) (lf 3490125) (lf 102263038083130)) (node (lf 117110136283269) (lf 117112082825364) (lf 100064887242806) (lf 119855224012890)) (node (lf 6375596055) (lf 7181475939) (lf 954846692342661144) (lf 675621311724306452)) (node (lf 12148170899) (lf 3187075) (lf 126451891093548) (lf 12148170899)))) (node (node (node (lf 1204359) (lf 12282290327) (lf 3473689) (lf 981883682867068980)) (node (lf 1695889) (lf 113263322349706) (lf 3391845) (lf 13422805098)) (node (lf 963870386017198214) (lf 1108003719927611542) (lf 1008923973604081750) (lf 666607515399782408)) (node (lf 55528894341157) (lf 1108012517094375590) (lf 810733702887145500) (lf 7453250307880231714852))) (node (node (lf 10000343173) (lf 1532087) (lf 3244337) (lf 7896161326730020814902)) (node (lf 10134659219) (lf 13893198023) (lf 3391859) (lf 963886876543598676)) (node (lf 10268893333) (lf 1558297154224275482) (lf 702645113209454616) (lf 666609714423037964)) (node (lf 1343624) (lf 2023635) (lf 1008892085552283676) (lf 8191264189316566958122))) (node (node (lf 1630343) (lf 117111478853765) (lf 3506491) (lf 109963646009402)) (node (lf 117108257235091) (lf 14698602707) (lf 83572212826136) (lf 1008923972731666518)) (node (lf 1286173) (lf 123710025162959) (lf 8264979098121896673304) (lf 7453250294686092181516)) (node (lf 3154468903) (lf 16577650871) (lf 13422805036) (lf 999910174259609674))) (node (node (lf 1269899) (lf 127008023044291) (lf 3342673) (lf 1008922878186094676)) (node (lf 7822230218758660702340) (lf 52232775721031) (lf 102263910547514) (lf 123153758847072)) (node (lf 1843357) (lf 126459072495778) (lf 963853891597418520) (lf 765693304271880212)) (node (lf 12550824099) (lf 3227913) (lf 8264961099116549947444) (lf 12550824099)))) (node (node (node (lf 1597579) (lf 66524279136309) (lf 3440925) (lf 1008905281033994292)) (node (lf 1187857) (lf 44535388921925) (lf 3539301) (lf 119854821228620)) (node (lf 31337759301653) (lf 66526426882133) (lf 123154631262304) (lf 675614716802023432)) (node (lf 10846928735012479320070) (lf 199018786078762) (lf 819740902544556060) (lf 90166933192740))) (node (node (lf 11074117765) (lf 13356277955) (lf 3424565) (lf 963870383869182006)) (node (lf 10403111059) (lf 1695943) (lf 3252619) (lf 981901275455766612)) (node (lf 84122707067016) (lf 122610245001371) (lf 8264952076524132401176) (lf 666609716033650700)) (node (lf 90067113590792198824411146) (lf 1728691) (lf 85770363502620) (lf 6979780656))) (node (node (lf 1188963496839159814) (lf 116561655931012) (lf 3211591) (lf 963872582892437562)) (node (lf 99516339658901) (lf 14698569875) (lf 85771236081692) (lf 117656200757334)) (node (lf 1279038238836817932) (lf 123160269373646) (lf 1008916277895102488) (lf 882782497342423052)) (node (lf 167129056133136) (lf 8121032793) (lf 117656200593452) (lf 167129056133136))) (node (node (lf 80999653353768227677749252) (lf 8486466157489772093574) (lf 3473749) (lf 1008923977697722454)) (node (lf 47832447000599) (lf 103367511432038939215151174) (lf 13422911588) (lf 123153758896224)) (node (lf 1843345) (lf 1603338648727339044) (lf 1008889887468552216) (lf 81370840236052)) (node (lf 1387139475112869908) (lf 3195149) (lf 109963243356212) (lf 1387139475112869908))))) (node (node (node (node (lf 548869) (lf 12148162708) (lf 3293455) (lf 954862085102796852)) (node (lf 647185) (lf 110514207752328) (lf 3359067) (lf 119860190232666)) (node (lf 84023517546408279781031942) (lf 135804653068487) (lf 116557561364556) (lf 8456700004)) (node (lf 11476967587) (lf 15504007367) (lf 1035911485635477528) (lf 999881586957287446))) (node (node (lf 1089541) (lf 1405189058262908952) (lf 3309863) (lf 98964503085108)) (node (lf 5436219409) (lf 1695823) (lf 3441003) (lf 8456536140)) (node (lf 31337759285257) (lf 66526963769429) (lf 9329115236) (lf 74773770731528)) (node (lf 1035927981061849222) (lf 974947) (lf 954848889621086236) (lf 91265371144230))) (node (node (lf 73735) (lf 14161600707) (lf 3408183) (lf 1008906380545622070)) (node (lf 7748434236364146507923) (lf 5839167571) (lf 3187075) (lf 116556689080404)) (node (lf 120407060603027) (lf 1826911) (lf 819738700165857304) (lf 675616913140924428)) (node (lf 26941055131685) (lf 8523800663) (lf 1008905279020367916) (lf 107759119401016))) (node (node (lf 13490135177) (lf 12027736550504854511622) (lf 3375437) (lf 102263037919290)) (node (lf 99516339626117) (lf 117112149942421) (lf 9329164332) (lf 119855223963738)) (node (lf 86321998758028) (lf 1843422) (lf 8265096191712208519192) (lf 8191264172823892541452)) (node (lf 12282405043) (lf 1040505) (lf 123153758814252) (lf 12282405043)))) (node (node (node (lf 1204357) (lf 31339772698647) (lf 3293463) (lf 963869284357554228)) (node (lf 81605370723245044590002182) (lf 1663051) (lf 3318163) (lf 13422805092)) (node (lf 118209782145171) (lf 1108007568553951430) (lf 963886877818667092) (lf 5460866824533992112136)) (node (lf 12013854883) (lf 16577781927) (lf 85770363043868) (lf 84669375381530))) (node (node (lf 4630585349) (lf 1414162721943142426) (lf 3522861) (lf 1008906378532192310)) (node (lf 1204243) (lf 5302214727) (lf 3285391) (lf 8456699980)) (node (lf 10330428896601853558792) (lf 1794139) (lf 9329164408) (lf 6124985642184786214924)) (node (lf 11141415048) (lf 679987) (lf 963856090620674076) (lf 93465468141610))) (node (node (lf 1122439) (lf 1613893) (lf 3391803) (lf 100063612059702)) (node (lf 46732801155093) (lf 14698586323) (lf 702645114081869848) (lf 116556689244244)) (node (lf 981870491076804746) (lf 69825364451415) (lf 819738703118647320) (lf 8191093036038052151308)) (node (lf 1351104630041640972) (lf 7986667575) (lf 100064014286892) (lf 6980042808))) (node (node (lf 352267) (lf 118211393167559) (lf 3539277) (lf 13422755916)) (node (lf 6641530511650192507012) (lf 117112082825364) (lf 109963646165050) (lf 119855224127578)) (node (lf 1286297) (lf 7181492323) (lf 8043744270026546003992) (lf 675621313871790100)) (node (lf 12550856883) (lf 3252619) (lf 8053932076) (lf 12550856883)))) (node (node (node (lf 1597575) (lf 16577388711) (lf 3195163) (lf 981883683269722164)) (node (lf 1695883) (lf 119860593516682) (lf 3424613) (lf 13422805112)) (node (lf 963870385950048390) (lf 1108007568553853078) (lf 117657073287254) (lf 666607517547266056)) (node (lf 12148056227) (lf 66527500755045) (lf 810733703289798684) (lf 765702103586127908))) (node (node (lf 11074084997) (lf 1523894) (lf 3309873) (lf 954863184614424630)) (node (lf 10403094675) (lf 14966972619) (lf 3424627) (lf 963886876946251860)) (node (lf 84122774184073) (lf 1558295504352788506) (lf 83570937135128) (lf 7231790286609372577804)) (node (lf 1400875) (lf 2023603) (lf 1008892086491807772) (lf 999892582073565226))) (node (node (lf 1122313) (lf 116561655931074) (lf 3350935) (lf 109963646058554)) (node (lf 99516339626131) (lf 14430134467) (lf 810733704162213916) (lf 117655798054998)) (node (lf 15944730714125) (lf 122610245099727) (lf 837753102030815256) (lf 765688907835981836)) (node (lf 1369121227842879504) (lf 135805122822326) (lf 8456339500) (lf 122052099637328))) (node (node (lf 1400971) (lf 127008023109831) (lf 3375445) (lf 116561655300180)) (node (lf 7822230220957683957892) (lf 52232775720983) (lf 13422911564) (lf 1035951067651424352)) (node (lf 1253521) (lf 57731139264581) (lf 8265123213309972791320) (lf 81367618945044)) (node (lf 12550824083) (lf 3260681) (lf 819754096281436212) (lf 12550824083)))) (node (node (node (lf 1335443) (lf 66524279136281) (lf 3490077) (lf 98964100382772)) (node (lf 1140957193) (lf 44535388921869) (lf 3260777) (lf 123152416637004)) (node (lf 48929945346069) (lf 48934106603545) (lf 123154631311456) (lf 693629115311538184)) (node (lf 10847144907794593103878) (lf 199018785882154) (lf 837755300651417628) (lf 90165859516452))) (node (node (lf 13221601413) (lf 13624713411) (lf 3473717) (lf 963870384271835190)) (node (lf 12013723795) (lf 1827023) (lf 3375481) (lf 1008922871475208276)) (node (lf 1269787) (lf 122060489244874) (lf 810731502521712664) (lf 666609716570521612)) (node (lf 90068884478223274941366282) (lf 135255098540210) (lf 1035913684256079900) (lf 122052099637296))) (node (node (lf 10268778629) (lf 1630279) (lf 3227975) (lf 981886981401952314)) (node (lf 117108525703317) (lf 1531272257522516036) (lf 85771236130844) (lf 117656200872022)) (node (lf 156132597465100) (lf 123160269340878) (lf 109961364307992) (lf 909804095509299212)) (node (lf 1466419) (lf 8121032761) (lf 119854821228588) (lf 1466419))) (node (node (lf 702640716170477700) (lf 8486466157489704943750) (lf 3490133) (lf 117661166927958)) (node (lf 84022336846697872777953286) (lf 103367511432038939215151126) (lf 13422911594) (lf 123153759010912)) (node (lf 123155772539024) (lf 1603336999258325028) (lf 1008889887871205400) (lf 882786897804951572)) (node (lf 1387137825643986964) (lf 3162383) (lf 109963243405364) (lf 1387137825643986964))))) (node (node (node (node (lf 286739) (lf 99517749035156) (lf 3162391) (lf 954862085505450036)) (node (lf 385055) (lf 110514207752328) (lf 3440987) (lf 123158725066848)) (node (lf 100615582834835) (lf 122609976533143) (lf 123154631229516) (lf 126451891126374)) (node (lf 12013838499) (lf 15504007335) (lf 83571340296216) (lf 82470352125974))) (node (node (lf 872488965) (lf 1531963) (lf 3162411) (lf 98964503199796)) (node (lf 9731940489) (lf 5436465227) (lf 3457387) (lf 126451891093580)) (node (lf 48929945329673) (lf 53332287332377) (lf 126453166309478) (lf 5534689831825006821388)) (node (lf 11208532105) (lf 974899) (lf 954848890023739420) (lf 91266445148198))) (node (node (lf 188423) (lf 15235342531) (lf 3227961) (lf 100063612010550)) (node (lf 1220629) (lf 6107603027) (lf 3219847) (lf 1035944470581657684)) (node (lf 120409073885339) (lf 53332690034775) (lf 7822239225953552613400) (lf 6272586616372495335436)) (node (lf 26941055131661) (lf 8523800631) (lf 98964099989548) (lf 111056043720760))) (node (node (lf 7379382255801213173892) (lf 98531217821735768159698950) (lf 3440973) (lf 1035930176930496570)) (node (lf 117108525670533) (lf 14295908548) (lf 954862086377865268) (lf 1035947769116541018)) (node (lf 2080595991) (lf 1859683) (lf 954846690597830680) (lf 999876089399148556)) (node (lf 12550840499) (lf 1040481) (lf 8053882924) (lf 12550840499)))) (node (node (node (lf 1335429) (lf 11437512781245968695318) (lf 3408153) (lf 963869284760207412)) (node (lf 1187979) (lf 58829979623499) (lf 3514795) (lf 126457259999334)) (node (lf 819738705199775878) (lf 999917328870719638) (lf 1008922874092453972) (lf 630578720528236552)) (node (lf 15235080355) (lf 15503777959) (lf 6715425576528734748700) (lf 8191102056431446442020))) (node (node (lf 2483134469) (lf 12550758555) (lf 3178801) (lf 100063611813942)) (node (lf 1543675923) (lf 6375989323) (lf 3482023) (lf 8043744303011894837332)) (node (lf 10330573011789929414664) (lf 52232909840411) (lf 702645111464624152) (lf 6272559594774731063308)) (node (lf 11141415048) (lf 1666396739890462770) (lf 981870488727535644) (lf 7305793452179133595690))) (node (node (lf 1237127) (lf 55531042086981) (lf 3440955) (lf 100064014712886)) (node (lf 46732801187861) (lf 14295916739) (lf 810731505138958360) (lf 981902374564741206)) (node (lf 981886983818403978) (lf 123710025195735) (lf 819738703521300504) (lf 738667311682322444)) (node (lf 3288719403) (lf 16577781975) (lf 102263037575212) (lf 122052770775096))) (node (node (lf 614411) (lf 127008023060679) (lf 3244369) (lf 13422805068)) (node (lf 7822122132367603810436) (lf 14295793812) (lf 102263910383674) (lf 123152416669792)) (node (lf 1286289) (lf 15504007363) (lf 8265105198911463276568) (lf 738671709728833556)) (node (lf 12282388643) (lf 3318163) (lf 8456585260) (lf 12282388643)))) (node (node (node (lf 1204363) (lf 1107986125593821334) (lf 3277083) (lf 1008905279691817012)) (node (lf 1695879) (lf 119860392116362) (lf 3457381) (lf 116556688949324)) (node (lf 1253401) (lf 9076798001593970114710) (lf 119856096542810) (lf 675614714654539784)) (node (lf 12148056197) (lf 197920146923622) (lf 8264961085922410414108) (lf 90163711967268))) (node (node (lf 13221568645) (lf 4765294659) (lf 3375413) (lf 954863185017077814)) (node (lf 12013707411) (lf 1695947) (lf 3506547) (lf 8265123246295321624660)) (node (lf 10268893321) (lf 122610245066955) (lf 83571339788312) (lf 7305577262904345001996)) (node (lf 58827831877675) (lf 1859795) (lf 1008892086894460956) (lf 93465468403754))) (node (node (lf 9739988966106397196292) (lf 109964384813188) (lf 3547567) (lf 954865383637680186)) (node (lf 117108525670547) (lf 14430134419) (lf 109961632899100) (lf 117656200708182)) (node (lf 156132597514260) (lf 1008928926708973774) (lf 954873082366558232) (lf 765688909446594572)) (node (lf 1369121227842879504) (lf 8121147481) (lf 116556688949292) (lf 1369121227842879504))) (node (node (lf 1663115) (lf 7896134315035445444742) (lf 3391829) (lf 116561655349332)) (node (lf 7822230220957885309060) (lf 48934106488855) (lf 116561655455828) (lf 1035951068054077536)) (node (lf 15100747921) (lf 57731139018789) (lf 981868290106933272) (lf 81369229623316)) (node (lf 1482805) (lf 3293449) (lf 819754096684089396) (lf 1482805)))) (node (node (node (lf 1597587) (lf 66524279119897) (lf 3522845) (lf 98964503035956)) (node (lf 3288473613) (lf 42336231399437) (lf 3309929) (lf 123153356161100)) (node (lf 31337759301641) (lf 66526963769431) (lf 123154362990688) (lf 765686709349597192)) (node (lf 12282290339) (lf 1630361895557480490) (lf 109961632743452) (lf 999889283538681892))) (node (node (lf 11074183301) (lf 14161584323) (lf 3506485) (lf 981884782378696758)) (node (lf 14161207443) (lf 1513254010252525584) (lf 3408249) (lf 1008922872817385556)) (node (lf 50031738724379) (lf 122060489244826) (lf 810731503863889944) (lf 8191020978444014092300)) (node (lf 11476942986) (lf 8523817079) (lf 85769960898588) (lf 6980042800))) (node (node (lf 13490004101) (lf 12027664488512300269574) (lf 3260743) (lf 1008908579166224442)) (node (lf 99516071190661) (lf 1531272257522515988) (lf 13422911532) (lf 1008926171352268890)) (node (lf 10537361557) (lf 122610177982670) (lf 109961364357144) (lf 76971183112204)) (node (lf 3691421747) (lf 8120901689) (lf 119855223881772) (lf 3691421747))) (node (node (lf 79174300680324) (lf 110514274869385) (lf 3539285) (lf 117661166977110)) (node (lf 84023517438318590189256710) (lf 122609976631495) (lf 13422878840) (lf 126451891093604)) (node (lf 1335331) (lf 1603338648727093284) (lf 83570937593880) (lf 738672805482364950)) (node (lf 1387139475112755220) (lf 3211535) (lf 98964100186164) (lf 1387139475112755220))))))
set_option maxRecDepth 524288 in
private def p14525 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x8bc0a5427b857609ea0c2c1850385223601a806691170b4c42d488986d60df2443c73d02421c9a442c0a90e75220e1c781a4910301d404c44098142015a0ddc047081106060e38181037521fe021802290fb0dbc1e883bc86d30da41bd43ef86d20fba43dc0db040921e6071820490ef0b4c19f40f7816a052a078c0f7001a03c243ac2cd05cd21ce1bc848f0949096e1d5837c84ab0954008825a90e311040fc486f869e0d92436c2cd05d121ae0f3823090d311dc249837907520b72433c2cd05d921961e9831690c70b2c175486185960ba20c7c18f1061113e23c844e90bf0194145485d87a6042c188485b828e0cfa0b8c17101312166067815a90af0dac1cf484f858e0cd241ec22f04690d5e130883d00b10ce615c82ff109e0ce40b8835690ab011c17c826708be0412429c0a100b1211605d884490a30d54169833c909f0ce40a6484d85a60d3c19e484b816a057c0a5438b8296053c061833c870b0e141c583bc90930dcc1de4245848e09141de484785960b9a415c485090e0cc2414c20b021d20960f282029023013c04c47ef86d20df2265c09d004e015a11bc23704bd13261068824898b0be408244c1803a066225dc0d5032a008a25cc23b04f906f60e7806d037912c61058227046912be0c38198895b0fcc02c4495893e10da214c01d017a08140cc41d983b20fda11fc241047e0ef20eac1cf03a900be04f802f039612521f0c4290846074a112c3e10449129e0248810892b01a441443ed80de0fb2157c1d10fdd0016025800484cf0abc1334059808a016202bc04500ad066e024819a828301ac0a042638096098a130c04b04c101ee034807a84bf012c12f426580960992082c047020903fe02380fe8203011c0804103808e040a07ec04701f91216260848488231304208448f8982125220cc4c90831111e25d844688af1314415444188ae1102216c4570859107e22b841e88fb123c23e446b891e11aa20ec48f0839128625784a688d312bc2344497895e125a24fc4cb096111ce26584a088ab1154239448d891a127a224c4ad08910ebe25c83ae896f12dc1d744b189620eba0e9c04903a5209605880471049020e038808280ff01c403f47dd80a21f72149c07705250a5e03b8296834b01440d241bf80ea06fa0e1c075038509e602982788227013c0894115809e0452033c04d00cd020603880808223013c088414d80e605320a5c073029509ee029827a84ef014c13b47e584861f923ecc0510fb1207602781331039043e027810e908b013c09b810e837b071c0de427d80a609f2421c35b06ba21061698342800f028408f8006904708340034811902206dc411483f80420962201c26f06250676024819c811b100c046483d88b20fc2409c41508b51fbe02287ee83a7074c408429580ee0a521fec045011a0ff426283f100b2000c4094409811a102407f483b842608d214cc077053120de41b829887db028415683ec8fdf076c3f7881090730a9c022823904c120de00a8098903702341fe84c510350fb602283ec90570ff4046481b87e20162409c813033912ce26484b3075d1096022842480b7011402d44258056015a003c04510561234212819b000e000c40d482b808a0fdc206882a88c7115423143ff87fe023241ac3e90d110cce1648347066506ee03681ba889b1324226483387ca189240bc8170e151016202808c88ef132423b483183c207ea417c1e1045520860f081f8902f0fa437d47eb83c608aa0b1c0a902c5131e15e835a80fb029c03e444b83c2112a211c4bb08450fce25d83f288bb011c04684090209112e0fc818f0455109e265844a837b06f44108426884300cc3f543fb898e0fea1f7c37b07d70ebc40b849080fb01c4018807c800b108421283eb07de0fc423080048803100404643ed811a0ff420083eb07da0fc422e8005800a0162416c4bb08b9099e11c82f904cd20ae02b800101f92036406808c905301ec0ea83fb098e10c2413c8270119102620484bb0801209e201840b01f9203620281d983b210d61f78434800b0014130416380e2058c4064407898a101a407c057011a203c1f84417895a105a412c16701f9208e210882187d610bc0ea481f898a108220ac4c7082911662628458829f01cc0a7481d8166043a40dc0fd00ae206620384c507e1205e26584b0838301d40e0481587de1092251c4c90945204e212808d07de1012408c1810335203e26283fc901b00e403e415180e605423ffc2b906bd063e3ff844a831b06340c783bc9017042c10b4809827e055a21cc4c90871201e0f28204900b07bc0114803830e008a221c4cb0885200616580dd81ba0ba23ffc4cb086d12d616382de891703ec1074485896a0eba23cc4c108f11206245848f08a511d623a84cb09090bee17d8475099612023fec1fb0837106c21dc4c108751fee00e801f06e50bf61e6832101f60bf23fcc2c505b91fde1188075030a06fa3fac0770566090c14c47f382661fc605980ec8fdf1084262842e8fdb024c0be47eb809a02ac09c806688bf117c205c4ad08151fa60f382028fcf025404b8022830f061c0c483bc8fcb014c15982768fc70af404c4315826602cc077430f862a0ecc18747e1851e0e72249c4c909251f7e14783348fbb0e3c3ec414d818605323edc2cf05a2008a3ecc18b03491f5e1a382c90661) (q (ReplayFast.packedGroup 6 0x11ec09e84a102b208c2497c24504f924b637083e508d524a6188831305720d6a007c00f003a24a2495c2d5077924a60798906913f033444f491b856a0a4a29dc21d0a7524561378288921b0f44137839292171a7c47486df0fbe1be2483c165015201fa47ac55d064e1a1a474c6df058e1afa46fc2e10d7d226615a835c8ce3226447a86710ce922663398687063619ea434c073003211923fec0e9040918263048615068e183a304c34b0692182229cc5390a760c8c305453986560c7c29c455986560c7c2ac4143828611920fac55b064619ea0f9c1f303ea008a31cc07300e205922ffc3c1078618e2255c21b043e152a254c21f11a909de1c982bb04ed0a5611e8296802b0d942398015052911ae36f83e70dd9119e1a683490da111960df8230854701941424015802a237c44c846708ca005423382cd067e17fc1b5813d051a0d9448c82a3073110ee21d848f03fa21a41be441f83be032410c87fd02b50a8e25584a9083e11ac15146f387ca1652233c46706ca185a233c3e506ca0a34379836b04660fa42f286450326077c10d81f908ce10f2473c24d05cd238e1e783bc854701e4151815b10d3093406382ec90af0b340218817807e0bb2234c46909421c4448a82a2802b005414ac2b705291bce38286ef87d21bca312c69507ce1a1a30bc8f1120d178612788688b1701941444473902e0f9448543798196150200ac01506f1119e250839886f30d944794159836a215a00ac28d11c600540ac85c107ce0d942d9415982b20de4239846706ca246a239c70307ce0d9437743798bde0f9c1b285e082b318941f383650c2d0056471815906f200542398193049e162c44cc36512110b8e44c82e288e711cc1f285ff86ca1bc2239c70507d20d94379401588e600522e2c2c5093d11ce1f283651231005600a84730d59162e0678911111111ce03b83e90d4205ec48b437991c60de42c683e50b1511b6486849886f311b41bc815888db0f94232c36510b10de61bc85f082b3238c0ac859507ca164a0acc28d0b8a23a42ff824f00f20a8c232846d08e6107c42b81b511ce04f40ac48e98c3e0f9430e45c586ca1712471c8e311d117fe30083e50bfd249e0ef81f8924b0f4410b492385a622c2484c5b71211227e44c889e92430f741bd491f879e09bc18649158392215a459c2a311660df2233c24f00f2119a47cc03b010521c6438871090b317c41f385e288cf033c151846708da11e420f82e110b20b0c09e833e86f30f9406785e90baa08cc1b5824f0b9a23e421e843f092e11f41bc48f187d223c2475c3e50c3d238e48a88eb11c6051c0b2816d01e507360c98079039924761f286068b6f0fa42db491b8d3a0f9c35549198d3e0f9c3564917856e0262378c70507ce1bc22e2c5c907ce171248ac01d037d244e45181fc9223126424d844108fa243e0fe83ad05c1243623e82e291e723cc1f383e90d99242e1f386f886f30de41ed82e29213170c1f385b4920f189c1f38618920b093c3fc490384860acc1494481890208b2480c2d5004523fe23e84988d5f0d241a586ae91fb033c06685328ce30c7c338484f804607d423ac2d707790b76163884f08ea0b7247dc2d7021a219247cc21b112923de37983e50de1233646682e291eb0c9418c867c8ac70c7c2b148f38d7e0f9436045b787ca16da478c3e50c3523961f285408977065c25d4429816610a242ac16b10a9001e0e88006855f0284157459182d21642133c04b04cd036e06d880691c7239447148ef80760662476c29505260b3411e82ec91d7003c0df48e9828e239e19f83bb0461239604981bf00420a4a471c40900fe00c401d81ac91c3064c0e648df828e236244fc0cd113d23761dc839286af0284002c35700091c461278888825304a438848db8d8e093c35347ff85fe1ffa46cc2cd067d235e1b8802291ab153c2a0821b0b11234e11882348813062c0df4029805210223b6c18303491c5638a811f0ed9234618e832106461afa467c2c705b9233623f844103fd232e451837e812f0edc1d88312802b025c00a82929193064c1bf43578012000c1ab48c7892a07e21b4c87106d1231616583129047047c4114005800a0672256c4ad08dd230e01880a700cd230600880150036008445fc7db05d522f63f382788c070aec13c45a581260e8a2c8c32f028102c60b380b1020914f60998110898712842444375886e110424f84c306ea0f8a297c53d0b2214bc06685a48b23032406785668a7b14f42c880cb0c05013e0278111002e026245dc2cb11730f4c1de48b786d60de245ac84b10d922ce235849891630f4c186487386d621cc1cc48af86d61244456c473073100f601e808291570dac1bd887190e2126a3ddc0650365139e27384f08f5b1eb43b181c70f7522a6065889e8a470f9429144b7896e11f416e48a787ca1392452c37b1147125c21e41fb83be03240fd489583be07ea201c3cf0805139e1f284f289b30dac1bd44d586d606dc1cd439d851e06dc1ce44cf80ee01cc44a44cd899a135426780cf09a1135606580c909cd133626684d5019a1362450c3cd0915227e162831d05bd22761b581b7051e0e7a44dc2c7064e033416f889983f6225e220847e912b0b341a148418a420f9c296445189421142283c07700e62102282c507064a1412449c81901f9224606f8208911f) (ReplayFast.packedGroup 6 0xdbc139839290ef03a4403424b876e0cfc1a1824b1235216e3ed82e690a30b5c189435783a20d5a40dc0451035210e10681d2846f0aa417b8236904f0ab411c825e898b05ac26243b187720ec410b4007841a001a29ec0b30a79129e0238826837306e4253480983d6081220dc809083620c241bc065021604ea08cc11b0ef21c8c08c8782901701cc03b83428a3f0434189866b062109de2ad86ce820f041c10b40a787a2068c13b407f814e01fa261c4c307ca147a1c6c38d0779201642880988dbf0f441c945ff859a0b440a8446788ce17fc36f433d8a0e0cf4011479987a624aa3c9c34f10ed11d61e784748e971d2c3cc81c70f251ff63d587b9038e1d823c7c0770f1d1f7e2ad82d311711c564218340824b079c102411b8e2a049408d871a8faf0d6c458478f847a008a3c0c111042d19ae15c82788be319ac2f8471183ca22e219ec2db028a0cf437dc91b06850cf619e833f052605143f34559847622f20fac55903e91b8610b80bf077919ae38581b70cd51b3e1e984748d6f035401146af83d207ac011455b83de156a339c8fb100a22ea306c5e50bbe0d1c2ed455b83e2008a2abc55b0aae0cac339455b86520c942ad45ff86961b3a2b7c6af0add17de1a386b48bc723d433a45d98d420a3c370457581d2082206bc7db0046035c174456f8d620d3435b456d8ada15d41a6856e8b8b15dc1a38572816f02dc05c83bc897b12f4101451f8cee19fc18e855e898719d42ae831d0cf912ce46581f889130f94243c5f7043a1502241c10f062511962f581930c410bf615b8836846306c444681aa83db12fc1f141dd8d5a080a0acc173001d050e26187de801f003c47b83e90de2003e23982fd001e05640a181ed03ba0eec11883e50bca19140c9821b09110ebe49b81f885fb003c1b581590286079c0ee83bb0bc618640c9843b094a1a7c17e86df051e0e6217ec1590286079c30c83bb001e178c0ee836b032610ec252814706860a341cc400f8462003c0ac814303da07741f288f30bca19140c9821b10e21a82118c14303ce185a0acc15908e5081e0c98913111105661f48159001e050c0f681e7046105661b5814303da07741dd885b02b2172c2ec85dd079a0d1c16484b309060bf40b6853482b3050c0ee81e703da0dac00783bb10b605640c9843b090e0f9c23586dd0fae0a3c48c41598bea18341e68613068e0b24259848305fa05b429f414388e605641038143075e0f9423282cb100215f42f2821f032608cc32281df09131bec0fc4465875e0f940a182330bca081c0c983af06d6050c0ac84890bfe0f94369892d0c8a0b2446343af86d6056424482070286178c36f8193075e0b2c34f828f07ae10ec0ef880a87af12941cc43af840e050c2f1819302b2122436f836b0da20b241198643079a077c1d7844103f208642e24375879e0ef4199c36f11ad0566239800f040e050c1b5815906660f94479892d07ae17941638193118e08cc322433382b2003c0a1846507ca0cca0acc00f02860dd41f2815886eb0dac007820702861194119885b0bfe0b0c1f288f306ea191225bc37103420e4a199c6c106361b4a103c20707ca0cca244c46510f90e7e191857c86670ccc0a187fd0c350cce10381430d82186c43d857d09120ca40ac432d8322080a103c1430c32050c00780e9040e147c434871082870fa41cf800f028608cc118c3e70596200432885890c4e1c2c2f881df04320dac0c981f9087a125c473837c828708cc1f384b7073e050c1188627027a1b7419984870e160b241b584850ca108c619687f704620d6436e86270e1617c43288409068e0b241b5819303be0f3408a878f075e1e04220820d03f112de445846b08cb051c25b846491170f9c00786ed10fb0b3442d439f8ffa0e7a388c197032a1f6c17446ad832a065c011426b87a2068c1b7826b072512f63fb815f04090e7e1f4800f8de223cc1cf800f0dfa1be42f1861906d6064c25e83bb03da190c356869f11d21c440a3834309220a3445644bd801e178c1cf861903261be41b586fd11e612f447486ad101708cc32146ad83be0f1c1d7844103fa03342e2c16d0af512f62f181930df20dac37e81470466119434f8643096e1c440ef83c70da21714248400f801e216225bc1470042222c169835505260d0a007c8f3073e003c0ee81ed0c2e11cc1f381931232093c3888499093611f4220890f03f203340b688d4801f0f9c00782330ca1003e007846b07ce0e7c30b88f3113605b42c4400f873e051c232816d001d123e137828088d30f4c405439f91e611cc42c836b091e1a7c1278489125a0a3c1cf813d08d2242a247c1e710f611cc47983e709121bb42c489350d5911b6127846d0e2112260f381470fee080a23cc2d510f911a62438489091e11a21cfc1e711d21be411887f7036a081c1cf80c7094a11e446f449f874a0dea1bac1df0436127c25b8375097a07e41bb83e2918f077c10d88c692730ca418d856e8df710f424b88e71111125624a81fc87d70fac388415982b21bea47fc8ff0e2124de451888882b31b8435081590d81050e00e8142906f01dc41b448583be0f342424935864e05622b6c349069615b2499c36b0735216e0a3885b113322641a1440f8872103a498c4c30731233e17088ff116d226e0ef821911350b760c9892682b30a3c12788cf05ba))) (q (ReplayFast.packedGroup 6 0xcec12480c48007214c001819a817b0124393801f017a059c394804f0182030c38680bf00921c9c05682f1110e040205fc38504f902f60248727015a03f405dc04f0d9d02c615c82b30e7e0cbc39c408d834a09f410582f10161012602480bf017a007c1d18381070a1cdc04682930e71023600b80130092026404d845b0e5a08e4156804f000a1c32024c45b0e5a131422f872f054a012405d872900d608e405682bd056e1cfc39c8169011a101420b88150b2212c40e9445f81761ca422f8169057a1cfa22fc2a508b61cb402480bb0e5201ac11c808d082e02b400e82bd056e1cfc39c845f0b211d26155873a88b7084c22d474387120e441de44c581461cea22fc2270385116e05f80bd003a0e361c381a484cf1cfc2c88738820b116c08242398e8602b400e826705760af415b87370e7e1ce411c81a504160e3439382f9098a116e22f8826871b00743a1823904c3084c0d2423984ce0aec39b82b70e7208e415e873f0e86022c056801f001a004c00b838104c2116c20a838d044e07cc2c8838701861ca21c6c26707020adc39c82bd0e7e0aec39b8743015a08d441d820b10aa1c9a133c01d04ce070c39781cf0e61099e00b80130e86007c00681f304ce0e8c1c3c3870719099e00f82270e8602b405f82db01860b5c39382990e521ce41d18381071e1cdc133835f0e7d1d0e3a1872c8e8f1cf409587328e8b01b40e2880c8e87074439840a381461af238ac81900b51b3e443870c8d7b013c38642f585ea1cf2212c2bb04f9013e3a08425009e1cda212c04d015601c415d8098881b029439d43fd84261c9a0ecc1cf038a076202cc16b02d21c9c394884500b21c3213cc01d018209e41de86cf079e069213cc0ad003e007407c807305e201441c381a5041608bc399872f07fa0404206840b086a0fd413c88fb0fc6026c45c873084f301cc15d82790132018c04d871487fb1c9c091873c845f062c11781c28207116420383fd0416084c3938733023e040a1fec7dd0fb21cdc1c1c38104c902164118732800f042c39d808501120aa415382ab0e6e1ce439f889b000e1cc2179c23f10fd015e028842500ae1cac0128183005a008c11f873484bf0e0c3a040598e620294015805907e2116415e82b70e7e1ce41fe8826809f013c39d413781460162027c73d00e202ac026804f0472245c39c404f81560aa435e825f05e20bdc17987270e7e04dc15e804e8d7b01c4055804d013220b423782a9057a1cfc1b187310583029416041d7838a075a1fec2f30e790cee19d87f4800f0e0415c8053071e1cb43a081d100e2026439d80ab0e1a0ff439c86bd000d0ff603782a707f91af605586bd0515001e15c80530e8201c404c80ab0e1a0e3c39687e5060e1c9c00387328e2b016c38646bd8476246a2f1c2a90e75063e0c7882e8aaf1f8c1b240dd85d2037407b45238aae178a289c203100e00fc077430586520cac35e42ff85fe0c140c6450d8eda06ca277c85907ca133e1f485e4895b12b40e481c50e8912b63a181c70efd0de612e856a86b70b2417d42bf814612b415f40f5808203d215fc29b057d097647e83790b2904b61ad825d013101c6267812d00e201d41ee83db0ff9133e453812c894b0f0c463449d893a0c6c1928512893b143418f850e890b0b1418d82de88230b1c06582de868b06dc03b807100ea01cc03c87530e8e0a3c09f84ee86630fa429142fb851e24c4198412d825a210212ec09500ee01cc38a412d8a12138c03a8529025a01dc038800b003214b40b984db00f2097428b828f0ea606dc278881311d206643a5425d8a1205cc26d807904ba01dc038807500e6133c3c9880b0682144428a83bb068a0f1443484f1036e1d543a9829b05f60c740bc84d2825b04b402a893e84b3068c0d84223902608d2096c019127e04b411181a5046a002c00c8813033206aa111c25909a613ac038807500e6234c11a82231026069c274821909c623a43c88797038e1d2212cc0650a01088e1da88dc825b14a404a800b003204b40cc88f5074504b611984f109c606dc49f8525041607dc0f28825100e069c063813909a6142412c8527072e0f4424e8217089203e44998223025a104425242598f42121412c47a180ee01d43d883830f450966292801b001601d42888259049e1ebc1c187a090d702541d1481380ea01cc435426784ce204c2c8493f85121402242c28f099e145a1ebc2c9051e12141eb410981a6042409d493d87ca17f249dc0ab111923561f288d48463084c118493787ca1b1249ac3e70ca11afe1d581f88b8b0f942d545b58b6a033c35f45898af60f9c2c445a986a60d922b6c5a9019a164a19bc56d0b8a15f2116c1e1036e08b2124c249066e0a6245dc2170dc222ec088492b815605f213bc27700451c66022804700961c62489c0a1117107660ec8424921f0b2c03fc3d302160c4a018c03100fd2176165885c921721843fcc04105cd0bee3fc82c505f523de05a80b9067d12de1e784b706de008a47ac1a3035523a629284e3032613a203dc02700f5237e1f2858083ab071c0ea48d78296232e006801f04ad22e60e781da91630b341af48ad817604423f8c0330fe103ce01980f291370acc121827c911708f448d488986a20d9243ec0cf112920fe021883f03310afe15382be90f7010c0cc43938d5e008c068820486df) (q (ReplayFast.packedGroup 6 0x10443a407b838e01ea060c28b09720a2205fc1e3114102f612882e6817720cc31140a986f6228c05440b18d6a0ca42b940ad862602cc241406981f601a2054c1e103f9028e0d281a88137064c24984390d7e0dea049c24d018e081a048c2bd074502360f084b281170e541b4408981ca035419940818152020201dc03f00760592043c24f119d021605c890080e70e6c228822880df09a41e982cb04a609fc2ad810908d20634011406981920864098840f1129016e1f486a080af119c37e4051904a00fc403404f83ca11a2025c01f002203b2016c8d1005a0ca419586b0809301dc02889168007000c3ac874f038a1d5a016c8d10da2234419386b2805700ac2bd8569063215c2002c119000a00b43b581270e2d00b6090811d0e2500ae01589390ac900ae1928562804b1fb41ae400980d2073c0e3880c800f07840c9822d036e23840aa81fc800b046c091812b0251000e00187a903921e6a001c1cb038e1e52000c0010e62073c39781d10e5a022c043804f0e1a000c39b805b07e2040c058873c800700040e7872f03a21cb4045808700061c9c002809b0126023c027870d00920e3c3ee8211042a1ccc497811f05e2015c08183f08003000404480030e4e001404d804f0e1a1cec00380850e59001e2f18737009e1c34155873f071e0232000c06f000203f41fb843507e21164001872702ce1ca4025872d0e6200241088215004a1cdc003872b017a001404d80a2800f001444280030e4e02440478049000e1cd411b873c804b001444280030e4e05ac39f81670e52013c386808d06721d0a004c005000203f41fb848d00061c9c0b3872900961cb4398809b009e1c3402480090e5e0764395876d0e660e043a083dd072d00260b7888e8003012c39680730e62000c39380050136013c3868045101e0094000802d0056129c39a872b04160022039c06d00d61cbc11787288097000c027870d110e03f41f8881f080e000c3938005009205bc3998843099202b2004c183000a0244047804f0e1a01240d2838100461e3c11d873907da1cda003c18305e5000e00380090e6e0c1c39f873d009e1c34398804b0e5a000c237873b05560d8c16040098e62012c39681d1000e0bc402d83f108b2207c12f819d0012098a02dc04f0e1a001404d80bb0e79012e027870d009600143a0805b017e1cf202dc0490346043a025c0070216012c39b830306160634441404b822e001404d804f0e1a012c1f8805a80971164003810b05e2012c39f804f00e60e04286407385621164132404b800e0bc400283010612063444281a505520e0a003c73b0e62013c386873d009204540888007022e001404d809302ee016c1fc845505820d8c0604005800a1cdc15d804a80df013c3a3870c8097001439b806f00961c9c0b3872900e6014c0b587e30e7d012e06180050e6e014c025872d00920454088820b022e03f41f8881f03a6220439740fd809e1c3407e8730818701bc002873700a6030c393816702d61ca439f80730fc5030e39d80c3000a1cdc025872d0e62013c38683070e7a1cfc1b1800308de0b02037c1010e5e01d406180050e6e014c398804b0e5a0744027870d081a011407f840100de1ce415980988203030c398804b0e5a0744027870d081a0114036840101ff013c38687310096000c39640c38e761d2439f80050e6e014c153873900ee1f8a002c73b0e62012c39681d1009e1c3420682a904be0012025c73b00a21cc4027870d0e8201c404c80ff05761cdc02582bd056e069439f87390416030c1fe82f9020a209c000846307f204da07fc0ff071e1cda07fc381009e1c3439882b70e7220e423084351226102439740a3839e075a02cc02d057d012e15e873f0096028c152818303161cac39781cf0e8a0164061c16b07f9023639e82b900a21cc4061827d060e0bfc393888701fa0fc4203808d0e5201cc04c80bf0e81030e11d8735005a090c15f873881830d7439f40bf8e6602fc1fa844900aa04ac286820b044902fe04d80bb8e6604ac02d40b180920bc417b872704260452001c1d1081a01241f9842300b6000c08b8829110d02b6397888f0e51012605887370bc602c439b80490e5a1cc4027870d04be0d5a024c0ad0e7e02ec39480c300921c9c0098017057a026413c817b06b902f6117872e815b1cc435e840d01761ca400f801d015a01b4037872f0e720adc0e18149053102b60248727047205ac058873705f202b444381ba81771cec39884c500921c9c0b3806b01621cdc02382390552101421a81da816301243938047017e02ec07f872d01821ca40b3823900d613141ff841507220e2405e820b015a007c0068013002e007411a822703e6213c3a182db028202c43fa835f04cd030606080c30e8503fe024872701fe02f205fc2a5017a0124393873b054e1ce405f872d01ff083439940bb8e7602f410580490e4e013c38688870176059c3948731107a1cbc38680a300b60fdc21a89128177007c05d827d0092013c386888701460bc439380ad0e2a03fa05dc0490e4e08e405682a505720acc39f87390e7605ac03780a3020202ec0dd410180921c9c15c82f50e7d02f60248727047202b405e82a505720acc39f87390e7605ac03780a305ea117205ec049017a102c1fa804f0e1a1cc444380fd881a016a05fc049003a0aac39f888303e2) (ReplayFast.packedGroup 6 0x12841f288f30bae1b2c34b807906d612940bc82c3073215ac146828f083e1aec09e8342838b01841f28636835b064c184403d838a1bcc0e288eb07b600f40e280bb07ca185c300846d02f2097201ec0bf038a06441f285c90c02185c03c817901e20974000803d00fa0a141c781ac838b0b8c0e2806105ee0afc0ef821b07ca168c43885c0838b0b8c15f819303890bde1f2859a85c70d3c17180cf043621f421f847d07d20f6c10d83e5119a12d41a8824f038e0bdc372435185d61a82171c0cf043621f421f847d090a02fc1ed81df04360f94171824d06ee123c36b434f869e01841ed80cf07ca1924327846d0c610d3e03083e50b9a064c324430987ca175a05fc0bf072a0a7205fc0bf06110d2e1a180c7027a056a183c2ff10d905260a4830710d90a7e430804b05e902fe03080bf02b2018405f82a9053e083e1d0820e853f0aa414f83e507ba1a342d085d30bfa19bc0bc82dd00f2157c21f80c902bb10740ae429f80c20a7a0aac0d310c105260a481548693018419d433d90c20bd413980ac82ab0b3446c834306a2055219dc3e507d2191219cc07101df0e8415840b7816e03ba19ac2d7065d0a1e4268903050d0cce15e8364865f0f4c28f401592360052193c03d0062020c142832180221092145c03d00620a2a18dc579064a159a06bc25101ad0186030831b063b02441b2431b80c20c2e0e3839507ca0fa437b430987ca1a3a15ac8d9056a0bfa183c2b301d90c0e43388d711b10c0603882df85be0d9217fc2cd025202d41a142b98572085a17cc5bb0bd201e435242eb87420baa17bc07106ca0d440f142eb80e2078a16fc17b03e500ce129828b00660baa15cc1e5022202cc102414581d60512159c7f905d101861e8807103460b7c08a8061057206ac12c803503320dc4159893a85eb042412b884685e70edc18186de816302c418d83230ad50b7e03888f504b20b7c49d806184b201c403082f18742026216fc03503460f44135806505720b7c0cc42ed85da1b4c195857285db0c7c1cf42d5859a0b5216fc01d03de1e0216cc07102ea0b6216dc19f03610b6604c826d0b150a1e1a7892283eb0914143414581b2008a083c1f1020d03160a280c480270f4406d81e500e2201c0098825034607d410b811502210b5642b84ae858b019412c42bf87ca16ea15cc1e5100e0ab40598216820b04143c042b383462432098c2c5019e04c416f42b182ea0262156c2251049022609281e7040606540cb8085055a09dc04480d901a20752156c08511c50aae16a8276841f204c0f1c17b013107560f38203032e1fdc09280b501dd01ce05f86290ca61a2c0f185d10d2206dc1b58072817f0aa405f829f043a0f940ea40bf87ca0a7c1558655017e20d410785a10caa0ac4156867e85630c8c0ea420f8b42195410782ad90c20ab406387eb08a610740ab420f82f219fc2af80fb02261e0a05fc8350cee1a3405f832903ab05e42af40bf8cee078c2d083c30562111425f820f07c603e41ca868f02f2157c05f81d50cfe1a141e7834f03350ac622684770fd60ab433f89050cdd0ab609e813f0f261a12155c17305530f9441a42a781fe0d241a6867a853f0f94315429d87ca1a320aac1551235022e0ef808a85370a3c164813f09020cd20a1c143113901a61908068853307b4174428991ee030a13ec27d05120a7414d875a85131f04150875c84fb1d7c3e3829f0f8505960a88164823f1c9408f8786809b013445f4075809a01d204bc04d012d06ee02681ba805b013401640fd809a03f2069c04d01a501be026806e810b01340424279809a0cca13bc04d06e90226026808884cf01341794265809a155a096c04d0259098e026885a84bf013425b4249809a0e4a121c04d067908e60268804846f01343ef40d7809a035a117c04d0ce508b602686ae844f01342ad4225809a1ab2106c04d110105c6026817083eb013425d41f3809a1f8a04cc04d0131008e026802283db01343ed41dd87160d020edc5e103d907660c980cf096a11ec23f8497088207f40ff83ab1241075e10f821b0a85075609f8411089e1faa0bbc28f10e500e6041803d00720bb20b4c04d03b904760bb816881cb0f8408e4053809a039435b404d80a60f94026850280a713fc026c053009a0a220e8c0e905da0eec10240078922126c213842d0882001a0a6c2cd0299038e071887907760ba20e5c3e50cc1072606584848027007c0098807097620920e3c3e50ddd06a630481a90c2107161f2858c812f0f4c1898097077600b2093c3c1024d00b63cc8276805700b401541bb877a0b6c16c8022818b0b6c062407580ea1f8a0d4c61b069a182a0cec349068e19fa0cdc2d3062106360c6819b0a9a0c6c2a4419b863a0ca431d418d8a8e18cc19186348317172410f85368303172c2e382190a6905de17881f50d0e0c842ae416983ea19f20aac04b11d9052e16582e7121e217411d866a828309741bc85ab0192181a09bc01701d904d609a856d0196032430241358ad214c4067853e825704ac4304131912e07f2095c84b0f2504a60a58342824f0f0c1df863c82470f9c36e412188ce1bb2069c0d301c2008a08ec1d10301046e04f81d4823304d43f84115879e0dba084c2cb121504160f886e08207079c25e4101801a10a207fc6790d0a0d2c34040fd807e200a061c0ed01e2)))) (q (q (ReplayFast.packedGroup 6 0x8cc1b28013060a0c04048829300ee149412685290a2e05dc28440478012047c0ca8173044608d40ea8013808605140b482e680130c2c08f8195008607dc04a820b02c608cc0e1884b017e05f406a80e9002600ac088802d00e200f404c82a5056e0af41a080570f6a1e143c587670f7a011c004402d82361edc02c84328027010c04a80bf02fa047c0ca83d3002601c40294013823e031c1008095008602fc0be80d501d2004c1e98195005a014c00d83730e220b0c02a82bf016e141428780870a39014e06a820100a6099c1348280805b047c0638201012a010c05f817d01aa03a40098195005a006c1b9871105860cc402ac5110a5214940438508805b047c1008095008602fc0be80d507a6065c0ca819100a60214033802d04ce09a42638285062e015407c80d908e6040c2358919051e0ad206cc0950466031c1f280d9082604bc1f4857c81b3125c25082490dca17a433286a5073a1c0a009c197002601dc18482770a2214a428b85250a120b1c04340bf80c609642d240598f9a108c22381d304421e9c0d38058816f0cac19284d08147065402182ad04ce07d204ac0bf023e088c1008197032a010c04a83b3076e07b405b409792320f9402d409582fa0b4c0318170811f0f9c37a408991320cfa033c2910471015e233805702420d1c36e405187ca0bb2021c0430272019a021c08f02e6023c0448807018e20940c8887701b6010c29180948087022402181e500a2201c4128259032a06c41308096812b13d427d84f708da13f2047c095104a010c1e981e5011e028c10b8183100e05e402881a301b20404075c01f0669036642380d9118a08fc45e40a382f605e411840958146023c021822302f2043c04a820507760ed40f581e90626010c112827301d502560478223014600fc0bc810f0086065404280eb079e025206fc84704760bd2051c0430446080c1da83bb0412028c40e8095862606cc01f8201032a057c1c481b0811f010c04780df104a201c02881e5009e042c04b809503460e8a06fc08f046a010c40982b1024a037c40e819d04e208b20cec2bd061d03f61f4862c811f05f404787ed00860224412880700a207941e982331096025c18a810d04260b2c45d80fd048e092c3eb409787a6085c0c18097010a09143a186028113022411a410f903a20240874089808602240b8415f88ea0aac011406792760cb2021c15f0086019c104816d1275057e2108042823f20940e240598a7a047a024c65107ce190a021c04900ce0164074857500860ba202cc2550093019c0b6804900b2067413d405980ce05cc05f404980ce05cc0b681d10986003c0d9818500e6201c0ce81b102de057c0b1853d00921c641d182a5057a0c6c1a080ff0fa21f4c02c87d484af0a743454043859e010c12b41e787ca0be2033c2ff01c6079c055806683cf079c0d94291852202620f3c2ff0572088c0b481b1032a08d40f3838c85730bfc403805103ca0ae4172825704820ef410a81b086371c7438f870f0e42002438d42b985fe0b9c43a8233057205a2004c167001106760d1819c85431f243e282a10ec50bfe17f831b065b1084104431b83660bfe17f893b05fe065c0ea81b100e6201c0808259042a1fec05b42ff85fe04e609c830b900e049411a42ff836605e40ca867105e203ac153803d0c490bc60ba825904460bc2051c20303d2028a179c2a90c490ae627e84f509da137c26b834509f10a9e3e6811703ee082c403822108920fd40b182a6823f047c3e6411b8ed21edc08d87be854f1c942658768833b07941e882b881ff0a9c07f819d0d110ad645784d881d706940d84067911a019c075820885270b9c1b287ff0501090e29b83230bb5083e36b83230b0107ee1668133047a0d0a0a6c3a905c104ce16686fb11b104560fc83a707c502761e782cb06790226409808880f7027403d4103838e1bc204fc21903f5002604f80088203079428940dd8bfe0372077c2ff052603dc15a407781de0f440f281a3042e209440380510202065412c853d02661084179811500ee144c0b98243098e247a03bc0ef100e09640d181e507a2085c1d080ab102201dc119887705fe0f9429584e509e6142c26e83450a3103be081822301dd040e0e2823503ce040c3fb81d5029a083c169c17d01560e1c0d840b187ca02c213bc50705a609da184c1e507a2068c10b810d08f20892124c36707720cb41bd422d845a09220b4c3bb05a20b3c0b4414584a609440a282988493092400e8168860b21d4444830704a20a4a137c1971121034e05a80c2817b094c01f82ee809b07b405e80ed0046094402640bd85d202f4069425f84de097a17bc021052d00f6180803c85d71b141948580857f0c1418d428d80ca05c201ec03d061505c60d9876d036102b640083cf04de0b2c0568860807b00f41468071074205c2146c061007a02fe0078234807b00f405f806100e207140ca819706720a3417581ed02fa018c15f42e38cb20c8c2a942bf846a06c40f38386851b075411a425d87520df20e2c7e9046900f601e82eb0c2d00f601e82eb0b6d06b61f48596807b06b40ef821b007a0bac1f283e9038e11cc35085e506d601e40c982dd094a0ebc21e843f05860934250841d07320a342ec834b10cd06b61758348807b00f448e803d0b8a00f449b803d035a071410d8927087a) (q (ReplayFast.packedGroup 6 0x1eec16d8198806f020c0a5807700ae0d6442c861712122464239846b032601e4147874d0eca0bdc0cc402d80de05b4004805d005a01943dd81b1033e21ec42f402d846600dc04080a706b2015c235885912122464239828f00f21d9414b802d1181029e43388d700ed017600483d1034623d406a810703620174032819904f2008405340ff811e1c2201bc0bf0596218c075803680ef0b34044406f80ee01bc005801900120664042c17300a901de198806f80120f7c042806f021e042c1f28077043e03fa03bc3e511ca01dc0c5410b821621bc087808500de046c10f83e501ff03c40c5814100aa23e407f80008237043c042806f11ca0f940c585330ad615cc0c98131046607842aa410f82e6042a042c11b043e042c0378173021e08cc1f2860f031616542fc80850c2a04fc16480bb0286180208dc3e5046601bc085818b0a82064c030855503c20f640b9810f0ae6046c08f857705920fbc2c283d111ea04860688198823f0c142af411b8abe094c07c410b8012042a088c1a31249042e1f2806f07d2185c10f857c80df00240bc806e81b70f4c085819b02ea0d5404c406f87ca01bc0b6806104660fa430b88f30b6e179433080cf032602a41b5847280df0f7c1f2823300de05b403083e9125a16dc330813f029e1e32037c06f0466036a087c10910c203b400e80fd8332015206bc92501661e0205fc1ef017d0356487885d02ea09d409640d1803a07bc0cf87808197035c131405b801200f4068805b01aa0fa406540d582da00fa065c4ab0221016e06883e500b6032a068c173007d016e2678193021d00fe004803d00b6034401f8055032203540ef821b07d222ac34e40d580b600fc07e405b807a034401f80d502f2016a003c00709b10356068803f00aa064406a81df07ca22ac35540d587ca18c2068c11f007f00f41f2803f01aa086c06881790675035606a88f0822314ec2f94101898203b206ac17901a100fe1f2803f00aa040406a8191021f0cec0ef88ab08e5035606a8055032223e408781df124e22ac21e85ef092e232412680f90d25043e2e680790ec5035602a819101aa18dc0ef88ab0d9504061f280cb00aa04042fe80bd06ca066415e817b00320262080c05511f220fc150403f807a1bcc1f2810f07ca1bcc0808055032200fc0d681df11560fa42d9403f80aa06442cd81df03f201540c8843d092e0dfc12682e705de0b4401f817901d90406080810f8436166a080c0550322166c0ef8927115610f42d38497020102fe0cf846880df211c03780be81d30d341ad40df849e0b8205fc0df121d016e10d821f0a89015602a81c7017e0f6c02a83e500b6015405f83e501d20fa448485e500f2064c154828b0e9d03a6004861b065615043dd85fc817f00f41f28055017e0fa448485e501d215f43dd868881d3064c10f80c9013607fc25f843d07c6125c24f40cb87d2186a05fc00900aa185a05bc8eb043e237a03bc5330ad607642bb401787a6211c084886104a203b400e801700ee02761a981e280ab015447a831c81170f94107405580aa00240bc806787ca034202ac03d02f2022c1d0806700aa0f94145817b041a02643d684e480ab00240658055013a020409383e3097e10e41f280e9024101561f2805480eb0ba415982e7119603b2033c03d02f2002403a83e500ce21bc09383e3097e10e409080b7017e044418240bf8282181c44a863680cf0f94004811b00ab03c40a080bf04aa1dbc3be80550326043a00dc01b00cd01be037890e8117002418e808a824b0a244364075810221bc1b2817b00ea0f94001824281d303a429b85cd0b1a027c2e440e98946026c00186010c2a02ec0da87e08117040c1f283e90c2e0cec2f2808b0ded032e065829f01d1043e0878600824316042dd861f013e192208fc3e50c01046e0428111859a052206ec3e50281022e0c9808a81ab07dc127837f093611040884085859a0c1406a808501b904460ff81790281015629b85cd0baa175c1948054817f192436285810b760be417583c307c612fc23b80bf03921b5a087c24f0ced0406127837e81ff165403c860081f321d414940ef87a6043416b892881d30f9433f83230abd039e183886d10ea08f407740db859a036a071c00d01ce059206ec0d510cd01fe43081090596012c19780ec806f042c09d807f006e156206dc0dd011103661ac80ff0f95035602580ee81a312a424340cb87ca19dc194855e817f032c20c847702b6104409e87930dc902de1f184bf08ee076c2d1869911521582051c187109100ee01d8906812b0b8c195831f0aa1021e043863b0792192a043c3cb079a1b62042c02d119604a2023c0470e0101de011808501660c4202cc2b703b901561e181da80a71a44336828f0d05013e15e835e808f198c0db85e6805b0a544458302802709143f3892e801300240bc801304660024021806505e205c2009c0090086019411a8825100e0794068801300e206c410a80a28027002411a80db04de209440380d10106011c02180e3030a0794105806503ee06c410a802d0026028a023c00901c608d4021880701a2031c412819503ca01941e9804f05b2068c15380a300360dcc1de82c311e6210428283250a3a021c28d4013893a144429083190a290026004817b02e6011c0098101002e0992009c0090086047c0ca8173008e) (ReplayFast.packedGroup 6 0x1792028c16d00670144019804f06c900ce058808b10ea21b40fd80b5027a0934063806b007a22dc019849909361074220806d0012030c29c814710620252036c3e510da031c036832302ae05cc2d6406d82ae05cc299406b87ca161c19186da80cf21841b282e9066622c200dc4e100b6138a009c11700360864009405991e2186202bc193104210f425084d48097072c32f4033800e016a010c8a10045004e08b80130012185a00dc021000e006c0198643000e087c00485f2808b001c03340338012001c01983e90be900ce00d8007043e24d200dc007003600860108013005f134c16f40218012004c00388d4802700240b98007002600fc05b4013802600240bd8021043213a402340218026001c0bd84eb008d004e004802f0026086427482de802700bc0b98021000e17d406480130c8e001c0b981810c9a18bc040836b00f20004025803301a604ca019c62f0c9a194431d80e90c7d004e003802f0bea05cc010863b031a18d432385cb115211ec24b80130c5e093c12d8130805f002410f8007091100860108219043a00242c94021800e166410f80090b1d00460108011033100b60f0819309b206dc2488427045100ae07f802d0056192c004862103be1bfc232802f006500e64308093108d00be37f870706d60024232802b0c9618840ef85eb005a16f4353807900721b9c14788b3049a00bc36c808705de0b240638494807317ac01685bd0d4e1bfc383836b00121194015864b0c42077c43782cd0db200e421d842b07aa073416a81790b06044c07d84ac80671b1c01988db03fa244421f837d08fa0532017c24d108e236a016c17301fd00ae384808f02e608cc33385bd001218840f0802b086e109c115813f0dce04f4293870907ce1bd43c98179000900ae2f582330cce002431081e1000e07e40c986fe805300242fd4027800e075c003862904321572012c2c9069a20aa011c67f07ca19f200dc54f07ce152a009c1930025005e0c987ee802700242fa4005800a004c0138017000a004c00d802900c60264152823306c2001c0b98023026a001c3ba8777014a1dc4105807d000206ac012818502fe1dcc07281b9037900a600d81b0804f05cc07840258eea1ddc05282c108e210d445c81c30ee5008e06e80b10ef1004e002801702e600b4009801b00de0c7200dc00503460c72009c2e905de0ecc168825301a20132002c007000a006c015801301e602e405a87cd00c202240124013802e006c01580070ef2001402f8013000e00ac01183d104d6068c068822700fe06ea009c017003600140318013013206ac41f82bb0501008e1ac87cb066e06a4066856f0d7617dc3604013802e006c01580070ef2001402f819f0f9a018409a82330422085441d8025018a06ec009802304820a02012c35900ae1f2a00dc017000a018c0128007004e08cc04c81ab0062212c0c282bd00ee006c03087cf0f5a0f94306401b8036040a013c017000a017c0cf80cb00c61fb404c402580be0a640cf802505d1001612c8005036100961d980a6800b08cc003819f1076009401587b90e461e0c00280f10142212c0b1816f0f121d8404c806b02ce009c152881b039e070c3d54005800e1ee43c1800502d61f2c15e835c804b08541198017004a067c0d982d500e900963f680c0800b001c3c18723041600143bc8029015e224a00bc2df002d003600e800d0331005e08e801702a6001c0b787b90132009439188c312761d843ce802f008a073c3d54025854a001c3dc8233004a1eac022c23303810096050804502a6001c105806d055e073c45c87a5086210bc41d83fb08ae1e0c03d81670ec205843c44017823a001c01280d9024a03c402c8778800f0024041801702e6002c00c800701fa149200bc009002d016606e8134802f005c0bc8082802f005c00380b6808f16a404c40178106011c0b9801700b20c7447a883f091d0166003868a802f05e400b40478466020c0b980070c3a1b542dc866303c21c0402386a3053605ec04c86e303e60162041c007020501d60cc88ef01c501be1e880d680bb16fc06786c880671b1c06785bc805b0eec0f781f105660ba406580ec800f0024037802d046613c4294836b09d201c447484e30152001c063863909b500b616f802d00de00cc004805d0c2e23cc066858880bb002430b88f308e621640c98919049e020c1d68206806708cc016806f0037002400d805d01ce0b2c1e98075125200cc3f9886080eb002403a405d816601742d2817c8167039c08e80b2803705bc04c80d507a60b2c00d80db04da131c18640db82de0b2c26382bb0462219200dc16f003604cc425886081ab05bc06a805706b2070417e847312322164235836b05f60a3c16487b3036e196a06ac8b500ed017613583d101a201740f68023006e0ba2059c05706b2002430b8909123221640c980790f3e23e43b3407f876e0ec44568088802f002400b8861021200dc076401782e6005c03f40a7876e0eec082408391fe037a02ec1a307a2003402f82530f0206bc1dd8816806f07c40598110805b01bc016800b01061402016c1790059001e0c98006805b00dc162802d001201743dd8083107e0c84151405d80ca00240b6883702ea036c077809901ea09b4141403780de1892016c17900de05b401680e101060174004823301ee00da041c00900ca))) (q (ReplayFast.packedGroup 6 0x4c00c400787ce001c11980570095005e00080490042007c00e83270016006414687bb000e08cc0c280430ea1004e0098001002200c400b401b8002007c01b8035003601a401940278002007c020402189de242403c809680030124000802d008a001401f8191008e001c0108029087a10fc479849708fa009c04b4047846a0006016800b00320014022803f032208cc0bc802f03be025c00088f2808b002c028403f8012012430b402d801600643dd801c8043208401081fe800307dc000824f03fa244421f847d004d00a60fb80018002013c016401f803a218400480290596100c00f80ad02322452014c01f051a011a00bc00511ce005a00fc009003e2004023401f90c200a400f8846805308cc0038847121e093411d8029017e0552014c00500e2139c022808d007d008601080cf005101460b68018809f008c067801a809305e4023c00b003100c600880308083011c01d400f8012000e0078002804b00441744017804a228c00b401f8082007a001c16d00060062000c3e7000216d2002c0010009011e00081228033000400c402b800200aa022c00111d1010e00085f0807f0004274403d800214b201dc0010da100e6000869e806f000436e403580021bf2019c0010ca100b600086cc8053000432b40238002189a010c0010b39006e00085c2802b005401080290036039c00080150cd217b400480bb000a064c0108023104210fc23e843d092e1b2402e80270d5100a60008009017617b40028193002a19a401180210b7e04fc2254023801200cc239402182e611ca00ac009000200540ac85be802b000400a86f9046619342f68001017605e4002802300321aa416e80c900f200fa00ac00107ce1c2a008c2cd003500060168173005a0d94000801d005a00440bc800900aa02f4080886d009d0046000801d005a0024430810902e601540cc8183020201940d84001805a05cc0108011001214bc078805511f2079c000401187ca005402d8011097e018400380090052026c05d40298bde00561f28029002a133a014c05b00c2004425f849309b20644042402182f200b2002c037006a00f433185b9000a1b0c010801b027e00a401d81028043040c010886f0da9008601a810303ee0084019c1790045008601a80050d86040c01e866303c2227c01c40058042001400d4021806a07dc0198023007a198c2dc80190192106a002c03503ee00cc011803d0cc616e400c80c9106210dc221810303c21c14292812b0daa00840028646807b00cc00c80090c3a00f42dc80c90bce1a8c03c82330c8e027c01fc15d087d00f60b981028077004c01cc1790afd00de0b986f0806b002430e403382f2040a014c0cf031d00960c981fe8047011400980188037006c23581730036177400486130046001c119865d0dc6015c37440238046009400d86e30c7e077c2d786b9019e17740c981fd087a10fc24b847d0d36009e127825d01bd009600d80230dc611ac2ee81930c7e077c37481790032004c1d7824d01f20072011c0090c26006e1f2801a80430f14245401d84ae007402d801d00420f942e94021802212fc0308009000e095c04d893c803b007411982570ba218a434a83c700421a0c02185fb03be064c348836b0cda014c0128023004e00e433a402786d60b1c1f5401d8ba2194c00485fb003a00cc12b4021805200840ac85d104ae007401a40218b3e008400385d104ae009c01ac6530067015c3484027846600862e88257032618a43368079004e249c21b844305e600840bc80188043077c20f813d0f260082013c02702f20bca017c33b009100461f28233005e00440168173050e006c01984dd0a5613941a2850a806702741b2402d87ca0fa42f28015020500461f48061000e0f9400886d3078200f41f14011800e018401683e500660f8c1e085db00220024307401183260042016c3e50dae00b40bc8580805f0f941f4804b0b9e01840038173038202043d6402d87820c8c1f1400b8012002a00ec00700e5006e376801b0012185200dc01b0bbe00742d886e5007e00540c98061005a07fc21e849709b21baa016c0c902f215da00ec6e50bbe05cc00a401b800e086c3204019805e162200ac00900b608cc03088f107d2072c01684728023018400383e3022a0e94452400b8026045c00182330016003c0be892b010216940d881b303420e3c43d8011050a005413e80368017045c009817b02e6002c00d8264801705cc18e80670742078c00581368007000c00e8019001608d40cc88f4803b045c001803b046a23d401a81a307a20664090801d04be24ea01dc00304b208d2001c86b000605c408b80050362084c1d1809105760c3a001c1170006014408b805f00220664048801d031221ac031805f013208d415d8005046e011c1178151125603cc01d4051822e01442d2888c80a3045c001c003035500de12b803f0cd900c606382e8803f03b4018810d05ae100c01b83d303e20b5c00f80a2806f00c408683d310a209fc0d94031806e03aa001c0ab034e000c412821300a207cc04c82bb0061014647a886a80630c3c002401b81e201c4266877a8007006c05581a703420e840df8031013201c4001401b834a00640558099066608d4007892a8007000c00d4033806605e401ec03d00b6071a01ec23300a20fa41f2803d010201540c280070f5a) (q (ReplayFast.packedGroup 2 0x7400180010016096403280188003003c001801d000200240028023007a006c00c87bb00ca06c400680bd03420132002c00109de002400a802f003e00141b583e700b200ec01c81df07ae0044012809305cd000e02484ef009200240018009005601240138005002a0db404b8617002e03a4003801d051a) (ReplayFast.packedGroup 0 0x92)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14525 : (runProg 6 (evenMask 217) (s14525,get4 s14525 0) p14525).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h36 h64 h79 h84 h88 h92 h96 h104 h108 h116 h117 h120 h127
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u119 := (R (R u120 (R (R (R Z2929 u88 88) u104 104) u116 116) 120) u128 128)
  have u118 := (R (R u120 (R (R (R Z2930 u88 88) u104 104) u116 116) 120) u128 128)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u95 := (R (R u96 (R (R (R Z1654 u88 88) u92 92) u94 94) 96) u128 128)
  have u80 := (R (R u96 (R (R (R Z1658 u88 88) u92 92) u94 94) 96) u128 128)
  have u114 := (R u126 (R u120 (R u118 Z2809 118) 120) 126)
  have u102 := (R u126 (R u120 (R u118 Z2812 118) 120) 126)
  have u86 := (R u126 (R u120 (R u118 Z2813 118) 120) 126)
  have u55 := (R u119 Z2825 119)
  have u124 := (R (R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122) u128 128)
  have u16 := (R u80 Z758 80)
  have u87 := (R u119 (R u95 (R u71 Z1175 71) 95) 119)
  have u31 := (R u95 Z1553 95)
  have good : Claims4 f s14525 := ⟨⟨⟨⟨⟨(R u1 Z5 1),Z1322,Z3385,(R (R Z5372 u102 102) u127 127)⟩,⟨(R (R Z297 u86 86) u102 102),(R (R (R Z1865 u104 104) u108 108) u116 116),Z3716,(R Z5680 u36 36)⟩,⟨Z517,Z2228,(R (R Z4508 u36 36) u124 124),(R (R (R Z5858 u114 114) u117 117) u124 124)⟩,⟨(R u1 Z823 1),Z2613,(R (R Z4893 u114 114) u127 127),Z7212⟩⟩,⟨⟨(R u65 Z33 65),(R (R Z1415 u20 20) u32 32),Z3498,(R Z5410 u124 124)⟩,⟨(R u7 Z340 7),Z1937,Z3801,(R (R Z5737 u102 102) u127 127)⟩,⟨Z555,Z2249,(R Z4668 u124 124),(R (R Z6835 u88 88) u108 108)⟩,⟨(R u84 Z947 84),(R u120 (R u119 Z2857 119) 120),(R (R Z5001 u36 36) u127 127),Z7570⟩⟩,⟨⟨(R u65 Z70 65),(R u65 Z1695 65),Z3570,(R Z5487 u127 127)⟩,⟨(R u65 Z430 65),(R (R Z2055 u36 36) u56 56),Z3861,(R Z5773 u127 127)⟩,⟨Z625,(R (R Z2345 u110 110) u125 125),(R Z4798 u127 127),(R Z6899 u116 116)⟩,⟨(R (R (R Z1073 u86 86) u87 87) u117 117),(R u57 Z3021 57),(R (R Z5053 u117 117) u127 127),(R Z7742 u92 92)⟩⟩,⟨⟨(R u84 Z184 84),(R Z1788 u36 36),Z3649,(R Z5571 u127 127)⟩,⟨Z481,(R (R Z2161 u46 46) u58 58),(R (R Z4232 u86 86) u114 114),(R Z5822 u127 127)⟩,⟨(R u80 Z680 80),Z2454,(R (R Z4858 u102 102) u127 127),(R (R Z6997 u92 92) u108 108)⟩,⟨(R u57 Z1242 57),Z3091,(R (R Z5294 u86 86) u117 117),(R u57 Z1242 57)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R (R Z1340 u92 92) u94 94) u122 122),Z3425,Z5382⟩,⟨(R u7 Z315 7),(R (R (R Z1869 u104 104) u108 108) u116 116),Z3738,(R (R Z5692 u36 36) u127 127)⟩,⟨Z523,Z2234,(R (R Z4548 u102 102) u124 124),(R (R Z5868 u124 124) u127 127)⟩,⟨(R u65 Z847 65),Z2655,(R (R Z4903 u124 124) u127 127),(R (R Z7358 u92 92) u108 108)⟩⟩,⟨⟨(R u1 Z37 1),(R (R (R Z1469 u30 30) u31 31) u61 61),Z3521,(R (R Z5452 u36 36) u124 124)⟩,⟨(R u80 (R u71 Z362 71) 80),(R u7 Z1984 7),Z3808,(R (R (R Z5748 u102 102) u117 117) u124 124)⟩,⟨Z562,Z2258,(R (R Z4716 u117 117) u124 124),Z6885⟩,⟨(R (R (R u84 Z1017 84) u88 88) u92 92),(R u57 Z2945 57),(R Z5019 u124 124),(R (R Z7641 u88 88) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u65 Z1703 65),Z3585,(R (R Z5498 u114 114) u127 127)⟩,⟨Z452,(R u57 Z2095 57),Z3875,(R (R Z5784 u117 117) u124 124)⟩,⟨Z644,Z2404,Z4804,(R Z6949 u92 92)⟩,⟨Z1082,(R u57 Z3032 57),(R (R Z5207 u86 86) u127 127),(R (R (R Z7761 u92 92) u104 104) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1793,Z3675,(R (R Z5582 u117 117) u124 124)⟩,⟨Z485,(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z4308 u124 124),(R (R Z5833 u117 117) u124 124)⟩,⟨(R u7 Z720 7),(R u57 Z2509 57),(R Z4866 u124 124),(R (R Z7032 u108 108) u116 116)⟩,⟨(R u121 Z1270 121),(R u64 (R u62 Z3276 62) 64),(R (R (R Z5302 u86 86) u114 114) u127 127),(R u121 Z1270 121)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u95 Z1378 95),Z3434,Z5390⟩,⟨(R u71 Z319 71),Z1908,Z3775,(R (R (R Z5703 u36 36) u117 117) u124 124)⟩,⟨(R Z541 u79 79),(R Z2238 u108 108),(R Z4584 u124 124),Z6731⟩,⟨Z864,Z2659,(R Z4946 u114 114),(R Z7502 u92 92)⟩⟩,⟨⟨(R u65 Z62 65),(R (R Z1498 u94 94) u125 125),Z3546,(R (R Z5463 u102 102) u127 127)⟩,⟨(R u1 Z398 1),(R u7 Z1995 7),Z3833,Z5754⟩,⟨(R Z569 u16 16),(R (R Z2316 u46 46) u61 61),(R Z4749 u124 124),(R Z6890 u88 88)⟩,⟨(R (R (R (R u84 Z1021 84) u88 88) u92 92) u116 116),(R u121 Z2955 121),(R Z5035 u127 127),Z7667⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1740,Z3594,(R (R Z5508 u124 124) u127 127)⟩,⟨Z469,(R u121 Z2119 121),Z4012,(R Z5800 u124 124)⟩,⟨(R Z651 u79 79),Z2429,Z4817,(R Z6972 u92 92)⟩,⟨(R u7 Z1135 7),(R u121 Z3059 121),(R (R (R Z5256 u36 36) u86 86) u124 124),(R Z7812 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z1802,Z3694,(R Z5663 u36 36)⟩,⟨Z489,Z2189,(R Z4416 u124 124),(R (R Z5841 u114 114) u124 124)⟩,⟨(R u80 Z799 80),(R u121 Z2548 121),(R Z4874 u124 124),(R Z7097 u92 92)⟩,⟨(R u121 Z1277 121),Z3351,(R (R (R Z5312 u86 86) u124 124) u127 127),(R u121 Z1277 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1397,Z3452,(R Z5401 u124 124)⟩,⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z1923 u117 117),Z3782,(R (R Z5724 u102 102) u127 127)⟩,⟨Z548,Z2243,(R Z4648 u127 127),Z6757⟩,⟨(R (R Z915 u86 86) u114 114),(R (R (R Z2740 u54 54) u55 55) u61 61),(R Z4964 u124 124),(R Z7516 u88 88)⟩⟩,⟨⟨(R u65 Z66 65),(R u1 Z1672 1),Z3564,Z5474⟩,⟨(R u65 Z422 65),(R u71 Z2021 71),Z3841,(R Z5766 u124 124)⟩,⟨(R u80 Z583 80),Z2334,Z4790,Z6895⟩,⟨Z1038,(R u121 Z2962 121),(R (R Z5045 u114 114) u124 124),(R (R (R Z7693 u88 88) u92 92) u108 108)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z1763 u102 102) u114 114),Z3642,Z5552⟩,⟨Z476,(R u121 Z2126 121),Z4084,(R Z5809 u124 124)⟩,⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z2450 u79 79) u127 127),(R Z4840 u36 36),(R (R Z6990 u88 88) u116 116)⟩,⟨(R (R Z1206 u32 32) u56 56),(R u64 Z3078 64),(R (R Z5283 u86 86) u124 124),(R (R Z1206 u32 32) u56 56)⟩⟩,⟨⟨Z267,Z1814,Z3710,(R Z5672 u36 36)⟩,⟨Z493,Z2207,(R Z4484 u36 36),(R (R Z5848 u117 117) u124 124)⟩,⟨(R u96 (R u80 Z803 80) 96),(R (R Z2581 u54 54) u58 58),(R Z4883 u114 114),(R (R Z7133 u92 92) u108 108)⟩,⟨(R (R Z1310 u30 30) u58 58),Z3359,(R Z5339 u127 127),(R (R Z1310 u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z1336 u92 92) u94 94) u122 122),Z3386,(R Z5376 u114 114)⟩,⟨(R (R Z298 u86 86) u102 102),(R (R Z1866 u104 104) u108 108),Z3718,(R (R Z5685 u36 36) u124 124)⟩,⟨Z518,Z2230,(R (R Z4510 u36 36) u127 127),(R (R (R Z5859 u114 114) u117 117) u127 127)⟩,⟨(R u65 Z840 65),Z2623,(R Z4896 u124 124),(R (R Z7253 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z34 65),(R (R Z1416 u20 20) u32 32),Z3501,(R (R Z5413 u117 117) u124 124)⟩,⟨(R u7 Z341 7),(R (R Z1949 u46 46) u54 54),Z3803,(R (R (R Z5741 u102 102) u114 114) u124 124)⟩,⟨Z556,Z2252,(R Z4672 u127 127),(R (R Z6844 u92 92) u108 108)⟩,⟨(R u84 Z952 84),(R (R u119 (R (R Z2877 u87 87) u117 117) 119) u127 127),(R (R Z5011 u102 102) u127 127),Z7572⟩⟩,⟨⟨(R u65 Z71 65),(R u65 Z1698 65),Z3572,(R Z5492 u124 124)⟩,⟨(R u65 Z431 65),Z2083,Z3864,(R (R Z5777 u114 114) u124 124)⟩,⟨Z631,(R (R Z2346 u110 110) u125 125),(R Z4801 u36 36),Z6903⟩,⟨(R (R Z1074 u86 86) u117 117),(R u57 Z3022 57),(R (R Z5056 u124 124) u127 127),(R (R Z7743 u92 92) u104 104)⟩⟩,⟨⟨(R u84 Z186 84),(R Z1789 u36 36),Z3651,(R (R Z5575 u114 114) u124 124)⟩,⟨Z482,(R (R Z2162 u46 46) u58 58),(R (R Z4248 u86 86) u124 124),(R (R Z5826 u114 114) u124 124)⟩,⟨(R u80 Z689 80),Z2459,Z4859,(R (R Z6999 u92 92) u116 116)⟩,⟨(R u57 Z1248 57),(R Z3095 u58 58),(R (R Z5296 u86 86) u124 124),(R u57 Z1248 57)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1341,Z3427,Z5383⟩,⟨(R u7 Z316 7),(R (R (R Z1870 u104 104) u108 108) u116 116),Z3739,(R (R (R Z5696 u36 36) u114 114) u124 124)⟩,⟨Z529,Z2235,(R (R Z4552 u102 102) u127 127),(R (R (R Z5871 u117 117) u124 124) u127 127)⟩,⟨(R u65 Z849 65),(R u119 Z2656 119),(R (R Z4935 u86 86) u124 124),(R Z7392 u108 108)⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1470 u30 30) u31 31) u61 61),Z3530,(R (R Z5453 u36 36) u127 127)⟩,⟨(R u80 (R u71 Z365 71) 80),(R u7 Z1986 7),Z3809,(R (R (R Z5749 u102 102) u117 117) u127 127)⟩,⟨Z566,Z2261,(R (R Z4720 u117 117) u127 127),Z6887⟩,⟨(R (R (R (R u84 Z1018 84) u88 88) u92 92) u116 116),(R u57 Z2946 57),(R Z5020 u127 127),(R (R Z7648 u92 92) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u65 Z1704 65),Z3589,(R Z5501 u124 124)⟩,⟨Z453,(R u121 Z2112 121),Z3881,(R (R Z5785 u117 117) u127 127)⟩,⟨(R Z646 u79 79),Z2407,Z4806,Z6953⟩,⟨Z1088,(R u57 Z3033 57),(R (R Z5220 u86 86) u124 124),(R (R Z7763 u92 92) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z1794,Z3677,(R (R Z5586 u124 124) u127 127)⟩,⟨Z486,(R (R Z2186 u108 108) u122 122),(R Z4364 u124 124),(R (R Z5834 u117 117) u127 127)⟩,⟨(R u7 Z723 7),(R u57 Z2512 57),(R Z4867 u127 127),(R Z7043 u92 92)⟩,⟨(R u121 Z1271 121),Z3318,(R (R Z5305 u86 86) u124 124),(R u121 Z1271 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u95 Z1384 95),Z3436,(R Z5395 u124 124)⟩,⟨(R u71 Z322 71),(R (R Z1920 u102 102) u117 117),Z3776,(R (R (R Z5704 u36 36) u117 117) u127 127)⟩,⟨(R Z544 u79 79),(R Z2239 u108 108),Z4596,(R Z6738 u92 92)⟩,⟨Z882,(R Z2663 u116 116),(R Z4950 u124 124),Z7506⟩⟩,⟨⟨(R u65 Z63 65),(R u96 (R u95 Z1580 95) 96),Z3547,Z5464⟩,⟨(R u65 Z415 65),(R u71 Z2016 71),Z3835,(R Z5759 u124 124)⟩,⟨(R u80 Z573 80),(R (R Z2318 u46 46) u61 61),(R Z4750 u127 127),(R Z6891 u92 92)⟩,⟨(R (R (R (R u84 Z1022 84) u88 88) u92 92) u116 116),(R u121 Z2956 121),(R Z5038 u117 117),Z7675⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1753,Z3595,(R (R Z5530 u36 36) u124 124)⟩,⟨Z470,(R u121 Z2121 121),(R Z4044 u124 124),(R Z5801 u127 127)⟩,⟨Z652,Z2432,Z4819,Z6976⟩,⟨(R u7 Z1141 7),(R u121 Z3060 121),(R (R (R Z5257 u36 36) u86 86) u127 127),(R Z7837 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z1805,Z3696,(R Z5665 u36 36)⟩,⟨Z490,Z2194,(R Z4420 u127 127),(R (R Z5842 u114 114) u127 127)⟩,⟨(R u96 (R u80 Z800 80) 96),(R (R Z2556 u114 114) u117 117),(R Z4875 u127 127),(R Z7108 u92 92)⟩,⟨(R u121 Z1279 121),Z3353,Z5320,(R u121 Z1279 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1398,Z3454,(R Z5402 u127 127)⟩,⟨Z334,Z1925,Z3783,(R (R Z5730 u102 102) u124 124)⟩,⟨Z549,Z2245,(R Z4652 u114 114),(R Z6760 u108 108)⟩,⟨(R Z938 u20 20),(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z4965 u127 127),(R (R Z7520 u88 88) u116 116)⟩⟩,⟨⟨(R u65 Z67 65),(R u65 Z1689 65),Z3566,(R Z5479 u124 124)⟩,⟨(R u65 Z424 65),(R u119 (R u71 Z2022 71) 119),Z3854,(R Z5767 u127 127)⟩,⟨(R (R Z596 u92 92) u108 108),Z2336,Z4792,(R Z6896 u104 104)⟩,⟨Z1044,(R u121 Z2963 121),(R (R Z5046 u114 114) u127 127),(R (R (R Z7695 u88 88) u92 92) u116 116)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z1764 u102 102) u114 114),Z3644,(R Z5557 u124 124)⟩,⟨Z478,(R u121 Z2128 121),(R Z4116 u124 124),(R (R Z5813 u117 117) u127 127)⟩,⟨(R (R Z677 u30 30) u46 46),(R (R Z2451 u79 79) u127 127),(R Z4842 u36 36),(R Z6993 u92 92)⟩,⟨(R (R (R Z1207 u20 20) u32 32) u56 56),(R u64 Z3088 64),(R (R Z5284 u86 86) u127 127),(R (R (R Z1207 u20 20) u32 32) u56 56)⟩⟩,⟨⟨Z268,Z1816,Z3712,(R Z5673 u36 36)⟩,⟨Z503,Z2210,(R (R Z4492 u36 36) u114 114),(R (R Z5849 u117 117) u127 127)⟩,⟨(R u96 (R u80 Z804 80) 96),(R (R Z2582 u54 54) u58 58),(R Z4887 u124 124),(R (R Z7135 u92 92) u116 116)⟩,⟨(R (R Z1311 u30 30) u58 58),Z3373,(R (R Z5361 u36 36) u124 124),(R (R Z1311 u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z1337 u92 92) u94 94) u122 122),Z3388,(R Z5380 u124 124)⟩,⟨(R u7 Z306 7),(R (R Z1867 u104 104) u116 116),Z3733,(R (R Z5686 u36 36) u127 127)⟩,⟨Z519,Z2232,(R Z4516 u102 102),(R (R (R Z5862 u114 114) u124 124) u127 127)⟩,⟨(R u65 Z843 65),(R u119 Z2651 119),(R Z4897 u127 127),(R Z7287 u108 108)⟩⟩,⟨⟨Z35,(R (R Z1419 u20 20) u32 32),Z3505,(R (R Z5414 u117 117) u127 127)⟩,⟨(R u7 Z344 7),Z1977,Z3805,(R (R (R Z5742 u102 102) u114 114) u127 127)⟩,⟨Z560,Z2254,(R (R Z4688 u114 114) u124 124),(R (R Z6879 u108 108) u116 116)⟩,⟨(R Z969 u87 87),(R u57 Z2939 57),(R Z5015 u114 114),(R (R Z7593 u92 92) u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u65 Z1700 65),Z3574,(R Z5493 u127 127)⟩,⟨Z436,(R u57 Z2086 57),Z3866,(R (R Z5778 u114 114) u127 127)⟩,⟨Z632,Z2401,(R Z4802 u102 102),(R Z6906 u88 88)⟩,⟨Z1077,(R u57 Z3030 57),(R Z5201 u86 86),(R (R Z7746 u92 92) u116 116)⟩⟩,⟨⟨(R u84 Z187 84),(R Z1790 u36 36),Z3671,(R (R Z5576 u114 114) u127 127)⟩,⟨Z483,Z2171,(R (R Z4252 u86 86) u127 127),(R (R Z5827 u114 114) u127 127)⟩,⟨(R (R Z703 u94 94) u110 110),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),Z4861,Z7024⟩,⟨(R u121 Z1265 121),(R u64 (R u62 Z3265 62) 64),(R (R Z5297 u86 86) u127 127),(R u121 Z1265 121)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1349,Z3428,(R Z5388 u124 124)⟩,⟨(R u7 Z317 7),Z1871,Z3756,(R (R (R Z5697 u36 36) u114 114) u127 127)⟩,⟨Z535,(R Z2236 u108 108),Z4556,Z6713⟩,⟨(R u65 Z851 65),(R u119 Z2657 119),(R (R Z4936 u86 86) u127 127),(R (R Z7393 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z39 1),(R (R Z1472 u30 30) u61 61),Z3534,(R Z5457 u102 102)⟩,⟨Z387,(R u7 Z1990 7),Z3823,(R (R (R Z5752 u102 102) u124 124) u127 127)⟩,⟨(R Z567 u16 16),Z2295,(R (R Z4732 u124 124) u127 127),Z6888⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R u57 Z2947 57),(R Z5028 u127 127),(R (R Z7650 u92 92) u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1712,Z3591,(R (R Z5504 u117 117) u124 124)⟩,⟨Z456,(R u121 Z2115 121),Z3976,(R (R Z5788 u124 124) u127 127)⟩,⟨(R Z647 u79 79),Z2413,(R Z4811 u124 124),Z6956⟩,⟨(R (R Z1101 u30 30) u54 54),(R u57 Z3034 57),(R (R Z5221 u86 86) u127 127),(R (R (R Z7764 u92 92) u108 108) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z1796,Z3679,(R (R (R Z5661 u36 36) u102 102) u124 124)⟩,⟨Z487,(R (R Z2187 u110 110) u122 122),(R Z4376 u36 36),(R (R Z5837 u124 124) u127 127)⟩,⟨(R u96 (R u80 Z796 80) 96),(R u57 Z2518 57),Z4868,(R Z7049 u108 108)⟩,⟨(R u121 Z1274 121),Z3322,(R (R (R Z5308 u86 86) u117 117) u124 124),(R u121 Z1274 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u95 Z1385 95),Z3443,(R Z5396 u127 127)⟩,⟨(R u71 Z326 71),(R (R Z1921 u102 102) u117 117),Z3778,(R (R (R Z5707 u36 36) u124 124) u127 127)⟩,⟨(R Z545 u79 79),(R Z2240 u108 108),(R Z4616 u124 124),(R Z6744 u108 108)⟩,⟨(R u84 Z892 84),Z2668,(R Z4951 u127 127),(R Z7510 u116 116)⟩⟩,⟨⟨(R u65 Z64 65),(R (R u95 (R (R Z1605 u79 79) u87 87) 95) u127 127),Z3550,(R Z5471 u124 124)⟩,⟨(R u65 Z418 65),(R u71 Z2018 71),Z3837,(R Z5760 u127 127)⟩,⟨Z574,(R (R Z2320 u46 46) u61 61),(R (R Z4782 u86 86) u124 124),Z6893⟩,⟨Z1023,(R u121 Z2957 121),(R Z5040 u124 124),(R Z7682 u108 108)⟩⟩,⟨⟨Z141,(R (R Z1759 u102 102) u114 114),Z3613,(R (R Z5531 u36 36) u127 127)⟩,⟨Z472,(R u121 Z2123 121),Z4060,(R (R Z5805 u114 114) u124 124)⟩,⟨Z657,Z2438,(R Z4825 u127 127),(R Z6977 u104 104)⟩,⟨(R (R Z1203 u20 20) u32 32),(R (R Z3069 u124 124) u127 127),(R (R (R Z5267 u86 86) u102 102) u127 127),(R (R Z7843 u104 104) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z1808,Z3707,(R (R Z5670 u36 36) u124 124)⟩,⟨Z491,Z2196,(R (R Z4472 u36 36) u102 102),(R Z5845 u124 124)⟩,⟨(R u96 (R u80 Z801 80) 96),Z2563,Z4876,(R (R Z7118 u88 88) u92 92)⟩,⟨(R u121 Z1280 121),Z3355,(R Z5325 u124 124),(R u121 Z1280 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1404,Z3456,(R (R Z5406 u114 114) u124 124)⟩,⟨(R u7 Z335 7),Z1928,Z3797,(R (R Z5734 u102 102) u117 117)⟩,⟨Z550,Z2246,(R Z4660 u117 117),(R Z6775 u108 108)⟩,⟨(R Z940 u20 20),(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z4977 u124 124),(R (R Z7527 u92 92) u108 108)⟩⟩,⟨⟨(R u65 Z68 65),(R u65 Z1692 65),Z3568,(R Z5480 u127 127)⟩,⟨(R u65 Z427 65),(R u119 (R u71 Z2023 71) 119),Z3858,(R Z5768 u114 114)⟩,⟨Z599,(R (R Z2342 u110 110) u125 125),(R Z4793 u114 114),(R Z6897 u108 108)⟩,⟨Z1046,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5049 u124 124),(R (R Z7727 u88 88) u108 108)⟩⟩,⟨⟨(R u84 Z181 84),Z1765,Z3645,(R Z5564 u124 124)⟩,⟨Z479,(R (R Z2157 u46 46) u58 58),(R Z4120 u127 127),(R (R Z5816 u124 124) u127 127)⟩,⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z2452 u79 79) u127 127),(R (R Z4847 u36 36) u124 124),(R Z6995 u92 92)⟩,⟨Z1235,(R u64 Z3089 64),(R (R Z5290 u86 86) u124 124),Z1235⟩⟩,⟨⟨(R Z294 u86 86),Z1817,Z3713,(R (R Z5678 u36 36) u124 124)⟩,⟨Z514,Z2212,(R (R Z4500 u36 36) u117 117),(R (R Z5852 u124 124) u127 127)⟩,⟨(R u80 (R Z806 u79 79) 80),(R (R Z2585 u54 54) u58 58),(R Z4888 u127 127),(R Z7150 u116 116)⟩,⟨(R (R Z1313 u30 30) u58 58),Z3382,(R (R Z5362 u36 36) u127 127),(R (R Z1313 u30 30) u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z1339 u94 94) u122 122),Z3422,(R Z5381 u127 127)⟩,⟨(R u7 Z314 7),(R (R Z1868 u108 108) u116 116),Z3737,(R (R Z5691 u36 36) u124 124)⟩,⟨Z522,Z2233,(R Z4528 u102 102),(R (R Z5864 u117 117) u124 124)⟩,⟨(R u65 Z845 65),(R u119 Z2652 119),(R (R Z4900 u117 117) u127 127),(R (R Z7288 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z36 1),Z1447,Z3517,(R (R Z5417 u124 124) u127 127)⟩,⟨(R u71 Z361 71),(R u7 Z1981 7),Z3806,(R (R Z5745 u102 102) u124 124)⟩,⟨Z561,Z2255,(R Z4704 u124 124),Z6884⟩,⟨(R u84 Z999 84),(R u57 Z2941 57),(R Z5017 u117 117),(R (R Z7628 u108 108) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u65 Z1701 65),Z3583,(R (R Z5497 u114 114) u124 124)⟩,⟨Z440,(R u57 Z2089 57),Z3868,(R Z5781 u124 124)⟩,⟨Z635,Z2402,Z4803,Z6920⟩,⟨Z1079,(R u57 Z3031 57),(R (R Z5206 u86 86) u124 124),(R (R Z7754 u92 92) u104 104)⟩⟩,⟨⟨Z189,Z1791,Z3674,(R Z5579 u124 124)⟩,⟨Z484,(R (R (R Z2183 u108 108) u110 110) u122 122),Z4276,(R Z5830 u124 124)⟩,⟨(R u7 Z716 7),Z2507,(R Z4862 u114 114),(R Z7031 u108 108)⟩,⟨(R u121 Z1268 121),(R u64 (R u62 Z3267 62) 64),(R (R (R Z5301 u86 86) u114 114) u124 124),(R u121 Z1268 121)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z1364 u31 31),Z3433,(R Z5389 u127 127)⟩,⟨(R u71 Z318 71),Z1879,Z3763,(R (R Z5701 u36 36) u127 127)⟩,⟨(R Z540 u79 79),(R Z2237 u108 108),Z4564,(R Z6727 u108 108)⟩,⟨(R u65 Z853 65),(R u119 Z2658 119),Z4937,Z7498⟩⟩,⟨⟨(R u1 Z41 1),(R u95 Z1487 95),Z3545,(R (R Z5462 u102 102) u124 124)⟩,⟨(R u1 Z389 1),(R u7 Z1992 7),Z3830,Z5753⟩,⟨(R Z568 u16 16),Z2310,(R Z4745 u114 114),Z6889⟩,⟨(R (R (R u84 Z1020 84) u92 92) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5034 u124 124),Z7660⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1729,Z3593,(R (R Z5505 u117 117) u127 127)⟩,⟨Z459,(R u121 Z2117 121),Z3988,(R Z5794 u124 124)⟩,⟨(R Z649 u79 79),Z2428,(R Z4812 u127 127),(R Z6957 u116 116)⟩,⟨(R u7 Z1132 7),(R u121 Z3058 121),(R (R Z5234 u86 86) u127 127),(R (R Z7766 u92 92) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z1799,Z3691,(R (R (R Z5662 u36 36) u102 102) u127 127)⟩,⟨Z488,(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z4408 u117 117),(R (R Z5839 u114 114) u117 117)⟩,⟨(R u96 (R u80 Z798 80) 96),(R u121 Z2547 121),Z4869,(R Z7093 u116 116)⟩,⟨(R u121 Z1276 121),Z3326,(R (R (R Z5309 u86 86) u117 117) u127 127),(R u121 Z1276 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z1391 u92 92),Z3446,(R Z5399 u117 117)⟩,⟨(R u71 Z329 71),(R (R Z1922 u102 102) u117 117),Z3780,(R (R Z5716 u102 102) u127 127)⟩,⟨Z546,Z2241,(R Z4644 u124 124),(R Z6754 u92 92)⟩,⟨(R u84 Z904 84),(R (R (R Z2691 u20 20) u36 36) u56 56),Z4959,(R (R Z7512 u88 88) u92 92)⟩⟩,⟨⟨(R u65 Z65 65),(R u1 Z1663 1),Z3563,(R Z5472 u127 127)⟩,⟨(R u65 Z421 65),(R u119 (R u71 Z2019 71) 119),Z3840,Z5761⟩,⟨(R u80 Z577 80),Z2332,(R (R Z4783 u86 86) u127 127),Z6894⟩,⟨Z1032,(R u121 Z2961 121),(R Z5041 u127 127),(R (R Z7683 u108 108) u116 116)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z1761 u102 102) u114 114),Z3620,(R Z5549 u124 124)⟩,⟨Z473,(R u121 Z2125 121),(R Z4076 u36 36),(R (R Z5806 u114 114) u127 127)⟩,⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z2449 u79 79),(R Z4839 u36 36),(R Z6980 u116 116)⟩,⟨(R (R Z1205 u20 20) u56 56),(R u64 Z3077 64),(R (R Z5276 u86 86) u127 127),(R (R Z1205 u20 20) u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1813,Z3708,(R (R Z5671 u36 36) u127 127)⟩,⟨Z492,Z2198,(R Z4476 u36 36),(R Z5846 u127 127)⟩,⟨(R u80 Z802 80),Z2576,(R Z4882 u127 127),(R (R Z7132 u92 92) u104 104)⟩,⟨Z1288,Z3357,(R Z5326 u127 127),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1410,Z3458,(R (R Z5407 u114 114) u127 127)⟩,⟨(R u7 Z337 7),Z1931,Z3799,(R (R Z5736 u102 102) u124 124)⟩,⟨Z554,Z2248,(R Z4666 u124 124),(R Z6825 u108 108)⟩,⟨(R u84 Z945 84),(R (R Z2744 u54 54) u61 61),(R (R Z5000 u36 36) u124 124),(R Z7561 u108 108)⟩⟩,⟨⟨(R u65 Z69 65),(R u65 Z1694 65),Z3569,(R Z5486 u124 124)⟩,⟨(R u65 Z428 65),(R (R Z2053 u36 36) u56 56),Z3859,(R Z5772 u124 124)⟩,⟨Z609,(R (R Z2344 u110 110) u125 125),(R Z4797 u124 124),Z6898⟩,⟨(R (R (R Z1072 u86 86) u87 87) u117 117),(R u57 Z3019 57),(R (R Z5052 u117 117) u124 124),(R (R (R Z7728 u88 88) u108 108) u116 116)⟩⟩,⟨⟨(R u84 Z183 84),(R Z1787 u36 36),Z3647,(R Z5570 u124 124)⟩,⟨Z480,(R (R Z2159 u46 46) u58 58),(R (R Z4208 u36 36) u86 86),(R Z5821 u124 124)⟩,⟨(R u80 Z679 80),(R (R Z2453 u79 79) u127 127),(R (R Z4848 u36 36) u127 127),(R (R Z6996 u92 92) u104 104)⟩,⟨(R u57 Z1239 57),(R u64 Z3090 64),(R (R Z5291 u86 86) u127 127),(R u57 Z1239 57)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z1848,Z3715,(R (R Z5679 u36 36) u127 127)⟩,⟨Z515,Z2226,(R (R Z4506 u36 36) u124 124),(R (R Z5855 u114 114) u124 124)⟩,⟨Z811,(R (R Z2586 u54 54) u58 58),(R (R Z4892 u114 114) u124 124),(R Z7204 u88 88)⟩,⟨(R (R Z1314 u30 30) u58 58),Z3384,(R (R Z5371 u102 102) u124 124),(R (R Z1314 u30 30) u58 58)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14525 ok14525)
