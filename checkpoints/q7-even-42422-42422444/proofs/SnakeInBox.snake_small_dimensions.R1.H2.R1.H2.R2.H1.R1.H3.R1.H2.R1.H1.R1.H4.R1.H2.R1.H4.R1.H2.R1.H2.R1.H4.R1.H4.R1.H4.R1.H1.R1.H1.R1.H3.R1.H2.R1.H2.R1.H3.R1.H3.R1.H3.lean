import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1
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
private def s14121 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 828747003898052630) (lf 155653) (lf 155653)) (lf 12148170899) (lf 16040911055) (lf 9329000534)) (node (lf 1695879) (lf 12953575607) (lf 3227913) (lf 7084387488397454164012)) (node (lf 1286173) (lf 990906280989769924) (lf 3440993) (lf 100063075106870)) (node (lf 56628540203047) (lf 193520556818464) (lf 819754097288069172) (lf 119854284357718))) (node (node (node (lf 1409359877) (lf 8191102050933888303130) (lf 1409359877) (lf 1409359877)) (lf 34638307581975) (lf 2023603) (lf 125353654567012)) (node (lf 14027202705) (lf 7121298999747529801888) (lf 3277083) (lf 94564443144236)) (node (lf 2080595991) (lf 1712209) (lf 3424633) (lf 1026922977138868282)) (node (lf 90068884478223274941366282) (lf 55531981545509) (lf 837769595309211702) (lf 1035953265735155812))) (node (node (node (lf 1630343) (lf 8191291214212866113584) (lf 1630343) (lf 1630343)) (lf 12953526455) (lf 16577781943) (lf 9329115248)) (node (lf 10182836931262867980292) (lf 15235342531) (lf 3359031) (lf 819754095744565300)) (node (lf 12953329809) (lf 14698569875) (lf 9060614155) (lf 1026926275673751616)) (node (lf 846771849111306380) (lf 61029808136231) (lf 1035930177937129530) (lf 720658405899026440))) (node (node (lf 112710479126669) (lf 12685107381) (lf 140753999085758) (lf 85769021194268)) (node (lf 1515669) (lf 15503777987) (lf 3260743) (lf 98963563479092)) (node (lf 11611185315) (lf 999920078253867210) (lf 819749699509993516) (lf 1026932873280389196)) (node (lf 11879702701) (lf 7181459531) (lf 112159246647372) (lf 891817184522125320)))) (node (node (node (node (lf 1106053) (lf 7305631311597431685142) (lf 1106053) (lf 1106053)) (lf 12550824083) (lf 13577312605488242360368) (lf 1026940570868416602)) (node (lf 5435957261) (lf 12819325087) (lf 3244301) (lf 837764096207568940)) (node (lf 1279039888305635348) (lf 990906280989720716) (lf 3309923) (lf 100063075188790)) (node (lf 15503646887) (lf 7181492323) (lf 98965106884660) (lf 126451354222678))) (node (node (node (lf 2483200005) (lf 7305703374689027883040) (lf 2483200005) (lf 2483200005)) (lf 11437512780695877238806) (lf 1108019663920054450) (lf 125353654616164)) (node (lf 5570224147) (lf 9445602264933327044768) (lf 3244321) (lf 981879284283686956)) (node (lf 10805829787) (lf 12396716465226540220432) (lf 3539321) (lf 918839883542921280)) (node (lf 783720904639398026) (lf 6778560549) (lf 100064618528822) (lf 125352379547748))) (node (node (lf 145136608681990) (lf 12953526453) (lf 25233924200) (lf 8412490002516081475612)) (node (lf 12147990677) (lf 11953940561512599404548) (lf 3391803) (lf 864790090273521716)) (node (lf 6644080675) (lf 1531270608053633044) (lf 819740903148535836) (lf 105560633327680)) (node (lf 4228259887) (lf 8781695141208057757862) (lf 105562445086784) (lf 855766396733407240))) (node (node (lf 112711552835717) (lf 12953559213) (lf 2105537) (lf 1026906484464451612)) (node (lf 32437539397651) (lf 1908933) (lf 3391829) (lf 1035926877456089140)) (node (lf 12148121765) (lf 14832853197) (lf 94567060373548) (lf 112157703094348)) (node (lf 106114751766673) (lf 876645) (lf 119855827861588) (lf 1044943972181000200)))) (node (node (node (node (lf 1335431) (lf 8560081966206000955414) (lf 1335431) (lf 1335431)) (lf 9002857885867424759972) (lf 811059) (lf 125353386082400)) (node (lf 3288604689) (lf 1581121) (lf 3260687) (lf 864785693971841068)) (node (lf 8117414157133615939732) (lf 5302214727) (lf 3482023) (lf 918836586081779770)) (node (lf 15637881009) (lf 15504023779) (lf 1026919680147488820) (lf 1026940569861783642))) (node (node (node (lf 13221666949) (lf 8191147093527231856678) (lf 13221666949) (lf 13221666949)) (lf 9076653869361651925158) (lf 8121147495) (lf 126452897808486)) (node (lf 14161240211) (lf 5033746499) (lf 3195179) (lf 1026915280154820652)) (node (lf 14966579355) (lf 1728595) (lf 3383707) (lf 105560230494272)) (node (lf 26941055131685) (lf 1099004218327990436) (lf 1035927978913873974) (lf 16443179016))) (node (node (lf 1155211) (lf 1414164371814629402) (lf 140753864720572) (lf 810733702350274588)) (node (lf 47832446984211) (lf 15369609413) (lf 3408193) (lf 918833287144243252)) (node (lf 11476967587) (lf 52232641372183) (lf 981870489734168604) (lf 112157300277324)) (node (lf 11745452199) (lf 62129454243941) (lf 1026926277217255488) (lf 101165807435784))) (node (node (lf 81605370723245044590002182) (lf 12684992669) (lf 3260675) (lf 85769424027676)) (node (lf 102815008792731) (lf 120410416455883) (lf 3359063) (lf 864791191529979958)) (node (lf 15369412773) (lf 53332690034775) (lf 94567060471852) (lf 7516979284)) (node (lf 3691421747) (lf 925773) (lf 9060565076) (lf 6125012663782550487052)))) (node (node (node (node (lf 1597587) (lf 8560145016600784257046) (lf 1597587) (lf 1597587)) (lf 9002857885867424645268) (lf 2007267) (lf 9060679776)) (node (lf 11879456909) (lf 1441187619047604256) (lf 3162391) (lf 94564443127852)) (node (lf 2214846491) (lf 13893198023) (lf 3539315) (lf 102262098280506)) (node (lf 127555698294950) (lf 1876069) (lf 98963563118599) (lf 125351842578528))) (node (node (node (lf 319495) (lf 7305766428382346068006) (lf 319495) (lf 319495)) (lf 9076653868811560468630) (lf 7986798647) (lf 9329049706)) (node (lf 46732801122323) (lf 14161584323) (lf 3391797) (lf 1035922479812231212)) (node (lf 53330676293649) (lf 5839151171) (lf 9060384779) (lf 1035933474257371200)) (node (lf 97318390292621) (lf 57731273252903) (lf 102263641767994) (lf 134702523777060))) (node (node (lf 1155085) (lf 855787295844155546) (lf 16577847519) (lf 864776897476165660)) (node (lf 12282159251) (lf 56630687883331) (lf 3547567) (lf 98963160743988)) (node (lf 1351717) (lf 1558297154224275530) (lf 85770967580700) (lf 112157703012428)) (node (lf 1450033) (lf 15638257893) (lf 112159246417996) (lf 999890383049900040))) (node (node (lf 1695889) (lf 35738356211759) (lf 3514795) (lf 810742498040643628)) (node (lf 6862900449933387776138) (lf 1679437) (lf 3440987) (lf 100063075008566)) (node (lf 125905692565637) (lf 14967070927) (lf 94567060602924) (lf 126451354222676)) (node (lf 3959840787) (lf 630829) (lf 9060483158) (lf 6124994653782087483412))))) (node (node (node (node (node (lf 548875) (lf 6125039690877872898070) (lf 548875) (lf 548875)) (lf 12550856883) (lf 16040911023) (lf 9060614230)) (node (lf 1433759) (lf 12953575599) (lf 3260681) (lf 837764094328520748)) (node (lf 18143888236565) (lf 936861435992506508) (lf 3490145) (lf 1026920777712959542)) (node (lf 10847144907794593103878) (lf 193520556703776) (lf 837768495797583924) (lf 1035953265466703958))) (node (node (node (lf 2483101701) (lf 8191210137324945391642) (lf 2483101701) (lf 2483101701)) (lf 11437260579116744491030) (lf 1859795) (lf 125351842578439)) (node (lf 1543675923) (lf 9445602264933595545776) (lf 3375389) (lf 94565114232876)) (node (lf 4228112411) (lf 62128917192783) (lf 3449251) (lf 1026922977675739194)) (node (lf 102816082665643) (lf 7047258181) (lf 864791193073483830) (lf 1035953266137808996))) (node (node (node (lf 1188959098322862084) (lf 891817192172601406) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 12953526455) (lf 206716307161192) (lf 6862963500321660567580)) (node (lf 10182981046450943836164) (lf 8338874188302428700867) (lf 3408183) (lf 837768493851426868)) (node (lf 864779649745649808) (lf 119860928987282) (lf 9060679691) (lf 1026926276210622528)) (node (lf 846773498580074636) (lf 108203214782563847118798918) (lf 102263910432826) (lf 747680004065902600))) (node (node (lf 112711552868493) (lf 12685107373) (lf 140753998954686) (lf 85769021210652)) (node (lf 1515681) (lf 15503843527) (lf 3293511) (lf 8486529193584326639668)) (node (lf 12148056227) (lf 999920078253867162) (lf 837764092583575559) (lf 1035940071595622476)) (node (lf 12953460911) (lf 7181459499) (lf 112159515082828) (lf 999903577189629960)))) (node (node (node (node (lf 1204357) (lf 828753600967917590) (lf 1204357) (lf 1204357)) (lf 1482805) (lf 974931) (lf 1035947770123173978)) (node (lf 2214731785) (lf 12819292335) (lf 3162383) (lf 864785692227010604)) (node (lf 1279039888305635340) (lf 1695823) (lf 3457383) (lf 100063612108854)) (node (lf 15637815463) (lf 6913024067) (lf 98965106901044) (lf 7517061206))) (node (node (node (lf 4630683653) (lf 8191147090228696973344) (lf 4630683653) (lf 4630683653)) (lf 11437512784544503480342) (lf 2007269) (lf 125353386246244)) (node (lf 14161191059) (lf 9445602263833815416992) (lf 3277089) (lf 94565114314796)) (node (lf 12819112095) (lf 14027448525) (lf 3187075) (lf 918839884214009920)) (node (lf 837765199746654346) (lf 1099005867797004484) (lf 981884783385329718) (lf 126451354255462))) (node (node (lf 106507) (lf 1515701) (lf 2105589) (lf 774704904928591900)) (node (lf 12147925125) (lf 13758931139) (lf 3522875) (lf 864790090944610356)) (node (lf 2886000675) (lf 186922681532436) (lf 918820094950866972) (lf 105561170247744)) (node (lf 3154468903) (lf 9076843046387410583718) (lf 105562176667712) (lf 891795194289242120))) (node (node (lf 112711552966797) (lf 12953559197) (lf 3162371) (lf 1026906485001322524)) (node (lf 50031738724379) (lf 1908945) (lf 3424597) (lf 98963563561012)) (node (lf 11611185285) (lf 14832853149) (lf 94567328809004) (lf 112158239965260)) (node (lf 12953460881) (lf 876621) (lf 9060483156) (lf 1071978764487606280)))) (node (node (node (node (lf 1597575) (lf 855785094336987158) (lf 1597575) (lf 1597575)) (lf 9002857885867424759956) (lf 679987) (lf 126452897726560)) (node (lf 5436088337) (lf 35738356162593) (lf 3178773) (lf 8412634126500250615852)) (node (lf 8117414157133615939724) (lf 6375989319) (lf 3359091) (lf 102261695610938)) (node (lf 101166882275492) (lf 15369789635) (lf 1035926879402246196) (lf 119854284488794))) (node (node (node (lf 1105927) (lf 8781442903887011250214) (lf 1105927) (lf 1105927)) (lf 9076653869361651925142) (lf 8121147479) (lf 126451354222603)) (node (lf 7748434236364146507923) (lf 5570617411) (lf 3244331) (lf 1026915280557473836)) (node (lf 1318945) (lf 5839167571) (lf 85770966892555) (lf 105560633147456)) (node (lf 3288703019) (lf 1099005867796758692) (lf 100064618692662) (lf 134702523662358))) (node (node (lf 1269899) (lf 1414162721943142426) (lf 17249001695) (lf 819740901202378780)) (node (lf 47832447049751) (lf 13758931077) (lf 3440961) (lf 918833287546896436)) (node (lf 11476983971) (lf 12618104422856248672326) (lf 1026906486007955484) (lf 112157702930508)) (node (lf 12819226795) (lf 66527500755045) (lf 105562176831552) (lf 792724797103849480))) (node (node (lf 1187975) (lf 1564735) (lf 3293443) (lf 85769960947740)) (node (lf 102814874558611) (lf 120410282221763) (lf 3408215) (lf 918834386655871030)) (node (lf 15369281669) (lf 53332690001999) (lf 1026915282100977708) (lf 125351439925332)) (node (lf 3959857203) (lf 925741) (lf 9060614228) (lf 7010456379322219577356)))) (node (node (node (node (lf 1597603) (lf 8560181045397803286550) (lf 1597603) (lf 1597603)) (lf 1499191) (lf 2007251) (lf 1035953267681312868)) (node (lf 14026940557) (lf 175926222913568) (lf 3227927) (lf 1026915279752036396)) (node (lf 2214846487) (lf 14966972619) (lf 3252619) (lf 102261695709242)) (node (lf 127555698294948) (lf 7047258211) (lf 98965107114036) (lf 125352379449440))) (node (node (node (lf 581639) (lf 909828291207708714) (lf 581639) (lf 581639)) (lf 106115288719541) (lf 7986667575) (lf 9060679786)) (node (lf 29139004465157) (lf 15235326147) (lf 3424565) (lf 94565517049900)) (node (lf 10625612834976808796176) (lf 5839151123) (lf 9060401163) (lf 105560230592576)) (node (lf 846773498580123812) (lf 61029808365639) (lf 102263641784378) (lf 134702523793446))) (node (node (lf 80999653353768227677749252) (lf 846779546229620890) (lf 16577847487) (lf 864776897878818844)) (node (lf 819742003734659206) (lf 56630687948871) (lf 3195205) (lf 98963563397172)) (node (lf 55528894275619) (lf 1558297154224275482) (lf 85770967646236) (lf 8486529206778466173004)) (node (lf 62126769446959) (lf 15638257893) (lf 112159246434380) (lf 891809487940616200))) (node (node (lf 1695883) (lf 35738356211743) (lf 3547567) (lf 810742498443296812)) (node (lf 8043492070650799079562) (lf 44535388872717) (lf 3277151) (lf 1035927976699150390)) (node (lf 125906229436549) (lf 122610177917086) (lf 94567329038380) (lf 7517061204)) (node (lf 12282405043) (lf 1957999) (lf 125353386082390) (lf 828744804740546580))))) (node (node (node (node (node (lf 286739) (lf 6493974572352735019030) (lf 286739) (lf 286739)) (lf 12282388627) (lf 131407076245678) (lf 9060679766)) (node (lf 7600842271574581133446) (lf 12953575583) (lf 3178765) (lf 837764095133827116)) (node (lf 15944730714125) (lf 990906280989769868) (lf 3514795) (lf 1026920778115612726)) (node (lf 12282290339) (lf 1859683) (lf 864790093561856052) (lf 125351439925334))) (node (node (node (lf 4630585349) (lf 828753601639006240) (lf 4630585349) (lf 4630585349)) (lf 11437512784544503578662) (lf 1859763) (lf 125353386180708)) (node (lf 1812111379) (lf 9445602264933595545760) (lf 3391773) (lf 94565516886060)) (node (lf 6375596055) (lf 62128917192781) (lf 3473785) (lf 102262098444346)) (node (lf 102815948431523) (lf 7047258149) (lf 918834388602028086) (lf 125351842627684))) (node (node (node (lf 1188959098322862084) (lf 1071965575314260038) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1515703) (lf 206716307161192) (lf 774704903452196892)) (node (lf 12147925139) (lf 1613893) (lf 3522871) (lf 837768494254080052)) (node (lf 2617548835) (lf 186922681647172) (lf 774704906874748956) (lf 1035933474525855808)) (node (lf 3288719403) (lf 108203214782563847118798886) (lf 102263642062906) (lf 792716001010696200))) (node (node (lf 95118293049477) (lf 12685107357) (lf 140753462083774) (lf 8486529180390187106332)) (node (lf 101165808402580) (lf 1035941177349128326) (lf 3178833) (lf 1026919678201331764)) (node (lf 15369281699) (lf 999920078253801626) (lf 837764098019508268) (lf 1035940071998275660)) (node (lf 12953460909) (lf 58830516477995) (lf 112159246712908) (lf 936857579513495560)))) (node (node (node (node (lf 1597573) (lf 7305658333195195957270) (lf 1597573) (lf 1597573)) (lf 169328347856932) (lf 974899) (lf 119855828041818)) (node (lf 3288473609) (lf 12819292319) (lf 3211535) (lf 8486367059599694495788)) (node (lf 88521223397517) (lf 5436465223) (lf 3285391) (lf 864793389479493690)) (node (lf 15637815461) (lf 6913024035) (lf 981883683873701940) (lf 8486529214475047567450))) (node (node (node (lf 4630814725) (lf 891813892027105312) (lf 4630814725) (lf 4630814725)) (lf 100617327796375) (lf 2007221) (lf 126450951569419)) (node (lf 10403111059) (lf 4765294659) (lf 3227941) (lf 94565516967980)) (node (lf 14966595743) (lf 14027432081) (lf 3219847) (lf 918839884616663104)) (node (lf 837765199679471754) (lf 1099005867797004452) (lf 100064618610742) (lf 126451891175526))) (node (node (lf 221195) (lf 1581241) (lf 2105533) (lf 774704905331245084)) (node (lf 99516339626117) (lf 15369543875) (lf 3277119) (lf 864790091615698996)) (node (lf 3422871587) (lf 52232641470535) (lf 85770967351324) (lf 112157300260940)) (node (lf 4228243495) (lf 9076870068535266164902) (lf 105562445103168) (lf 1044917583901540360))) (node (node (lf 6346382602072256233604) (lf 12685058221) (lf 3195139) (lf 1035913683316555804)) (node (lf 85232590831888008332066826) (lf 127557309087940) (lf 3490133) (lf 98964100431924)) (node (lf 15369347237) (lf 14832738461) (lf 94567060389932) (lf 112158240014412)) (node (lf 864788446912544912) (lf 876589) (lf 125353386082388) (lf 5682272791614206427148)))) (node (node (node (node (lf 1335435) (lf 891813891356016662) (lf 1335435) (lf 1335435)) (lf 9002839869819446395028) (lf 1666396739890462770) (lf 9060565088)) (node (lf 5436219409) (lf 175926223028272) (lf 3195157) (lf 918828889097732140)) (node (lf 8117414155484147122316) (lf 14027448523) (lf 3391859) (lf 102262098264122)) (node (lf 127555161342116) (lf 15369789603) (lf 98963160465415) (lf 119854821408858))) (node (node (node (lf 73735) (lf 891813892429758502) (lf 73735) (lf 73735)) (lf 9076626847213796245654) (lf 8121147447) (lf 126452897874022)) (node (lf 1220629) (lf 6644359235) (lf 3178801) (lf 1026915281094344748)) (node (lf 53330676293663) (lf 6107603027) (lf 98965106622475) (lf 105559559422016)) (node (lf 3288703013) (lf 57731273482311) (lf 100064618741814) (lf 134702523695130))) (node (node (lf 1400971) (lf 855787295844221098) (lf 17249001663) (lf 819740901605031964)) (node (lf 10256632915856606773254) (lf 15369543813) (lf 3506497) (lf 98963160727604)) (node (lf 12013887651) (lf 12618104422856248672278) (lf 1035913685262712860) (lf 981896876469731404)) (node (lf 16040452267) (lf 66528037642343) (lf 105562176880704) (lf 101166210138120))) (node (node (lf 1302673) (lf 35738356244535) (lf 3449251) (lf 7527082324569524437036)) (node (lf 120407060603027) (lf 927853687049044106) (lf 3424599) (lf 918834387058524214)) (node (lf 99517413499013) (lf 53332690001951) (lf 94567060553772) (lf 125351842578516)) (node (lf 3959873587) (lf 827469) (lf 9060679764) (lf 8191210129628363997196)))) (node (node (node (node (lf 7158066364012550996100) (lf 8560289131788860375062) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 34638307680295) (lf 2023651) (lf 125351439925255)) (node (lf 11879587985) (lf 106115691389105) (lf 3277079) (lf 94565114216492)) (node (lf 4228128799) (lf 16040714443) (lf 3375481) (lf 8486529196882861523002)) (node (lf 1400875) (lf 57731139264581) (lf 98963563118603) (lf 126451354222688))) (node (node (node (lf 1237127) (lf 7674737344151785357360) (lf 1237127) (lf 1237127)) (lf 12416639157) (lf 2023655) (lf 9329115242)) (node (lf 46732801187861) (lf 13624729795) (lf 3506485) (lf 94566053920812)) (node (lf 10805813393) (lf 6107586579) (lf 119855827861515) (lf 8486529200181396406336)) (node (lf 792728653582860428) (lf 61029808365607) (lf 981886982408585274) (lf 134702523826218))) (node (node (lf 81000833945388945089052676) (lf 855786745484361882) (lf 16577716415) (lf 918820093004709916)) (node (lf 1319063) (lf 12027664488512300269574) (lf 3162439) (lf 981883681927544884)) (node (lf 55528894341157) (lf 122610379350171) (lf 810742499986800684) (lf 1026932872340865100)) (node (lf 62126769446957) (lf 1908967) (lf 1026932874287022156) (lf 108863999754248))) (node (node (lf 1302663) (lf 11732417495893935505438) (lf 3178761) (lf 819749697295401004)) (node (lf 8043618172539944263818) (lf 114912724082829) (lf 3318163) (lf 100062672371766)) (node (lf 8412526040113556504708) (lf 53332689952801) (lf 94567060668460) (lf 8053981268)) (node (lf 12550840499) (lf 62129856897103) (lf 126452897726550) (lf 7305631310497920057364))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 828750302432985110) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 12550824099) (lf 7583965233) (lf 119855827910746)) (node (lf 1140957193) (lf 12819325111) (lf 3195149) (lf 837764095804915756)) (node (lf 18143888187405) (lf 990904631520952460) (lf 3539297) (lf 1026920778652483638)) (node (lf 12282355879) (lf 6913040483) (lf 918833289090400308) (lf 125351842578518))) (node (node (node (lf 1409392645) (lf 7305658338692754096160) (lf 1409392645) (lf 1409392645)) (lf 11437512784544503578646) (lf 1728691) (lf 125351842578443)) (node (lf 1812127763) (lf 9445602264933595480224) (lf 3440925) (lf 981879283881033772)) (node (lf 6375858207) (lf 62128917192721) (lf 3506553) (lf 102262635364410)) (node (lf 102816082649251) (lf 57731139018789) (lf 100064618512438) (lf 125352379498596))) (node (node (lf 145136138895364) (lf 12953526453) (lf 25233924214) (lf 774704903586414620)) (node (lf 99516339626131) (lf 55531042086981) (lf 3359035) (lf 864790090139303988)) (node (lf 2885984291) (lf 186922681647124) (lf 810733703893778460) (lf 1035933474928508992)) (node (lf 3288719399) (lf 9076870068535266394278) (lf 105562176651328) (lf 101165136265224))) (node (node (lf 112710479093893) (lf 12953559221) (lf 135255903944894) (lf 1026906484061798428)) (node (lf 1269787) (lf 1630405) (lf 3375445) (lf 1026919678603984948)) (node (lf 125906229436579) (lf 990912328639266970) (lf 918828891312324652) (lf 1035940072535146572)) (node (lf 11879686289) (lf 925803) (lf 9060401236) (lf 999907975236206600)))) (node (node (node (node (lf 1204359) (lf 7674638250666331865110) (lf 1204359) (lf 1204359)) (lf 169328347856916) (lf 811091) (lf 119855828107354)) (node (lf 5435957257) (lf 7084410014100092207262) (lf 3244303) (lf 864785693569187884)) (node (lf 86322065875085) (lf 6376005711) (lf 3457393) (lf 918836585679126586)) (node (lf 15637880997) (lf 106993846205060452603936802) (lf 98965106982964) (lf 1026940569324912730))) (node (node (node (lf 11074183301) (lf 7305766425083811184672) (lf 11074183301) (lf 11074183301)) (lf 7010591510958326464662) (lf 2023543) (lf 126453166194790)) (node (lf 14161207443) (lf 6644342851) (lf 3309863) (lf 8486529189186280128556)) (node (lf 10671579287) (lf 114912791199888) (lf 3416479) (lf 105559559405632)) (node (lf 1417261) (lf 9003056068993060733092) (lf 1026920779659116598) (lf 8053981290))) (node (node (lf 352267) (lf 1414164371814629418) (lf 1810621) (lf 810733701947621404)) (node (lf 810733704834072708) (lf 125907840311491) (lf 3375425) (lf 864790092018352180)) (node (lf 6644097059) (lf 52232641470487) (lf 85770967367708) (lf 112157702914124)) (node (lf 16040468655) (lf 1908841) (lf 105562176749632) (lf 747685501624123400))) (node (node (lf 7526974222789667537028) (lf 12685058205) (lf 3227907) (lf 1035913683719208988)) (node (lf 85232590957989897410068490) (lf 1663051) (lf 3539285) (lf 864791191127326774)) (node (lf 12148056197) (lf 1826911) (lf 981879286095626284) (lf 7114326100)) (node (lf 1466419) (lf 925797) (lf 126452897726548) (lf 828744804203675660)))) (node (node (node (node (lf 1335443) (lf 1044936278686892054) (lf 1335443) (lf 1335443)) (lf 9002857884217955877012) (lf 2023669) (lf 9060614240)) (node (lf 10805715085) (lf 175926223028256) (lf 3227925) (lf 918828889500385324)) (node (lf 8117414157133615890572) (lf 14966989007) (lf 3506547) (lf 102261695627322)) (node (lf 127555698213028) (lf 15504007363) (lf 98963160465419) (lf 125351439925344))) (node (node (node (lf 188423) (lf 999900283486847014) (lf 188423) (lf 188423)) (lf 9076653869361651826838) (lf 7986798679) (lf 9060614250)) (node (lf 46731190509587) (lf 13624713411) (lf 3375413) (lf 1035922479409578028)) (node (lf 53330676293661) (lf 6107619411) (lf 102263641554955) (lf 105560230510656)) (node (lf 3020201997) (lf 57731273482279) (lf 100064618807350) (lf 134702523744288))) (node (node (lf 1663115) (lf 855787295844221082) (lf 17248805055) (lf 837755299711893532)) (node (lf 10256777031044682629126) (lf 125907840311429) (lf 3522881) (lf 98963563380788)) (node (lf 15235113123) (lf 12618104419007622332438) (lf 85770967531548) (lf 112157300359244)) (node (lf 16040452263) (lf 66528037642341) (lf 105562176946240) (lf 891803990382395400))) (node (node (lf 1433745) (lf 35738356244527) (lf 3482023) (lf 8412526040109193527340)) (node (lf 120409073885339) (lf 981897982089117834) (lf 3391835) (lf 100062672355382)) (node (lf 125906229502117) (lf 12913148743045081579550) (lf 94567328989228) (lf 126450951569492)) (node (lf 3691405347) (lf 827437) (lf 119855827861590) (lf 5903633724897170210836)))) (node (node (node (node (lf 872488965) (lf 8781695096670051434518) (lf 872488965) (lf 872488965)) (lf 30239992635415) (lf 2023635) (lf 125351439925259)) (node (lf 14027071633) (lf 106115691323553) (lf 3195163) (lf 94565516869676)) (node (lf 6375612447) (lf 16040845519) (lf 3408249) (lf 1026922976736215098)) (node (lf 58827831877675) (lf 6778806341) (lf 98965107179572) (lf 7517061216))) (node (node (node (lf 1368199) (lf 8560181059691454447664) (lf 1368199) (lf 1368199)) (lf 12416639157) (lf 2023607) (lf 9060679792)) (node (lf 46732801122309) (lf 14161600707) (lf 3522869) (lf 94566053969964)) (node (lf 12953329821) (lf 14698569923) (lf 9060565003) (lf 1026926275271098432)) (node (lf 846773498580123788) (lf 56631493189671) (lf 1026922978682372154) (lf 134705745166440))) (node (node (lf 81000834017446539126980612) (lf 12953559227) (lf 140753999085790) (lf 918820093407363100)) (node (lf 1319061) (lf 12027736546106338197510) (lf 3211591) (lf 98963160825908)) (node (lf 10773348923200854310916) (lf 122610245066907) (lf 819749699241558060) (lf 1026932872743518284)) (node (lf 11216124826914795126800) (lf 1908965) (lf 1035940073810214988) (lf 122058139484168))) (node (node (lf 1433735) (lf 12953575611) (lf 3211529) (lf 819749697698054188)) (node (lf 8043618172539877081226) (lf 112713566560397) (lf 3408225) (lf 100062672453686)) (node (lf 56628540137507) (lf 193520556818512) (lf 94567329103916) (lf 119853881704534)) (node (lf 12148170915) (lf 62129856897071) (lf 9060565078) (lf 7305658332095684329492))))))
set_option maxRecDepth 524288 in
private def p14121 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb5400e45678ace055a2b5c05100aa05dc0e0456780a201540f2816903790cc60b4821882af0cc40ab44ed87b20eaa198c3310c5215fa239c47309da0d122b0c36d06090cc62bd824d0ac215ac0fa843500ae0154223851f0fe2159c19885150aee0f841f1883a8663015c0298331066a0b042b748a38a3e12e444947f39106083a3f8c3eb0aed1fb63f687f104421fca25ec4bd09da21f2320c347041e12fc277463d8c7a0f9c32048a188d2118a1c7c26d071d227e134805100aa170a314c3f30c8115ee2bd83f30c7118862bd863907e615da2bdc3e707da15ea2e1c1e5037d15962b283ef07d218e22b2c62107ce18a21c7c1690381001e1c7800688f710d4113844708f614a2226c479068d055e2b283f30b8505560aa81570851112e226844b040e10a40ab825a81430284197414580720514045489d81960862446c09d025a0212425c4d109a612e4290884a8457142442642238446103411544e580aa074c042412f88d611fa06dc03709c9018e0f4826900c606fa056c12f015a036a428c1fb04de084a08bc36d00d6045a319c1690421026e04d832e8c5b01ac0e1453183e212fc106452f884a0ec2296c1fd04b514ae0bb82168a47092410c451b81ee045228bc36b0a2d146627f837e8a2f03dc1b14513872a0e4c00e4511868e0d1405a82c5022e0c24286c13306420e0a285c433088e142644c8296898f18cc1f3862c8947131c251450583e6094a27ac1e5054512be22e825680970134025810b826e042a240c35b09f20c5e290844685830da41b3409f825a027c18b40b186be02c215fc2c1057e10a20c1c4af03050bee0fd821080bb007c17d888f0902017211bc2710381057e0a381a1046e057a265c3350995093e0f9824e8653122c19444cb89961052256c2ad0075106616884190755008608c81030042010a15cc2bb057210a211bc4ad096508be1178421046d12be257803a890b012c24242df82362232022c04b0089011e08d8850806b00d4023405f8096017a0d0c04f034103b602680ec81df0134077403b80760b7a16ec03b05b9035e01b80d681ab00dc06a405d8096017226cc52309e9129629784a488db146c23644ad8a3612b224bc51b092d122e295848a811714ac04544d789b2135a265c4d9099512fe26c84be8a07141428144ed8a0a13b227ec5110a1511c62988470871f13f41c744fb8a1a13ea255c50d095511ae296846a89b714b426d44158a321052239c517082911c62898414871f14241c7400788e6001a237c471000d11b6237800688d711b4003408b88d6001a021c08b006a010a42ac05510a90eb621583ac842b10b410a4217885a085a17ac05705e906b602a81ac835301540d440db807a036a037c05100dd01b6028806c876710ac1d943af88560eba1d8c42b0761084e2168212843310b410c4211885a0842058c053016103ee02980fa81f3014c07c485b885a216a021c05b00850b9613681ba8553010417242a185521134150485181460352248c05510a1060e01c818280e312440384317862e0212242c48500bd226e0f1808480030004447c0350085222e16582ec89cb01c444780d685ef015c17b432989ca0ca2245c48b00e11456297851508291d6e01a875a809300d4024475b8046010a266c50d099912a600380710eb611b2246c05511151216242807089131234038408791320a6a02dc4a90275011601a808700b60114240c48109110d6e19b837106b5132629784c891331484269447988f213b244bc861070113de29784f6912b126c25945218a461482274c52f09d1224e0f9820e91032204106489183e60832441c4bf09b214a4223486f83e621ba258c1a100e21d6c25844a98952120628d848090df08344378250898f14c426344e39102111225ac8830889121e296848683bf12d40ef4485891614ac242448f891e01c2257c4af09fa138a24dc51b0935223e24d851b091d12662958498911b00dc011808b0a1f010c038850f08f9128628684a0893f14b424f488b82a206b226ec52b09b91d6e296848c81fb014c07e44958a5a12520d5c05503a606aa25ac071096a143e295848a88ef11dc28746bf87ce1afa262c1710eb503fe02980fe88f711ec262486f90de131a444c347110f13b4223847988f2149a442c0eb021121ae43584c69107083c440c51f097314bc25c487f8a3e111a43dc42d10f511d6290847509a60a5243ec333068d21ee0fd821290f3104c1074877826e0e0243ac4d508f2140c1c04873866a0d6a267c297044e133c260c531098121c609b8296897712ec14b847509a521be29884b690db07c410744a7894e13ae29184ea90d714c428e44f18a6213c2434c25704b2081c0d4485582ae07540d4441988322152433c26b08a12196221886386fe218629085230a010eae21583aa90bf0ccc1a2476784ae096c02a815103a606a23b0c27f04ad1d6e216824704ce08421e8c75b0ec20f441eb87668ec31db41e987648eb71d843af83d50eb52176234826908a11276286849c90b709840fe821080f701ec040801c815702ac1a1485980e601f40a14857885a05c41d9416782f6059c00e485584d6214e1b6845090a307540d5484f8866111a058c0b101f5213621a84469097111c206820c909321241f681710dd521260b681710cf5211e0fa8275049d0d661b8833706b1) (q (ReplayFast.packedGroup 6 0xfcc2cd410f9246245c0d382390c0e0db44628301064200f4008891705ee099408780e301c2044407385ff0a321a9c306410f84ca043c08681a905d624b20d3c83b06da099417b86bf00a2019c2108455034e0952087c26501ca0bac08783ab084a06a2303c6190c2e17ac30386150b5a184c19a81f107aa0c7248bc3930f251afe1b682f7129a014403386bf121d069e48b807f034e243a4a6c2650846109c1a183b101e61d9a28cc35b06e21462103c25704b20154103491380a6015412c490f84ca081c00e80f30351081e10382090039114e12c825700aa108422948699226252a183c27f05490bde17b830688a711a413f886904b20754230444b81ee099441d82f308a6115c225890f10d1215612a88550851252e234827f08c51e4e1ef83aa8d7f10ac10383950851190632083eb07da0f9c34b46a98d4e1e4c1f686a88d4f0f9c35346bb8d760fb435f494987da0f9c33f494787e619f241dc42b10751ab61f683e70d592516101828704ad23be101828704a91e8633889310f5d1a3e3a483f30d1d1a561f986708c8319041f883f30d291aee3d783f30d791ac612f87a108d223ba353c3f30d4d096e12d83ef07e61ac212dc7a507ee1aea0e9c6ab07e61e7a0d4c25b04ae074c0d4494383e21fca44cc1371131250644b844682cb0e540b283ac927f09144754917922e06a223ac475088924f6101825c9273076449c4917872a245a43fc1f10a2a21fa475c18911d524ee07d8017035123be13f88ee8d3707c421c847085ff0bfc34d83f70ee51a6e1f682ff8d360fa434e412b826e0a6a030c26506d20bc407b88f306c6108c213876704ae0ec40e982ff0352044c0308011025524b621283aa8c931104496413d827a0fa4324413d827a199a0aec15d11032204426464987ee192a09ec3ed0c910186030813d022524de49b867907ee1b9249cc133053524de1f4867787da19da49ac1f1041923ce1b5826511e519d61f683eb0ce923ae22088ea926719e41fc86d0926302f4490492f83b206ea496c189079524862058920922710843b04907858e217a477c8ef08c522060f88880894f129c43e430984d2244a17bc2f7062a0c22430c8610885237e48388de925704dc115c2750455146627b8518925301ac13885110891249e1688046865b0cb404248c580262312043c087088d231604082f68a230db428f852709d2140c288445f88d2117a18ec3890862231200dc31d03aa06b400d82f6924b0f54206492385a213b2490c44710f3147c25c84e910f1247e16283b0923b220422447a184fe1e8244cc29b1132111248dc41708a1222619988888f4311a43d045f187ce17c248cc3e70e65245e0a883b0922b02f443e491383ca070a488c72507de1c7a487c07f003924361ed83ac920f0fa448348ff91fe1d22444c43311110b4e169830889a7134c43e48c7918e21320bcc2d702f20ec2485c3e70d9d24260b683b2920f0f9c3d4490582da0eb2481c59107de166a480c3ef0ef5042609b810887930f741e448fd91f219c20e8c8fd0e91054e0a981d103591e862328463087a1e8247fc3ef0e7d23f61f4874080eb01dc03a81ad002e03e247dc3e907ce1d0247cc3e707d219a247bc3e707d21e6243cc879068d23d633383ef0ce1077e04a81de91bf1ebc1f787a68113022437283e70dcd02261f783e90dd5017621988de808b022402e401f803e011245dc36b11e9011e1b688ba806f00dc023476184be1d82428c46910a115ae136856a847f032411f40b1826202c247ac0f706c923ce07b8363084e096a026c04d009e1412478c32506fd23be210825491db079415348eb840608c2428c28110a123a621283ca91cf109c11a48e583fa098412b47a1863a0754202471d87ae0f5438e476987ae0f543d0475d91c61da41f883ef0eb91da647187a507ea1da2471c3e707d60fa43af48e18d3a0fcc3bd48df86660d5a455c26d1155237609f826b08d20a92090c04d014e048425448db870e0f4c46248d9821a01ba46bc3350689024608d809101b5235603f8073049a07b22ffc5ff07ce180a24dc49b01ad234e0ee829a914b10f445248d1833e211a23cc479089100061898033024a0d4429d808d038e122c06d847d0001233e1f9856c919b18fc0ee85d6919710d4271886c919303dc1018256847310fc11c48839106224a0a7c14f0891231e28f84b910d9053e28f84e9069505360a7814d08e1231622184710a39230e23c8442918318441f48614917f0e441d643cd8ab604dc2eb43c9879a10741e448bd8aa60fa42ab48bb80d60c2245cc62507ee15e245bc0cf01c922d62be859f02ba18aa451c8a3089122ce097888e916304cc07248ad84ca22b2457c025111e0b2426d847e8eb71d6c23e81810915045e1388116915b0dac07b8110847300fc01e8287040608e2455c1770a5e0842454c03f007a07ec11a48a784f20892452c041007e0e441e544cf807e00f4140822e8247048409184ce9143098c12b4851887e118241dc26510a500be01783b08fe3142422444d389d6134a3b2c3eb0de919063b483f90d7518a61f587648aff0fac3a7457b87d6197a25bc0e704a10e7625b84bf08e214a41ce84428aef097c228440d8862110a205c40b081a190211fc23f10a1139621f8281114104ae09584e489db0e44276456f84e201ac0df42cd859a) (ReplayFast.packedGroup 6 0x22442f781a902b2217c1d082c50762186a111c43f087a16c420f85170aaa17bc05dc0bd10d902a6217843f088e147c25c834f06a20dc4234836f015214e405d85a70b7207c40688893112200a411140bb8bd212e421f842f083e145c2d3854d03e2034443680bb044502a627484c9083e21f405480bd056a09f429e804d8a66013428b8536856b105c2d5854905670dac433427d817e10bc0f88223808200cc126858f0fba05fc01a851508fa0e2c045421f887e10f41ed842f007e00f429d85fd0b52111c28f8527097213a428185e7049a180c054821f070604cc0728307016a224c2dd421f824a035c24e8483061e0c9c06d818100921f52054c0a901460d1a0e6c1f304a1060e10e80d3030610fc2d481f1087a17f4234836f052210bc020803d088e11ec28f85250a3a09cc25c84fd0982119411483fb030205fc10f8411039a0e1c1db85fb07be206a10fc1270a7600cc20781cd06260acc16e84df09c2133427d827d06ee224c448833d005211aa0e6c42f07860f543014183887e10f410e83db01a610bc1b9821f0b6207c4427847b0a3a13041148183066617ba0c1c1cd09e20d5c0a68471056a060a10fc3db06e2034c1b7821d085e087c223851d098213c41ab822303e208a4208c3bf0351088e217843f088e147428f84e90b56088c23883890b650ef62da83250b49088e21f841f03e6168428b8549122a169a10fc041007a0d341268814843b162c10e83330b1108762c5861101a60dbc234842f088e147c292851d09fa130410f821d087e160421e8593085e08a4111841104e611941fd83c507aa166a10ec4f1085e0d5c21f8581087a164c01e83c1077e0ee410e421f885e10f42c9843f0b02111c28e836f00820d4430a821f049a139c22d8471077a211230ac24d0b1d184621780d307b6162c22385270a06147c274803d0b1221f41c080b5026617aa10ec21d0bf30f7c48144e780820884126884281a7167c2fc843f0b6e18142fa8291085e010401f803d09ce203406986111069139e1998041049a185443e84e709de13c425f83570442210c449827f0b89185601e80b5017a039409f855a8c23010401f87d701c2038c3ff8827017a02fc02145f98c0a17e421f85b7087a18d42fa842f06a2184430a83890c7518560f883330a2a130c1144611887a18d401e83c10772093431f861108b6207c1ef861387de18aa308c5f5007a003c00488dd0ab6033c05e87fa8bf318141ed843f0b6e17d42fc84ff03e20e0430984ef097e083c099803d0c21184e099803d10fa184605a85ea8bf300f4274887d016a02f42ad813f0bd7093407245cf86c615de03e800f0aee114413580f88b5b02f41a543db87b617e22b8c441047a22a21edc8c10ae2184c1ed88a48b1f010401f883506a220da2b8c6190b9e16b430b85710b1e07c42f5831d0c2915c6354803f0496065c0b881690c220fdc2b846178d5a18622f5c3330bd5173e12286a90c3210cc01f803d033208bc0ec8273099e173c30b83d508e91ad60f984708d5b0f5430b46a987be230210ec81f08b6116440c881d043a0d3428a444d889a110a353c1f504ea08921d3c3510fc10c1e234830684df09bc1d3432d87ba0cb21cec261073900e601c875a824704640914025804a223a319c26d0c651a8e21e840308c10eae1d58165059919d605e88928a13142422246378de618361f8870885e30bc41b04607839e22322ffc28505060212183c25f060d15d62ba87af07e21daa2bac3e707d61db22b0c0d9046912ee212841d046506c60d88294856f015c15b439d83fa084a15bc2b700390c6e05180d681eb12ec106407b86d60d0407a807b06360d9a03dc36b073a0d8c17a80f500f513e60ff8201003913ae3ed83510f89112e3e683510fd10f864088351107d0f2e0358560874f032410c4231840a08c2089c11301be04521cec36b06c10e5e0ac819285130cd4199878082c7058c10840f184ca0a24078825687270f840d441d3886a074a1a4c24d0549058e0b1816f00390cb62208189072e0b841e542bf8d6a0fb43d3425b87ee0fa435e41d383e211c4239839d0a3a08341d38442835310d443f400d801a053e12d83e707da0fa435940cd86560cb2030c4eb10e500be1b88380802b0afc154400d85ae1aec132800d01ee018401781fd0ece06a4008864104ca07f410b80b5019a0ec41e782c5029d003616b86a90896074c35d844b001a15d41f98636801b0cd422582650c8200bc0fe8015001a03341c983cf06921d9c073817b09031e2c1f986a288971aa422586ac869307f410b83b1016a0d22225c265005e07f435d83e707da112c3b380c9042d112e07386a502f710cc240416782e20eba066c26503fa112c07980cd002a0e4c1d583ad059e059a066c0cd02f6085a275c4f909d6235a1a4c2c50691114e13f845286370c6c17a451986de118a23cc435110e235a22bc863088d115633a8932889701843b383ac805f00bc320439582e60eca1c9c3950726243a17bc2cf07610b5e47083e707da1a7a006c36d001a019c16b82f6869311e41a4410f83e210d41124061884a0e540d4402f90760db4132810f01ee018422b825704b2109c212820900aa0d9c225806705ae00bc08a41a785e20c02030c0611175043e168810e82231dc41f3876e802b014c00a81a8821f043c48b81a70aba))) (q (ReplayFast.packedGroup 6 0xcc2fb85ab0c1614f41ba837303e224d43f98159016a01342f4833310be0b1402f837d0272043c1498279091611f402484eb0322112c1d783d30c11017e01f829b03b206541ef8609070e074a026c03f007a039409981048027009c1ed801306d60da421784470a4e140c28f84e9009a04dc49883830bb20c942f9404d883a15342a5854f10be0b1416387930aa5004e21783db004e111c28f84c900760dbc20f836301ce004c08f8139026e017c02680d304ea0732026c3db00760dcc013842f003e107c1b7836301ce004c08f8139026e017c0f887f3016a111c28f84b9126a00a40ac837d02661294264804d0a52135c28e84c109d21074020803d0066039407f843d0aaa153442f82c5021e0a4c13c848b08fa223c275819108960ebc1e98552821f05640f88041007e043c14a847b007207641a8819505d61f9207fc3db06e610bc223851f097224d40f8821b083e0dbc25284c9009a14a426b851d098201fc03e80410a2e0a3c07f810f052a11ec0e382df074d03fe099842f07b607c43f980b5007a03941b984470a3e12e449a802902b204e408f84f709d21074210804100660a4c13c8275091611f421e888f02361704275885f03220b1422583af07a616fa02fc3db083e0dbc21784470a3e1294264804d097200cc09d8373087e152402f85170b42169c07f81f3039a224413b8505066602e405f848f028e14541c5846c827710fc2d440138076004c01340d38a9e145c2dd405f887a16c2009c42f07b6111c29484d70536149c2818383080e10bc1ed84470a52135c14d85270a060e0c04a8033052e0724093830f083e0dbc28f84a5099201341b0808100260ca417c82f4809b012c026402780760dbc1ed842f083e00cc29a843f0b02213428f85270a521294264850309ae162c1ba837106e61634069827304f209d42c185170a8e04dc1c18087012a1224243813b01ce042c0848027028a0be419488d300bd05162c383250b3504ee210841f06c6113c12b40d381a6145c1b5858306c607d425b40d390e2151a061c041007a204c1a88842807710fc21e803a8123028c19d835480770f6c21784470a4e140c06980910a3a13c429284fd0a3e13a401d85930b12160429a8877008200cc43e83330702217c1bf835506a604d409c82c500560c8406882db05da03041e783df092616442cd848b070e0ffc0c083c4807702441ed842f088e149c281851d09e2147c27484b9008200cc07f80c3098e16c42f789350666217c05c80bf06fe0d4c16282ad06420c34176803b07be137c30d815b08d5030e1ed842f0122111c29385030a3e13a402080c30b4e217c1bf82c506420bb4090c3df023b16bc1f785b481870f6c217809101a6111c293850301fe02d428e84f10982147c27484b9008200fc01e81f1126a00a406183330702217c05c837f06a604cc09a8139058a0ab419082db01ca0bb41e78191063a04741128293106211640d483bb10650476019818102fe14fc25440c387b610bc04880d3088e149c281887701fe147c25c8935005205640f8852909ae147426084f7084200fc29c854d0236043c113829501a20764061819509260f7c0a285ed0672236a08dc27304ea16e4132825701ce03dc1ad85e8820b0a6c0ec819281ff111c28f84e910fa1fcc0f885a681a702441ed801f085e171c22385270a06147c274804110be0dfc162832105da0f7c2e883ef0ba9024621f801f07b610bc223852909ae149c281851d0982147c27b84210a76162c2e585a910ee07c42a787f3087a17f42f3838101720dfc069847b021e0a540c080910646180a069c27304ea16ec132825701ce03dc43985f68153099412b40938992073202dc5f307de17b2010c60307de17ea00fc0a9043a034c20b83db010201f4234801f06f6117402d8093085e10fc22385270a06147c25c841700e6002407f836910ba01b408283810042041e2d983ed0abd0086010886c820b155c1f6854481ff111c293850300e60024037837f07020ef40f887f30042152c192855881270d742bb405b88d2105c159401f81a60f6c10e84690152105c20f8183003e016c1b585ce80b710bc22385270a060e04099800f0012033c01e85ea803f10bc21f84470a3e13dc0398009024209a4135806d003e16a42d585a10a9203ac1ad401f885e111c293850307020dfc049807d001e03fc28e84f1052207c444087f30052007c139811d004215442a7833706aa088402d4021807e00f408181070fd9007e0f8842f087a111c28e87f3110201f400780ff0a4e140c28f84c909720a44010837f0126046c22d87f50fc6208c08281b7003d0486217843d087e111c29385030a3a147c26484b90522087c139845b06fe0e040498021023613dc264842f0b52168419b835903e6093c28a83e50b65046e27884c109ee132425c803303e20894113811b0bfa170419b835906b6224c448824f06a6053415883110052072c090411b8446046c27b84b9009211f42418499095604ec436810306b60c6a111c0410fce0f043f54021852216f444981cd004209343ef421f88d210bc22385270a060e04099834880b700fc3ec8821111e040c02d41838152034c21783db088e149c28183810266093418340a9843a0f6c0698183043e10bc21e843f088e147c27484b9069e0dc41b7841d015216c430582230b82) (q (ReplayFast.packedGroup 6 0xc84493867880bf1b7c09786cd0dda1b540bf825107e21b4409b864f081a149c281852509fa10c419183fd07e60dfc33c831304e201ac1e1840f0a2100de1998510800b16542cb8489093e123c24b86ed02fe1b7c09786cd0daa103428f84e909921b6401b887d10be0dc405a802b0dba094409b81f700be03041f986c3000a07e415d825284a31b7c09786cd0dda05fc20685270a060e0c2188407010d07de09786cd0dbe04cc09b88ad0c9d05fe16d86ec825f1bb40bf812e82a3109c20f894b06be1d82097c6d908661b7c37586dd066e0b1c3688151060204bc28f8527064213dc281835906b600bc177808905a208f436a864f020611320bfc6eb058e1b441b4808907e610ac0bf41a7848205120bfc85d0cf1054616c8256828b11a40a2409182a2043a045c36912460b44202832b034d00de36a86d9066610cc36f85950b2e1b3422389410a3e14742938137027204d427484c109e2140c43e885f06aa0d4c048837f00560ab4060830d0926137424c808b0916094401b817f03ee229a16cc2d90dd50c06492844305b21ba20b2c3df02c90bf6491864085f70b4417ac3df12110b761ef82a285b71bac12b83d70dca248c076845485b30f5c49186e4858f0fc437542c187de1b9215ec6e907e602240768678811b023428742bb809e12c215ac0eb020905160a28462856309fc0a2894a82830504158414d88d2097c0a642b383ea1452158c1eb05550a961f885e485470b441d9414588d20a94151814508c10aa621e84628527144c0bb83b084df092c13741658756059428982cd072909f613684f9042d09de29784c484c3099c291425d83120f220dec26d0a55047e1368169023d006e0de81c3089e098c00d830484b3107c213823284af1ba41ea86ea818f09b410080c70a5503b60b680ec8187099c06140d183fa0342128c30d0959093e0aa81ac815f08b421482b9015e0d0a11ec36d060108a609b8884844715941118620844b06240cc42238c7a0f3c0b680ed07660b4411183eb0bc60f542ef42238c7a18e41ea862e843f0c941c1405580ae0154029825904ba113c2138366843b2134435884680a3014402a838e841f056407641d58346159a0abc1b704fe07940ab41d3884223a20e6c05500a60a1c49e41b780a201540db815704d2170a0dbc05500a606da0e3c26909e906de12f82588347015402982610a5906760b4826e81f3006419f82c101f20d8204cc1c1013201ba047c43509c624d2012c08f0049060e21a8508825304b40948868830309d44238295033a24ba0adc46904d20a0427a414d84fe0a8a0a3c28711d5051618f860682770f5c332412f88660dc4432411f847a0bea08dc405063e118a087c1d5035904160fa825081f304c407c40ff86320af415440ed87222432018c24b0061034e27c801d018a084a068c261042d00c60b8816510ae0eb410a82bb0062031400e409b84ce05c404d40c3847621ea04dc23b05f5024e17e809a80c3068c006405f814a0464076404d905620a41a888048093090c267403b8126134201cc133053e14641c04035897a224a016c897109d009e2198882803f05641e781968027007c20e83db0026009c2cf8035087e16dc01c85f5005a04cc1c0804909fd00b621783db0bae10f431a843f0b6e07c42fa833305b20b6c2a1841d007e00cc01d83cd026a04e402484c309e601341aa80d10059013621f85b70a8610bc210808100fa00fc01986a7044a1714139827904ca013424582570c1e0dec23e80e70fb20094030402d83e206040bf83bf09521054239802d0a610136210841f01ee145c13284ae809312e4274893510be0b140ac83a9076218aa01dc33303e20e0427f85010a0e12e427484d909ae24d4107885f06aa024414d8297005a08843e78515011a00ea01cc013004e167c21f85b703e2007c2eb803507b610bc02085f506660d4c27984d9097213a42808935041e217c43b838106fe02d4162855b02660c8417683df0c7e22d419281170bc900d60098604804f004c302801307b610fc2cf801f0bae10f431a83710c1e0dcc1ba836f085e107c013803906a20d3416c85b703e2150c1ed803f007a00cc07180e10bea00d411487f910061f0c26180b9017e04e428a803b871a22ca01ac5b70a8600f4019817f030200ec3e087f7017202fc0978034807716dc2a1807f00fa00f401983cd0272145c24585c5051e11f413a80490f9100e600985b70b3e007c2eb8543085e107c1ed8041007a17d401d8333009a0d5c3e580e309e6202425c8139007224d201dc5f50b6e0f6c03f807d008200fc07180e10076145c2e2828f04ea20e2026c0130b6e08840c0801f0026167c20f85f50a860f6c03f807d0082038c070803b0a2e0dac2e2828f06c620bc3f080e705be21ba01dc041079a156c05e87fc804f16dc1ed83710c1e0dbc03f807d008200fc01e85f5004e205441a822101860a3c28b83cd10b220b2013c33303e200fc01e835110160efc1dc841508e6205c25f83df126a0ea43154013803e004c2c2842f083a172c21f85a311020564223851f09d222042e3885f058a0ea41d885d0802700ec1ed842f083a009c223851f097213a421f801306e216a449a81590bce235c16283a9076217ea009c01300760f6c013843d087e10bc223852909ae1474260851f09d212e420e8041007a) (ReplayFast.packedGroup 6 0x6540b6811c814b00040528241020d029601f8009002206640c983df02f900b6052802c817f09340cc40a5886a111c28f84b903e208340ac8001007e09340c9402d805a010401f83df05da0654168816d0bca0fe42be40a3800605c445c408d849a000203fc333056501f61b7829f08c501ce1898442808b00f40078009116d000e000803f03ca000a01dc0010476133a012c2651191001613a81b1108d00060008245000a009201ac3d50c3500b6309863e804b17c42f94005804a0c5401f8005005a076401a8045007606541ef807300fa18940ae83f50af201342f0407d862a07640ee83ef0ae601341f885dc80e707642cd859103ba0fd42ae8587009b09c431640458002092c0ac8045062a00b42cd81dd0aba05b403e4045806a22040124035805a00d40ec8005000223342be83df031e09c431583f50c5a179201ac02d03b200fc31f88cd0afa06540b68612805b0004125800500020384071802d0c7e0a9408b803387e615f2016c001004a00d400280e307b60ccc21d83150082213c28f851d0a4e14a427484f10a06135c1a2804d058a01cc17683cf03220f7c022835506a600b41bf82ad02720c3403f884f0a3e13a421d8315006615043128475120e09e4194407f862a00fc478847504421f4c1f788ae80fb0fbc2c8407380020f6c427851f0972038c0708025087602040398041007e00f4004801106420bac1978457022e23540ca83e102b205f449a89230b360f542c9404d84f604d414c4035800a000407080e30c060fcc2b683f1022e176a002c005062a00d4012884d0a52135c1ed812b0ab20f9c2ab4045808200f41b7804d06fa0bbc40740058002092c0ec8025006a00fc002819502b2220415d859a800b0f741ef8005126222f2002c59b0b260f9c00240358ab60004125859f017a00d201dc24b00010096000802501c216dc2d3803b0a9216d41f883f30b4a045c2af403b800224c41258580804b038c000401f8ada0fdc2fd400382d2064a000c003062a00941ed85e70866213c2938503003e153409b800110ed007e2f3884f0a3e12e4219803d003e039405a80c90b12220c43685b90472169a00fc5e7109e14a426b813301be007c2c4823f073a169c04585b8803f179c427852909ae00fc105829b0026076400f85a7072e2202012c5f500070c5401280030b3e00ec03f807d008200f41ed8045047e0324072839d02660a3c302881310860a5c1a88874808b0f6c18a80250006167c01d803d10b20f3407282970c0a02d4269403b807e00f4139822f0b6e09d42e2839d11ca02d406480e70ab618141ed84a7021100961ed8315000600f40128133026e039401d80b51111009601e803f004a08bc1398003062a011411f88a9085e00044a040458a16162a012c31500060094022858b062616a418e84470a52135c00080c9073a16ec045c275052d000618a8041007e00f442c8807105a20943e88001010d01160128315000604cc09b803b807a162c2a780c901c9009601e884f0666147c2748347016a22c4199884f0a3e13a41a3885f005602d42938503000601f4039803d063a0e0c18d802508fe125407281430202011406080a3014a1fbc086880080070c5401e803304160c6405a80bf01720f6c00980e502660c8c01d801f0626111c043851f0a4e14a4274850309ae0e0c14b830f012a049c0e4808b0636217c447847d08fe122c26d80030a820fc41f782c8811700f4019853b0b52036c04687c6803f00fc01e822f046a09cc0f780f5003e1fc201dc31506320f6c01e80b501ca04cc191836f00fa01cc0a1803f0c0a0dc4307836b011608bc097823904e60d8c01d85c481170c5418c807d00e600f405a83db01ca050c09983230c0a0dc4307836b06360dd41b9836f0416004c05f807f007e16dc0f8808b04e60a3c07a826501ee23cc0ac8113032606e40f6408b8a8600cc233863f011a13542818383043e0c842f284d1041601fc25c84e9126a217c1628047011622d2046c297053609e40464323807e00f41c084ff0a0e12e426b8297053609cc0ec822f063a16dc1cb8934863b0c4c4a0431b808200f43e383510fb90c6649080358c0a21f401a84ef0b8a12fc11c886d0b6d0c562ea83e70ba50ac612f827f12260ac2189c433086a16a2188c3ef07e615ca182c6b307f21d7a0a2c5ff028905061268140845b054c0dd40af845a02bc214830186820cfc00e42f38e161d2c13a8726834315ec338409d813a0a7c0f6414b8296072c0d042ef90820d4441e42bf84da0cc212ac27f04be095212dc25b057d00ee073803a81d703ac08240fd826203f216dc9190e610b662bf877a807700ec14b42c7870a0ec215ec3e707d61b4a15dc3e700bd05ae1f3873e82c305840b5801c820b09d408242778e9a0f9c3a7415587de0f9c0aa425384a6017a12bc3e70e01094e32b80bd0e25071638283e90e11057e0e2815e84a31e843bd41f98cd21b9c3ba89310f510556333805f0f4e24c43b9410f884a1084213815502a6043c1e341f782e209da07cc2f301f101ee00b807a833b092c0ce415b8482056a049c315012501ee005807a83b7097c229417f812e2362097c41f11cd017e37582bd000b04bc36686df04a2017c09a817f027200120bfc6df025e1b34376817f04a20fc436881370c9e1034292847703b60ffc20483f30112)))) (q (q (ReplayFast.packedGroup 6 0x53c01a816903ca02ba08ec3cf04460424059410f87d61cb2084c1710212092c10a80c500b5042621281ff040200f40b340f58e820f4c3a3401d803a03d2049c0b3012603d61258223079e1d740a7826d0c660afc0ff80cb00e60b84445409381660076125842d04460f3c3ae814f04da05a401a8633057e109c21281ff0402043c065801d03820b8416580930585035609083d5027502ce05982bb01660f5406a83e70239035606a80b307ae248c08440d581660f5407a80d4823b1ddc498866c81eb1d740768640816702cc1e7811d01ea212415140f581ea0476059812712460bec08e41278002049c46380ff017a0682093c6f507d61c22092c79907a61e72090c66f07a619a208ec00101720f54128811b82360fb4326411b85ae0fb405e88c70cfd039607286f882130f9c054410785120d12072c9310ca903663a983eb0f1502ce000808902aa07e41d283e911021c2203fc38900fd02be1168194815705d406580d081531dcc4988666814b04f417f8931126d02762188433086a1bea036c74507da1a32007c05f0cf61b3c00786c4806304c4057402782e209ba00ac0c10eb9003e0cf821c801707c421a884d126222043f985290cd2056405a84d70182238a000c00f0062003c000816d00160b44320400b8016081421f824501b208cc1468027030e003c083800102e605b4215864104460f3c00a400b813a003a000c00f079e0a8c21f8001084609140cb8187030a027403680d909760a04146842b050e093c3208109001602d407f892101e9002e00580e5016605fc11b8142813b088c02d4001879e09140cb818500da061c054842b044624141d7842905aa000415c8259014a02ac04e80e48213079c0cd4107801e03b417e40ff84ee0fc416c40f5857a017a05cc0f5017103ee06a86290f5503de17a864080f30fb433d401580820052036c223079e1094102803d075d005617680ff002a08f4181807900d903d61f383f30d6d03561f383f10ec502e63d583ed0d7102a6122819a8063088c1e781fb0061028619986b480bb139418f8850801f003c1e983d702121e241eb83d3109e147c27487790746217a013c2050ac100861f38772801f003c0838798801f03d411f80210dce003c3d1802101ea1e1c21884470a3a13c428f84b90c46189c10d805d0e42220c44880290eea0ccc05c80270d690176132894501ce03dc0bd878e804f0ccc21883b5071a0e2c02e835308de049424e80d4801f008437380210f0e09140c483cf109e147c25c800f0e4222440ac8196804b100c2008038804303d411f802501ea09ac01040078052213c28f84e908660ccc05c885f07ce14541578149000d009601283d501ea028438e86e30e7a0f543c183d5109e009c28f8529016a12e426b889102b20fcc1f886af01820f42050c16b079e09140c4819702b208940ec80fb04460284139828d051600e40f380a90cee0b02054c84b052902861e782450312065c1968441044608c4050814e8043088c0104025848a03d40a383d5050e080c01280a90f1a039c0bd878281eb042407a811387ce1da207ac0f5021b047c0a74109848a0cb40c4844104460f3c07d8225032e053c0f081e7014200e41468230820f0f9c3cb40fb85c6100412e40f58cd21dd449886e681c321b402f40df817a12d206dc24d038d034e08d8460819f056406040cd926a21b40ac80c3816a030608b8939009902c60a886b106c102060f58080815f02c407d820910a9000600080ae817f00040a240a580020c02051c001056102860008160813f000413e408d80020a4a042c0010a250206000889a80fb00042ff4031800200c2039c00101a5016e00081648093000415b4045800213e2020c001019900fe0008206807b0004166403b8002027a01cc00101090076000801c806b07f41258632805f00bc2808433062d00ce219833303ea00cc1cd83a308e500ce21983330886147c27482b3073e217a010c43f00020a040d3401f891a06fa009c24b10b50046132851a801f0a1c49f40098002058a001c00111e6145c0d283008003000c00081e50026000c004818d000207940c88011079e00f4010851f09d2003c09f80e5016a0f7c43e801e801f008429385030a3e13a40008033016a0984007403390fa233c30140218002012403940138be60fcc2b440098012004600180010c7e07940194009800600240008249007e065c0b88011016a004c2b880350042147a01ac313088d004e0b880130042147c01d8072804313a402d887d0041004e0b88039002600e401a40118002092401f819707b6099c020803d0186039410983130842074c00881710a02218429080390c362494009403987a60f5c318401382e21892008c4690071002600480030002010417682c500920c4c223851f0a4e12e42748503049a000401e800f027e039418380b50696162444985b8801f0004234801307b600e402240098006000401e83210012003c1ed801308d20124189808d08ae01f407240098002000c040803f00120044234808d03ca065c050841902f9000e00180a2801f003c00480ce8147000401f80be80070bac001402d82ee070a001c02d00060ba4000803f048e0662001c02d000200fc124800303ee064c00082490622028a016c001005a093401f85f9033100b601680a50002056c052803f0242) (q (ReplayFast.packedGroup 6 0x1c222851f097224d4006803d007e06d41f98671017622643b7403f8c9624c434e403d8cb224c4398403384ea211c0d98294802b053c001c00b086a001c00a803d04da000c0bb800f006a02d406280cb003a0b1401984450a3e14a426484e909ae06041a587128067001c39888c30055000e00181af0016016c01f8033086a001c222852909ae1474260851f09d21324025876f0e3607d413a8105108e1a9c1138297024603a40a58103096621f424d404b800e04dc0c18275122100ce21a8007088a1474260851f0992199c330865703ea09d408288470d4e00cc1138123014e052c44a80d6807f00d401e4029886a111429484d70a3e132404781f1096a00a413a884702be0a5201ec4350016001c02584450a52135c28f84a500be023c0ac81f1096a0054036803f017a1dbc438889904e609d40ec871304c6070c02c8069007a042a01fc00b0006017c0368661000e10d4222851f09d2023c0ac803f0cc5012e005805f000607c421a800700961962036c00b00be07c40018435000e12d447a80bd0165012e06f8730802b002c21a800700f2111428f8529099213a426b801504da1d740bb818100961d34039870e8097002c21a8079000e111428f80150eba1324136852909ae05dc0c083f10e4a00d400ac435000e111428f84b90016017c025800b000610d400384450a3e12e400a805e809702ec07f4015802a0fc433840158cba02ec3a64003801610d4003827100e2111428f85290972132426b807f00060db403580cd022a017c073800f020a244408b80e30739000e005807101fe1d7400a80030ead00563ae80ff00e2002c1f8879f000710d400384450a3e12e403f852909ae149c28184e9099209c400a805f011e05640c0804b007e1c5c3bf8601000500fe199803f10bd005621a8007088a14a426b851f09d213240bb806d002a060438b407f816a0324070407980161cac1f8874880e3002c39b873b00161d241388435000e110c1f8872b00d600dc398405b801623fa025c33508f200fe0d482c5058d00f607388a1007a00fa024c1370115003e0bb8217001e00f621282f6805702d4065805a801f05dc2b58217013e10940bc400b801600f4003802b009201c403c8435088a149c281851f094a0f9c1f6807f010a003c09b8877009608ac3f8808707060c3c2b1827b04f2077a007c3ed0d42003c342408587da190c323800f8666003a03fc6830c8a24ac34c4079807a002c0158049002705c400940738346034405a80cb018a0d2c042891e80e310d4222852909ae147c27484c904da05dc0c0803507ce1c5438c801582ee0052024c14f006a0fa41f388f911ee24ac390400f886a003a015c00b004e002c0ce814e802b012442f400f843a0f8c159400b807a001c00a800f001600ac017c3e700f100ae17c81af07ce10d422285270a06147c27484a50b32194437086db0dae167409b887710fa217c11587f1010e0e0c017830f06ea00ac05b8279012a01c424284a101de042a005c00f002a002c17d83e70235003e00a800700e601fc00683e7001d01fe1f386e10db61b5c199892880e7005421a803d000e111429484d70a3e12e4066800d086a001c222851f09920f9c1f682d700e61a24199821d07c606a200ac015057a0f9c1f580ff1262197a00ac64104e2002c21a803d000e111429484d70a3e13240b68181057a10d400384450a3e12e443680b50a4e140c27b83e707d6190406c87590bc61c440018755066e0e4c1ac400b802a0fa41f3800b014900560448435007a001c222852909ae147c25c808f10da056405a8015029d012643e82c5016a01241d8406d82ee02ac06880b500b703141a582c50039012621281bc807b23ec0248007007a1734032403d886a111428f84e9018215ac0bb805b037a1094100803c80b702d4062887d00b501260248007121610d4222851f09720f9c32d80bb0e6501161678044809323ec00384350886147428f80490e5e1cd419983eb0e52248c39c83890d360acc365870d0192031c006404991f6001c21a84430a4e140c28f84e9011a248c024891901aa0fb4036800d0d1601fc34040d5924e143408b40c78ad605dc06381bd084a00f60ff803d0761016e2e4805a809302d406488c70d8e21f43644047808e01241e540c187ce0fb434840b392021dca057c3e70ec9024e1ef8171054502361f3810e80f719f41f9870880e71a94468871880cb0f7c084402186d203e200ec56b011900660e283ef0039005e125803502d207941728153032500460f081ac8013092c022800880070dac4568011026601941c0836f0005002e3d287410eea002c3734007879e005c1ea8019000e005c1eb8001003b0f9c3814007803a01cc00b83d7004201cc00b83d507ae0f9c160861f0c3a07c444088c7000e1e1200ec07b00e6007203dc017022601ce00b83d5079e006600c8923117e05b4320401981f60bec05c40178002005c0e28001002e1c241f583ed0dea0bec33f4017802e00640a7819d0112053c3ae806b086a111c44089430a52056405a84d7061203040e84019802e10d41e780190546056444088488033088c02d801901ee03fc03d8447058a147c2748106802f047404980b3023a092c06a8125086a0f3c00b80f5026e021c0ec819b02d2053a00bc11d01660f3c057400980e6005c00440af84ce) (ReplayFast.packedGroup 5 0x228c48e80410a51011602680910add01060ac84d7018500b6020802d008d010e135842b08d2214a01fc2dd002d00f602e837b09c900e61cc83ef03a100b61b6806705a5008e003802280570de417840238072008c00ec46903ca0072011c039027e00fc01c803d008a0a14015830b053a09fc234836d04d60a44080845112361efc3db802d031606343de87bb0f621ee402781cb00460b7c3d98043023202b43da404588d2007401c403f807209ac2348348803b09ac126801c807b0e643ae4039801200de1f4805f07320fbc47e89310ef500d632580150d3900ce00b875c805707ac0f181570071009e029805706c9008613288ee802f190417a82c5000e112428f84e9002d007609f82aa802f03fc42f80d907e20f9c3a84015817a102c43c844280271a7c05d864c8023252403d400f887e020c14680d2801711a414186a280130024013801101da237a004c009006a009c12d8013001300240ce80108013092c0058027002e004408f826d0c660afc0f780b500a2005401580090042003c1f787ad0efa1c2c3ca801d070e10e4265400f8e861c8c33587910f36003c2518228803b19cc39382f30e160ad43ca400f8e461c1c07587908017003c00e824b0c821d74136800a805b12440d58460804f005c008811f000500460a780930c81003e0ce8027001d002e0158169002a00b431981ff0842109c008800a805b02640dd402b82de227200bc0170136043200bc01703aa01940a7401d802600d4007c00f07e60fc41f78692801f0c141fa83f70d2d002e10c80cb10b610b400a802d037601bc03b824e800b073c202400380060014377801d0ca61bfc09b8033001600dc37b80070892147c29484e909ae003c33e88d30e11003e136802b001d00de0018005003a194c02f89310ded00ce00280030c6d007600280030dfa000c00286ff000e10cc221801d0de61c244a3827100d600dc37b401d80060014306401584da003c2b58177115608440658044800b000c0038005002a002c4a4826d001e02d406280cb003a0b14224851f07ce13a41a586f8802b000c12b803300060f9c3608007000600141f386f101ca112429484d70a3e12e437c80150d8100ce0018948802b24a44908413016a033c106400b80060062002c0af0007000c005803d000a005421a8007007e111428f85290992135c00980490e3600cc3554049886a001c222852909ae01241f98671026e08ac39240498d0e0124325403f8006002c347403d800a009c00a4005807a002c001805f000e00541cc868f000a00a634383f30e49001621a84450a3e12e449a852909ae13240028028807b002c001805f086a))) (q (q (ReplayFast.packedGroup 4 0x53c00e80150016003e0028469001e00f2005c00b0502005601180170012001c0448019086a232c22180150a3e0f9c25c82530cce19d43b9400b829e11a400582a9025a09a4476400b829e09a421e846908c20aa40058017000a056c0f281b7054e009404b803b003e006a00bc04f000a09340ed814d01460c1c0f18421025224ec12a40158cd200bc00a8774800b001400b889f029d005e00b837900660934234826901b6050422e80be802f005c0198027000a1d72013c46906d22174013841b082e00ac1b1846308be01f40f48063008a01d2019c005029d005e00b803306d202c200bc27f00aa0de4126801702520c1a00bc24d01020532002c017085611a41b4885d1246015c121843f0502214406981d7045e037402e80050541015e01f802980120042009c09d0886147c28e84b900b20b1400882d7005e02e40098159058e00a2009c3ed07ce004c4a440298052015c24040598886147c274803585ae00bc01a85ad07da1a5201ac2d7005e16b401a83e70c99004601788810021015e21b80a080a70fb4392405187b20e4432482e709d9013e13f846901b5006e00d8032809b0024017404b91be15d417d86ba807f056401f402b86d200aa018c03101f901260008448808f0bec00b402f80be0af402f808905f600ba020c1f30892) (ReplayFast.packedGroup 3 0x11c326400b8002001c1f383f3008e192a000c0030002011c00540018eba0024002800b000200840d2806104e22514079820301e20734016400180021d74006802f001e0f9c38f80410e7d003e000874100821c82006c75d000200bc01c83e907de0104392400b829e012428f84b9001a0134005803f1121002e00583f300a5002e34483e70d0d001e0048931005d000e00180058016011c002800b0c82010c003800b00a2003a003c0070012004c1078028800b002c3208043002211a413f8461129610ac12f80050062076a008c007085e110c28f84e9000e10fc20e800b00120044320815900860ec416280348017)) (q (ReplayFast.packedGroup 1 0x19a2002c0a900bd000e00180490a52135c00080050016044416d800d07ce198409b88d3008e1a72006c77b07da011c34f400b8002001c005867107da) (ReplayFast.packedGroup 0 0x12c0048001006e00040048003000a0f9c3ba80030012000400283e7000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14121 : (runProg 6 (evenMask 217) (s14121,get4 s14121 0) p14121).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h68 h76 h84 h100 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s14121 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z7178 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u121 Z1271 121),(R u127 Z2868 127),(R (R Z4608 u107 107) u117 117)⟩,⟨(R u71 Z329 71),(R u127 Z1586 127),Z3353,Z5222⟩,⟨Z652,(R Z1971 u118 118),Z3760,(R (R Z5491 u112 112) u120 120)⟩,⟨Z935,(R (R (R Z2477 u44 44) u46 46) u64 64),Z4254,(R (R Z5793 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7329,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1358,(R u121 Z2957 121),(R Z4680 u117 117)⟩,⟨(R u71 Z370 71),Z1653,Z3446,(R (R Z5278 u107 107) u112 112)⟩,⟨(R u7 Z716 7),Z2030,Z3860,(R Z5574 u120 120)⟩,⟨Z1046,Z2570,Z4314,(R Z5853 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7724,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u84 Z1425 84),(R u121 Z3059 121),(R (R Z4724 u120 120) u124 124)⟩,⟨(R Z461 u12 12),(R u65 Z1701 65),Z3572,(R Z5324 u120 120)⟩,⟨(R u76 Z801 76),(R u121 Z2128 121),(R Z3963 u120 120),(R Z5640 u120 120)⟩,⟨(R Z1127 u118 118),Z2632,Z4402,(R Z6749 u68 68)⟩⟩,⟨⟨Z288,(R u126 Z1533 126),(R u127 (R Z3259 u125 125) 127),(R (R Z5017 u106 106) u117 117)⟩,⟨(R u108 (R u76 Z588 76) 108),(R u100 Z1794 100),Z3647,(R (R Z5400 u112 112) u120 120)⟩,⟨(R u84 Z891 84),(R Z2342 u125 125),Z4196,(R Z5741 u124 124)⟩,⟨(R u84 Z1209 84),(R u54 Z2725 54),(R Z4542 u120 120),(R Z6849 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7195,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u121 Z1280 121),(R Z2903 u64 64),Z4626⟩,⟨(R u7 Z338 7),(R u127 Z1595 127),Z3375,(R Z5232 u120 120)⟩,⟨(R (R Z675 u30 30) u46 46),(R Z1976 u118 118),Z3773,(R (R Z5503 u117 117) u120 120)⟩,⟨(R u84 Z952 84),(R u57 Z2518 57),(R Z4274 u106 106),(R (R Z5808 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7437,(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1365 u28 28),(R (R u121 Z2964 121) u125 125),(R Z4684 u120 120)⟩,⟨(R u1 Z402 1),Z1657,Z3471,(R Z5289 u120 120)⟩,⟨(R u71 Z733 71),(R Z2053 u36 36),Z3864,(R Z5601 u112 112)⟩,⟨(R Z1072 u117 117),(R u54 Z2579 54),(R Z4334 u107 107),(R (R Z5860 u120 120) u124 124)⟩⟩,⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R u76 Z1432 76),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z4931⟩,⟨(R u76 Z478 76),(R Z1735 u36 36),Z3591,(R Z5343 u107 107)⟩,⟨(R u1 Z821 1),(R (R Z2160 u44 44) u58 58),Z4062,(R (R Z5647 u117 117) u120 120)⟩,⟨(R u7 Z1137 7),Z2662,(R Z4432 u106 106),(R Z6755 u68 68)⟩⟩,⟨⟨Z292,(R u126 Z1541 126),(R u127 (R u126 Z3294 126) 127),(R Z5044 u120 120)⟩,⟨Z605,(R u108 (R u100 Z1858 100) 108),Z3708,(R Z5408 u117 117)⟩,⟨(R u84 Z901 84),(R u126 Z2382 126),(R Z4214 u106 106),(R (R Z5747 u117 117) u120 120)⟩,⟨Z1222,(R u62 (R u54 Z2777 54) 62),(R Z4558 u106 106),(R Z6867 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z7246,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1336,(R u57 Z2946 57),(R Z4650 u112 112)⟩,⟨(R u7 Z342 7),Z1606,Z3386,(R Z5244 u120 120)⟩,⟨Z701,(R u7 Z1990 7),Z3830,(R Z5539 u120 120)⟩,⟨(R u84 Z1014 84),(R u121 Z2535 121),Z4290,(R Z5826 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z7585,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1389,(R u57 Z3020 57),(R Z4698 u120 120)⟩,⟨(R u65 Z431 65),(R u1 Z1672 1),Z3519,(R Z5299 u117 117)⟩,⟨(R u71 Z746 71),Z2083,Z3881,(R (R Z5613 u106 106) u117 117)⟩,⟨Z1077,(R Z2611 u118 118),Z4350,(R (R Z5990 u28 28) u68 68)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z1470 u30 30) u61 61),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z4949 u120 120)⟩,⟨Z509,(R u100 Z1750 100),Z3615,(R Z5369 u117 117)⟩,⟨(R u65 Z843 65),Z2207,Z4090,(R (R Z5721 u107 107) u117 117)⟩,⟨(R u71 Z1167 71),Z2667,Z4446,(R (R Z6783 u28 28) u68 68)⟩⟩,⟨⟨(R u7 Z317 7),(R u126 Z1546 126),Z3323,(R (R Z5051 u117 117) u120 120)⟩,⟨Z628,Z1899,Z3716,(R Z5440 u120 120)⟩,⟨(R u84 Z905 84),Z2402,(R Z4226 u112 112),(R (R (R Z5771 u106 106) u112 112) u120 120)⟩,⟨(R u57 Z1239 57),(R u62 (R u54 Z2786 54) 62),(R (R Z4574 u106 106) u117 117),Z6919⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z7263,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1340,(R u121 Z2951 121),(R (R Z4666 u112 112) u124 124)⟩,⟨(R u71 Z363 71),(R (R Z1631 u28 28) u64 64),Z3422,(R (R Z5270 u106 106) u112 112)⟩,⟨(R u7 Z707 7),(R u71 Z2016 71),Z3841,(R (R Z5556 u107 107) u120 120)⟩,⟨(R u84 (R Z1021 u68 68) 84),Z2560,(R Z4301 u120 120),(R (R Z5840 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7598,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1393,(R u57 Z3033 57),(R (R Z4712 u117 117) u120 120)⟩,⟨Z450,(R u65 Z1694 65),Z3564,(R Z5304 u120 120)⟩,⟨Z778,(R u57 Z2097 57),(R Z3935 u106 106),(R Z5633 u112 112)⟩,⟨Z1105,Z2623,(R Z4382 u106 106),(R Z6362 u28 28)⟩⟩,⟨⟨Z247,(R Z1497 u125 125),(R u127 Z3254 127),(R Z4987 u117 117)⟩,⟨(R u76 Z522 76),Z1779,Z3620,(R (R Z5386 u107 107) u117 117)⟩,⟨Z864,(R (R Z2316 u46 46) u61 61),(R Z4110 u120 120),(R (R Z5735 u112 112) u120 120)⟩,⟨Z1182,(R u100 Z2695 100),(R Z4514 u106 106),(R Z6815 u68 68)⟩⟩,⟨⟨(R u71 Z322 71),Z1558,Z3337,(R Z5204 u117 117)⟩,⟨Z646,Z1924,Z3737,(R (R Z5470 u106 106) u120 120)⟩,⟨Z909,(R u127 Z2441 127),(R Z4242 u120 120),(R (R Z5780 u106 106) u120 120)⟩,⟨(R u57 Z1254 57),(R u62 (R u54 Z2792 54) 62),(R (R Z4594 u107 107) u112 112),Z7040⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z7189,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u121 Z1274 121),(R u127 Z2869 127),(R (R Z4610 u107 107) u120 120)⟩,⟨(R u71 Z330 71),(R u127 Z1588 127),Z3355,(R Z5225 u106 106)⟩,⟨Z653,(R Z1973 u118 118),Z3762,(R Z5495 u117 117)⟩,⟨(R Z940 u20 20),(R (R (R Z2480 u44 44) u46 46) u64 64),Z4258,(R Z5802 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z7367,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1362 u28 28),(R u121 Z2961 121),(R Z4681 u120 120)⟩,⟨(R u1 Z389 1),Z1654,Z3451,(R (R Z5281 u107 107) u117 117)⟩,⟨(R u7 Z719 7),Z2038,Z3861,(R Z5575 u124 124)⟩,⟨Z1051,(R u54 Z2572 54),Z4318,(R Z5854 u120 120)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z7734 u28 28),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u76 Z1426 76),(R (R (R Z3092 u44 44) u58 58) u64 64),Z4923⟩,⟨(R Z462 u12 12),Z1706,Z3574,(R Z5336 u117 117)⟩,⟨(R Z808 u112 112),(R (R Z2131 u106 106) u107 107),(R Z3967 u124 124),(R Z5641 u124 124)⟩,⟨(R Z1128 u118 118),Z2634,(R Z4412 u120 120),(R Z6751 u68 68)⟩⟩,⟨⟨Z289,(R u126 Z1535 126),(R u127 (R Z3260 u125 125) 127),(R (R Z5025 u107 107) u117 117)⟩,⟨(R u108 (R u76 Z591 76) 108),(R u100 Z1797 100),Z3649,Z5403⟩,⟨(R u84 Z892 84),(R Z2344 u125 125),Z4197,(R Z5743 u117 117)⟩,⟨(R u84 Z1213 84),(R u54 Z2726 54),(R Z4544 u120 120),(R Z6853 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z7217 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1288,(R u57 Z2940 57),Z4630⟩,⟨(R u7 Z339 7),(R u127 Z1597 127),Z3382,(R Z5238 u107 107)⟩,⟨(R (R Z676 u30 30) u46 46),Z1977,Z3789,(R (R Z5506 u120 120) u124 124)⟩,⟨(R u84 Z1003 84),(R u57 Z2521 57),(R Z4278 u107 107),(R (R (R Z5811 u107 107) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z7441,(R u1 Z44 1),(R u1 Z44 1)⟩,(R Z1366 u28 28),(R u126 (R u121 Z2996 121) 126),(R Z4686 u124 124)⟩,⟨(R u65 Z422 65),Z1658,Z3472,(R (R Z5294 u112 112) u117 117)⟩,⟨(R u71 Z739 71),(R u100 Z2057 100),Z3866,(R Z5604 u117 117)⟩,⟨(R Z1073 u117 117),(R Z2607 u118 118),Z4338,(R (R Z5863 u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R u84 (R u76 Z1434 76) 84),(R u126 Z3200 126),(R Z4933 u117 117)⟩,⟨(R u76 Z480 76),(R u100 Z1739 100),Z3596,(R Z5345 u112 112)⟩,⟨(R u1 Z823 1),(R (R (R Z2162 u44 44) u46 46) u58 58),Z4078,(R (R Z5650 u120 120) u124 124)⟩,⟨(R u7 Z1141 7),Z2663,(R Z4434 u107 107),(R Z6757 u68 68)⟩⟩,⟨⟨Z293,(R u126 Z1542 126),Z3317,(R Z5045 u124 124)⟩,⟨Z609,(R u108 (R u100 Z1861 100) 108),Z3710,(R (R Z5412 u117 117) u120 120)⟩,⟨(R u84 Z902 84),(R u126 Z2384 126),(R Z4216 u106 106),(R (R Z5748 u117 117) u124 124)⟩,⟨(R u84 Z1225 84),(R u62 (R u54 Z2780 54) 62),(R (R Z4562 u106 106) u112 112),(R Z6882 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z7248 u28 28),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1337,(R u57 Z2947 57),(R Z4654 u112 112)⟩,⟨(R u7 Z343 7),Z1614,Z3412,Z5262⟩,⟨Z702,(R u7 Z1995 7),Z3833,(R (R Z5547 u106 106) u117 117)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R u121 Z2541 121),Z4294,(R (R Z5832 u117 117) u120 120)⟩⟩,⟨⟨⟨Z88,Z7587,Z88,Z88⟩,Z1390,(R u57 Z3021 57),(R Z4699 u120 120)⟩,⟨Z436,(R u1 Z1674 1),Z3521,(R Z5300 u120 120)⟩,⟨Z758,(R u57 Z2086 57),Z3899,(R (R Z5614 u106 106) u120 120)⟩,⟨(R u54 Z1080 54),(R Z2612 u118 118),(R Z4354 u117 117),(R Z6194 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z1472 u30 30) u61 61),(R u127 Z3243 127),(R Z4962 u117 117)⟩,⟨Z512,(R u100 Z1751 100),Z3616,(R Z5370 u120 120)⟩,⟨(R u65 Z849 65),(R Z2210 u44 44),Z4098,(R (R Z5722 u107 107) u120 120)⟩,⟨(R u71 Z1169 71),Z2668,(R Z4454 u117 117),(R Z6807 u68 68)⟩⟩,⟨⟨(R u71 Z319 71),Z1553,Z3325,(R (R Z5054 u120 120) u124 124)⟩,⟨Z631,Z1902,Z3718,(R Z5460 u117 117)⟩,⟨(R u84 Z906 84),Z2406,Z4230,(R (R Z5775 u106 106) u117 117)⟩,⟨(R u57 Z1242 57),(R u62 (R u54 Z2787 54) 62),(R (R Z4578 u106 106) u120 120),Z6923⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7276,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1341,(R u121 Z2952 121),Z4674⟩,⟨(R u71 Z364 71),(R (R (R Z1632 u28 28) u30 30) u64 64),Z3425,(R Z5271 u106 106)⟩,⟨(R u7 Z710 7),(R u71 Z2018 71),Z3854,(R (R Z5568 u112 112) u117 117)⟩,⟨(R u84 (R Z1022 u68 68) 84),(R u54 Z2561 54),(R Z4302 u120 120),(R (R Z5841 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7646 u28 28),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1421,(R u57 Z3034 57),(R (R Z4714 u117 117) u124 124)⟩,⟨Z457,(R u65 Z1695 65),Z3566,(R (R Z5307 u117 117) u120 120)⟩,⟨(R Z779 u12 12),(R u57 Z2099 57),(R Z3939 u107 107),(R (R Z5634 u112 112) u117 117)⟩,⟨(R Z1124 u118 118),Z2625,(R Z4386 u107 107),(R Z6410 u28 28)⟩⟩,⟨⟨Z268,(R Z1498 u125 125),(R u127 Z3255 127),(R Z4988 u120 120)⟩,⟨(R Z545 u107 107),Z1782,Z3633,(R (R Z5387 u107 107) u120 120)⟩,⟨Z873,(R (R Z2318 u46 46) u61 61),(R Z4114 u124 124),Z5738⟩,⟨Z1191,(R u84 Z2696 84),(R Z4518 u107 107),(R Z6832 u68 68)⟩⟩,⟨⟨(R u71 Z326 71),Z1559,Z3339,(R Z5205 u120 120)⟩,⟨Z647,Z1937,Z3754,(R Z5476 u107 107)⟩,⟨Z910,(R (R Z2449 u107 107) u112 112),(R Z4244 u120 120),(R (R (R Z5783 u106 106) u117 117) u120 120)⟩,⟨(R u121 Z1265 121),Z2825,(R Z4598 u107 107),(R Z7043 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z7191,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u121 Z1277 121),(R (R Z2874 u117 117) u120 120),(R (R Z4614 u107 107) u124 124)⟩,⟨(R u71 Z333 71),(R u127 Z1589 127),Z3372,(R Z5228 u112 112)⟩,⟨Z657,(R Z1974 u118 118),Z3763,(R Z5496 u120 120)⟩,⟨(R u84 Z945 84),Z2507,Z4262,(R (R Z5803 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7413 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1363 u28 28),(R u121 Z2962 121),(R Z4682 u120 120)⟩,⟨(R u1 Z392 1),Z1655,Z3452,(R (R Z5282 u107 107) u120 120)⟩,⟨(R u7 Z723 7),Z2044,Z3862,(R (R Z5581 u117 117) u120 120)⟩,⟨Z1054,(R u54 Z2573 54),Z4326,(R (R Z5857 u117 117) u120 120)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R Z7753 u28 28),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,(R u84 (R u76 Z1428 76) 84),(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z4927 u106 106)⟩,⟨(R u76 Z469 76),Z1712,Z3579,(R Z5337 u120 120)⟩,⟨(R u1 Z814 1),(R (R (R Z2157 u44 44) u46 46) u58 58),Z4054,(R Z5643 u117 117)⟩,⟨(R u7 Z1132 7),Z2635,(R Z4414 u124 124),(R Z6753 u68 68)⟩⟩,⟨⟨Z290,(R u126 Z1536 126),(R u127 (R Z3261 u125 125) 127),Z5042⟩,⟨(R u76 (R Z593 u68 68) 76),(R Z1817 u107 107),Z3689,(R Z5404 u117 117)⟩,⟨(R u84 Z894 84),(R Z2345 u125 125),Z4200,(R Z5744 u120 120)⟩,⟨(R u84 Z1219 84),Z2738,(R Z4546 u124 124),(R Z6864 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7220,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u57 Z2941 57),(R Z4638 u120 120)⟩,⟨(R u7 Z340 7),(R u127 Z1598 127),Z3384,Z5242⟩,⟨Z680,(R u7 Z1984 7),Z3823,(R Z5514 u112 112)⟩,⟨(R u84 Z1009 84),(R u57 Z2522 57),Z4282,Z5823⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z7446 u28 28),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1381,(R u126 (R u121 Z2998 121) 126),(R Z4695 u117 117)⟩,⟨(R u65 Z424 65),(R u1 Z1663 1),Z3491,(R (R Z5295 u112 112) u120 120)⟩,⟨(R u71 Z740 71),(R u100 Z2069 100),Z3868,(R Z5605 u120 120)⟩,⟨(R Z1075 u117 117),(R Z2608 u118 118),(R Z4342 u112 112),(R (R Z5866 u120 120) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R u84 (R u76 Z1437 76) 84),(R u126 Z3203 126),(R Z4934 u120 120)⟩,⟨Z483,(R u100 Z1741 100),Z3610,(R Z5348 u117 117)⟩,⟨(R u1 Z825 1),Z2200,(R Z4082 u106 106),(R (R Z5713 u106 106) u117 117)⟩,⟨(R u7 Z1146 7),Z2664,(R Z4436 u107 107),(R Z6762 u68 68)⟩⟩,⟨⟨Z294,(R u126 Z1544 126),Z3319,(R Z5047 u117 117)⟩,⟨Z621,(R u100 (R Z1867 u68 68) 100),Z3713,(R (R Z5413 u117 117) u124 124)⟩,⟨(R u84 Z903 84),(R u126 Z2394 126),(R Z4218 u107 107),(R (R Z5750 u120 120) u124 124)⟩,⟨(R Z1232 u120 120),(R u62 (R u54 Z2781 54) 62),(R Z4566 u106 106),Z6901⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7250 u28 28),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1338,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4658 u112 112) u117 117)⟩,⟨(R u7 Z344 7),(R (R (R Z1628 u28 28) u30 30) u64 64),Z3413,(R Z5264 u117 117)⟩,⟨Z703,(R u71 Z2007 71),Z3835,(R (R Z5548 u106 106) u120 120)⟩,⟨(R u84 (R Z1019 u68 68) 84),(R u121 Z2542 121),(R Z4297 u117 117),(R (R Z5835 u120 120) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z7590 u28 28),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1391,(R u57 Z3022 57),(R Z4702 u124 124)⟩,⟨Z440,(R u1 Z1675 1),Z3545,(R Z5301 u124 124)⟩,⟨Z768,(R u57 Z2089 57),Z3911,(R (R Z5618 u107 107) u112 112)⟩,⟨(R u54 Z1089 54),Z2616,(R Z4358 u120 120),(R Z6254 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z1495 u125 125),(R u127 Z3244 127),(R Z4963 u120 120)⟩,⟨(R Z514 u12 12),(R u100 Z1754 100),Z3618,(R (R Z5378 u106 106) u117 117)⟩,⟨(R u65 Z854 65),(R Z2212 u44 44),Z4102,(R Z5729 u120 120)⟩,⟨(R u71 Z1171 71),Z2671,(R Z4458 u120 120),(R (R Z6808 u28 28) u68 68)⟩⟩,⟨⟨(R u71 Z320 71),Z1554,Z3333,Z5197⟩,⟨Z632,(R Z1920 u117 117),Z3719,(R Z5461 u120 120)⟩,⟨Z907,Z2408,(R Z4238 u117 117),(R (R Z5776 u106 106) u120 120)⟩,⟨(R u57 Z1248 57),(R u62 (R u54 Z2789 54) 62),(R (R Z4582 u106 106) u124 124),Z7006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z7290,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1352,(R u121 Z2955 121),(R Z4677 u117 117)⟩,⟨(R u71 Z368 71),Z1637,Z3427,(R (R Z5273 u106 106) u117 117)⟩,⟨(R u7 Z713 7),(R u71 Z2019 71),Z3858,Z5572⟩,⟨Z1023,Z2563,(R Z4303 u120 120),(R (R Z5844 u112 112) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7713,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u84 Z1422 84),(R u127 (R u121 Z3055 121) 127),(R (R Z4716 u117 117) u124 124)⟩,⟨Z459,(R u65 Z1698 65),Z3569,(R (R Z5308 u117 117) u124 124)⟩,⟨(R u76 Z795 76),(R u57 Z2102 57),Z3943,Z5638⟩,⟨(R Z1125 u118 118),Z2626,Z4390,(R Z6454 u28 28)⟩⟩,⟨⟨Z269,(R Z1499 u125 125),(R u127 Z3256 127),(R Z5008 u117 117)⟩,⟨(R u108 (R u76 Z579 76) 108),(R Z1787 u36 36),Z3642,(R Z5393 u117 117)⟩,⟨Z882,Z2325,Z4190,(R Z5739 u117 117)⟩,⟨Z1197,(R u100 (R u84 Z2702 84) 100),Z4530,(R (R Z6841 u28 28) u68 68)⟩⟩,⟨⟨(R u71 Z327 71),(R Z1577 u63 63),Z3351,(R Z5218 u117 117)⟩,⟨Z649,Z1954,Z3756,(R (R Z5477 u107 107) u117 117)⟩,⟨Z915,Z2463,(R Z4246 u124 124),(R (R (R Z5786 u106 106) u120 120) u124 124)⟩,⟨(R u121 Z1268 121),Z2831,(R Z4602 u107 107),Z7075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z7192 u28 28),(R u1 Z18 1),(R u1 Z18 1)⟩,(R u121 Z1279 121),(R u54 Z2894 54),(R Z4622 u112 112)⟩,⟨(R u7 Z335 7),(R u127 Z1592 127),Z3373,(R Z5231 u117 117)⟩,⟨Z663,(R Z1975 u118 118),Z3764,(R Z5497 u124 124)⟩,⟨(R u84 Z948 84),(R u57 Z2509 57),Z4270,(R (R Z5804 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7416,(R u1 Z40 1),(R u1 Z40 1)⟩,(R Z1364 u28 28),(R u121 Z2963 121),(R Z4683 u120 120)⟩,⟨(R u1 Z398 1),Z1656,Z3454,(R Z5288 u117 117)⟩,⟨(R u7 Z725 7),Z2050,Z3863,(R (R Z5584 u120 120) u124 124)⟩,⟨Z1060,Z2576,(R Z4330 u106 106),(R (R Z5858 u117 117) u124 124)⟩⟩,⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R u84 Z1431 84),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4928 u107 107)⟩,⟨Z472,Z1729,Z3589,(R Z5342 u106 106)⟩,⟨(R u1 Z817 1),(R (R (R Z2159 u44 44) u46 46) u58 58),Z4058,(R Z5644 u120 120)⟩,⟨(R u7 Z1135 7),Z2661,(R Z4430 u106 106),(R (R Z6754 u28 28) u68 68)⟩⟩,⟨⟨Z291,(R u126 Z1539 126),(R u127 (R Z3263 u125 125) 127),(R Z5043 u117 117)⟩,⟨Z599,(R u108 (R u100 Z1846 100) 108),Z3707,(R Z5405 u120 120)⟩,⟨Z899,(R Z2346 u125 125),Z4212,(R Z5745 u124 124)⟩,⟨(R u84 Z1220 84),(R u62 (R u54 Z2774 54) 62),(R (R Z4554 u106 106) u107 107),(R Z6866 u68 68)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z7243,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u57 Z2945 57),(R Z4642 u124 124)⟩,⟨(R u7 Z341 7),Z1600,Z3385,(R Z5243 u117 117)⟩,⟨Z683,(R u7 Z1986 7),Z3829,(R Z5538 u117 117)⟩,⟨(R u84 Z1011 84),Z2530,(R Z4286 u112 112),(R Z5825 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7454,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1388,Z3018,(R Z4696 u117 117)⟩,⟨(R u65 Z428 65),(R u1 Z1669 1),Z3505,Z5298⟩,⟨(R u71 Z742 71),(R (R Z2080 u112 112) u120 120),Z3875,(R (R Z5610 u106 106) u112 112)⟩,⟨Z1076,Z2610,Z4346,(R (R (R Z5869 u117 117) u120 120) u124 124)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z1469 u30 30) u61 61),(R u126 Z3209 126),(R Z4948 u117 117)⟩,⟨(R Z491 u106 106),Z1744,Z3614,(R Z5349 u120 120)⟩,⟨(R u1 Z827 1),Z2202,(R Z4086 u107 107),(R (R Z5714 u106 106) u120 120)⟩,⟨(R u71 Z1165 71),Z2666,(R Z4442 u112 112),(R Z6780 u68 68)⟩⟩,⟨⟨Z295,(R u126 Z1545 126),Z3321,(R Z5048 u120 120)⟩,⟨Z625,Z1871,Z3715,(R Z5439 u117 117)⟩,⟨(R u84 Z904 84),Z2401,Z4224,(R (R (R Z5770 u106 106) u112 112) u117 117)⟩,⟨Z1235,(R u62 (R u54 Z2783 54) 62),(R Z4570 u106 106),(R Z6907 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z7255 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1339,(R u121 Z2949 121),(R (R Z4662 u112 112) u120 120)⟩,⟨(R u71 Z362 71),(R (R (R Z1629 u28 28) u30 30) u64 64),Z3415,(R Z5265 u120 120)⟩,⟨Z704,(R u71 Z2012 71),Z3840,(R (R Z5555 u107 107) u117 117)⟩,⟨(R u84 (R Z1020 u68 68) 84),(R u121 Z2547 121),(R Z4299 u117 117),(R (R Z5839 u112 112) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z7594 u28 28),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1392,(R u57 Z3032 57),(R (R Z4710 u117 117) u120 120)⟩,⟨Z447,(R u65 Z1692 65),Z3563,(R Z5303 u117 117)⟩,⟨Z774,(R u57 Z2095 57),Z3919,(R (R Z5621 u107 107) u117 117)⟩,⟨(R u54 Z1095 54),Z2617,(R Z4362 u124 124),(R Z6310 u28 28)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z1496 u125 125),(R u127 Z3247 127),(R Z4975 u117 117)⟩,⟨(R Z515 u12 12),Z1757,Z3619,(R (R Z5379 u106 106) u120 120)⟩,⟨(R u65 Z856 65),(R Z2213 u44 44),(R Z4106 u117 117),(R (R Z5734 u112 112) u117 117)⟩,⟨(R u71 Z1174 71),Z2677,(R Z4462 u124 124),(R Z6811 u68 68)⟩⟩,⟨⟨(R u71 Z321 71),Z1555,Z3335,Z5202⟩,⟨Z635,(R Z1923 u117 117),Z3735,(R (R Z5469 u106 106) u117 117)⟩,⟨Z908,(R Z2427 u63 63),(R Z4240 u117 117),(R (R Z5779 u106 106) u117 117)⟩,⟨(R u57 Z1250 57),(R u62 (R u54 Z2790 54) 62),(R Z4590 u107 107),Z7038⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7292,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1355,(R u121 Z2956 121),(R Z4679 u117 117)⟩,⟨(R u71 Z369 71),Z1640,Z3443,(R (R Z5274 u106 106) u120 120)⟩,⟨(R u7 Z714 7),(R u71 Z2023 71),Z3859,(R Z5573 u117 117)⟩,⟨Z1032,(R u54 Z2566 54),(R Z4306 u124 124),(R (R (R Z5847 u112 112) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7716,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u76 Z1423 76),(R u127 (R u121 Z3057 121) 127),(R (R Z4722 u120 120) u124 124)⟩,⟨Z460,(R u65 Z1700 65),Z3570,(R (R Z5310 u120 120) u124 124)⟩,⟨(R u76 Z796 76),(R u121 Z2126 121),(R Z3959 u117 117),(R Z5639 u117 117)⟩,⟨(R Z1126 u118 118),Z2629,Z4398,(R Z6562 u28 28)⟩⟩,⟨⟨Z270,(R u126 Z1530 126),(R u127 (R Z3258 u125 125) 127),(R Z5009 u120 120)⟩,⟨(R u108 (R u76 Z585 76) 108),(R Z1788 u36 36),Z3644,(R (R Z5399 u112 112) u117 117)⟩,⟨(R Z887 u20 20),Z2334,Z4194,(R Z5740 u120 120)⟩,⟨(R Z1205 u20 20),(R u100 (R u84 Z2708 84) 100),Z4536,(R (R Z6845 u28 28) u68 68)⟩⟩,⟨⟨(R u71 Z328 71),(R u127 Z1583 127),Z3352,(R Z5219 u120 120)⟩,⟨Z651,Z1957,Z3759,(R (R Z5490 u112 112) u117 117)⟩,⟨Z932,(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z4248 u124 124),(R (R Z5792 u107 107) u117 117)⟩,⟨(R u121 Z1270 121),Z2832,(R (R Z4606 u107 107) u117 117),Z7100⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14121 ok14121)
