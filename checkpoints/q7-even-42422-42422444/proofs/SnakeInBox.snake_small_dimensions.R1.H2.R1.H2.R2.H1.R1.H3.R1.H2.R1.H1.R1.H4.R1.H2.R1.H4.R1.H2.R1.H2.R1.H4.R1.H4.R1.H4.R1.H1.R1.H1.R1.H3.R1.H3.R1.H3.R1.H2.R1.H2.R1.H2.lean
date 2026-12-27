import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s33376 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309867) (lf 57349) (lf 57349)) (node (lf 1318945) (lf 819740904289386520) (lf 1318945) (lf 1318945)) (node (lf 16711622809) (lf 981902378725457974) (lf 16711622809) (lf 16711622809)) (node (lf 15504007363) (lf 91268592222216) (lf 15504007363) (lf 15504007363))) (node (node (lf 13490004101) (lf 3506533) (lf 13490004101) (lf 13490004101)) (node (lf 1368103) (lf 8855491081263790243864) (lf 1368103) (lf 1368103)) (node (lf 14161633475) (lf 131954818023496) (lf 14161633475) (lf 14161633475)) (node (lf 1080994218402152620) (lf 6494019607249497178132) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 7674638256168252833928) (lf 98966516588596) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 792728653582860428) (lf 1080990364876013670) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1053955576127045770) (lf 1080992568060018794) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1666396739890462770) (lf 12349292570) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88520954929301) (lf 1116998268757737479) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170899) (lf 7896026217641687826484) (lf 12148170899) (lf 12148170899)) (node (lf 16577650887) (lf 16443015204) (lf 16577650887) (lf 16577650887)) (node (lf 2105599) (lf 1071964475802632260) (lf 2105599) (lf 2105599)))) (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 10805813393) (lf 8633850929201975492632) (lf 10805813393) (lf 10805813393)) (node (lf 69823216672799) (lf 9371972910223507357750) (lf 69823216672799) (lf 69823216672799)) (node (lf 1099008066820014244) (lf 107761266884616) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1206973497100812292) (lf 3457393) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12416508069) (lf 119858848301108) (lf 12416508069) (lf 12416508069)) (node (lf 1630279) (lf 125358687682646) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 111060607123476) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7748434236364146507923) (lf 139648446742539) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702695) (lf 100067101294636) (lf 11879702695) (lf 11879702695)) (node (lf 14966989007) (lf 9150666050922397696102) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 999900283084193824) (lf 8523817079) (lf 8523817079))) (node (node (lf 10805780617) (lf 14362402902) (lf 10805780617) (lf 10805780617)) (node (lf 1098979476296319124) (lf 8486403092794760036404) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 120410684874907) (lf 16443228222) (lf 120410684874907) (lf 120410684874907)) (node (lf 3449251) (lf 114362363281476) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 3211591) (lf 4630585349) (lf 4630585349)) (node (lf 11476983971) (lf 8412580072309605793816) (lf 11476983971) (lf 11476983971)) (node (lf 140200551833775) (lf 125357211287616) (lf 140200551833775) (lf 140200551833775)) (node (lf 1108016365720846534) (lf 8781388846397831544844) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1695889) (lf 3416479) (lf 1695889) (lf 1695889)) (node (lf 10994466657705893576714) (lf 1026926278626541632) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 127008023044291) (lf 139653278580836) (lf 127008023044291) (lf 127008023044291)) (node (lf 140203773485231) (lf 7674593214670058078230) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 810731505810817156) (lf 12080021511) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 62126769446929) (lf 8486403088396713525292) (lf 62126769446929) (lf 62126769446929)) (node (lf 16174948559) (lf 1103478675124649996) (lf 16174948559) (lf 16174948559)) (node (lf 17114783927) (lf 7305793448880598712356) (lf 17114783927) (lf 17114783927))) (node (node (lf 8043492070650799079562) (lf 119861129830486) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015777091735) (lf 1053962171652587572) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967070879) (lf 828743704423596040) (lf 14967070879) (lf 14967070879)) (lf 3244303))) (node (node (node (lf 13221798021) (lf 3539285) (lf 13221798021) (lf 13221798021)) (node (lf 11611185315) (lf 139648178307096) (lf 11611185315) (lf 11611185315)) (node (lf 1153027620231119024) (lf 8486529200181396406336) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 130307900137643) (lf 828744804740546580) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 2214731785) (lf 774702701744422923) (lf 2214731785) (lf 2214731785)) (node (lf 24741897609229) (lf 16107405424) (lf 24741897609229) (lf 24741897609229)) (node (lf 110514274869385) (lf 8855464093750886432854) (lf 110514274869385) (lf 110514274869385)) (node (lf 141303419363505) (lf 7305766419586253045782) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 118209782145171) (lf 900819985864507403) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030833297) (lf 1080983768879988780) (lf 132503030833297) (lf 132503030833297)) (node (lf 981902380672499858) (lf 1103512760656707606) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 17181868268) (lf 882806693443436586) (lf 17181868268) (lf 17181868268))) (node (node (lf 4228112411) (lf 136354072715384) (lf 4228112411) (lf 4228112411)) (node (lf 101717107974297) (lf 9371810780636921724982) (lf 101717107974297) (lf 101717107974297)) (node (lf 1712289) (lf 6125039683181291503624) (lf 1712289) (lf 1712289)) (lf 3211553)))) (node (node (node (node (lf 548869) (lf 3522861) (lf 548869) (lf 548869)) (node (lf 1297054836638023696) (lf 963856092365504536) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 12752142506) (lf 9150548930943806783542) (lf 12752142506) (lf 12752142506)) (node (lf 8634112179769926238370) (lf 96766150443016) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 7379382255801213173892) (lf 3424615) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 10846928735012479320070) (lf 819749700650844204) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6778560579) (lf 1080983770759037000) (lf 6778560579) (lf 6778560579)) (node (lf 62129856929871) (lf 855785094202769428) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 5570207763) (lf 109961632866376) (lf 5570207763) (lf 5570207763)) (node (lf 1062946280693858444) (lf 1144042958682570858) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436465227) (lf 1144050659424714872) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 6494001599448057430048) (lf 2007219) (lf 2007219))) (node (node (lf 88520954929289) (lf 13422878792) (lf 88520954929289) (lf 88520954929289)) (node (lf 1466531) (lf 9150404814656219037748) (lf 1466531) (lf 1466531)) (node (lf 9076798001593970114710) (lf 1103489671985922086) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249018049) (lf 13960151120) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 1597575) (lf 3522871) (lf 1597575) (lf 1597575)) (node (lf 12953329817) (lf 7084360455804573614104) (lf 12953329817) (lf 12953329817)) (node (lf 12953575583) (lf 9150666024534118629430) (lf 12953575583) (lf 12953575583)) (node (lf 61029808136231) (lf 122054918258696) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 702640716170477700) (lf 3424627) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416508041) (lf 1080962877085319220) (lf 12416508041) (lf 12416508041)) (node (lf 56630687883331) (lf 136353804124246) (lf 56630687883331) (lf 56630687883331)) (node (lf 140203907735787) (lf 7305604289999667413014) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 3556974613) (lf 119858310512647) (lf 3556974613) (lf 3556974613)) (node (lf 12819226795) (lf 8855256905078282829868) (lf 12819226795) (lf 12819226795)) (node (lf 16040714443) (lf 9372063010803357253738) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 7674728328156437577760) (lf 8523800679) (lf 8523800679))) (node (node (lf 1270031589404983306) (lf 1785867) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1499191) (lf 125356405981236) (lf 1499191) (lf 1499191)) (node (lf 120410617757850) (lf 16443293766) (lf 120410617757850) (lf 120410617757850)) (node (lf 3383707) (lf 114362497499206) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3424585) (lf 2483200005) (lf 2483200005)) (node (lf 1351717) (lf 9371810764144247308312) (lf 1351717) (lf 1351717)) (node (lf 35738356162593) (lf 136352327729216) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108016365720617126) (lf 93467883945996) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1302663) (lf 3441023) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 1144019868938387520) (lf 129204361732267) (lf 129204361732267)) (node (lf 8486466154191170060422) (lf 139653412798566) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9372026984762366017710) (lf 7305676347593705472022) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 47830433718291) (lf 963869285364187188) (lf 47830433718291) (lf 47830433718291)) (node (lf 11216124835161333661712) (lf 14631141420) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 16174948497) (lf 1103464382010146836) (lf 16174948497) (lf 16174948497)) (node (lf 9372063017957162926262) (lf 130852890460196) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88521223348365) (lf 1117010364392734806) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015642841255) (lf 8855464075059188760628) (lf 105015642841255) (lf 105015642841255)) (node (lf 17114587343) (lf 8191020976244990836744) (lf 17114587343) (lf 17114587343)) (lf 3162391))) (node (node (node (lf 319495) (lf 3490135) (lf 319495) (lf 319495)) (node (lf 125906229436579) (lf 9371909843336049639448) (lf 125906229436579) (lf 125906229436579)) (node (lf 1597507) (lf 9371972915721065496640) (lf 1597507) (lf 1597507)) (node (lf 129207851638955) (lf 6125039689778361270292) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436088337) (lf 10200743943) (lf 5436088337) (lf 5436088337)) (node (lf 1351104630041640972) (lf 1053959971018719318) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912455598217) (lf 9371999949413457674326) (lf 114912455598217) (lf 114912455598217)) (node (lf 1153054011731837136) (lf 7674728322658879438870) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 7896026202252887867526) (lf 119858982346806) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 132504104607889) (lf 8634103141776224976940) (lf 132504104607889) (lf 132504104607889)) (node (lf 186922480205844) (lf 1103472079396962336) (lf 186922480205844) (lf 186922480205844)) (node (lf 1720444884563640382) (lf 12349472816) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 6375858207) (lf 1080989262411497479) (lf 6375858207) (lf 6375858207)) (node (lf 136902151184567) (lf 8633977046484216512566) (lf 136902151184567) (lf 136902151184567)) (node (lf 6913040483) (lf 7674566185375712411656) (lf 6913040483) (lf 6913040483)) (lf 3195173)))) (node (node (node (node (lf 286739) (lf 3309873) (lf 286739) (lf 286739)) (node (lf 106113677910173) (lf 1080949682677350424) (lf 106113677910173) (lf 106113677910173)) (node (lf 104465551409306) (lf 1053962171786805302) (lf 104465551409306) (lf 104465551409306)) (node (lf 1603336999258325028) (lf 936849886690279432) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 352267) (lf 3441003) (lf 352267) (lf 352267)) (node (lf 15503515811) (lf 1053936881274535980) (lf 15503515811) (lf 15503515811)) (node (lf 125907571876035) (lf 8634112164368642523208) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856897071) (lf 999900282278887444) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10134659219) (lf 1278091) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 6715425585324827770924) (lf 7449485359) (lf 7449485359)) (node (lf 5302214727) (lf 9371981942711529554020) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 7674593220167616217120) (lf 1859795) (lf 1859795))) (node (node (lf 12416393367) (lf 119860189790219) (lf 12416393367) (lf 12416393367)) (node (lf 169328347856916) (lf 981890283963154484) (lf 169328347856916) (lf 169328347856916)) (node (lf 14430052505) (lf 1103512761730449446) (lf 14430052505) (lf 14430052505)) (node (lf 3162371) (lf 114361960628286) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335443) (lf 3375425) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 100065759117336) (lf 2885984291) (lf 2885984291)) (node (lf 140200686117047) (lf 981894682815037504) (lf 140200686117047) (lf 140200686117047)) (node (lf 13208400242012120989734) (lf 6272568601973985820684) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 139271) (lf 3408249) (lf 139271) (lf 139271)) (node (lf 12416589961) (lf 12215091254) (lf 12416589961) (lf 12416589961)) (node (lf 98531217821732469624815622) (lf 15705260138) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507192058063) (lf 7674566193072293806102) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516339626131) (lf 1026915279751708683) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 7896071249239915102252) (lf 16040583343) (lf 16040583343)) (node (lf 8781650092566125297862) (lf 1103472077786349576) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986798647) (lf 108862389141536) (lf 7986798647) (lf 7986798647))) (node (node (lf 10671595675) (lf 15301640203) (lf 10671595675) (lf 10671595675)) (node (lf 11437260579116744491030) (lf 136351522422836) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825364418591) (lf 1103512765488545886) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260681) (lf 130855843250256) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3342667) (lf 10000343173) (lf 10000343173)) (node (lf 29140078338053) (lf 9371846792941266337816) (lf 29140078338053) (lf 29140078338053)) (node (lf 175926222913568) (lf 8486466149786613104704) (lf 175926222913568) (lf 175926222913568)) (node (lf 1630363545429098570) (lf 882806691430170636) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1695903) (lf 83571943604235) (lf 1695903) (lf 1695903)) (node (lf 11745452195) (lf 1080973872201597000) (lf 11745452195) (lf 11745452195)) (node (lf 44535120453701) (lf 136355548954736) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372022478413690945710) (lf 855785094336987158) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 47832447049751) (lf 1026919680147488820) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953460911) (lf 136350985551916) (lf 12953460911) (lf 12953460911)) (node (lf 680003) (lf 1103486372243030036) (lf 680003) (lf 680003)) (node (lf 25233924214) (lf 107763280150566) (lf 25233924214) (lf 25233924214))) (node (node (lf 86321998758028) (lf 125358956118027) (lf 86321998758028) (lf 86321998758028)) (node (lf 7010591510958326464662) (lf 8855491096656953032756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 140202699612319) (lf 828744803935240200) (lf 140202699612319) (lf 140202699612319)) (lf 3408153))) (node (node (node (lf 1368199) (lf 3277151) (lf 1368199) (lf 1368199)) (node (lf 12148056197) (lf 8634103130781108699160) (lf 12148056197) (lf 12148056197)) (node (lf 5033746499) (lf 9371999937318829768768) (lf 5033746499) (lf 5033746499)) (node (lf 1062978719843958954) (lf 87970862596116) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 11879456909) (lf 963853892201398296) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577771) (lf 126458468204646) (lf 130304007577771) (lf 130304007577771)) (node (lf 1663051) (lf 1035953273251348580) (lf 1663051) (lf 1663051)) (node (lf 1153054011731607728) (lf 8191246163922941165590) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 18143619768341) (lf 1080963973643681803) (lf 18143619768341) (lf 18143619768341)) (node (lf 3557187619) (lf 8855491092258906521644) (lf 3557187619) (lf 3557187619)) (node (lf 12618104422856248672326) (lf 16442982432) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 140204310257855) (lf 882809992917844030) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 14966595743) (lf 1080990361923141639) (lf 14966595743) (lf 14966595743)) (node (lf 12953526453) (lf 117659958689846) (lf 12953526453) (lf 12953526453)) (node (lf 6913024067) (lf 828752500516749320) (lf 6913024067) (lf 6913024067)) (lf 3211559)))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 1106053) (lf 1106053)) (node (lf 88521223381137) (lf 7084324427007554584600) (lf 88521223381137) (lf 88521223381137)) (node (lf 69823350956087) (lf 8486529194683838267446) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099008066820260036) (lf 104462731952136) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1400971) (lf 3342703) (lf 1400971) (lf 1400971)) (node (lf 127005875298467) (lf 864790094971142196) (lf 127005875298467) (lf 127005875298467)) (node (lf 1026930679425286276) (lf 9371999941716876279880) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076833871) (lf 107762072190996) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 10403111059) (lf 131951865454704) (lf 10403111059) (lf 10403111059)) (node (lf 4228243495) (lf 981883686356418604) (lf 4228243495) (lf 4228243495)) (node (lf 7449731143) (lf 9150666049822886068324) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 855785095008075808) (lf 2040053) (lf 2040053))) (node (node (lf 101715094446217) (lf 1080973870792310856) (lf 101715094446217) (lf 101715094446217)) (node (lf 101716973740181) (lf 8855301945472603127860) (lf 101716973740181) (lf 101716973740181)) (node (lf 136353804779672) (lf 16443113520) (lf 136353804779672) (lf 136353804779672)) (node (lf 3260675) (lf 8191246189211708604484) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3522881) (lf 1089541) (lf 1089541)) (node (lf 6644097059) (lf 9150404799263056248856) (lf 6644097059) (lf 6644097059)) (node (lf 12819292319) (lf 9150485886046581620800) (lf 12819292319) (lf 12819292319)) (node (lf 135805726941383) (lf 82472767504396) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1187979) (lf 3506553) (lf 1187979) (lf 1187979)) (node (lf 101166211170440) (lf 1116992773615976502) (lf 101166211170440) (lf 101166211170440)) (node (lf 127007486189767) (lf 126459138850916) (lf 127007486189767) (lf 127007486189767)) (node (lf 140203773485287) (lf 7305649325995941199894) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 99516339626117) (lf 819754097288069172) (lf 99516339626117) (lf 99516339626117)) (node (lf 62126769446959) (lf 8855301941074556616748) (lf 62126769446959) (lf 62126769446959)) (node (lf 1513254010252492816) (lf 1103464381473275916) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 16712130775) (lf 828759099465662500) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698127515) (lf 16644104312) (lf 14698127515) (lf 14698127515)) (node (lf 11437512784544503480342) (lf 8855401024664405458996) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12913288357382309134366) (lf 6493884492663606050824) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3244301))) (node (node (node (lf 11074117765) (lf 3342673) (lf 11074117765) (lf 11074117765)) (node (lf 10773132750418740527108) (lf 126454038577176) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 141300197744817) (lf 1035947773948379200) (lf 141300197744817) (lf 141300197744817)) (node (lf 13355938164155175485482) (lf 108861046964236) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1140957193) (lf 126452897726475) (lf 1140957193) (lf 1140957193)) (node (lf 8633859947400709554314) (lf 1786012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1477224663142154308) (lf 1035947775424774230) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 202317723713584) (lf 936849887629803542) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 84023517546408279781031942) (lf 1116991672695062580) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879686289) (lf 8855401020266358947884) (lf 11879686289) (lf 11879686289)) (node (lf 14430134467) (lf 1103489670912180246) (lf 14430134467) (lf 14430134467)) (node (lf 1153058410315284664) (lf 8191291208715307974694) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 2214846487) (lf 128657491050507) (lf 2214846487) (lf 2214846487)) (node (lf 9076653869361651826838) (lf 7896071254737473241142) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 2105567) (lf 7674521149379438624776) (lf 2105567) (lf 2105567)) (lf 3195163))) (node (node (node (lf 79791760533807327459983364) (lf 3375461) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 8634112137980363456536) (lf 125906229502117) (lf 125906229502117)) (node (lf 15235326147) (lf 14631370824) (lf 15235326147) (lf 15235326147)) (node (lf 15906726061) (lf 90169885884436) (lf 15906726061) (lf 15906726061))) (node (node (lf 14026940553) (lf 1080947482513244184) (lf 14026940553) (lf 14026940553)) (node (lf 97318390243469) (lf 1053967667600113764) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206509461699) (lf 1144039664308437092) (lf 129206509461699) (lf 129206509461699)) (node (lf 974899) (lf 122055857782806) (lf 974899) (lf 974899))) (node (node (lf 1261025489527685140) (lf 12886007872) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 11289650596080848748562) (lf 9372062976718496792620) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 14430134471) (lf 1103486373316771876) (lf 14430134471) (lf 14430134471)) (node (lf 1153061708849987774) (lf 891820490707484740) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 12819095703) (lf 1144042956669141003) (lf 12819095703) (lf 12819095703)) (node (lf 16711622837) (lf 128655075131446) (lf 16711622837) (lf 16711622837)) (node (lf 15772459235) (lf 7305658325498614562824) (lf 15772459235) (lf 15772459235)) (lf 3162411))))) (node (node (node (node (node (lf 90117) (lf 3375405) (lf 90117) (lf 90117)) (node (lf 35736342749209) (lf 864776900563173400) (lf 35736342749209) (lf 35736342749209)) (node (lf 9150449853405433594008) (lf 8412679167994082541622) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15504007331) (lf 6494019600652427411464) (lf 15504007331) (lf 15504007331))) (node (node (lf 10268844169) (lf 3539301) (lf 10268844169) (lf 10268844169)) (node (lf 30239724199971) (lf 9150666008041444212760) (lf 30239724199971) (lf 30239724199971)) (node (lf 15235375299) (lf 136352864600136) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 828755799856988180) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 98966516621364) (lf 1204243) (lf 1204243)) (node (lf 1062946280693907620) (lf 1144040759659315302) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1053962173398212746) (lf 1117021365079048298) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 2023669) (lf 107762474844186) (lf 2023669) (lf 2023669))) (node (node (lf 84122774184073) (lf 1116998268757737483) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499315) (lf 981884786404933684) (lf 1499315) (lf 1499315)) (node (lf 14430036119) (lf 1103512761596231716) (lf 14430036119) (lf 14430036119)) (node (lf 17249067201) (lf 936857586492899398) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1138823) (lf 3408183) (lf 1138823) (lf 1138823)) (node (lf 12953329821) (lf 8855211858086892765208) (lf 12953329821) (lf 12953329821)) (node (lf 11732417495893667069982) (lf 9150620988537844842550) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1892455) (lf 108860778528776) (lf 1892455) (lf 1892455))) (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (node (lf 11208532105) (lf 1026919681556774964) (lf 11208532105) (lf 11208532105)) (node (lf 47833655337027) (lf 126458199326806) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826438291503) (lf 114359142055956) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1220629) (lf 900814492534374444) (lf 1220629) (lf 1220629)) (node (lf 12819243183) (lf 981884785868062764) (lf 12819243183) (lf 12819243183)) (node (lf 16040730831) (lf 9372063008604333998182) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 12349341728) (lf 8121147495) (lf 8121147495))) (node (node (lf 12416458905) (lf 14362435670) (lf 12416458905) (lf 12416458905)) (node (lf 9002839869819446395028) (lf 9371846808334429126708) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122060489244874) (lf 1103512763341062206) (lf 122060489244874) (lf 122060489244874)) (node (lf 3482023) (lf 122058944790596) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1409392645) (lf 3227975) (lf 1409392645) (lf 1409392645)) (node (lf 12013887651) (lf 8486367048604578218008) (lf 12013887651) (lf 12013887651)) (node (lf 140200551833759) (lf 126456722931776) (lf 140200551833759) (lf 140200551833759)) (node (lf 1108016365720846502) (lf 7305658327697637818380) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1302667) (lf 3359103) (lf 1302667) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 1035933477881299008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127008023109831) (lf 128658296356966) (lf 127008023109831) (lf 127008023109831)) (node (lf 140203773452495) (lf 91269531746326) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 810733704834072708) (lf 12080701492) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11215908654132681342992) (lf 9150485875051465343020) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16174948553) (lf 134702523580428) (lf 16174948553) (lf 16174948553)) (node (lf 16577781975) (lf 7674728330355460833316) (lf 16577781975) (lf 16577781975))) (node (node (lf 88521223397525) (lf 1026938371845161046) (lf 88521223397525) (lf 88521223397525)) (node (lf 135802505339063) (lf 1080983769416859700) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967038159) (lf 7231790284410349322248) (lf 14967038159) (lf 14967038159)) (lf 3260687))) (node (node (node (lf 1105927) (lf 3359063) (lf 1105927) (lf 1105927)) (node (lf 12148056227) (lf 8412679151501408124952) (lf 12148056227) (lf 12148056227)) (node (lf 1153027620231119008) (lf 8634103152771341254720) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 131407411962059) (lf 7305586274501646270484) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473609) (lf 810731504870522904) (lf 3288473609) (lf 3288473609)) (node (lf 26941055082509) (lf 16644276344) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027399367) (lf 9371972927815693402198) (lf 14027399367) (lf 14027399367)) (node (lf 132507191877809) (lf 7674701301061115166742) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 118209782210711) (lf 12214919222) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953460881) (lf 1117012565899018284) (lf 12953460881) (lf 12953460881)) (node (lf 680005) (lf 1103472078994309146) (lf 680005) (lf 680005)) (node (lf 2089087) (lf 12349423658) (lf 2089087) (lf 2089087))) (node (node (lf 6375596059) (lf 139652607565950) (lf 6375596059) (lf 6375596059)) (node (lf 136901614297269) (lf 109963377180726) (lf 136901614297269) (lf 136901614297269)) (node (lf 2105505) (lf 6493974564656153624584) (lf 2105505) (lf 2105505)) (lf 3244321)))) (node (node (node (node (lf 286727) (lf 3178801) (lf 286727) (lf 286727)) (node (lf 1297071879269629976) (lf 1026906487148806168) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 12752142490) (lf 9371909859828724056118) (lf 12752142490) (lf 12752142490)) (node (lf 1876069) (lf 855785093397463048) (lf 1876069) (lf 1876069))) (node (node (lf 1138699) (lf 3457383) (lf 1138699) (lf 1138699)) (node (lf 10847144907794593103878) (lf 900814493943660588) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6778593349) (lf 1117012567778066504) (lf 6778593349) (lf 6778593349)) (node (lf 62129856929839) (lf 882806691967041556) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 1812127763) (lf 1277959) (lf 1812127763) (lf 1812127763)) (node (lf 3288719403) (lf 1117024659453182064) (lf 3288719403) (lf 3288719403)) (node (lf 5436465223) (lf 8634112179761805312100) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 828753601639006240) (lf 2023651) (lf 2023651))) (node (node (lf 101715631349911) (lf 13422362635) (lf 101715631349911) (lf 101715631349911)) (node (lf 1466515) (lf 7379562419573154644020) (lf 1466515) (lf 1466515)) (node (lf 1761481) (lf 1103496269055787046) (lf 1761481) (lf 1761481)) (node (lf 2105585) (lf 15973417070) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1204363) (lf 3277119) (lf 1204363) (lf 1204363)) (node (lf 12953329809) (lf 98966247473176) (lf 12953329809) (lf 12953329809)) (node (lf 17114341567) (lf 9372026953419035902006) (lf 17114341567) (lf 17114341567)) (node (lf 13208400242012121219142) (lf 130851011411976) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 774698310208405636) (lf 3539315) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416589989) (lf 1116991674104348724) (lf 12416589989) (lf 12416589989)) (node (lf 56630687948871) (lf 139652339056726) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507192090831) (lf 6493974572352735019030) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 3556941829) (lf 119858311258156) (lf 3556941829) (lf 3556941829)) (node (lf 16040452267) (lf 9150404810258172526636) (lf 16040452267) (lf 16040452267)) (node (lf 14966972615) (lf 9372063014101892137072) (lf 14966972615) (lf 14966972615)) (node (lf 8523800663) (lf 8191237162221244547104) (lf 8523800663) (lf 8523800663))) (node (node (lf 155032951603210) (lf 1785995) (lf 155032951603210) (lf 155032951603210)) (node (lf 30239992635415) (lf 126455917625396) (lf 30239992635415) (lf 30239992635415)) (node (lf 999919527894007962) (lf 16443326538) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3178761) (lf 122059079008326) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4630683653) (lf 3457353) (lf 4630683653) (lf 4630683653)) (node (lf 29140078338083) (lf 109961363914776) (lf 29140078338083) (lf 29140078338083)) (node (lf 175926223028272) (lf 139650862661696) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870067985174806694) (lf 828759097855049740) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433735) (lf 3473791) (lf 1433735) (lf 1433735)) (node (lf 11611234467) (lf 13423050824) (lf 11611234467) (lf 11611234467)) (node (lf 8486466157489772093574) (lf 131957099724906) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 8855513644349823500462) (lf 7305703369191469744150) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 30238650343447) (lf 119858848129076) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879702701) (lf 125355869110316) (lf 11879702701) (lf 11879702701)) (node (lf 1080978823360086160) (lf 1103469879568367636) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2039929) (lf 93469628776486) (lf 2039929) (lf 2039929))) (node (node (lf 720662262378037388) (lf 1144031962157006934) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015642841239) (lf 9371972909123995729972) (lf 105015642841239) (lf 105015642841239)) (node (lf 17114587295) (lf 81372987424776) (lf 17114587295) (lf 17114587295)) (lf 3227927))) (node (node (node (lf 581639) (lf 3162463) (lf 581639) (lf 581639)) (node (lf 12148121765) (lf 1026940572009267224) (lf 12148121765) (lf 12148121765)) (node (lf 4765294659) (lf 9150620994035402981440) (lf 4765294659) (lf 4765294659)) (node (lf 1071986469458690250) (lf 6493974571253223391252) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5436219409) (lf 10201653272) (lf 5436219409) (lf 5436219409)) (node (lf 1351106279510409228) (lf 1080981568782991446) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13490495625) (lf 9150666042126304673878) (lf 13490495625) (lf 13490495625)) (node (lf 1153054011731837104) (lf 8191237156723686408214) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7896026205551489900678) (lf 1026920777309929483) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8855301943827497320592) (lf 9150611975841031946284) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761367) (lf 1103473178908606496) (lf 1761367) (lf 1761367)) (node (lf 1720444884563509310) (lf 107763951239216) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805829787) (lf 1080989263955099748) (lf 10805829787) (lf 10805829787)) (node (lf 12416639129) (lf 8855337975369133785142) (lf 12416639129) (lf 12416639129)) (node (lf 7181475939) (lf 87970057289736) (lf 7181475939) (lf 7181475939)) (lf 3227941)))) (node (node (node (node (lf 548883) (lf 3195187) (lf 548883) (lf 548883)) (node (lf 10805829789) (lf 1116978479696379928) (lf 10805829789) (lf 10805829789)) (node (lf 1564735) (lf 1080983769551077430) (lf 1564735) (lf 1564735)) (node (lf 1603336999258325028) (lf 999900281473581064) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 614411) (lf 3457387) (lf 614411) (lf 614411)) (node (lf 12282355879) (lf 1116987276057837612) (lf 12282355879) (lf 12282355879)) (node (lf 125907571875973) (lf 9150620998433449492552) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826572574799) (lf 12349243412) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403094675) (lf 117658214260822) (lf 10403094675) (lf 10403094675)) (node (lf 3154468903) (lf 7379508371979579588652) (lf 3154468903) (lf 3154468903)) (node (lf 6375989323) (lf 8855491123045232099428) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 8191102054232423186464) (lf 1859763) (lf 1859763))) (node (node (lf 88520954912905) (lf 1026930675263766600) (lf 88520954912905) (lf 88520954912905)) (node (lf 1387137825643986964) (lf 8412580087702768582708) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 2040009) (lf 1103478677137915946) (lf 2040009) (lf 2040009)) (node (lf 3187075) (lf 8781587032269226901566) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 3422855203) (lf 8412535036313332006936) (lf 3422855203) (lf 3422855203)) (node (lf 140200686117039) (lf 8486403099391829803072) (lf 140200686117039) (lf 140200686117039)) (node (lf 131407143526599) (lf 6493929530858903093260) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253969) (lf 3424633) (lf 253969) (lf 253969)) (node (lf 828759099600830600) (lf 1026920781068402742) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 98531217821735768159698950) (lf 16107913328) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192058031) (lf 87970996813846) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 86321931657349) (lf 1053936877918584843) (lf 86321931657349) (lf 86321931657349)) (node (lf 1450033) (lf 981890283426283564) (lf 1450033) (lf 1450033)) (node (lf 1712209) (lf 1103489669972656136) (lf 1712209) (lf 1712209)) (node (lf 7986667575) (lf 130852622024736) (lf 7986667575) (lf 7986667575))) (node (node (lf 120407194837147) (lf 15435874315) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437512784544503578662) (lf 139650057355316) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1576312102153994270) (lf 16443621486) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3293449) (lf 130856782774366) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 55528894341157) (lf 117657945423896) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691389105) (lf 8855401031261475225664) (lf 106115691389105) (lf 106115691389105)) (node (lf 1630363545429098538) (lf 891813890684928012) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1695919) (lf 100064618266635) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 1117002669220626504) (lf 129204361715875) (lf 129204361715875)) (node (lf 40136939708425) (lf 139654083887216) (lf 40136939708425) (lf 40136939708425)) (node (lf 1974385) (lf 882806692101259286) (lf 1974385) (lf 1974385))) (node (node (lf 84022336846697872777953286) (lf 1026919677798285323) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16174686383) (lf 139649520484396) (lf 16174686383) (lf 16174686383)) (node (lf 679955) (lf 1103496267847827476) (lf 679955) (lf 679955)) (node (lf 3080313) (lf 7674737338654227218470) (lf 3080313) (lf 3080313))) (node (node (lf 87971467526284) (lf 125358956437604) (lf 87971467526284) (lf 87971467526284)) (node (lf 9076653869361651925158) (lf 9150666023434607001652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699579599) (lf 7010438362724686807048) (lf 140202699579599) (lf 140202699579599)) (lf 3490073))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (node (lf 15369412773) (lf 8855464059666025971736) (lf 15369412773) (lf 15369412773)) (node (lf 13356277955) (lf 9150666030031676768320) (lf 13356277955) (lf 13356277955)) (node (lf 1071985919098699946) (lf 6272631656766815633428) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 14026940557) (lf 1026904284635267079) (lf 14026940557) (lf 14026940557)) (node (lf 95119232770189) (lf 136354072854648) (lf 95119232770189) (lf 95119232770189)) (node (lf 1486230763019452426) (lf 1053967671760863332) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1153054011597390000) (lf 108861718052886) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 13745439023113) (lf 1144014369970962486) (lf 13745439023113) (lf 13745439023113)) (node (lf 3557187603) (lf 9371999926323713490988) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856248672278) (lf 1103473179177041956) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 140203773386943) (lf 891817192172601406) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10671579287) (lf 1144040758250029158) (lf 10671579287) (lf 10671579287)) (node (lf 106115288703129) (lf 14631223350) (lf 106115288703129) (lf 106115288703129)) (node (lf 7181459523) (lf 90169080578056) (lf 7181459523) (lf 7181459523)) (lf 3227943)))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 1138821) (lf 1138821)) (node (lf 106113677893785) (lf 94568200896536) (lf 106113677893785) (lf 106113677893785)) (node (lf 69823350956079) (lf 8634103147273783115830) (lf 69823350956079) (lf 69823350956079)) (node (lf 1099008066820260004) (lf 8781505937789120135176) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1663115) (lf 3375473) (lf 1663115) (lf 1663115)) (node (lf 127005875364007) (lf 900818891990171700) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026930679425286276) (lf 9150666034429723279432) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 61030076833839) (lf 7674737328758622568468) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 12013723795) (lf 136349911933048) (lf 12013723795) (lf 12013723795)) (node (lf 7449468967) (lf 9150395803058917769260) (lf 7449468967) (lf 7449468967)) (node (lf 7449862223) (lf 9372026978707803340900) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 882806692772347936) (lf 2007269) (lf 2007269))) (node (node (lf 10268876937) (lf 1117002667811340360) (lf 10268876937) (lf 10268876937)) (node (lf 99517816152213) (lf 9371810779537410097204) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610245066955) (lf 1103512762401538096) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293443) (lf 108864805060676) (lf 3293443) (lf 3293443)))) (node (node (node (lf 872488965) (lf 3547567) (lf 872488965) (lf 872488965)) (node (lf 3422904355) (lf 105563317338136) (lf 3422904355) (lf 3422904355)) (node (lf 17114325175) (lf 9371846814931498893376) (lf 17114325175) (lf 17114325175)) (node (lf 135805726941351) (lf 828750301761896460) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187975) (lf 3539321) (lf 1187975) (lf 1187975)) (node (lf 101166882275464) (lf 1144014371380248630) (lf 101166882275464) (lf 101166882275464)) (node (lf 127008023060679) (lf 128658162139236) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407411994831) (lf 7674584207470803320854) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 6641530511650192507012) (lf 819754097556504628) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416605713) (lf 9371810775139363586092) (lf 35737416605713) (lf 35737416605713)) (node (lf 12396716465226540187664) (lf 1103472078054785036) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16712130743) (lf 96768029491236) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671579283) (lf 16643981323) (lf 10671579283) (lf 10671579283)) (node (lf 105015777091763) (lf 9371909858729212428340) (lf 105015777091763) (lf 105015777091763)) (node (lf 14967070935) (lf 828739306377019400) (lf 14967070935) (lf 14967070935)) (lf 3293453))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 10773348927599370608674) (lf 128653061865496) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 106115288670369) (lf 1053962172457893952) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407546245347) (lf 111060070252556) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 2214731789) (lf 85772108619800) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 15302099044) (lf 1417261) (lf 1417261)) (node (lf 1477220814650114056) (lf 1080983771698561110) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 202317723467824) (lf 999900282413105174) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 100615582834835) (lf 1144013270459334708) (lf 100615582834835) (lf 100615582834835)) (node (lf 16174686381) (lf 1026940573351444524) (lf 16174686381) (lf 16174686381)) (node (lf 14430134419) (lf 1103490770423824406) (lf 14430134419) (lf 14430134419)) (node (lf 2105589) (lf 130853024677926) (lf 2105589) (lf 2105589))) (node (node (lf 4228128799) (lf 128657491320938) (lf 4228128799) (lf 4228128799)) (node (lf 9076653868811560468630) (lf 981890284097372214) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826977) (lf 82472499068936) (lf 1826977) (lf 1826977)) (lf 3244315))) (node (node (node (lf 9740205138888510980100) (lf 3391845) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 8855473066865280729112) (lf 125905692565637) (lf 125905692565637)) (node (lf 13624729795) (lf 125357748158536) (lf 13624729795) (lf 13624729795)) (node (lf 16175177957) (lf 7305658332095684329492) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879587985) (lf 1116976279532273688) (lf 11879587985) (lf 11879587985)) (node (lf 130304007577765) (lf 1080989265364385892) (lf 130304007577765) (lf 130304007577765)) (node (lf 129207314800843) (lf 1080990369036763238) (lf 129207314800843) (lf 129207314800843)) (node (lf 811091) (lf 130851950936086) (lf 811091) (lf 811091))) (node (node (lf 1261021641035644936) (lf 12885426187) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 12282405043) (lf 7084369478396991160372) (lf 12282405043) (lf 12282405043)) (node (lf 14430134423) (lf 1103489671851704356) (lf 14430134423) (lf 14430134423)) (node (lf 1153061708313116862) (lf 936856486981271620) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 14966579351) (lf 1144050653250650119) (lf 14966579351) (lf 14966579351)) (node (lf 136901614280857) (lf 131953610063926) (lf 136901614280857) (lf 136901614280857)) (node (lf 15369789635) (lf 7453232278088559411208) (lf 15369789635) (lf 15369789635)) (lf 3195179))))) (node (node (node (node (node (lf 155653) (lf 3391789) (lf 155653) (lf 155653)) (node (lf 35736342700049) (lf 900805697582202904) (lf 35736342700049) (lf 35736342700049)) (node (lf 12819259547) (lf 8486466144289054965814) (lf 12819259547) (lf 12819259547)) (node (lf 15772442819) (lf 828755799051681800) (lf 15772442819) (lf 15772442819))) (node (node (lf 13490069641) (lf 3359079) (lf 13490069641) (lf 13490069641)) (node (lf 56628540137507) (lf 9372062965723380514840) (lf 56628540137507) (lf 56628540137507)) (node (lf 8338874188302428700867) (lf 139651399532616) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929895) (lf 828759098391920660) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1543675923) (lf 100066028216374) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907596) (lf 1080992563899269226) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1053962173196812426) (lf 1117024663613931632) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007267) (lf 108861986488346) (lf 2007267) (lf 2007267))) (node (node (lf 101715094462613) (lf 1144019866924613639) (lf 101715094462613) (lf 101715094462613)) (node (lf 12282388643) (lf 8412535051706494795828) (lf 12282388643) (lf 12282388643)) (node (lf 122609976631447) (lf 1103475378334548006) (lf 122609976631447) (lf 122609976631447)) (node (lf 17249018097) (lf 13289062470) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 106113677861009) (lf 9150359763266782461976) (lf 106113677861009) (lf 106113677861009)) (node (lf 12953575607) (lf 9371981917422762115126) (lf 12953575607) (lf 12953575607)) (node (lf 61029808365607) (lf 111059801817096) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 95118293049477) (lf 3359091) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416589991) (lf 1035926880811532340) (lf 12416589991) (lf 12416589991)) (node (lf 47834058006599) (lf 128657222615126) (lf 47834058006599) (lf 47834058006599)) (node (lf 110620845065368920025317422) (lf 122055723565076) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 3556941843) (lf 11543085067) (lf 3556941843) (lf 3556941843)) (node (lf 16040468655) (lf 8412535047308448284716) (lf 16040468655) (lf 16040468655)) (node (lf 13893198023) (lf 9150666053121420951658) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 1071957877122252832) (lf 8121147479) (lf 8121147479))) (node (node (lf 12416393353) (lf 1785863) (lf 12416393353) (lf 12416393353)) (node (lf 1098977826827436180) (lf 117659824472116) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122060489244826) (lf 1103490773510832196) (lf 122060489244826) (lf 122060489244826)) (node (lf 3514795) (lf 130855037943876) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483134469) (lf 3293511) (lf 2483134469) (lf 2483134469)) (node (lf 15235113123) (lf 8855301930079440338968) (lf 15235113123) (lf 15235113123)) (node (lf 9371810785588483047582) (lf 128655746220096) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1071983720075411622) (lf 8191102043237306908684) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1433739) (lf 3383707) (lf 1433739) (lf 1433739)) (node (lf 10994736874783047434250) (lf 1053947876390813760) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 7896134315035445444742) (lf 131956831289446) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203773452463) (lf 6494019608349008805910) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 810733705035423876) (lf 12080021515) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 11216124826914795126800) (lf 9371846803936382615596) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14027399313) (lf 1103486371706159116) (lf 14027399313) (lf 14027399313)) (node (lf 16577781943) (lf 107763145932836) (lf 16577781943) (lf 16577781943))) (node (node (lf 88521223397517) (lf 1035945571099918422) (lf 88521223397517) (lf 88521223397517)) (node (lf 101717107859607) (lf 1117012566435889204) (lf 101717107859607) (lf 101717107859607)) (node (lf 17114587351) (lf 7305577260705321746440) (lf 17114587351) (lf 17114587351)) (lf 3293455))) (node (node (node (lf 73735) (lf 3408215) (lf 73735) (lf 73735)) (node (lf 15369281699) (lf 8634040080386325397528) (lf 15369281699) (lf 15369281699)) (node (lf 1153027620231053472) (lf 8855464081656258527296) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 131407411962027) (lf 7674521155976508391444) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957257) (lf 819738704125280280) (lf 5435957257) (lf 5435957257)) (node (lf 1351106279510458404) (lf 17046929534) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 13490512009) (lf 9371981935014948159574) (lf 13490512009) (lf 13490512009)) (node (lf 132507057660081) (lf 104463671476246) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6715326495144419672198) (lf 12214255627) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 16174817457) (lf 1144034163663290412) (lf 16174817457) (lf 16174817457)) (node (lf 679957) (lf 1103473178505953306) (lf 679957) (lf 679957)) (node (lf 69826438225983) (lf 111062083518506) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 4228112407) (lf 1035953265466703879) (lf 4228112407) (lf 4228112407)) (node (lf 12953526455) (lf 8412616117599299239990) (lf 12953526455) (lf 12953526455)) (node (lf 140752388227232) (lf 828750301493461000) (lf 140752388227232) (lf 140752388227232)) (lf 3277089)))) (node (node (node (node (lf 286731) (lf 3211569) (lf 286731) (lf 286731)) (node (lf 1297071879269580816) (lf 1035913686403563544) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 12752076954) (lf 1026940574022533174) (lf 12752076954) (lf 12752076954)) (node (lf 195719848542276) (lf 882806691161735176) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 106507) (lf 3359083) (lf 106507) (lf 106507)) (node (lf 10847144912193109417990) (lf 11544002604) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6778560517) (lf 8634103157169387765832) (lf 6778560517) (lf 6778560517)) (node (lf 69826572574823) (lf 891813891221798932) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 3422740499) (lf 1278087) (lf 3422740499) (lf 3422740499)) (node (lf 3288719399) (lf 1144046257217454192) (lf 3288719399) (lf 3288719399)) (node (lf 6376005711) (lf 8855473108646722584676) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 7305658338692754096160) (lf 2023635) (lf 2023635))) (node (node (lf 10805780631) (lf 963880280480464968) (lf 10805780631) (lf 10805780631)) (node (lf 1482805) (lf 105565196386356) (lf 1482805) (lf 1482805)) (node (lf 2040023) (lf 1103503965637296166) (lf 2040023) (lf 2040023)) (node (lf 17248952513) (lf 107764890763326) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 1335435) (lf 3309887) (lf 1335435) (lf 1335435)) (node (lf 7084274890716363292816) (lf 8486313005409049673752) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115691372719) (lf 9372062982216054931510) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400242012121219110) (lf 81373255860236) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 774704907479523466) (lf 3252619) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879620745) (lf 1144013271868620852) (lf 11879620745) (lf 11879620745)) (node (lf 98530627489893313900199942) (lf 15302606948) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192090799) (lf 828750302432985110) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 86321931657363) (lf 1026915279751708679) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226791) (lf 7379562415175108132908) (lf 12819226791) (lf 12819226791)) (node (lf 16040714439) (lf 1103463281693196296) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 107762877497376) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270031589404983306) (lf 15301640199) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 34638307581975) (lf 128654940913716) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 16443375696) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 130855172161606) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630814725) (lf 3162443) (lf 4630814725) (lf 4630814725)) (node (lf 55528357404707) (lf 8633977029991542095896) (lf 55528357404707) (lf 55528357404707)) (node (lf 175926223028256) (lf 981902379396546624) (lf 175926223028256) (lf 175926223028256)) (node (lf 1925227) (lf 96766418878476) (lf 1925227) (lf 1925227))) (node (node (lf 1695879) (lf 3506559) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 1035937875927810120) (lf 129204227498147) (lf 129204227498147)) (node (lf 8486466157489704943750) (lf 136355146301546) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9372026984762365821102) (lf 7674638250666331865110) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 47830836387863) (lf 119858848161844) (lf 47830836387863) (lf 47830836387863)) (node (lf 106114751783085) (lf 126455380754476) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728595) (lf 1103472078591655956) (lf 1728595) (lf 1728595)) (node (lf 25233924214) (lf 936849888703545382) (lf 25233924214) (lf 25233924214))) (node (node (lf 87971467575444) (lf 125358956118023) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015642742935) (lf 8855473082258443518004) (lf 105015642742935) (lf 105015642742935)) (node (lf 140202699612375) (lf 6272568599774962565128) (lf 140202699612375) (lf 140202699612375)) (lf 3293463))) (node (node (node (lf 1122439) (lf 3211615) (lf 1122439) (lf 1122439)) (node (lf 11611185285) (lf 1117012564556840984) (lf 11611185285) (lf 11611185285)) (node (lf 5033730115) (lf 8855491103254022799424) (lf 5033730115) (lf 5033730115)) (node (lf 1071986469458690218) (lf 828750302298767380) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 9731940489) (lf 10200743947) (lf 9731940489) (lf 9731940489)) (node (lf 97318390292645) (lf 1144031963566293078) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399305) (lf 9372026971011221946454) (lf 14027399305) (lf 14027399305)) (node (lf 1085498367919390896) (lf 107762206408726) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 7896026205551422750854) (lf 1035927978913873974) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466419) (lf 9371972904725949218860) (lf 1466419) (lf 1466419)) (node (lf 52232641470487) (lf 1103489671583268896) (lf 52232641470487) (lf 52232641470487)) (node (lf 141304358887615) (lf 108863462883376) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10805829783) (lf 1080989262411497483) (lf 10805829783) (lf 10805829783)) (node (lf 16711622839) (lf 9150485880549023481910) (lf 16711622839) (lf 16711622839)) (node (lf 6778806307) (lf 6272631650169745866760) (lf 6778806307) (lf 6778806307)) (lf 3309861)))) (node (node (node (node (lf 548899) (lf 3375413) (lf 548899) (lf 548899)) (node (lf 10805829785) (lf 1144000077460652056) (lf 10805829785) (lf 10805829785)) (node (lf 35738356211759) (lf 1117012566570106934) (lf 35738356211759) (lf 35738356211759)) (node (lf 195719848296484) (lf 12349145096) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1155211) (lf 3285391) (lf 1155211) (lf 1155211)) (node (lf 15503581351) (lf 1144008873822109740) (lf 15503581351) (lf 15503581351)) (node (lf 125357748953282) (lf 9371981927318366765128) (lf 125357748953282) (lf 125357748953282)) (node (lf 69826572574767) (lf 7674701299961603538964) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013707411) (lf 126454307315814) (lf 12013707411) (lf 12013707411)) (node (lf 4228243499) (lf 98967589650476) (lf 4228243499) (lf 4228243499)) (node (lf 7449731147) (lf 9150639028225121796196) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 91270202834976) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349909) (lf 1035937874518523976) (lf 101715631349909) (lf 101715631349909)) (node (lf 169328347742228) (lf 8486367063997741006900) (lf 169328347742228) (lf 169328347742228)) (node (lf 1646745) (lf 16443064362) (lf 1646745) (lf 1646745)) (node (lf 3195139) (lf 8781650082664010203198) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597603) (lf 3440961) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 8633895965198249279512) (lf 2886000675) (lf 2886000675)) (node (lf 140200686117023) (lf 8633977051981774651456) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407143526567) (lf 7305586270103599759372) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647215) (lf 3449251) (lf 647215) (lf 647215)) (node (lf 101166882275492) (lf 1053942378832674870) (lf 101166882275492) (lf 101166882275492)) (node (lf 113812943986883) (lf 16644784248) (lf 113812943986883) (lf 113812943986883)) (node (lf 140203907735759) (lf 6272631657866327261206) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 99516339658901) (lf 1080958476085460999) (lf 99516339658901) (lf 99516339658901)) (node (lf 35737416622125) (lf 8412580083304722071596) (lf 35737416622125) (lf 35737416622125)) (node (lf 62127843434569) (lf 1103490769484300296) (lf 62127843434569) (lf 62127843434569)) (node (lf 17114800375) (lf 828755800930730020) (lf 17114800375) (lf 17114800375))) (node (node (lf 10537361555) (lf 15704342539) (lf 10537361555) (lf 10537361555)) (node (lf 11437512784544503578646) (lf 981902378591240244) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1576329145188270110) (lf 6051162634893771505672) (lf 1576329145188270110) (lf 1576329145188270110)) (lf 3326217))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 55528357404677) (lf 14630977560) (lf 55528357404677) (lf 55528357404677)) (node (lf 106115691389089) (lf 9371909865326282195008) (lf 106115691389089) (lf 106115691389089)) (node (lf 1630363545428901930) (lf 12349177868) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7600842271574581133446) (lf 1105931) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 15772016811) (lf 1144024266984898632) (lf 15772016811) (lf 15772016811)) (node (lf 44535120453641) (lf 139654620758136) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129856716849) (lf 891813891356016662) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 84023517438318590189256710) (lf 1035926879402246196) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132504104607919) (lf 981902378054369324) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839151171) (lf 16442884116) (lf 5839151171) (lf 5839151171)) (node (lf 16712130745) (lf 8191246172719034187814) (lf 16712130745) (lf 16712130745))) (node (node (lf 1302559) (lf 126458468032614) (lf 1302559) (lf 1302559)) (node (lf 9076653869361651925142) (lf 9372026952319524274228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9371950412022486253726) (lf 7231799291609604079624) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3522841))) (node (node (node (lf 40133852274697) (lf 3342687) (lf 40133852274697) (lf 40133852274697)) (node (lf 15369281669) (lf 9150611964845915668504) (lf 15369281669) (lf 15369281669)) (node (lf 13624713411) (lf 9372062987713613070400) (lf 13624713411) (lf 13624713411)) (node (lf 16175177963) (lf 6493992585651732906004) (lf 16175177963) (lf 16175177963))) (node (node (lf 10805715081) (lf 1035911486239457304) (lf 10805715081) (lf 10805715081)) (node (lf 130303739125925) (lf 139652607737982) (lf 130303739125925) (lf 130303739125925)) (node (lf 12175328513094792527882) (lf 1080989269525135460) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974947) (lf 8781541974282720559126) (lf 974947) (lf 974947))) (node (node (lf 18143619768329) (lf 900825483422728199) (lf 18143619768329) (lf 18143619768329)) (node (lf 3691405347) (lf 9150666019036560490540) (lf 3691405347) (lf 3691405347)) (node (lf 12618104419007622332438) (lf 1103475378200330276) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1153061708850118878) (lf 936853188446388286) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 12819095707) (lf 1080992560946429959) (lf 12819095707) (lf 12819095707)) (node (lf 136902151184565) (lf 125356540198966) (lf 136902151184565) (lf 136902151184565)) (node (lf 7181459491) (lf 828753600028393480) (lf 7181459491) (lf 7181459491)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 1204357) (lf 1204357)) (node (lf 10805813401) (lf 7895981166252251250712) (lf 10805813401) (lf 10805813401)) (node (lf 69823350956063) (lf 8855464076158700388406) (lf 69823350956063) (lf 69823350956063)) (node (lf 1099004218327990436) (lf 7305793433487435923464) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1155085) (lf 3408241) (lf 1155085) (lf 1155085)) (node (lf 8486322024707295297670) (lf 12080873524) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125357547602052) (lf 9372062992111659581512) (lf 125357547602052) (lf 125357547602052)) (node (lf 69826438324303) (lf 8191246162823429537812) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161207443) (lf 136349911965816) (lf 14161207443) (lf 14161207443)) (node (lf 7449600047) (lf 9371756731943835041836) (lf 7449600047) (lf 7449600047)) (node (lf 14027448523) (lf 9372063007504822370404) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 891813892027105312) (lf 2007221) (lf 2007221))) (node (node (lf 12416393365) (lf 1117002668079775816) (lf 12416393365) (lf 12416393365)) (node (lf 101716973625493) (lf 109963242962996) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245066907) (lf 134703329247300) (lf 122610245066907) (lf 122610245066907)) (node (lf 3318163) (lf 111063828348996) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 3178821) (lf 1409359877) (lf 1409359877)) (node (lf 11208532131) (lf 7896071238244798824472) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 117660629778496) (lf 17114325167) (lf 17114325167)) (node (lf 131407143297191) (lf 828752500785184780) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1302673) (lf 3187075) (lf 1302673) (lf 1302673)) (node (lf 101166882259080) (lf 900825489059938368) (lf 101166882259080) (lf 101166882259080)) (node (lf 118211393151171) (lf 131956697071716) (lf 118211393151171) (lf 118211393151171)) (node (lf 131407411994799) (lf 90170020102166) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 702645114753925252) (lf 900818890580885556) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 62126769446957) (lf 109962706092076) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027448521) (lf 1103473177566429196) (lf 14027448521) (lf 14027448521)) (node (lf 17114783975) (lf 12349374500) (lf 17114783975) (lf 17114783975))) (node (node (lf 14698143899) (lf 17046683655) (lf 14698143899) (lf 14698143899)) (node (lf 101717107957911) (lf 1026940573888315444) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967070927) (lf 7305541231908302716936) (lf 14967070927) (lf 14967070927)) (lf 3162383))) (node (node (node (lf 11074183301) (lf 3473749) (lf 11074183301) (lf 11074183301)) (node (lf 10773348923200854310916) (lf 131951596797976) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197630113) (lf 1080983770222166080) (lf 141300197630113) (lf 141300197630113)) (node (lf 131407546245323) (lf 130851279847436) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473613) (lf 85772108652568) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 15436316774) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912455614661) (lf 1117012568717590614) (lf 114912455614661) (lf 114912455614661)) (node (lf 132507192107217) (lf 12349259798) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 100615985504407) (lf 900819985864507399) (lf 100615985504407) (lf 100615985504407)) (node (lf 106114751766673) (lf 1035947772606201900) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 1103496267982045206) (lf 14698569923) (lf 14698569923)) (node (lf 2105581) (lf 828759099868315690) (lf 2105581) (lf 2105581))) (node (node (lf 6375612447) (lf 131956026204272) (lf 6375612447) (lf 6375612447)) (node (lf 106115288719541) (lf 8412580088802280210486) (lf 106115288719541) (lf 106115288719541)) (node (lf 17248805025) (lf 8781325793804024987656) (lf 17248805025) (lf 17248805025)) (lf 3277083))) (node (node (node (lf 9740205143286557491204) (lf 3424613) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 125906229436549) (lf 9150620972045170425880) (lf 125906229436549) (lf 125906229436549)) (node (lf 14161600707) (lf 126457259802696) (lf 14161600707) (lf 14161600707)) (node (lf 16175177901) (lf 8191102047635353419796) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027071633) (lf 1143997877296545816) (lf 14027071633) (lf 14027071633)) (node (lf 130304007577741) (lf 1144039660147687524) (lf 130304007577741) (lf 130304007577741)) (node (lf 129207314768067) (lf 1117019166055792742) (lf 129207314768067) (lf 129207314768067)) (node (lf 811059) (lf 7305658335394219212826) (lf 811059) (lf 811059))) (node (node (lf 1261025489527685128) (lf 963875882433953856) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1482931) (lf 7379517383576880857140) (lf 1482931) (lf 1482931)) (node (lf 14967038151) (lf 1103492970386636836) (lf 14967038151) (lf 14967038151)) (node (lf 17249067257) (lf 999906881764573252) (lf 17249067257) (lf 17249067257))) (node (node (lf 14966841503) (lf 1144050653250650123) (lf 14966841503) (lf 14966841503)) (node (lf 12953526425) (lf 136351656640566) (lf 12953526425) (lf 12953526425)) (node (lf 15369789603) (lf 7674593206973476683784) (lf 15369789603) (lf 15369789603)) (lf 3244331))))) (node (node (node (node (node (lf 286725) (lf 3440941) (lf 286725) (lf 286725)) (node (lf 10625612834976808763408) (lf 10470227992) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 12819194011) (lf 8855401025763917086774) (lf 12819194011) (lf 12819194011)) (node (lf 15772442787) (lf 7231916385199915925512) (lf 15772442787) (lf 15772442787))) (node (node (lf 13490135177) (lf 3408231) (lf 13490135177) (lf 13490135177)) (node (lf 56628540203047) (lf 810742501396086828) (lf 56628540203047) (lf 56628540203047)) (node (lf 1613893) (lf 1035947774485250120) (lf 1613893) (lf 1613893)) (node (lf 69826572574827) (lf 96766955749396) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812111379) (lf 105563586388032) (lf 1812111379) (lf 1812111379)) (node (lf 1062944631225090188) (lf 1117021360918298730) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1695823) (lf 1144046261378203760) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 6125057710773940551712) (lf 2007251) (lf 2007251))) (node (node (lf 10268893333) (lf 13422362631) (lf 10268893333) (lf 10268893333)) (node (lf 12282388627) (lf 8855256909476329340980) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 1103486373450989606) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105593) (lf 13557497930) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1335431) (lf 3473719) (lf 1335431) (lf 1335431)) (node (lf 10805780625) (lf 9371720692151699734552) (lf 10805780625) (lf 10805780625)) (node (lf 12953575599) (lf 8855491097756464660534) (lf 12953575599) (lf 12953575599)) (node (lf 56631493189671) (lf 114358336749576) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 6346382602072256233604) (lf 3391859) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879637129) (lf 1053941279321047092) (lf 11879637129) (lf 11879637129)) (node (lf 56630687899719) (lf 131955757547606) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192090855) (lf 130851816718356) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1677893637) (lf 963864887317676076) (lf 1677893637) (lf 1677893637)) (node (lf 11745452199) (lf 8633895976193365557292) (lf 11745452199) (lf 11745452199)) (node (lf 14966972619) (lf 9372026982006338224234) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 7305793446681575456800) (lf 8121147447) (lf 8121147447))) (node (node (lf 6789122479188201341064) (lf 1785991) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1098979476296204436) (lf 14631206964) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122060489179290) (lf 16443277380) (lf 122060489179290) (lf 122060489179290)) (node (lf 3547567) (lf 8191291226307494019142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 4630618117) (lf 4630618117)) (node (lf 8338730055520019054755) (lf 9150449835259330035736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1581121) (lf 131954281152576) (lf 1581121) (lf 1581121)) (node (lf 1108012517094375590) (lf 828755799320117260) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1695883) (lf 3408255) (lf 1695883) (lf 1695883)) (node (lf 11745468587) (lf 1116998271174115392) (lf 11745468587) (lf 11745468587)) (node (lf 8486430125394151096454) (lf 136354877866086) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9372026984762366017742) (lf 828755799991205910) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1237015) (lf 12080734260) (lf 1237015) (lf 1237015)) (node (lf 11216124835161333678096) (lf 117659287601196) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 132505178546321) (lf 16442818572) (lf 132505178546321) (lf 132505178546321)) (node (lf 16577650871) (lf 7674737337554715590692) (lf 16577650871) (lf 16577650871))) (node (node (lf 86322065875085) (lf 1080981567373705302) (lf 86322065875085) (lf 86322065875085)) (node (lf 135802102669463) (lf 1144034164200161332) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038111) (lf 7674512142180183867400) (lf 14967038111) (lf 14967038111)) (lf 3326223))) (node (node (node (lf 188423) (lf 3424599) (lf 188423) (lf 188423)) (node (lf 125905692565667) (lf 8855401009271242670104) (lf 125905692565667) (lf 125905692565667)) (node (lf 1153027619828400288) (lf 9150611986836148224064) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 131407411765419) (lf 82473304375316) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288604689) (lf 900803497418096664) (lf 3288604689) (lf 3288604689)) (node (lf 1351106279510458380) (lf 119861130002518) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14027399365) (lf 8855491115348650704982) (lf 14027399365) (lf 14027399365)) (node (lf 141303419117745) (lf 7305793441184017317910) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7895918115861830975622) (lf 963870384875814966) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174686353) (lf 8486529189186280128556) (lf 16174686353) (lf 16174686353)) (node (lf 565269) (lf 16442933274) (lf 565269) (lf 565269)) (node (lf 1720444884563640414) (lf 130853293113386) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 6375596055) (lf 1053967664244621323) (lf 6375596055) (lf 6375596055)) (node (lf 106115288719513) (lf 8486403093894271664182) (lf 106115288719513) (lf 106115288719513)) (node (lf 1859683) (lf 7305631303900850290696) (lf 1859683) (lf 1859683)) (lf 3178789)))) (node (node (node (node (lf 548875) (lf 3244337) (lf 548875) (lf 548875)) (node (lf 88521357631641) (lf 1053928084913078296) (lf 88521357631641) (lf 88521357631641)) (node (lf 11946770586) (lf 1035947773277290550) (lf 11946770586) (lf 11946770586)) (node (lf 195719848542244) (lf 891813890416492552) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 221195) (lf 3391851) (lf 221195) (lf 221195)) (node (lf 12282290339) (lf 963864888726962220) (lf 12282290339) (lf 12282290339)) (node (lf 11953940559313576148996) (lf 9150611991234194735176) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129856897103) (lf 936849887495585812) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5570224147) (lf 1277963) (lf 5570224147) (lf 5570224147)) (node (lf 4228259887) (lf 1144050655263965304) (lf 4228259887) (lf 4228259887)) (node (lf 7449747535) (lf 9150621013826612281444) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 7453232291282698944544) (lf 2023603) (lf 2023603))) (node (node (lf 10268893321) (lf 119860190306376) (lf 10268893321) (lf 10268893321)) (node (lf 169328347856932) (lf 7896071253637961613364) (lf 169328347856932) (lf 169328347856932)) (node (lf 1761433) (lf 16443031590) (lf 1761433) (lf 1761433)) (node (lf 2105537) (lf 108864402407486) (lf 2105537) (lf 2105537)))) (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 8855247886883911794712) (lf 2617548835) (lf 2617548835)) (node (lf 106115691372703) (lf 109964048269376) (lf 106115691372703) (lf 106115691372703)) (node (lf 13208400238163494748198) (lf 6051207673089068548108) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 774704907278172292) (lf 3375481) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416491657) (lf 864791194482769974) (lf 12416491657) (lf 12416491657)) (node (lf 98531217785703672605851654) (lf 15436824678) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203907735783) (lf 7305631311597431685142) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 99516071190675) (lf 1026915282100977708) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452263) (lf 105564659515436) (lf 16040452263) (lf 16040452263)) (node (lf 16040845519) (lf 1103464381204840456) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 7674737335355692335136) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421711769747) (lf 15301927012) (lf 87421711769747) (lf 87421711769747)) (node (lf 65424633159703) (lf 131953475846196) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825364418639) (lf 16443490398) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227913) (lf 8191291228506517274698) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 9463472261) (lf 9463472261)) (node (lf 55528894275619) (lf 9150485864056349065240) (lf 55528894275619) (lf 55528894275619)) (node (lf 1441187619047604256) (lf 8412679173491640680512) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61030076604459) (lf 855785093665898508) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 3539327) (lf 1433759) (lf 1433759)) (node (lf 15772000427) (lf 1053952274437324872) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 139653681234026) (lf 1646665) (lf 1646665)) (node (lf 9372026984762097385646) (lf 96767089967126) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 47832447000599) (lf 1026919677798285319) (lf 47832447000599) (lf 47832447000599)) (node (lf 132503030849709) (lf 128654404042796) (lf 132503030849709) (lf 132503030849709)) (node (lf 712787) (lf 1103473178103300116) (lf 712787) (lf 712787)) (node (lf 25233924214) (lf 12349390886) (lf 25233924214) (lf 25233924214))) (node (node (lf 87971467575436) (lf 125358956404836) (lf 87971467575436) (lf 87971467575436)) (node (lf 135802505322663) (lf 9371981916323250487348) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245099679) (lf 6493929528659879837704) (lf 122610245099679) (lf 122610245099679)) (lf 3326231))) (node (node (node (lf 1237127) (lf 3244383) (lf 1237127) (lf 1237127)) (node (lf 15369347237) (lf 8486529178191163850776) (lf 15369347237) (lf 15369347237)) (node (lf 5570601027) (lf 9150639008433912496192) (lf 5570601027) (lf 5570601027)) (node (lf 1071986469458493610) (lf 7674566191972782178324) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10805715085) (lf 10201686040) (lf 10805715085) (lf 10805715085)) (node (lf 97318390292621) (lf 125358956576868) (lf 97318390292621) (lf 97318390292621)) (node (lf 936859236700815496) (lf 9372062999808240975958) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9445818464107209818288) (lf 7674737329858134196246) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1253401) (lf 1080963975187660854) (lf 1253401) (lf 1253401)) (node (lf 3691421747) (lf 9150620983040286703660) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 1103496268653133856) (lf 52232641372183) (lf 52232641372183)) (node (lf 140204310388927) (lf 130853695766576) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 12819112095) (lf 1144039658134208523) (lf 12819112095) (lf 12819112095)) (node (lf 136901614297241) (lf 9371846809433940754486) (lf 136901614297241) (lf 136901614297241)) (node (lf 7181492323) (lf 6493992579054663139336) (lf 7181492323) (lf 7181492323)) (lf 3162407)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329823) (lf 6715389545532692463640) (lf 12953329823) (lf 12953329823)) (node (lf 35738356211743) (lf 1144034164334379062) (lf 35738356211743) (lf 35738356211743)) (node (lf 130307497435301) (lf 1071957875511640072) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1269899) (lf 3309935) (lf 1269899) (lf 1269899)) (node (lf 15503646887) (lf 819754098697355316) (lf 15503646887) (lf 15503646887)) (node (lf 109964384813188) (lf 8855491107652069310536) (lf 109964384813188) (lf 109964384813188)) (node (lf 69826438324327) (lf 7305793440084505690132) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161191059) (lf 128653330300939) (lf 14161191059) (lf 14161191059)) (node (lf 7449468971) (lf 7896017206044386557996) (lf 7449468971) (lf 7449468971)) (node (lf 6375989319) (lf 9371999957110039068772) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 8781397864592202580000) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10805780629) (lf 1053952271081603079) (lf 10805780629) (lf 10805780629)) (node (lf 101716973740197) (lf 8633941016587685855284) (lf 101716973740197) (lf 101716973740197)) (node (lf 2039961) (lf 1103496269726875696) (lf 2039961) (lf 2039961)) (node (lf 3227907) (lf 130854635290686) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 8855256894083166552088) (lf 3422871587) (lf 3422871587)) (node (lf 12819292335) (lf 8855337980866691924032) (lf 12819292335) (lf 12819292335)) (node (lf 127008828350631) (lf 7674521151578461880332) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 81605370723245044590002182) (lf 3473785) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 96768164659336) (lf 1080963976596946998) (lf 96768164659336) (lf 96768164659336)) (node (lf 127007083520195) (lf 17047437438) (lf 127007083520195) (lf 127007083520195)) (node (lf 140203907735727) (lf 6493992586751244533782) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 99516071190661) (lf 1144008871808172043) (lf 99516071190661) (lf 99516071190661)) (node (lf 62125695688749) (lf 8633941012189639344172) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843385361) (lf 16442785800) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130791) (lf 93469494558756) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407060603027) (lf 16107044875) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437512780695877238806) (lf 8412679166894570913844) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1576329145188204574) (lf 6272523563778688778248) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3195149))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10000375941) (lf 10000375941)) (node (lf 55528894275589) (lf 125354526933016) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691323553) (lf 1026940574693621824) (lf 106115691323553) (lf 106115691323553)) (node (lf 1630361895557480490) (lf 107761535320076) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1187857) (lf 117656804573195) (lf 1187857) (lf 1187857)) (node (lf 15771984035) (lf 14362574934) (lf 15771984035) (lf 15771984035)) (node (lf 44535120437257) (lf 1026940576170016854) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317723713616) (lf 909828289865531414) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 84023517546408279848181766) (lf 1080962874132037643) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953460909) (lf 8412679162496524402732) (lf 12953460909) (lf 12953460909)) (node (lf 14698602707) (lf 1103473178237517846) (lf 14698602707) (lf 14698602707)) (node (lf 17249018041) (lf 108862791794726) (lf 17249018041) (lf 17249018041))) (node (node (lf 2214846491) (lf 126458468065382) (lf 2214846491) (lf 2214846491)) (node (lf 9076626847213796245654) (lf 105565330604086) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827025) (lf 7305586267904576503816) (lf 1827025) (lf 1827025)) (lf 3162395))) (node (node (node (lf 9739988966106397196292) (lf 3514795) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 9371972893730832941080) (lf 99517413499013) (lf 99517413499013)) (node (lf 14161584323) (lf 117661166649416) (lf 14161584323) (lf 14161584323)) (node (lf 15906726117) (lf 7231862348601457147924) (lf 15906726117) (lf 15906726117))) (node (node (lf 11879456905) (lf 1035911486507892760) (lf 11879456905) (lf 11879456905)) (node (lf 130303739125901) (lf 1035953269090599012) (lf 130303739125901) (lf 130303739125901)) (node (lf 120410416439491) (lf 1117018066544164964) (lf 120410416439491) (lf 120410416439491)) (node (lf 974931) (lf 114359276273686) (lf 974931) (lf 974931))) (node (node (lf 18143619751945) (lf 900825483422728203) (lf 18143619751945) (lf 18143619751945)) (node (lf 3691405331) (lf 9372026947921477763116) (lf 3691405331) (lf 3691405331)) (node (lf 14967038163) (lf 1103478676735262756) (lf 14967038163) (lf 14967038163)) (node (lf 1153061708850118846) (lf 12752191550) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14966579355) (lf 1080992560946429963) (lf 14966579355) (lf 14966579355)) (node (lf 12416622745) (lf 126456051843126) (lf 12416622745) (lf 12416622745)) (node (lf 15504023779) (lf 7231871349203642138632) (lf 15504023779) (lf 15504023779)) (lf 3326247)))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 106113677893777) (lf 8412490000317058220056) (lf 106113677893777) (lf 106113677893777)) (node (lf 69823216672815) (lf 9150611981338590085174) (lf 69823216672815) (lf 69823216672815)) (node (lf 9003074083391570215076) (lf 8191237149027105013768) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 9887652990688889487364) (lf 3441009) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879637157) (lf 963869286773473332) (lf 11879637157) (lf 11879637157)) (node (lf 125357748953220) (lf 14631485526) (lf 125357748953220) (lf 125357748953220)) (node (lf 69826438324271) (lf 108861583835156) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 14161240211) (lf 139648446816382) (lf 14161240211) (lf 14161240211)) (node (lf 11879702699) (lf 7379517379178834346028) (lf 11879702699) (lf 11879702699)) (node (lf 14027448519) (lf 9150639029324633423974) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 936849888300892192) (lf 2023543) (lf 2023543))) (node (node (lf 101715631349897) (lf 1144024265575612488) (lf 101715631349897) (lf 101715631349897)) (node (lf 1098979476296319140) (lf 981894682009731124) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610245001371) (lf 2007224) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326211) (lf 8191291225207982391364) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483101701) (lf 3162439) (lf 2483101701) (lf 2483101701)) (node (lf 11476967587) (lf 981890282084106264) (lf 11476967587) (lf 11476967587)) (node (lf 17114325151) (lf 14631305280) (lf 17114325151) (lf 17114325151)) (node (lf 135805189808295) (lf 90169349013516) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (node (lf 1400875) (lf 12886179904) (lf 1400875) (lf 1400875)) (node (lf 127007486173379) (lf 136354743648356) (lf 127007486173379) (lf 127007486173379)) (node (lf 140203773485263) (lf 828753600967917590) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 810733705035423890) (lf 900818890849321012) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 62125695672337) (lf 981894681472860204) (lf 62125695672337) (lf 62125695672337)) (node (lf 132505178595529) (lf 1103475376589717516) (lf 132505178595529) (lf 132505178595529)) (node (lf 17114783959) (lf 104464611000356) (lf 17114783959) (lf 17114783959))) (node (node (lf 14698111123) (lf 17046757502) (lf 14698111123) (lf 14698111123)) (node (lf 105015777091751) (lf 1035947773143072820) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114587355) (lf 6493920521460625080328) (lf 17114587355) (lf 17114587355)) (lf 3211535))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 88255274414894044026257412) (lf 136349643374616) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 869299194036617376) (lf 1144034165005467712) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407546245291) (lf 6493929535256949604372) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5435957261) (lf 774702707851493400) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131661) (lf 15704752234) (lf 26941055131661) (lf 26941055131661)) (node (lf 13490512069) (lf 8634103164865969160278) (lf 13490512069) (lf 13490512069)) (node (lf 132507192107185) (lf 1071957876451164182) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 118209782161559) (lf 900819990092513334) (lf 118209782161559) (lf 118209782161559)) (node (lf 132504104607917) (lf 1053962171115716652) (lf 132504104607917) (lf 132504104607917)) (node (lf 14698569875) (lf 16442900502) (lf 14698569875) (lf 14698569875)) (node (lf 2007277) (lf 96768432144426) (lf 2007277) (lf 2007277))) (node (node (lf 2080595991) (lf 136354072682616) (lf 2080595991) (lf 2080595991)) (node (lf 12416639157) (lf 9150449851752004452406) (lf 12416639157) (lf 12416639157)) (node (lf 2105553) (lf 84671522357256) (lf 2105553) (lf 2105553)) (lf 3178785))) (node (node (node (lf 9740205143287027277830) (lf 3457381) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8412526040113556504708) (lf 9371981900930087698456) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235342531) (lf 128656283091016) (lf 15235342531) (lf 15235342531)) (node (lf 15906676909) (lf 91269397528596) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027202705) (lf 94568470110252) (lf 14027202705) (lf 14027202705)) (node (lf 130303739076749) (lf 1053968767111741542) (lf 130303739076749) (lf 130303739076749)) (node (lf 981897982089117834) (lf 1144040763820064870) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 679987) (lf 882806692369694746) (lf 679987) (lf 679987))) (node (node (lf 1261025489527668744) (lf 1080969473014235200) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12148170915) (lf 100067638165556) (lf 12148170915) (lf 12148170915)) (node (lf 14967038103) (lf 1103503965503078436) (lf 14967038103) (lf 14967038103)) (node (lf 17249067249) (lf 13154844740) (lf 17249067249) (lf 17249067249))) (node (node (lf 8191210140627843104918) (lf 774704908015599640) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16711688377) (lf 139650191573046) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 8191102041038283653128) (lf 15772475619) (lf 15772475619)) (lf 3260715))))))
set_option maxRecDepth 524288 in
private def p33376 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41e60f790789ffb02647fe432781320c9a7fbc7191fed13fe04d84fe815f0254057461b8e36186a1d1c71d07450e9638e83a48a03026c28045058136141214ec07105390b6604c82d8898f01cc263416580de05920b5c06f02d505b6037816c811301b404440ad812a02b20b4c06f02d1059e03781668c331c6c30c46218e36188230ec71b0c39187e38d861e87431c741d043a78e3a0e9a1cfc71d073d1d6638c87589f7f025c7df41c1812e0702264c0730991132e03984ca898b01cc262508d830a42327f3c71d1fcd3f8623d8fe09faf01547eb4fb780e23eda054c1c9015143563c08760a1a701bc0f6818b02c9081e1038076a08707b40378181208543463028036a19f015c825507181c641c20c4c06f03da06240b25059861e039c22483428ff741643fd50cd809e03b482540a9812a03bc054505f812a417a266c0730999432e2ab85a8a1931aa4863c77f0ef5431607e854a905b21cc4164851905e21423ebc8bd0fad233604680dd05c6011404f47f5802e23343fa50c3820a05c40a950c1806612723e1c03509390a2e034828a816f1f0c05b50bf809e03b482750bd81fe147c06a50bb81fe42e629080d4a16f0d4406a50b586a60352859c5430de542c607981d2a15f20fc3d547d98fb22102854c3eb07a5414e31588a7110d1efe05b884f0f7d40c61899030909f22fc42747bd80ca02dc3de88bd0f5601ec003903286c30d8406a4843816e414c0aa47c1816e1ef43e088bd115a1eac42190a9095942b6038832101a942ae26b8538a153002403d4011875a0042853c57d0c8d42963d787fca1471424032847109aa12ba281c09b0a52140a3e3c7c7016d428605b87bd117a1eac03d509f80ca05d40aa509d8f5e215a84dc7bd016d42661b28464a06740cc14548a79182229c380509788e6125a847c065211d42560ba909381c201fe032807ea12306740e6508f807e01da82ec17501c20c34008504180ca40b23e6c449068d004603287cd10e61fd41448011000e41023e6c0650f661f3482e482b912a20aa3edc7cb0fb5411600b80b7208a1e52400c87310014236088907a908f20bc42350478f7e02da0d4c0b7208e06a27e9c0b71fa614e2845c0b70a763f4e7e987bca113421c2284207a0ee081a160c0910581029e04a80f105f2029a843c8b310692a9e5538129141d2336439879a8f4b1e9442f48b3916a22ca3e2c7c5016d21a643488771199216e460885aa10b05c41c85083a0420e3a840d075071d41fe2f48fca918723144619024a0fb148c06a507b80de07e41e08164a0f3067c22a80f504591fe645e87f88fe722b43f950778fc61ebe45687aea0e301a48385075a0421d3a839c7fb20b20d127f4c0511fd141c601e80768f6f22fc3db480b90160d12055c09501551ea63d488c30ed541be7e18878a0771c0481d8878814f01640535061812201a411a906105861fc445f87faa0db088c233506b812a0164055c0f30155414604d85028fdf013c02881d08f3b026c28e85028f271fbc3fa87930f3a1eac4229050a0d31f0405b5051a0a201ea833c0b7095e1f04832c8ad1085418e3fa88731089418611a828aa0bf0b6c05544b388e215bc259505d80ee00140a9505b813e0d0c3db9059917e203282bc09b20ab147406a47cb915a1f2a829c7cb115a1f02408c79d1021414600484aea09f025405547c9917a1f22826c067007e03840ba902d80ee02dc81687aa8fbb22543ee44dd89ba1262825c095015140f681e87eea09322f43f747d9917e1f6241fc8bd107d411e3ec9045917e1efa3efc7df0411410e0888164a083054c03b903f8f9240f645e87aaa077231445250398f3a1fd281bc2230bc940d6463888f9182223a819c7f5016e1e743e25031846a0a22817c343101702dc405902d917a1ef2450c8cb0db21e8e3d188a0a05709cc7f64fc58e423f12414c77f0d5e1dda3d3c7a710511e963d288b8a03f407c461502982be0f5a813c7230e994096390876aa0471d441c890219162205e4608816a0331c7480c47a191661e8441a844aa03f1ea44578750a03b0ccc225501b8e5e129c2b8501986f60e8280bc7190f0a1d6280ac7210ea1404e396876aa02304d48084831906220864628820a0231c641be83fb0741206640c844d0f4220d2807c8c3118a2052806c36f0721402e0a783b4915322a438050098e6a1dda803c5c91ffd1f4e3d287d2a00b1e8441283b490c723144315003881610341c482d8a00322d440c4fff86d20d5406a4609806200cc3044ffd848a0cac16c4ffb868208142284327864e0b627fcc8c3118a226a7fbc77d0eb13fd6396841907653fce00e8033092d3fc6205840f013208fc19482d89fdf10ac2054fed8e3a0fc41cf4feb8f061d827f4c06d01ea064c0444fe786fa0e7a7f2c099081d3f8e06380cd006d3f86039852509893f7e03680fd034213b40444fdd8dd21bcc1928fdb8a5e03527ecc1170ac13f5e07a806d034213ac044486b917a21aa7eac11102793f4e45e88529fa30c943674fcf8e3a09cc3104fcd8a3e01cc26e8473098d09a613e8269006d3f2e3a7860f1f9322c443dc8c110f53f1e38a870d03e607d41ea453d8a7a151406a4fc58e9e1da44578fc3918a230a7e0c7250ea13efe08f81c09f7b1c9c3a84fbb8ea21be41c74fb9867a1b6a7dbc241064e0a727dac33d05c9) (ReplayFast.packedGroup 6 0x1db43b0909f05e219fc33b827306d647b41d291ef03863fa4361840f1f6e0ada178c1ef0e3a1db43b08331088a0bc4207809703860e94124826b0d021afc35c80d5139f27544b489df139e1cc483f51efa3b2035404b840ea3db01bc0388073019a162436587110c8d47ae4c489af891626ba178c1ef0cbe1a0417a82f1074a3fa415b80711f6e1b0c8ec51e98db2479e3d188b6a3cb45a47de51e38bd217bc60d43b989fe19ca1d8c3b10df20ee2839c2dd0581193e36a864f20e5478601d80a0a3bf01740a051dd8c7a0a728edc1df021606b28ecc099065203528ebc7950f59210e0338842a3ab018401b51d38f021dd28e8c0f5034202228e7c601239b1d1438b47fb86160d0c3fd82c085870c2c11882dd0585472e0f9811902d947262be91c78a56132a8d2c5252349471632991c388260afc20451c1880a1b9a17ec2fd237f03c482751bd884a46ee1c18408a37317942ca854aa36f14bc7e843fb87f60e828dac5e90c1d46ce1ab8466a36304d41d051af84d60e7a8d6c7890ec105162ab85a4827f051400e813ea3571a1c3b451a9865211128d3c6750ec1469623d84c6a34718348d0c8771121467e3c28760a33b0e4c8cdc6fd0c25127e33d86f2892b1254010849ea33311d424b5197903e0e3a8cac37d081d464e046809105cd464613c83a4a31f0fcc1d3518d8f1a0d94375518b8f161d82442c36f08320ed2401c88510054626167840e8cab1a1c32a51878bf219aa8c2c22308c5460e209840aa30306e42d2517f8f1a0d94233517d91621d428bdd177072145e62fe85fb006d45de37c8750a2eb1c342d143618126024432a434f869e0d828b9d1670bc945c635b86b501aa459c2a485e4a2df1adc06a516d8e4a45ae3a89169a10e11328b3c22104260352173c33d05cd459619886caa2c7104c2265161859e19b28afc2cf0811457611f82d8a2b7024c0489150a2b322cc448515786ae11828aac7710815454e290854901a945462f58656a29f01a44229065207241a4006828aa29b025407780d4a29711cc26f84c4a29303cc8a3c05b209545163db8840a28712bc8a0d0af00f542e60f880fd217144fe2ff866aa27b0c3c224882d8f8a20b4211513b8a461b2a7dfc59d1f7d44e606080bf21c617fc36651378892076c103513583ca0eb40a951338aae16ec2d151318afe05b2023c0df008e027a87ac67721e941ce16e823120e544be069854aa25b1eac03d512b80b6413a1dec58309c605a41de90eaa1e700fc03d50d18d9e43cc36646398c0e4342319c6330c721c5a23fc32306d50f1e0f7822c877b0ef41e3831588fe11f438b41a981220c540d4479b8fda1e6a894d03d0515449e23b8496a24b147c263512389c6132a890c6b50ee9447e1bd839ea23b1394044511b8a56133288cc7ab222f1434426511580ae413a889c73f0f0217143bc51118f6a216429d418b83da062a887c1fb02c9062e22d818b045944362fc8618a21719d4354866e8dcf441c22246e58dce1b943b0510983c206b2883c383081d441633e8306a20710a406a50bb864607f485d510183fa3f6a87fc6cf0d9a43f62ff8670a1f711ac25646ab8d5603523f0c20901421edc3f050f988ee126a87bc03b040d43be29790ee9fb70cc47ed50f58bf219c2879c5ff0c8d41de83b8208a1e314ac26250ef8ee6438a876c05f212d43ae28f84c4a1d30e3c40b88330895439e17f8760a1cb00d424c47df909a1f7a871c3310d9d4386018827ea1bf04c41318036a1bb19c42fc860704fd436e2ed8774a1b301ec81e9030a1af1ebc03d50c38a5a11cc26350bd8e3a1c6420150ab8f3e2052852c1f902220592839c30b20e60b0a84fc7730662111284dc0ef209d418e239849aa0c319e4182505da07e01da82dd0a500f5413641c844c88ef11e423b8716a067078c426476d86621db42224fe58f021cfc2e287749183208440a48bd80ba230206ec0dd008a0b8c45e43d987b2059a462c0dd061a011411782e305121fc43db809e8153015c05448c1873a05021ecc74707a50f461e8870f07b122fe83184ae917b023482d48b580d240ca3c9c06b0f2522b60ec904c9157039485548a98a1a14ea3e6c30f0f9912ce28984b2914b025c7f248a383b2430a44cc0732179225e0ec909e912b076482e48938626418203dc06500f501de032807680fb019403e407980ca01e2144c06905110b0e04882c2835b023c0d644b180d612c2257c06b095d027e046809e895b01ac256428d80d20a320acc06702b10556033815482af019c0ab415380ce054a279c09309e5028604680a0858b024416244f5812613d20d5c08f0355222645a88a890fb22d44444867916a219a424c8b51091209645a882490ef22d443e4805918220123cbc8ad0f2d1fae45687ea909b22f484d4791917a1e4241dc8bd109920e641d8838903f20ec40f4809907620223eac83b0fa9217e43b885e911b228c449488b9146222a425c8a3109521fe451887e8f3f23143cf4885918a223243ac8c5110920be417889890e720bc43a4859905e2162438c873112d1fb643987ec9027225443847e5912a1f921bcc8bf06f11e5645f87948fd322fc3f4470191561c023cfc8a50e010de64098378802f1e7c00b479b8f36005a3ccc799002d1e5e3cb80168f2b1e5400b47918f22005a103c0e100ca081a818c0692061)) (q (ReplayFast.packedGroup 6 0xcf44934e9d8052006438d849a9d3701b474d8e9d0bae38a274ece9b1d3a133c7a084d100da08e47104f419d363cbe0368e269e5706e49484f298ad61662793c74125453b9e909862a9d3b01b474d80731c453a6e74d8e9d09a6135c24380731dce175c7d54ee780e601bc012801925b23e9c777819d0bb60504797839d01c205d40ec8eeb1e8d3a7674d84cf00e63cac2eb8e9d033a08e47734e9d9e56175c26780730052006474e84971dcf4afc7bd4e9d9d363cac2eb85db1e4e3a7407084cf00e601bc012801902820e7411c8f4309aa3b9c7948f409e8703840378ee91e863ca60ec8eea9e4f133c03980290032125c79384d51e513cae26782391f453bae83b908e9d3b133c0148019092e01cc0378e9d09aa3e6477385db25a93a7674e8f9f1dd2176c0ba8f289d3b175c2f08eeb02ea3caa74dd2c100e63a7474d8dc325cf133c11c4e9da58201cc2eb8e9ca5834b0426a8ea30bae3a9211cc0290032125a11bc239046e1e7a972c74d0f3e22ba971c5f70c35004618c8010a5c31e343b04649902e0e52322c6490e161912816c03b20594b7e76981751e354b767bf92db89a63e1296ccf8325af134c7bd52d582ea3c9a969c7210ecd4b461179294a59f00a400c867b09314a9639e92a48f7f024c23887bf09e54b36066802925894b2e23884f2a59317a430652c784a61852962c6750a014b0e95f8e0ea58301b46e5514387da4ac274bc015000e450a6e1c0731b86135426b8e969b8701cc0368dc509a2370a95bc06f00da4ada95fc4d509ae3de27f5c67f1fd50fa639d83e924814af633f8760a1d30dbc87452bba32e46d295bce6d256e3704037806d257305c46e852b780de39b40368de49cdb39b40ba81771cc139b673681731d594ad66ec81711b8d4ace0b98ed89e4305d47904fb39f5618a47d952b180e201bc39d838307ad4abe20c9013255b112c955c839119d4aa60dc81cca54f205c1c84e6582ea05dc73252a580e601c43578648a4df10ac23248dba4de236a951c07100de10ec1c183da92db053c4b652a180e601bc0368ed51c1e05d478e529f80e201bc1bd83d6a53b01bc0368ed91c2205d478f529b80e601c494cc5f70c8d3fde39a8ff6a52f01c4037843107a14a5618688b48f271e4c14552938e221c5412352918706102a947c22f251b0c6c14550d78a72435c42b528b809e03b404452898bfe19ca890c77f22414a1e35d85ff0c814a1606080bf0ee61b42941c47509fd077e3a0877682b3077c0858158a503019c0f387c4a4ff156493ec4830e2d06060c081668de3017c24e46ed8dda1d74378527ba2d21d4a93bd27722261c9c21d85c5156e41fc65952798a52198c2418500a4ef1c94653527587ca118a939c16707b549c65518129141549be0948900a4db22c443d860ca4d717ac2f78cb8a4d31abc8cec73d0ee921863a3871690bb1e3c3b046fb8916184e42e85690df61bfc30992330721217642e886110fe207c8ce5267891649962f5860ca4c70f8480c52278e8210c491351778aae168c8d28588a04345dc43f860f0dea1bf43a79021072545de40d88b722ee0e4a930c3ff2481497e0e79115a22a073292ec5f70c31466630d861900c246628d1c5eb2346194292dc6850bde194292cc491092600da860c01d2181495e20c844ca1fb026c04c90fca4ab1184929c3330db1494643b889ea49f1cdc9205197a32e220a13cc095013219fc13c8306a49b09ac180524b84d60e9a894d12900f54926431857290531cf4414524788261dda723c2e31c8d491604d80970b4d43de0eb90f6a4871cdc3ac52418f121d6291fc22908cd48f67e18768a47719ec3b05219812a025c90c52398d061da291bc129204548d6307923390fe206a918c26f0601489604a809906be4892917c095012e0742481c095012e240a916c5eb0c1d48ae04d80970b7e169a481c223039d237646e81291205402e399900aa453207c43052278f061de2912c67d0609488e1358306a4431c9c9105005a00a232290fd21f076948861da8751243f1e9c45d521d855a119a90dc71d0ec1432e04d80972195486610d81cea42f025404b821d039d485644488c8a4271bd437d8570a4231c5c122840ea41f024418587c4a41b01a41178790a417024c289884ca4130c640f49068a40f08bc12c5205826e0e9a901c057240303c4177904ea3ff1ca43b451fd81f647ee0f780d4a3f303ec8fbc1f101a947d629684ca9ecf11344198835102e33f64598fba80a7014c04442f18b1a07bc11682f10b16176c67e873f23a533f60f785db20fe100c1be84130402111406280cb065a0c8c194840f038607140da83a521a60924157827104c609ac139803723ea33f43c585e10de133f667e8f6719fe405445888bb10f620e48fb844d18c147de30a844d091630ca7b3c7231ece1d3c45888bb10f620e48da844d18d13d9e391874f1f8a22c445d868d10f620e48da844d18c933f67b38cfca3eb1d0c30086429ecf34247b3868d1a093d9e7b78ea71cba3bec7158f6705be05cc51248c3918622ba8f9c5eb1f9547c630a91ed9f921d3a178c1ef045a427c83f858b05e141fe2ab918085e307bc2c6840306fa0bc411649cf84d60ada178c1ef0e3a1db43b08331088a0bc435a86af0cf61b7c8f7806d00e20adc12489ce93bf17ac30942f183de0cc4222873f0e3a) (ReplayFast.packedGroup 6 0x1882991c48b23e14c86137861aa63f0cac376531d800a242298dd1590ca94c662718644a62f1cd43bc5315979a1a5c5ea513186561b3286bc0e521ad437e0fd9130877b09c486f41e183220ef20d4c1e103514bae39492eaa41301a49044e078e4a381a6eac5331ba903b604a80ec935f19e44d74d3580d234d2989c1e3035947f619191fca1671e2c85948a981d222a23e6c0e70f9912ce03584b2864f1424193418183da06028eec32f23b94c4620c9012a13f07f484f418b81f6062a451c067114541ee3c1907aa61f0df420451878cee461a931c13524c549a63bf92689f7f07dc7df4ffd8cca3ff2804c77d20114c3633082f725ed200e33d86d3100626c297bd2f72612413a985d0510a0212048c05309803e0084983c2d901a61402982c75d0eea1dec38684070b494c0e3148792a60306e42d352ff83724bf62d28715081d4bde05f80c105b200d428052f58a5e4b9e19580d4a5bb14ac2be914aa5671c3c204528d86661192936c25305d1483e90789310cee24ca907c67f0cf2279a401d20f011a02444db89250cea094c4da82e91006456a907c67d136d44de1c183d2a23310ac3bb507b8862077a83bd1590ea141c63898646a0bb17e433b861aa0b31b6c80fd1e70ea53f6e07187929f4f1c541eb42f188aa0bc27cfc177007a44da7abc37d081512c623584b09e9b0b7482c4e9d8a520cac33386ca8f273a5c3c94e9b8b9a051270fc7810ef1381e2a785749bef1cbc392872b1a45375626a92fc992b375464a86851931375634686871921371e30a92510db103b603680ed1fb5370e11783190511210e301803689e71c84421432788da13ca120c241064d356608c907a8d931e2c7bd423d847a0a72363c6c701a61b224d7c2cf06051f8634687691192209443e83b30dfa18b22efc21b0f06118a141c7230bd249b43a742398c524a32002c0050fc2133c11c828309a626bc2ef806f0ec23e9c77649af80de3a746ac48d580de3aca141c06f00da00146ed4239899e1f84002823900de371c26984d51dd100163f0828309a613549738fa10bc2001414181730fc2134c01e92e7020a133c2eb8f4d1e590a0e00287e125ce0a0c0b88e9a91a31c1c381858885070a0c4754843a03e1d9a3fac41911850a0e97388d1050600143f087f51b8605bc0d188d51eae04142eb8843135e1c6c6ea8dbc90870764038806d1bee381c70f830d01ce15bc28b88429b8723446e14df38582200490748d98aee1c5a3fac8d105061f840028dc300da3e7c3718e2b00e201cc322806d020a01c403182ab1c0238846f9862908d6012c11788d90fea4a3a7abc06d1bd5234697388d10fc2134c14181a31e59234646887e109a60014267803d02de04142eb8f4d81c23d5c82e8e1d1f4523463f084d509a6133c11c8fa08947158438b4283800a048c14192b700da1f8403784a31ba213542f092b289470014141817300da3852141c06d1c2a1f8426a828301c23e242f08f228507001401e80770fc2135403992dd1f121784838806d000a048c03781a711a21eac3e487ad0fc2135401e807100c63c7c76c8f4d114607640828155094612941418794a0e3133c7abce9d1f4e36f270ec1e70ade0552141c28310991f860398f85000a1f8470e85e11ead3e66171822f061a037497a84470f721fac3f9920705120e341d484029eaf068c83b8f9902e623442ed817300e601c40318f571f523db47d5830d01ca41c40f39118a59f0cf42285077a59e41dc97b52cf88b6133c03985e1259e4bf67cd84d71f514b3e06580bb00520064967836b0cfe126297bc5e30ec141de0398da8802307940084e1d9c3a01cc7984e1d8fc20014070803d1c3a3e66039806f1de538760ec90769bcf076497b4dbd8bbe1d8269ac091046a1e523f0c7e1099e00a400c84971b851f86036807300de375c69a8005099e00a400c85e11bce05c40ec85df1f3e125c7cc8e1d1b7a012c06dc0db0fc13cbe3db80a09b8701cc0368e231c4213447134005800a4b9c039806d1b86388c74dc06d1c4201b474d85e11bd53a6e2688f2e9b8700140368e15000a01cc0368dc31c45376603980710e86191a6e1d2e7000a01b47108e9b0b5a08046e1875d0bca375626780cd0176152c33d89ae9b873a6c97380051a5a1d842ef8dc70ade370a6e3c06f00da37542688dd89b873a6c2d689a125d24b9c0028d2d0ec2177c6e18025033a00640a0839d0c3e26bc0368e209b8701b46e18dc69a5b01b401280190e3a34b40ce8140a5f701c40368e00a5f3009400c8142a5e30eb444a4005a5e2010426b80051d3601cc0378ef31f52079c2f08f3125ef038483bc17520ee01da97ac2e3013d4bce33d925ca5e34b9c00280731f353d4645b87528f9f16cc43987ce800b13542698e9b0a2e4b9c26780cd017601cc038806f00c64b7474c8fa11b4e3bb47a8819d0a96079c2b785e11e5a05d446880050dca3daa977c22f05114bb60e2904aa5d71a3431547a58f4a1d4a974c07300de4b66388870b0b114b56346841923fd16e63e788730b714b063878588a547032c064878f0f021112002c0e3061a213442187ab000a01da909c2351169184e1298612a0eb48cc30a4fa7819a02ec967854a9f3f02ec26780cd0a95230e4619014901b1fa44064f99803202ac7bdc67d0ec13d1e3938f43a0ea40327a0c9c712fa))) (q (q (ReplayFast.packedGroup 6 0x10648744f67a3da499273bd327260d140e73b85031ece3eec9a590508a071dfc7dd842b0a061dea7b3cfbb0f3a39dc7b39050a18f153c66e4f678a52431c209877f27464d141008bf3187e479465a4e779f764d247b38ba70a0a008401985970b2619f401a867b04fe11d48dd8141195a094c63c8a55091639da8ddcfbb269219f45a44e77825239da7b3d3c11f764d243ae867d0cf6414428e9345196e08040698505006a0b6456c8cb5169232b481b8253187e4e147b391bb17e54f862458c7ea7bb04a49ca53378bfa4cda9a4d3dd1f764d229eecfbb0f3a1e2c65b8ad9268a32d4100822327ba30fa9e0cfbb174d4ed6030849aa377104c8dd53a78d2e1ca43b352e586de4b929b3c29727694d269b39050a6871c0c3828640a0ef0aa43224fbba0ee3eec9828adf20ee3eec982875d0ebe4d0c9d393e115c61d749d19269259a026c9e085eb04a64d22982d2ff261614a4982534995ba4d2455853c18cf64f0456d53e1a59a026c33e93c115194e9e3ae875f268649a433d84f1274d4f063ae93e925fe45c498253a797622ea454e93c125fe22c415f93e0a6871cd498b934b0eea140493c84810b4a101438b4fbba0ee19f49f68adf27e24fbc83b867d27da19ec56d825327e63eec57186fb0b262b2a7ddc4f10cf64d0c56d825315ca19ec56d85eb0cfa13c47dd89df11222ac4328868327d54d0e33d8adb04a617ac9a193a6a7e704a450393f327eb165c57153f395b6094c57293cf8e424f3a9f8d0770cfa4fb433e8a8ca7df41dc33e8a9d27db060497f53eba7364dd29f2c4a727c94fa60de843f0b4a1c343bc53e5a7ca1d429f3c875115d4f9645b888b0c55458e10091629f9717a43918fcaa7c70dbc398879ea7c3223c8a853df882640729eec7210ea222ec41c845106661bca9edc36508c14f669569376a7af1d141eb53d58bee4f4e3a293b0a7a3033c11649df8bd60dbc39693091036205443f879f0ac6277a502c12914094f3e3a888b1233721ec40b8395071e159c8cd53cd84a6420e8418fbca1030dbc84053cb86ce03529e4c751116221ec40b89df0ace0e529e3c241226d4f161958408a16b0d9c85a53478e760fb43ac533d852e42a283bd33d0efe4d1c83b53c3a46a4c229dfc7350ee94d263988fcaa0ef41dc99e9349278a2b7c278877f27464d2493493bf0efe2b6c2f58a8d15622b8c129836f0e6a4f0c1c753bf95b64efc3918adca78b2a749a4d34926154f0e40d888d0eea1a0c32853c1a04e2eaa99ed077267a4bfc54e878b27824d1e9b493470a014f0697f8ae515be4f048cf8ae2a7832b6c39093bf951a4ef612991f2815f016405753b386661bb29d3cae5260e2b729ccc25326130dbc1c7527d890249f2983c5ef0d2e1942121c759054a1baa0cac6830c810606983930925ee090404d930b037241fc0e780d301a213dc7f185a503a2400c121870d028206040ca821b277d4d0e44888770c1d4cf68cf9343267a4e6456f5343a7322b8a99ec4f1057e41dc97b9309260e4d0c9d9915111221d2c99e878d27764e9a99ed2f726124c1c9de824101363eec98581b920fe073c06980d109ee3f8c2d281d12006090c386814103024cf29dfc3d708893eee4599001151a094c7dd53b3a7662b6a9ded3b315394eee0dc87610e0e16929dcc52901a94ede1c1842508154ed63a29136a76706e40e881cf275f08740a053678f0a4d1e28e85290dd14c1e0188033260d4d0e98493690a024d9c7f15077a0ee1dfc9a193470ec210f438385a5080e4eca83bd39909e241dc9d7919f15be2b945718abf23161c84384871b08122b6c20985eb0ea21e2c45888bb111e20e4328844b0d060ccc3778303060a152402c904aa0ef4e6427882bf233e2b7c5728ae323161c8438d8adb20ee45429d9c09b2692140401480d5069e1524182914d26894ec614b8646a75f1e341af8303060a1bcc13693ad81e6412a62ac72518a94eae209844aa753157c0df85a4a74f22cc571901515c93fbe3878feea74b147428053a388761d043bc53a186b61bca9cfc7430c814e761c191cea73711ec2928500a73306e42d287072315413682688cea5674acc3bc508386de420a9cbc73f0e2d4e563248750a7271bf432b5391836a07429c7c0d108894e361f283d0a717224443b9264a7131df498b5387800a266a9c2c41923c94e0e019802102814e0634b8cf087270dbc1c9537f840211329bec7190f0e1d829bdc559006d4de61998450a11342243a853778e5a10643b4420f841e03529bac2970c894dce0d881cea6e31e048ce536f869e1bba9b6c5330dad4dae2f7872325c9220642f8880a6d3120c23a8618a6cf091411f861aa6cb1c8c83b925aa6634d6499888c8a6c71a347e2536187aa07cc08c81c0a6bf420c3a9535d91661d4a9adc8b10ea54d66394868d0ecd4d5e8008394a6ab053c76f5353825228529a8c6870d2e2f32324c64911614d3e01b838b269b156c38b534b8e6a44828d0c5eb2342499a9a4d1210efe4d02501c12914054d1e21f9342a33f1c648cf53458f1617929a1c77f0ef24d063818760a67f0d7418451ad8e3246b28d0d1a10cad4cf6222819507ad4cee253862aa6731a1c2795337847e187a99ac6871f894cce44688cb0ed14cc64599014a65f08a42cc532d8d1a47fa995c1eb01a94ca6002893ca64f4564813532584de) (ReplayFast.packedGroup 6 0x48baa87c5bf23014cee342933aaa1b10ac88943e387c61634a85ccb52a0b16ec83f54f790f6499a6e3c48b1b8d52fea1593f1039e074400f93aea8ff1cb420c950485e3087417854358f1e088c9f8840f039e51fc00f92010b0a119a1f1d4f707c652fca1a9507837232d2a1ac78f04463fc49f8840f286a073c00f920108ce06747f6947ea97f32d40dc94ef235252fca7fc1b927e2007c84d840f048200d4a3f81810b7a14040c3819d0b521c341eb54ef81a21704985d30b260151ce1ef947287c74df434083e32157088ca3d43e387c6541c0dc8cb087c7541c0dc83e32023327c2f58787268e153c5d38b4921562fca1f1d507037206c4a15901102ce0f8c64f901114aa2fcc0a78593092a53bca7f5509837232da1f1c7870e760f8c3ac55079fe2102c9f894730b2e51fc1f1839eaa0b1a1c19e940caa070fd423155018b5a40daa7fc3f91da553f620c94fba09a4ddaa7cc0c10ba953de9828cb5260a0fbe38c83ef19622fcc64f8b490bd6153c855949f174d53d621f81b1081553ce2458c82a9e317243bd54ef891631e2a76c78122e21dd2a14d2632851507621e941d08114c163c085bf26024c149dd54b58856507c3bb81b1296953ae60893cd16bd53a63c68fff08cd539e3a18717108718044215273a85610242058241036249ca814c603205153969fb8036a9c706e4205486990d215caa70c2bf111e52a2a6fc14707a13d467a8860ea9bb0f949ed54db96462d542a792e4a7b71e349ed54d9916222bc4478fc322a2409427885ad0b4d534e0dc94d320fd535e9e68c16a157094c1b790aaa9ab10ec3a09136a9a7173c8d454d18e4a1c9c60054cf84c609c401b54cd8e8a0a5c30084b70c8d532e7f881c3074153262228331065a1912a5fc1b9297d531e1b7872d111153161fe917e907b1d1c41e54c3900a20caa60c559239d52fe7f894bd87be3f9aa5ac6b5296952ee3bf86af24d21bac85d86e89ea321fc7a845d38ba61dd29c5d38b29513f267e487529be70c2c6f954b981d61b54188880aa5cb1c9c97254b7857e1a0c3294fc99f9248b2a5ac6b71ffe52cea0980d4a47b122c640489ba47a226a9ecc4190d0e4f629dfc391277e15ca9f9c0b7102616ca37dc1290df544de1c193f3226d4ab619e92aca85700c4a1550ab8e6642ac98454b186de04a41c854a184a65282a57c38b27e1438602e90e0a95b0ffc92754aba622403c9844b818e561cb45c05333a66652a62f58652a6af094c9ab82e89013094c17488092459484690893f0830306e40c085a69013202444154a787fe118a41bc33d1f7220dc22554a586d60adaa51c01f00620502a50c36f2575527e1fc8ff6a93b1a043b0547f803e00c4a3f549b839a52660e7949780ae050241bc7a3106d52562ac8268a92704740b454918e7a1ddaa47c413057e4c3aa46c559272d522e1fb91b0a9130fcc8d8548784e61872a42c5590e2d520e343940aa903071c1d2427d827209f41d2547f8282426aa3ec4eb057151ee1ff917ea8f3016c0e854778d0e4ddaa3ac2a10c8d51ce8d480bd03de497a8d4c40f2352102a848c33d0db14026249861c8b0b068c84843ef8efa0e0c21d941b232e4e8c80483ef1ffa16149cb547186760cd405b546f863e1022a36c4870f49507e215941ea0071114801546b8a4e1402a34c557280d519e343833d2815519615f8652a8c722dc445862ca8c31ad429f86e8a8b31d0ca2c50298522191a41ec3eb20511e4611887970ffa0b02247c791107a123aa2fc5f70c39517633d92e2a8b719ec31054598976191a84dc1cd21360742a2bc6870dad515600f8035092d514e02a82b6a39b1c6c2fb91cca74f16b49d3545184ea18822e6c5cd20fd513e19e87a0a89b17bc34b86528fc31cb43f047a58f4a15a2a25c36f0e4e0ecaa24c00511cd511e04b8023285d5116a138408a887009c12382d101a9510604b802d27e150fe39087270e463092a1ec1b51fe150562939414a87717bc3428652a873191c32082950d9950de23182ab08c950d69f881cd03a2007c10f904ea86707bc0e65431a09e074aa17c40b081a0264a13542d812e0264206542b836a4fc2a14d401036a5004a0d81b102cd509e1c4838b006d2f66393872517b1507e206840b01321c3ca0f4fef9fde505aa12c42b08c5508e19e844aa8430c7c16c541f8f0610ac801840d283b0cac3bb541b870610ec3a093f307b550662048ffd0e2d505e3c1842b0ef1505623a8500a5a71a1c96951c58bde1a5c8e291fea827087c23254118e8a0a5c2fb8642a81f19ec8cf533d8e8a4cf2a06d2ad0ed10f9e212838307b644dc1f38166a81747a480a54098d1a1b5aa03c6470c86501629684c4a8074ddc20c92ac87df1cec1c18409081609040d881b507dd4d5e9ab8806a8030e0c21d840aa32f0e0c21d8408a043094c8cb856720414f1e8de8425278d4f3e12993cea77f205c43251f18efa4efa874c33d04a643a28cbc25323e24b1c37c9196a7ff070c0e053fd900a22c29fdc1650b110fbe1ed913707de059a9fcc5ef1a1d4fde3a286030e2d4fce120840885331c443868298a7e3103c205832905b10a6614c864aa7df1c4c204449980be12629f6c12320194fae2fe82650c354f063a18716a46b48d41ca534981ce4b4299bc697260e40d48ff5327a66e0b623d0c7a10e9d46ee22284089f77)) (q (ReplayFast.packedGroup 6 0x191493a8fe0836f06dc9e55523863e0c943365521a332461aa8fc4131f8954760f98166aa33018430c551786fa0e82a8ac1f302320592a44c37d2911544623a803682ab04140aa4481890213faa7fc3d707a607e40b354958e36218438d94cb2929206640c838ea9f302f4a7c54f786621b420d7c1af039a07b409048858e5a2212430c37b10c10f661ec83d0a9df157c0db94eb28d616a2a75c5a30b4a14040db8fe291834c244608884a9b706cc2d2521f8e42487c80a54d9807a01e286fd0df034d535e1eb94d1823a1c5aa65c747269952fe30d87130bf617f41d294b5826200daa4ec37f070200daa21c385288551ce05f80c10da1510e1c38036a8831b4437654359bb615bc711455b8e8e156c1c38716a85704d41d35429904a232210cc115022e1c5a107c219041d506e20c8b7ea64317e433c9320a7fb028c0e753cb8abe1692672c72319c9440e2139102a79319e442e53bd81460d7418253afa9960e7a9d5c55d0a012cde59b91aaa46b094c91a535f8d0e4c1620c8fc4a51b00aca8852758e86190a615c7210e4e30aa84cd1cb0399248e0028922a04b06e42d450078426070c8d4500381e644aa693c68126f933a605f80bd088931c619682b2925711cc26443e38a8215248f743558bd61942122c2bb00a60ad20c0c18106aa31c40c08355200e33a4122892b07c533a63c790250e2a1c241c595170ec10d560c09273048a06043c783e31a4e0d54812892a973750fc3a6424583021e3c11183e3048a1c54384870f07160df41c1876117365454a8b8ce9174e4f345f94b9b83021e3c12283558e125272122c18107c6401c812824506aa31c45cd8ce996ca1c842f58b1929b6162c3a88b3f29ee22c25cdc355204a33a43908b9b277a2e0a674d4d7178d31c63c78223084a42621aac9030f1e088c2159003081211943818355296a009c16c42458302401c812878f04460f8c1228ce9204a49cc3c7822318e24f345e18b77178d49ce3c782232157109493a42458302240c3c7822307c653d4215840908ca0afc120831f05b21d4c122823f1162223ca5486830ef617241b19442a04b06e4a1a50078302088c7e48d26a007240c3c7822329ea10ac204846506aa1b9416c9037004e401a7e4c3f122fd349e0c08ced8f1e1a0490d4ce996c22ddc5b24c719826305c5bbd3352906104c946418183020e0c1be83e316ee2e9c5e08bd184a62d225e0d08317e52dde38a950f275d06060c08bd116ee2f046584b7796ee32c25e8c18107c62f445e08b4907c606045e88bc1196e1c849de8ba697a350aca208bd116ee31c465b89a70e421d4445888af07be21ec4478fc3073e499c8e294cf18f253346574c71969217ac65b89a9134a2fcca8c948b14a92f465bb8c3e978306e4a7f8bb5a9de46a25cbc5430dd92dde0dc8ff1081651cc1cf4809864611120c0c18107c64c145bb8b97101224aea758bc090132e5c5bb94f5260a51042f58bb5163224ac40494da976b2e6c5c1896904a62024a6893c897373ef4458881727322e9a5cbd41b0e8210ec8899137032249ca5bbd305285651048558cb129ea269c5f988090e4e3ef464f816d116222bc45c854f10f6218c3e9948b07de499c52a8caf18f2053c14185431c0e3bdc2b9848d0ace145c86b817a87df49a441483ef087a454a1f7d2690d5e0fbc41448098b8a1cfca7643ef8b921bb421e93ca83030f8c801818107de20245b08d011786094c9e487211a0d20260c083ef07c6400ca148b7710121d4c4588b65111e1a1c99a8b37a38652a2404c5eb166e0cf4a418bc687df060480183e307de49dc5b08d01277a2f0a1f7c18120060f8c1f7880916ef2f048108b5e90132d242f5833d166e1e0440485c50b164e8c5cf8b8316e7122c3938f6690131e045da87250e9a22dc45d87a310721b64341868510122efa5b8d35f0dfa3d4259bc2531ea1202639e93ab0eed0fbe1f1818120062e4462d8b3304a63f220c0d00307c606e498295050816103ca5f8413057e02740c083ef202a22c4a6c880517a249b45b843ef97aa2ddc6938ced04a61c949e4418187c6400c0dc93052a0a102c209840f057e52fc04e8b3710120fbc80a88af1f8640942d6818087df2dcc1f78ce916771c943d048098372102c2099305266a2d4c0dc840f057e4c144048bb2966f2cec5cb8c71166e49b49fe901496774cd45cd88091675400e1f1871d20061a043b08781196e50a46598b4928ce32c2a8dd4cf073d54663908751117620e4457886310423f0c458938508324c449bb9513040a080c34f869d28e21f1440990390b66153c0a788a71c0e0ec41ba8238aa27106422554e186ee4112a14cc5f18b631743438fc5202a104c45894e1081142ae21d91132851400ea2081b9260a3fc4205840f073e0ca4a7783df20050fbe693833d18e10f8e1f187150e120e2c1be83ef21561e2c3b09513196a545e0dc85a9259a240c11181b9230217042de949b0b0a53a2a8ac42b08ca1b7c3bb55138e2a544c9d78cb4aa27543c65a50ab87c60fbc38486810ec232d43c7878107061c540dc91810b5217042de85dd013614040e790030042404605f904e87df16349be868121560fbc9d78cb107de4ebc1be901087df1c54a8783eea75f0e0c1be838b0e2a06e48c085a90b8216f404d90030a0202fc010925f275e426aa88c01b0282) (q (ReplayFast.packedGroup 6 0xb846f750718552191a701c4eb0c4137b638790708efb1df49a347d98132025c8ca44b389661f649894db79b6e37b41718e02ac9f09aca15519f8cfa467ab26c2ef0646103c0fa80d4ac97026404d90f4ac930b3c4d78307209703c4825564784d60c0ab20c72b029e106422595f51069588e69b96411b592f4e38c871d2c462f4ab22c0f500a558ae26a84d72c554ec6382870309764ec2b21c75b0ebe1bcab15d62b1b51590626a8da89b2f03940718d96a15b42b4321563f83724edaa59c34d296558f6079963b8a3a152a462cd991b02351c4628d8ea07740ec3065639892a369ab1bc475093958ae6d380612c55366e18d830d1b350a2e186828aac6b42bc03e56338a12435a03cc0e500f139b6382875f1cd958c638488a4ac5f1c6c24a562da2de3f92831c05520c558ae38d9062955704a4555562982461c7491788dcac4f1adc375562582461c64917891cac4704a454156218e8a0f6ab0fc6790bfe19b2b0ecf4f1dba0eb47bb561b87e24f6a7f7c1f103d63fbab0cc0a30611585e2be8fe0ac2b1e0c2189156a48f112c3419246ac270b2c2074f5184923d42b08c68320f5439600f90e4a997532c01b51f98a5e47e2b07c67b0dd10ad615a82b7010e100aa93c1f72a4d583639e86b90c85582e38d87610cfe44aab04c40f07320e2c0a040dd88920c3c06e48698e5621a43b551eda3da499ab03c6870ca5581629795f2ac07044c08b85a4ac031a9c89f55ff81320cacaaa55fda0de2a12981c519260557ee06c807aabf31b1c365852f0ef157de28f84caabeb209443383b50dfe15d2955d2ab24ad22fe28c88bea3cf479c36d47bb8fda1eeaaf9c3310d9957c675184d51d3d57be01d8de69d4b3a942b78e9eabdb03fc2a555eb88e2144425755e9817a03442a555a389e2168aa9fc1fb02d536fead1953f1b7d1fee11882dd0ff5579e1b2854aabcb01542758088abc719e49be551d82325472af0c0510281577e0b58169017a0074044514f8a4a11ec266400fa29e12bc00780151169568633b95a0abbb019c03483b6864f1b5c1938354abb74a2c15947978f961e5c2aa8154abb316fc2d24185830a575e0888168abab07e40b555d382524a9aae8c4df0c8d573e197823c8f8701843e1827ea98b086ca6255cd8492420aae5c06104fd57261fc8273073e1c3c38987590eba186a23cc3f708f1571ea4e8037025e0e82ae2c37d1fd9570e139839eab831804260864688f319ec13993eb1f9e186c1d1847900be04bc01b55bf8e461a5c3b344838e2216942d4848328d5485690a876aab7b149c27f51cf8e3a473a92ac68d236a41bc43d8413113a4952928c6d724a21832addc2972b731d14adbc5ff0c8520b60f4850d105956d627e85a2ab6707a420f956eab630d943c6945d0de61bac30d86210a4617e43689473065e0ad415b83fd00aa13a4044506fa65a41bc8da55af87ba4062ad6c3dd223d55be075850d205d21fe2f5887f111a55bc30755ab86be1e34232551180c25442ad4c67d25c1230639688c09fb70c347ed50058e5a4014809505583d6025c07e9054a143019485055a78a2211c425655a58cce44c2ad1c17702ea397aad0c5f90cd9567e35486eaab231aa433650818e4e5644840559d81c601eaacdc4132ad956662ff9160ab2f06e4acac71508154556387870d037245548c0559383721612ac8c249056d3c86143862c92fb25f420c89669c273b6c7908e12ab1f146411788beab1b00144c6558b8cce1402ac4c4131185561e06680cb0cf219f436555859172409aac1c0cd0196197436555818c5213caabfc4d31f4155f63a3957ca3cf479c3a7557d87be4a7aabdc17302e237aaabcc07100de1c4c38583d6aaef37d43148e0eaaeb038c070844ea25b00fc906912caae70394074817ca3af475c03d4dc580e601b42b781751b8955c63bf81deaadf52a412482bf060555b6039807100de1d14a9b871307b555ae3a2929eaad3458416793eea2c319e48b05567890e14cc277435d82e20d72a12c783284940de3c79036aacb19fc99240ed83fa03b298bc77d262d099e33f82669f3303647cc51718efe45c289ec1db22793bae0708eea917f18a445f823886bb07640aa407989ae010403c434d86ba0d3406a554f8f02553aab1c05f1fe604f298bc7350eea0cc498b556180a20222aafc73d0d8a1ddaaaec61927d64962aadc0f9010e152aaacc05f092d555e1c083a0aaab03f483e5553858e10328b7c6b522dd47e619291f8886b10d421980d4aaa308ac232554f8b7e179299fc0a3267d553605f80c10d99552e06780d10d99552604b809b0b510f561ea82a107b5532ea2194ca87870f0c38b415b82b60f5aa23c0970132030c06286e7288d551e2fb95458e8a0a5ca035543844645faaa0c6210c3617ec24b553f82ee05c46e7553d87a20a7c30d87130e160f5231dc63b0e2d54ee11181d2aa7306740cd82baaa6f1d1432355358e3654ce33d918a84cf17f4133861aaa63074c0e7811323bd54be02f8140aa5b160418a552b8bfa3cd2a42c037036a50ba95cc559090937de3a3948499cb37dc6724f5d83a6073c0988f5ca39f0dec8e74e6d8d5a19b26f2ce6d1bca4ae46e0534d8e864d327aec097006d3cd633d861a9c8f3d747238f34aa5351cc376551181365442a93c1fd081554960da813103a151a63869468a797) (ReplayFast.packedGroup 6 0x25c24081d30226473cb5786df0e3a23647ff94e922a604040ce95e091b31b7c8e796af03a6073c46c8773037253e246cc75f0e3a1dcc198852f0b76101c87f96b309fd1b7e8e796af03fa1dcc0e7848103a6044c04b852f037210142ea857710ba1d0c36f88d8a9ef0d8c23351cf839e1dcc0fe852f239e1634a7b51cf8ee607f4209852f0b5a473c2c594f7837217528e7c005270e44e6461899e890307f43b981cf0a5e427c0dc81b503a617542408019227255f40a051398ee607f40e781b90a5e1754240909f0e8e01bc1c1807107d60f5a2bbc7730a5e43bcb4894f6890307f43b981cf037214bc2ea81d3080e120487794f70f16469c33a871d0e0a163c338938309fd1206b57909f0ee614bc0fe81cf037217543a381d3036a0e0c04b84810ebe1b7c2bb87168dbf210c89c80510dba1b7c08045778ee607f40e781b90a5e15dc2ea448183fa1dcc0e781b9213e14bc2ea81d3080e5ac42ff8671090213fc8e796b38b1e4e0ab58c33103fa1dcc0e781b92d5e14bc2ea81d3036a025caf9918b22a61c742c795e106ce0402b57d101012e073a370c6e10dbe1d82a81c57f2a7d46563c29194a3f31e24a814ee78e7a1724361877490eb1cbc43188751dcd3b163c1846308c247e43bb449b80be4e0c24d4eb5813a2a1c75a82e31d895ab604e82df1c8d5aae18a84c4ad53007c018813ca7a302fc9e856a7827204c442156a580be43e2b51c0ef01595a8634394a8ad3f1cf43bc514189a64502b4ec1cf00ae0732b4dc05d00b207428a0d1412b4d4dee08b937aa9cb0dec8e794e4ad33044c0e053ad80ae4eb2b4bc11303d60702b4ac31509915a4e2af855d04d15a463c591a6ad1f19d433c836aac5b1704a6d56278336595aaaec3f7285551468bc861ca77319e41678306a70333e49c08cf284ef04e413b53758272423a93bc6a90eed47de3bf83532c4d403eaae93eb22f24964a285009a612403c9bb46ad8f1a19f41af86f28d571ab43554c01a93a0e92573c61d0e260e921f0c5f720110e8e1bd83e1026e0e8a357cae70d5e3f94392872718021c7c3c0843b0eed407e1ac82b699b312ec9ba4c4d8ea605e43e988b88d5f1abc573c721196d275e13594bc84ef09dc84746af93ae1abc573927695e33d4415b4ae78e4e2bc45738bf30b8a489c61f4ae795e21c943938c01189a10c466c918515cd3366392872707ca3002578c68315e214cc80f86d695e32bc42e28725193d2bc63c0871f1c3e17942098af093af47dc39287230e4e303c66c87810b8a444c9138413066231644eb86cb0a461794578c20124f5275e3918727181e1c9466c85c50f02444c22189d513ae58b42a48af0a3ef1ae48fb4af18bca088457851f78e4632ba79bc1291551393604d8071065e4ee2724c09b0a4e47da71fcf371c9a38fc16e8e48ad1b1d742304ed99db23a3c0b98e10a30b1e3c8c2568b8cfa152a928c5e924a1484e1899212a3230e040989190ad131a1436b56878cfe187ab42c6832b415a0e33b82d724b24432b40c0e710154ece80a841911763f1441c86832766112a929c6792c3e0c0c3419252a13342640d3567f8bd64b92b3ec36f2ba622c47e0567b8cf20b3c33853ff83d6545c08993feacf319fc13792e2a3f714340f4884ca2530cc48fd511d82de04fc6f250ed81ce44a27afc05122393cee26f90ec9e6f3cdc7af82e11e753cde17182df1e6d59de19286e306d5445e0749116a7ef1b1c36785290ce1423e1be83a4a0e708c4839503f82a640fc8475129862241a283ec32b0c8940f62fc861e908f19e4184407d81fe01f23ded1290f791fdeace8007051118fe1d682888c7718dc31f87168c6b18d431d438583ba40f214cc38505324fda03ec32520f900263fb9049108e1eac257800900f959d60108088ace7134487d4dc3875a370ab38c5ff0cce190ab37c5830b31133629684cc82db07e40b654d1865e14b4365508b82365342839c30b20e540f6286908a851b40f414651d588ee4752b36c6d50a753dee072807a8da30cac29486670da23a74280877f006a3dec16c52138122484a894c003001a44a2888d11100f5476e0c895148fb7176c2c4415982b21f6c8ed566b8146074a890c77f01aa45bc89085210ddd59a63a0877f08761ddc3549136accf0e7c80c805d0279160633e835b2c8d072e82781ca8af316042bc87169d6f08f415e4e339f7a3082543ca8705c20b747194a879c5e0b7c75b49ff93fe04a45435665a5be38320abc17502ad598e52b8129175159862e49120acbf36cc6d486291b1d5976030849cacb7016cb1bc71b2c6d596602f8142a5134a2418355b78e6e4d4e35395b68027004c2564aa5881e07d42044a0d941a04a45524aada6a62ab2b2bc0f92ac1595626a84d11c4126260028988a557517414e82b680471f6404a802b0036025c9558023039e050a011c023043a4aac015801b02854aae9558095012e5952011d2ab0045488e04a80992445008e04a8097004659560e58910a20b025404c9104a513006c0169288aca703ac3fd52aba55626aab28c22302794aae2ed92449ebb4aac988402380460254017802b003600b409e8f5d02814a261ad827e9ceb0b8416f8e74a32b0d6c3755107813602649444e89a1fe19ba6f7cf1902ea3b426dcc1731d1136de04c8097220d36d66db8def1b6a0b746dc4def85be))))) (q (q (q (ReplayFast.packedGroup 6 0x9400c8f41256e04f4037806d0b5a3b5c01393450bca27549518def134e234c8c089e291a701bc0368f4112f25c7c2d68027268a27542f292a31bde4a7476b8989099e25f420c88d31d5a25ba4d3c9a70d06258c98289be934f1c4438692a100de01c40368df500e6192c76f87650c5227ca013ced702de01bc0368f410b5a009400c92b7027a1c744c480cd0196032403980710a8636f44ea84451bde269c013870d21a23b7c3b289be804f032c05d807100da00a400c802729d65a3c15d49d59dae16b40b7802500323d0495b813d254201bc038806d1bea03341e88fa72ad6438c8c08edf0c52275276bc16f004a00647a092b7027a5c7c2d689890f0217942a187811dae543c4d34ed780e601c401480250e1a1c442b087750c8e4c0474e92fe9d8f4ac44dc4eada542142c037807100da37d4031856f0b62374475680e10a722154429884f109a4b2c34a83131dae3b7cac18ec69e834ac44dc80c9017605bc11695170386048c100871d12f2032c8b587272e3e5c8486a8751117222ec1be8fe70816103c3e9883908260bd48ae8179089e19d40a78f40ae4345ac1d480c9017605bc11695170386032c2228f56ae3f162c4c4516b840225e4038806f12c60f4494f84130e3e45aab8ec3ad23c95c66037806d034e3794a2452b1a562164c06580c91fee1114002971912bd5c6e29991e6a43719f490d54638bd2518ab8cc07100de5872b2ac4870ad155fe10f93fca8f31c54b87919b85ae103a3b6c05f28f10f9e33c82cf231210343848713070607f43b0876d22c1046608c91cb03e60f9a81ec42b285a466a7d4c7250e4e259a713c3fd207937566ea8e272afe3ea27cbcf251f2d37566ea96551c455c5ea8195d5271114d634485350dad5c563af875b0dd14cae04b932a9f5f143c28d85151f5d577e0c795de9c7b0b7471e4fc7812e3f1cb89969898171c9460550b38cfa42caa65cdf72995419e035851920cd5c4e38b970f8abe5c3ab88c21d03995c3e2ae8036a27b024c89e570d8baa1e043bb570b88ea5684280566d8a1e59b2b84c0fb08ae0daa78acf331e6218a478a56e5adca5acaa5bc75d0876465ca5b8776ae0f1d3c458888f23d20b7432947fb8e461a1481391591f9647a445b87fb0f4603ac36b5705acf614a48b040838106089c08057038a921bba704ce090daa389aac5d4351c5136e66dc8e0aa0c30b3c83051458a52562a090c1bf0abe0482023d673228a011a97ac09925e940ce0479032ae0300fc86b56ff98fa122c65c5159a04e4564a1d4eb383ba079c75956fd80ce01a476156fb879a5252b7cc14f153d5bde27d96ee9e6f3cdc50856f58abe04f273ace751c595bcea1391a88787510c1e156f1818e13ec2d385a922021c4433956ef8b7a169ab5ec091061641a2792d6bd1e4949be3c1926eab3f1dfcacf427b8cfe09ec1339258addb0f7c80c56eb87e2550a826d04d26594a9e38787130c8520c6418844c8df31be495356e98a5213fab73c26f06b6516c24f91490611421e2269087202909ee13d8618828700cc0108142adcb1af489f427ba2f209ec310426184c209b401b56599fe65962b71c4cf00f545ee2268833106a205c459917a95572aac5094e719ce255ec75956c785520f6ab5cc22f2d7618fa93cd2790b4505b608d816c98171c9c3908c0aad2f03f4b6356958e525ae231fc3190c7d055e0ec8156ab6310aca1654d38cf656c2a34c03129a5518638894688303182c0c04829a8c220a2965c511259559de3829694ace7142cb3952778efe49daa68c63d29a13d7e0cd8f5eac9f03fcb3b561587ee593ab02c7732c0958361f29614abf717fcb0655c1807657eaad2c7432b81560e29495a4a59b4b34ac155918cea5642a23c02f288d33963a58ce49dcf1e04773562789da589ab00c1c32d2d443633b910ca9df19d4b0054d7870e535aa5cc50f29714f9639293e4a27b039c89e54d3803a53baa34c55d28d10bc611082f0a75f0df49d754bb8b9a534aa30d2a52975511e00d944690c31c744304ce58e4233929f4c77f28c117462e893e88f9f1f3c0aa52e78cd619c429692e69d6f3adc15d52ed81de4bb2961c1992cad116622c87609f4f1c347d34f83a5863e0ab4ac70b0e265a5226ec47309b95b8619c86910db15b7e3419410adbb20941d956db8826402ab6cc3e51d895b5e0a78c4cadab0d8c10f8466a4771c6c91d56d38e6e4b8c150929885270a4c14b86caada31d04a00838308764d828f4d1e90e9d5b3e29786ccad9b20e4a8956cb843a1792b64c14d0292411295ec71b2579561642f9584ad8f148c89456c58b7e47c2b61d4951f6e1022b60c25323695afe12992baad7b5af469086971a495af6343868d1a3d3c966918d2b0d0a34a26f7cdef1c153b7e7928edf02ea385a816c08d00ca036481656bb8fe21edc46656b98bde1a5c31654db83ba076c46145cf8b9e536ab5bc1b921355ad62a18598ad6719c4335925186561b3a75ac78f2435226e44d86d69c631a349284a879d6a2a1c71856b1829e0edab57c2d7048d3c2e02f8ff302813afe0dc93f09beb3c2c75f81751be955f61599495865a0a72a05c1f5088948e61bd9494906320c41d951cf8d1a502a8cdc42b1d8b3b14a0b503d844a53da46cc67720791bd6129919a8dbf179c37a92390cd915fe2bf951c890314bc19881fd039e) (ReplayFast.packedGroup 6 0x342c589c51f821c942a788af10c6381c28b8572801b000c00680630ece25e446f891f000a162c4e28fc10e4a22bc4318e071fb64222047c26b211d018e4bc88df123e1d9c002820504061ef42c58319061a2cec4e2400d8006237c48f876700e601bc0368dd700c6162c4e28fc10e4a153c45d88af0faa218c0bd85730246145c006406391be247c3b3817d0faa22ec2c58fc113890036037806d1a5e01cc6eb8003121a00144bc80cb017608041028203001e484c186831b1b9a373c6ee86e1137e074a001c06f00da376c48f89790bc6080c1028201004e237c3918751116e1e8c458887b131201cc037802502ee000c006803f0082018c73188bd1d71018e2c5806f0c4e12ac03186111d7a249c13789c2801b247c2c588df000a01bc03d87ad0f6e1fa4050800d011e0c4c28b84ab2b02272c4e085bf1df10c4e4c4802700e601bc01280191cc622f40a08eb9071a481a047c0bb0032417a031c6290a2e12ac8489581139627044e385432a9d00360378e388007009c46f89790e461d4445d88390e962624002806f00060034031808f1c7202347cc90a10632112a047c06f1d79018e0138005001a01ec3d687b7131225e40378025117a38b4155808d013e397c19a90a0801b2624013806f004a00fc01d8e2d117a38ba001c8df12f21c8c3a888bb107222c442d808f001a000c0208313000a018c3e0854f0ad1003648f808f0c52162c46f89790e461d444578863000a01ec3d5904910d62354850800d11ae0a242a793050b6e15ca46ac8df12f21c8c3a888bb10720c4e18c830d0895023e4868989004e001406580bb00e601bc0128d5b1cc622f40e38eb91d5200fc04790a1061a0c4c18d8ecb1d923bd437089be8bc7237c4bc87230ea222ec41c88b90fa622dc3d1800500e601bc031801902f205f401e85e31d5e17842ed8eef1de203942868f7b0f561eb43da87b710b214ec967809f2dc238d481992ed1d51178e46f89790e461d4445c87d302f205f401e88bb1072247c00280bb00e601bc0368029003223542f085e31dee13bc072850b1ef61eb43da87b710b2127429d960b259e027c71c48df91be247e0138005123e0fe43b38995124600144cd878b247637d44c94923804e00143b38995123e0fe44cd897907be257c7de88af1f8622dc3d1871d13324b544cf896f1fca435434195872122248a4b7c02707f23b5a48fc767004e001448f8989080601bc2cc8747131e256e2dd9176923f4ca44c49449000a009400c914312be0504094891f029e16344c6491f80de399a3b3c02700e601c43b386450d06247c9c391430e6e0fe432393290e2200144af897913125124497899f1212543c4c7492f86de1cb420c9377118e2324a7e8817104a42141da491f8ece237e2c989b88ecf1d9c002807300e2191434188df254a247c6ec92e90b5a13cc2c5899e923f01c403986450d06272c7e284132ada25f246fc07100e600144bc891f0e7a191c2f3929b11be264c2c589c2923f01c403986450d06033406590d10e8a1d0c4b393051395237e46f807100e61914341891f0b16271a48fc753116222dc43d87a3125d237e0028ead131a267c6ec85c525d11d9e002807300e201b47e088b70f46191434187671d5a267c952873d13324a6c32389930bce1b641998af08ecf01c40398767254a1cf494d86470bce237c793891e925f01cc036860d2ace1b5a48fc41312f23f0445d883900e201b448f901d056d247e4c480270e96100c4bc826b1ea227aca11892e91bf01c4039873d254a1914341802712f23f0445b87a30e962624036956d0806247c47c86d9067a0ccc4e788de923f3f0445788630e4a387c2d685bf0a9e15cc0a789688ecf01c403986450d0625e47e088af1f861c944ad84132ada374448f93050ece16b44b491811209247e4c480270e96100c4b7891e92b701c403986450d0625e47e088bb107222bc43188211162216c392874b0c46262400280cb019201bc0368fc511fa256c2228973029e402c6e983b11dc21bfc2b985171fb6112a4adc98911fa01c403986450ad6009c06680cb00da0f7c3a2895b21a25ad409484ef0a9e595276cc14f1dc93b5e4c485989d8f09cc82e4ead80e201cc3228683000a25e49828fc52b36257a6fad1eb050537be391868523d13746388870d00e601c432349f38cfe4df24f1c78129212756124908e931316544c446d18da2168a4e4c135034d26fe177836a92b303840719088804f009c2bbc9890b2a23aa013c989256225e4039806f00da009400c816f004e05046f285e10bb6162c2bb8959139204a44d3ce611d1a15bc7484577803205bc01281410b16269c2bb81291d2515de036806f003205bc01281411bca08040388576934f01bc036801902de00940a08ed90b16133c03987271f7a22c4457881710c652c44a4854f029e15cc76a8dd11cc2145c09390d68aef24e44a483d11f82104c8b440279d8e3d04037806d131201c40138e130aee26fc1e889a6937f15dc7a0806d00de009c7098ec713121dc494f89a78b163ea42df8751138222bc4b4854f029e49222bbcf4100da01bc0138e131d8e05bc0128019256e04f495080711bea1c744bc80cb0192269c6f788c3088a55ac4f986290aee3b7a4d3c07100de104c1e8896f0832234c4b4496f8826278c469c37d29c5009e4bc8ec702de)) (q (ReplayFast.packedGroup 6 0x9a00cc00300520ffc012801900521634ac640258b2600a200cc0290b26262412480030052009400c806f000a239c03891f9256e104c09e8ff7249e267c4ca95432b922664837899280e3000c111890880df2624002856b004f009c473406d8bde4cea014c029003201bc24e800300320334012807302820fc4038806d04e60ae2039c0030ece0bfc1ab80bb003250c400182230ecd01be17f806f00320334012800307e205043b383570176413ca9d406f80de3b740368e1500e6000c0ba8767230a0bfc00184571e4501ce189800307ba0bfc1b280cd066601cc03688fb11f20de4393971b09dd0de606688e506f2178a1eec019019a00940a08767000601c403682b904920f7411192b687bb000c06688fb11c6420c1ee4313819a0c4ca2443dd91aa2392189c767270e21540018223019a01bc0128019256e048c0a0859907ba15ac00292a112be3ef445888b9131e216c3e985bb0b3e0c4a3b3c7670b164c723b3c91b00de1f54038800305fe006401280cd0ece04ec43a92b708ae0f444d089432cfa258a43ac7d5123603343b3800310ea235694b85e3aaf2000c038806f271a104c17f8365019a01cca9b85e290eb23c4392887511c91f5606687d511d521d6471836f11b6408a3eac91b00060f943b38905122659f4480476780060fc4a8b80cd004a006409e457788d6563a066c9b90b2a1f5400183f30aee0bfc038806d00521d9c1b282b904e6126406680bb00e601b4484854b1ba921ae1f988618f1e08a423147d580061f542ca88750f1e1d9c11492f90bca46142d6886b08262182435c875000608a4a124861800a44e23eac2ff0006033405d85952bcd0bfe17f800300e201b41fe82ba85ff01c403682bb1372000c1f2806d00e20adc3ea858b1f52218400c886b004a050412480030176235ca9d904f05fe36f438188d491af1d44458881711b60e5448048d58faa162c7d48751116221ec430886b049201cc0388dbd0e0a1c6c3238963210625448da895490eb0ff4001486190d6218224fc78d093d21ae001807100da0fc415d486193721f54001886110d60f9449c87270ea222bc43183fd11c6000c3c787270b1625242a7814f120254042b9486190c2000c43583fd07ca009400c8141000624144b48223255121ae038806d057521864dc807100da42021eed57907b91f569c387d510ab000c00283fd07ca0fc4a24895f127a59f44c6898f2a0a4c723eac0030d224c723b3c00300de01b411481a68d231e3c83645e391f623e447e936311e90f76001807100de0f747d38860841b052c0f49220841719e433640b3841a02cc105459f82963b6c0ee81788627000c037806d004a00641898e912ca2384a189c517062515de001806f00da086c4e4437980060f7494b40cb829e0dbc9df40c98a1a5c02013c16f000a2634039806f004a00640a093292e3204a42ed89a6801b1a1484840038aee243448f8989004e032c06480190006162c006820102e205d469683791382167c1ef837d2552538c0dc84452c12073c2df90d5261a169a2cfc989004a00640a092a886f3009c001814f06f2237c2a78767123e162c2f188b110b6000c00681710ad2121c0ba898900e601b40128019028237146e485d709dd0de61ef8962801b000c2cf8149029e237c39280270ece25e448f858b0bc622ec41c88b90fa622c442d88af001a00142a787d502e604a442a869110ea08dc31f87f106f201cc037806d114e1894313886a90eb1d9c48f858b12f2237c8b485e290d750d443a485592f2237c3b3891f0b16178c45d8839089a25e400288df001a1d9c48f858b0bc622bc458885b11721f4c45d88390b3e000c0a787d50252104c4a58989004e237c3a584031e5624323eac7250faa05fa2cfc76711be25e448f858b0bc622c440b890d0b3e2524094839122f627041b6841329c51f568b6854f063208dc2b4828908a201043ded0490f565672348c9c507be25b22f1c7511f821c8c4e2459f801a000c46f802712f20f7cb8e8966835b142c256400d800601cc038800d0bc2175c97d81751e1a178c789400d8006003448f858b11be1d9c002897900e601c403681ad02e2080c0ba8df90b3e15bc4e295850625167e0368071000606b40ba802702e237f46968979040a0804006890d019a02ec0148dff0bb21d843488dfb0a0213fc33c859f24bd1a46038807300da37e4002853910aa213c9654611867237ba0d6c003001a243446f87671312009c002897900e200940d685e30c2205cc3de8f111cd23c4c6b580e5117a17643b08f07007e3dec3d587b5107e216429d87d51e1e569c0a686908fab033406580bb00e200a496685011e2e5a3c36a8f088d23024caf590a10e460ce434891e88f7b01c42ed8f591cfa0724722803b21ad1846038806d1bc2176c6ff45e38006003448f858b11be1d9c00281e70ade271439187511162216c189812302522524847824904e63f2c4e143138b6621bc83290fb095a15442b441ad80e601c40368df91e1a05cc2ed8e7b1eaa070c0e481e71dfa390c0858063ab821eac3eb81ac801b01cc038806d001a018c285850d1bf23d540ba85db1e19018e039807100da37f47a981750a2e3c442ed8f58801b01cc03885e10bae00340ba8f0d0a2e3c4a006c07300e201b46ff85171bf1000e038806f1d86237c48f87670006) (q (ReplayFast.packedGroup 6 0x9c47f8951715a3044c09e495d905a23d44ae8aca92c32b3c63c495d84460fc4348836318f206e492f482d92ba2b444b38fdb1f4e22bc7e188b70f4622c4447887b05b631ec47a8447105a25845f58c7e92c322dc3d186790f1e21745f3896097d71c843439339245a5a848d586d90dae1434118842101d6261c6f94be7859e566492986830db23f14199841320c21034232805925d9258616787090e0a1024b829161084e1b3a4aecfdb18f61c8447a896112ba325c91e8f6692c323d47ed82230f1e2ddc63f895d920619e4167885d277a1c2438284092e0a27aa416cbeb12ba25845f386d91f8a13cc36b830f01d620b261ac68110b92cb61fe8fc095ab0df41f891ae959f54142cc4abd8826234a4c8c6832a3d23d647a8abd17c623d44c88ad1202a22ec41c84191f8a1a0c34686872a260cf45458acd2b322b3a4c8cad511eb40f463d8fdb17c6259c4c881b90e4e4054458888f191230dc5c593cf165a415420988f5081a13c415f82cf22a230d282ad015115e3f0c7e2932d23561a0c6199599186932264578fc31162223c40b81b9288e4c442d6918125fe4c0438a82bf09e2538c8d4915103de3bd4b4e8123000640345d649919862405445788211f861c9c20c93772622146c6448b9f13224b5484187a1110a512c843834103b24b4281ecc7b12ce511c1be8c79037240f281fc37d04ee46240da8968a07b234c80e91a903fa235c0c0501d83720df446985e303fa46a25f3c6830d1a1a1c5f3959917d13f761c08fdca01f1a9c8c64073845201ca7ffc4f122653f7610e81d30d9241ac85f90df26891ea63d488149fb7259c6424fc78f1e088c2324fc18f1e48fa56ac96715a93ea6b1e81d29f4f1d3c80a872717dd3e6619e95129eb31aec35e80d49eab00fc6f34f538d764a1c292913e92bf257c89f43dd8efe0f727a8d5f90eed3d0639e8eb888bf117c89b4f2786960d6406a4f1783da05aa789c0c101a208b2788c1d300b60bf21a6c1b106993c3e3a094b69e1b18e433940cb8e66032a784c29125253c1e31e82b681ef03dc0444efd9fae4a2c0e94ef99c72266c85880d49273030c06789389deb07d4a1943698f06172c1b495511ab53bc6b5483a486d30da43c1898d1ab653c2777d42d1ba70d8c6e94ee19dc205162df81449dc310ac7ab83f127fe50921f7d2690b960fba056c0f101593b6e12491b48007000ca3c4ed780064bd2765c00326553b260018fc69d8b000cb894ec380065c3a75cc00320793abe00194ca84c3000c130427b800609ea756c0032de10f0e00183c29d53000cb794ea580064b9a73ec0032d2d39ee0018ec49cd3000c85a4e6380065a0a72fc00328a130060018c009c93000cb494479800611e2722c0031c91390e001937a9c73000c8b948438006210a71ac00329cd38be00196a69c27000ca7246ab80061aaa6ffc00320ad37f600191d49bf7000ca88407d800601f26fcc003225137d600191209bc3000cb264ddd800652ca6ecc00322f1375e001934e9ba7000c85b4dd1800657fa6e7c00328890d36001834c886b000c21a4dcd800655526e4c00320a9371600195c69ab7000c8b74d2f8006403a696c0032909083e001820e9677000ca5f4af1800648e24f5c00322050fbe00183ee939f000ca7649cb800652721f1c00307c527260019442938f000ca7449c58006533a4e1c003284d2706001942e937f000c92c49b9800647624d3c00323dd268600191fc869f000c1a7499f800645324cdc00322cd26660019170932b000c85c43bd80060ef24c9c0032201263e00190ba931b000c7ff498980063f72134c00304d1035600180d48a7b000c29e4037800600da1eec6a9059e0f72443c88f110d0f761ee877492fb1b24b48818092f310ec88949738c0a52324b7c7d90b7e235a4b6c37d07ee46ba4b4c63922c1259e5658c7910ab16fc8aa81b92a1e4c0442a92fc92c716fcaec93ab0b4d257e7f0864a92931aa44a44955a2ea1b424a8c71d234d252e35485bf12931b4433190c90e1a564420395d892873a94733493d8782575249cc00301a257a48b94927a6fe553a48fc741123d248e3bf921a923f000c21896d8920b0fc41ab826b1209246e001877f2cc2454c9b749138cfa4652486c0f1039d0f7688583dd2b210bfe17f86e900061d040ef90bb0ee924262e28900920b492c15e8fe908cd2406001873d0f024dc47738e1f0d060cc49b6917291fb16b481b48fb8bd240ea47cc2cf27de59ea47ad597204923c638a902491d7548c078836a91cf0fdc7f348e58246423a46bc0030372235c8c0813928f1238e139908e91bf53cc64748db80065c3cada803691af423c1be81b92d36462484d46638b7e1c4438585a30cc61b4246ac65f0ef521d698093bb0cc24bfa31cc0030c7121562ae91450da11f56097859e8ecf1ae4acc46d18b7e474a2f1c27700dd167e001951a88bf000c13194cf0c0a5c4a1eec6052b790de6051906086270afcb4242ff8cea567a0a2d4170e061c343c1842b2d3e1dec36892b2819b166439f81452a2a45da05dc6b9233901ce1fe845e80e319e43b0406f80064bfc8c082cb2e1d011e0f581c3045900a6071903e804f15bc0234025800604e4a5a40198222059a002d08b02cd000e0018029000a0fd400c8789073e1c3c3ac400580521634014800307fe001401485930b2e) (ReplayFast.packedGroup 6 0x3e646314a15942a30840c08aba942b1c9c3a688b110f628540c0926716112856393874d117620e45b68a1515f92af614790de924322ec41c88b70f460cf492390908b3f0df438e90f92d4a09c4847428f92421d1414b94cd07be2af42cf8aed010e0e8c0ad828f0fb200da576c37b0e8a0f7c14b83d307ae07e40b3459f86f61d141ef829707a60f5ca66816119b257cc063859e957b24841bd874507be0a5c21d83d2924333b4a1a89210b16302c55e818118422f74592946718352af655e818116da2da49af8b34957b2af40c0874d1a2e318c45d833d2d992af60c0874d117620e450a8a21a66a4d7c2099248942b31a419e8abd19f1248667684cf0c4641f4a1a858b18161d3c50a892115120cf455d9483156928565608ac517d62b22490c74f117620e44908a152a264d7c19e8a2092431d3c45d8839115e218c45b87a31ff62484a89935f067a2a42490cafd16122a544908aed1ece4b3c848814f0912080c34590671c0d50d638e868121a941f61be87d907ee1f547f380350066008430084b720fa4bd61be8fe71fe21f6438e873d1d8a19040e086c5087e4bd2a19c43f2a4e5a7a94dc687212141c65588adf157e4d7c5724dc5a0e213ba4e5c3f71396371283ed2f925360a5483e41958e221c3429984e3032a1b5a08ac1b92552526c018811527e14eae14893aaa05312ec3a19029191150c65388a4128ee29da84cc3fd043642629c3c73d270d50be09196b6a84f3b9c2df930aa8172eb45ca9477179d4ffe4e38a58a7f73b9c4b14abd957a112a6e2cdc50062167a94ac37525294fbe0dc91a8a79b344c68692e91a354f064fb915b13d94efe1f8869106ae33b298ad315175926fe389837f070226fca4351bf80b20be617c91bea77715a42a78ca6a767139c81b518f82d657540f684628fab0fdc3ea9516826f09c409b918ea7570b2c12353a78252281a9c3c6c50c850f8613a83e0a2cb444c8b28fe4980f1c943938c06a6f71a1c688536f917620e42258abea6c329dc519841914813c261658f08a69f13b415d533b8a461b32259c71d23150ad615a8fb70605042e08584b2a28f59e48a345ab837a16aa4e0c1bd1382169c38a9526938306f42d441bb806600746e789c1058e06ec06a532baa4e46a2994c4031d6d0da63b98368980b1c8c602532589da1bb298fcabf27662ac298ec38b04e64fc4089908ea61f06fca574121871604828b1c37d238908f61b282bd057608f4197832d22c54c365fa93b318814bee986827104c64bea2e7c5cf0aae06dc9fd530d873e0e9c09c89caa5fb00941d252fb804a272c1d052f986fa3f9c97a940b1fe14bd61be8fe722ba1022976c32328dd3bc61bf8ef09e0f3c1c27752e98d2e4c12602c7250e4e30128a3c67d06b64c9413792e906121dfc8a352e98cfa5b9a8fec70b23f94b9e9e68b9ca59b16fc96652e1a9f21792966c4051c3d4b2e139955ca56f100c94582bca5631c843b452a5a8aa423c1be9375026a4a8e6448598a54304fc716529f82464aa294ec81510423fd294dd30f1fe207d4a6452978cf61c6c970529388324cca943c54f2cfd3f761fb871d291604d47ee955ca4f33f241f893af17cd49667de88bb10724c1428d93852a260774b4049c78e4e271a929c3fd06ae3f02925c78b0dd5492656088d318ad48fe05f8295048948e601183f70e3a0df47f3951704c609c40978843191148de5599221aa0a30324e3c36f246d08961f9842913d608944e3521b8d62130c32252138e2e047421d83d4a40f54741ea51fd8e2216fc93c86d0a3f303041b5511b8156073a266c4cd22361dd28f7c2190279016602c805d03a511ce2fb929908e6501a35bc2bd077e0ada220c4410d6e55c28f5c5c50bc947662099184a3ab09cca5e51d386ae1a428cec27504ca00da8cad3070b5a568a8c6d1df2a5e18728bcc5c10bc945de089840aa2eb0fac2cc5173804a5bb28a4c71b0bf2156a8a3d149228d45c616c831f263d451e8a380f12a510a6e3a286b30536190a578d46b0a0509a613485fb15e11826304821888871d0422185cb0ef145be65c91c5197545b6341957085ff1dfc01186750d520bfa8b5c35b135d42e685c8f2a8b573b0c2d55169884a53728b3c1291795173e2ab85cea2c71e34b4686eaa2a74e0c09f9469036652628a6c7110b45151e29f854701a9450e22080d4a27f10dc21c80d4a273590c31a5129aa3a3d5a0b3c37b0782059c08883a0a24303542a49344841f083c09981a6a2170184a2951038a06168a880c5d50bc9437e3a58598a1a3060466050c986b642ca85dc80f068942e68b192a8a16f489c297907aa16b0e0c2129361276d42c61138df8a1170f6ca8e9290a1131e042df93a2a10f10942314e138e8a0a5c1f5815b0e3a0e8c709415b870e056a840cf2b0b5a5622836d3a92935417ea8e83daa0af10ec7955055a74e168a81ec4131e55407e36286c301a93fb6042901e9f4f10941f2936688bf1d0421d845f2da10a3e147826305710e8e13883a2992f0fc4a8b837d1fda098c1388ad50e3a390c6448e351c5e17fc0978be69913390c9e049618f1e08a45bb495d857e581a416c5591c6916164ae8fdb105a31ec47a858515364f3c5454585844631e44b081b92d3a073c2c2904f01e21a4261bc22b29ed2fae4578fc31162223cb50948f23552f9e1be8fed07e2)))) (q (q (ReplayFast.packedGroup 6 0x310c5988a3b029e2f643a688b711161a646208abf17b23d9c8f9804d0e9a22e43e98c4f02d205ac0c2811b023a06ba627cef721ae159c0bd4b3196623b7451d814f18792cc60b5953f03da4d12208c74b0806367ca99874b08063f742088b31189e40845c74fdd945229048108a188823053c76e81692396575408d8f9908213b6e13c919104f5398e76d8e629e43053cb6b817b0406081485046998bde1a64255862a8d3717bc34d8f209cc7398c5074fab8e9a22e43e988af10c6053cb6b857502f608142358c969f470c0c1848fb72bb53e660b4816b0062033c16c4f3b8a6608043c085e4951f1e8c445868500da42445474f09a38e179277ec5ef22b21a146f782bf0c5a0ccc18082812bb5398e47296d68fab0df43ea41bb805606ea72ac78123d538d69318fdc8b0b1d2c2c24e298fb240fa037d24500dd235e92288d68bc749142f14e138f165c0a6f0c0eb2cd9373e267962a92c31c3c4b04cf986465c22221c03328d10f2e3c0844282db0f2c0b64cd980ce5b223e0c06b0f811e5e0878796992f01948eb4c8986f6599a626c0951bc130ae39995f4980f01048a04bdd8132398a5b9c3332d591fde18687f696db077488b4b258cf259220bfc31b26050536a168dce80db1cbc03640639e461d4c45c87d3024607240e18c4d02fe39547808149029a018a584c35b0cfa48b443f82490d064c9415e4ab784923bf455b937905792ade10081d3039a4a2ca8a8e151eaa3b72553c1170e96100c09f8e93154e237455b83ef18161d34458887b0e96100c09f8e93161249c4a2e8a9d2b9a2ac255bc1170e96100c09f8e93154e1d4c592967913fe1ac455f8ab715c12c963a58403027e3a4c9388753116221ec584d2650e96100c56ac13f0ace3a4a55bc73d0f0224824d5cbcb170a2f249af8b928d873dfc7c284d11f1106565d78b8d16fe4d7c5d9415babae555c0b4411782b625b40ad826b211e3f9c1be87d9022e38bc55b93ab004a1b0c86481948d8712dc3ec8e2f06fa1c7439e94f50c8e190423b82950d8637142a280d4832b056cb3c826b211e1f6408b837d1c5e4eac0128ab70e3a4dd409889ab1fce2b544eb901d18161d3c45b87a3196606542438cad1ece32c20cace2f03292bf6242870d0c8d1e761488246832b12dc3ce84850e1a06546e2479da0a21e74294907709dd2ade0ad826b211e1c743ec837d022e4dd40988e2f21be26ae6448f091c69045e0ad826b211e0df4b3c871d156e26ac33e835b0612015c86693ad027a045c15b49ab956e056c135908f15aa0df43ec89d70e3a1ac439e96790f023b9ca19941d0a7a03541ac8085056e045c09e805f00ae13bc08094d121b5045e08b90c113552ade0ad8ad506fa275cb3c874b15fa0d6c55b4afd82b609ac8478ad506fa275cb3c8afd0cfa0c249458057275a0adc09e86ed022e44e257ec37d0e962ade2c290df156e2ac45b98ade95db2a948dd4abb9f463eac2698e28956b3e3c70c84d31f1926ae31d84ee92c31c5496695d88de311dc3784225933607320adc15b04e6239c0ad82730bee521c38e874b0fb2423c02f82251fe64a9409e422582b609cca2e822506fa40ac84787d925c647543ae85f7290e124435880250522091c16889611e7619124b0d54b26765b3c8d481c30bc91ac68388ae0851f55244d542258e7a056c13985f7290e1c74112837d211e11dcaac42258e7a056c13985f7290e1c741f084910fb20df484790290e2e086409e94270ac1056e112815b12c108961478ab507ee2aec3ec813706ca3f249ed89cb006a0df4a8b8225084e4fc435896010dda3b0c27b89950b452aee55a83f7051e1f641be87d51fce522c01a8033004218047f8907d15764be406786b3052a07049e58ec30b4616b45728abf0fea2ac255dc601004200cc01a837d0e3a1cf418a92f4956b0a3c93c828f0e3a1d2c3ec83ef156a5ad455d4aeb97ea32840a78a5695772aec986897d263d2aee8688ae4956b0a3c3ec83ef06fa1c742c58a11202a22c443d8ab5156e25f49338ade956f2b6ca5d8cac956b2b2ca5d8c7894232b94a5d8cb6851f2ad45089263051e2b8255aca11051e2ad4a448ae0956b28441fb828f0e962ad4603837d1fce522c124907d15f64c8c2c24ab5a47228464b0828f0c4650d455d8a11277e2f9a508cc2b0e9a22c444793c1117620e445788211422060468d8d13183a31945398ce1260a4e1420c9513029e1a74a6d820520164a541d84a1198561d34457886310422bec6238aeb14222c1455b8b0d156a053c98293850832381c1d8869d0d3e536c102800e957b17ac7b385630f3d2aeea1a828f157654140c08cf4957730ac3a58afb0b16161455ad1ed16092886300948c851f50d4147874506f60a5c1ef83d3082628849318ae5266a2b7a0adc3df1fce1f641ef901904c60dec3a2829702b60e8c931871d1c26210c76493f0944325841474a15a196155c71a496186f61d141ef829707a60f5c0fc87d91fce059c0b0c37b0e8a0f7c14b83d70e3a0584a6089c4851f50d41478a1514422ad4a44896115bd2ad61be948b20e1288660583f706fa3f9ca4582490e9a22c443d8b09245a2bf250acabd051f0a3c3a58585286a1f6464b8a15202a22c443d8a21246e06049338ab49443405445d88390e4228840c08beb15223e645624a21a02a22ec41c8a2116d2) (ReplayFast.packedGroup 6 0x6046858d1316d24b549678fb91e76345a0d4c233022e3014007874d115e218c0a78e070a9e15cc28b85ad099e22e43e981a915bd0b066318181158909e65268a7914e2122c141423b801e32940078a5b001e08cc08b8c050e9a153c4578863029e15cc2d68adf0bc632c2119c00f17f2003c3a988b1175a205ca588a5a841b0ccc15f9646839706045f241af8a9e1c9c1f041ab84f219fc30d8713039505261b7900d27fe15949b5411b940a2a6a007c74b001e1662031d3d1133d003e031800f1561018e08d81af00c6045c0078149180a1d3445b87a317f62c840068bf68293018c08d81af022e003c2678edb180a1d3445b87a3111622c41c681490a9e25945fd926b17ea2fdc30891592d12229c7b38489091a1a6411d90d70ace28c445d883911721f4c7fd8cd902f50526602874d116e1e8c44588b10582300a08dc00f1562003c03190c9041a046a031c00f17e2003c558800f14621d2c201800f099e05241338b7f02523a4c5f98063040204520a4c00f0a9e1c943a584030ffa3b74033814915d61d4c458888f23e617ac7b3915b0912123445382330f322fcc3ee81b903563c02133d67904de559433f826728fa0ad4093c3210539046e0c08bf4801f003c529800f15ae06bc007811b022e049c267837504e63ef4458885b0fb24dd484781230262397c24393bb0ad24d7c2a68cab2a1e327a1bac38d1f7a22dc3d1888b11621c9c65082c1911e47cc2f58f67091a329c651800d22b21a1492d82310c56569c147c2590fda211213ec7d9263a34ba093c11b001e2b5c093820d8cf609cc2088f3509261c441478b3a824f003c08b8ca10e4e47cc1248fbd116222bc7e1888f1946268c1be8181238a19f41ad8cab27d247dc18494f50146035208dc00f1f7a22c440b94b11749003e0d7811b022e003c0938a070a9e3ef4458885b041a09cc13e836d137e4dac47b427d8a9e0e9413e8123026215a424388ef1cbd083652c838d1f7a22dc3d1936b06da0ddc1ba820d14e600348ac8def143e0afc199826b249a5204207420d9f7a22c4447872723e63d9c8ad8489091a060416d825911d21e6a093ca070e3a54cc52b871d12f9003e08d8117035e3ef44578863099e053c2a78e0710ae0b0409389b31602003c1bb83750952083457b812311c50b0642b81af1f7a22bc431814f1c0e153c08d8117099e049c4d982c104e63314007836d06ee0dd41d2812304190b060d78117136612a47de88af10c6053c703854f198a4d7c007837d1a220ddc1ba94f5041a05ac0918edd211e023c1558b67067a3b3a093c8570a9e046c0d784cf05824dac093836d06ee0dd413983a5024626dc106c54f029e3ef445c87d31162216c393856902f601047d5400f8e4e053c7de88af10c615cc28b8821116e1e8c458900b114e0edc10684150be617d445f800f06821b62254c54f1f7a22c439385eb1ece1234453856706ee0dd47d541278e4e053c0d78fbd115e218c2a785731c0e145c0358117116e222c458888f0d360b049b584a927820ddc1ba88e5279a1d8c0938203040a1f1c0bec8730b6d049e0a78fbd11721f4c39396d702fa049c40648e58e4e053c7de88af10c6153c2b98e070a2e22e43e98f67091a159c79048578e4e053c7de88af10c6153c2b985ad1c0e145c45c87d3099e06a442b867b12222b649d48d2e90af133c7de88b90fa6046c393814f115e218c2a785731c0e145c2d681a9022e2b74393814f035e3ef445788630a9e15cc2d68e070a2e046c45c87d3099e4dac1bb83750352133c56d854f1f7a22c4447872723e63d9c8ad848d049223947d541a98da61d2cb5a878b035120364ac8c968353053c2f2820104265b5c0be816b007a3bdcab99110823706bc3a584030a9e06a4406811b154e29749af8a55284e298208dcfbd116e222c516811b1dba215c39385ef0d0a4dac1d5862c945b29ec517836f26d520360d4874b080606bc0a7880d154e1ff476e480d9f7a22c440b94b1099e2ebc1608baa83531d2c2018d9f2d6a43247c481a9101a17aca998a5690af4ffc516480d8a9e4b9451541a99f7a22e43e988af10c6053c7038edd2ae601ac2858169239657547cc81031e023ddc0d48f628ffb05ac8e595d703da0732160c14f1f7a22e43e988b70f46222c39385ef0d361a6400691590d0a37bcb44862d068201a41428df30582080c3fe96d702fa1ebc01e8f7a882319ec7e741af8e9606bc2cc43e18bde4dac253862f0756381a0d7c1af17ad096e139867b039709f459d41af835e045c40681af154e1d2c08b840304b60f84b3c81cb1dba053c51d41cb82d6472caeb80bd03da072a12dc25b14524a1c520425b8e96100c0a7811b1db906be2678bd90e9a22dc3d1888b1162223c0d7825b18a2314c2f7868524b637bcb44862b0a12569c075906510ae14e212dc411035e2f6451e8c43147617bc139860b071a2f643a688b70f46222c0a78c470d0a37bc12d862d06663cf475e8281030a0adc2758ae6947b310c3a688af10c6290c0a78c4722b20afc3fd854f0ae62b042d692ff18ad10463a5840302363b74208880d947a271c5c74411829e104208dc1692396575408d840a84b717bc34d91590d0a37bcb4482312e0e03ac1a1880d04b5290e52287fb14811046514854f06de4dac52141afa19210440d7867b096506be2a184cf187a)) (q (ReplayFast.packedGroup 6 0x1c6c45d8839115e3f0c16d867f2e224354b3c82b526be542215ac4a919a506be393874f115e218c45b888b174a2e740d78baa84cf099c54e83b715b5099e1338ba904ce003c2ca872723da2e72133c7270e9e22c440b900d02460edc007821d255232b20a8c41702a20ed2017c27304ce1654a2d801b005e125a11dc23b157d09f62df937084cf11e413987131e6908ee00782672596003c10e827d0e4e1d3c091823a84fb4aa461f4267801e1654393874d116221ec6209267185d08ee4588817201a2e32118c6330b11080e20b87de8397110c0dc949a835716fc48041a98d0e0c9a0cac1b51dea3aa20a4c70d1c3d003e0a48bf902922ac40a4800f0352045c0ca81ab039609cc15a8b9b116222dc457888f0f463f0ca8282c11646304c1019090839705240d5823b001d06ae0ca800f0352045c0a4826b03560ad45cd943f2a0a304c6068beb182d065600781a9032a0524106823a8353052400781a9039608c43a988b711761e8c41c950504ce304c591929b182d099e94685c5064224045fd423b83024882118d50517b5080e6098685181d072ea9a800f029206a43a988b110f6162c0e59267244106a63a5840302921d4c45b888b0352080c38d826f0cfe59e413390d51f460ccc5fd943f1dfa520c6124203801e05240d492210ea622c443d858b24ce16120d4c753116221ec3a581a92192080c124922d17e90526118814915bd08c60a4800f2a0a32c2106c2731e6a17ec33d93eb1f9e09f4aac908e832b1c7436441498e4e003c0a48375022e08c43a688b70f46065425d83e104764d7c581800d152906561188375022e05240ca867f09760a3c11d935f160645641068dee8b033ffc9b244bb82922afa1f0cfe522ca148c7898e5486eb05243a58403027e3a4c9d38a9c84f30a3c3584149832a1c9c00782310e9a22dc3d182790292045c1ba83e109764d7ca828b65001a33fa25dc00f046209e40a4811707c2541468392e919f50dd6393874d117620e44578fc30cfe488c147837526be0df4508437585b60dd4254d311260a4ba49c295130d3a1a7c0ee89b313e25a021bad01d1a0d052613c872704621d3445d88391162205c0ca800f0e96100c0a483e106ea12ec9af858b095254145e344bb8e96100c393874d117620e44588817001e162c2549505178512a6984900d0492048c55b945e8823421444243758e4e1d344578fc3116e1e8c458881706ea4d7c208940b001a2c72208c36f201a52c42b2936b14fd0dd61ba900d2962159451643e184f21c9c118874d116e1e8c00791131fca104c34185cd24f6080472a85330dae32ca190d1131fca4594209852326fe39520a4c74b080609e439382310e9a22bc7e188b7111622c440b819504de59e4133828f02921c9c1908375a62a4ddc5ea43219dfa502a13cc72704621d344578fc31162223c0ca800f04f2045c13982b505830df4a828c59238a317a15ad1131fca45942918e5505e23f9a0d5c27303550a3e33f871b21a909e600787270e9a22c440b9505172252c451f4231aa6a06520d4c26f2cf206ac0d44195832a2b6c0ca8727001e47b42c58aca832b0654393800f04f2045c11882b50e9a22c4457888f1f860a3c630916318d10ad60ca818084f30654393800f0ad61d3445888af1176205c7e1883904f206041ba82b526224c1434e869f270a544ca6d80e70b66204c4d689b1016d0ad65e594b114ed09e60ca800f046306041904195856a06541188117051e09e4118826b022e003c39f82c112ce3f948b280c10a4614b4847859f2ac2375213cc231022e065415a8279051f33049748cb884f3248c118c1951f7a22c440b823124e240345514231832a3ef44578fc31162205c0078279197a0c8411842798e96100c6cf86c8846326aca589430832b0ad40078195022e06541db87271ece47cc8f685eb1f7a22dc16d856b07c208c41ad867d04f221fc64286972dfd08c61188cc926be3312118cfbd116e1e8c445872725d2334c026868522b25a243158231051e59ca0cac74b08060edc39391ed1f7a22c443d88b707c22e745848194876f3ef44578727076d0f8639391ed0b16259a15ac2b518810dd652094b117250ad615a81170e4e0dd48f68c2e86eb1c9c1ba827984f21d321bacc470ff6310a15ac7270e96100c3a688b110f6499415a8ad5001e1d0c393874d116221ec933874b080617ac5c68a3b185e0dbc09484bb114e3a4c2a68c3f27064094a3585ce856b003c1ba83e08353100c1ad867d056a06a21f0c7270e9a22bc54c83b786de2af21bac7270e9a22bc2f58b8d18864f8c2a68c3f204a17342788e7718950c862e68cac8583162c0074279916e09ac1ad85810cfa21fc7db8683264a0ada11dcb0d25d22c02119d5051959080e1ad867d256e0c220d4c35b0cfa3e8a007c1a9001e2fe20d4c00f194a003c11981a915be153c13987d9211e4dd4091813128da397a0d4c233022e003c11d8203035209e4602874d040622bc431814f1c0e0b040c08ade8583342c2538c8c8407337c0c08ae88353003c11d81a914e2060450741a9801e08cc08b8c050e9a22c443d88af0476153c26782c1117620e443188b70f46053c703857300d6145c0d4832115f22bfc48b8a911cc62c147fd82032dc23f4c7dc4321980a153c3a688af10c6053c2b985ad117620e47e188b70f46) (q (ReplayFast.packedGroup 6 0x56b42e6829f07ad042e1f883811f821e3c233822b06fe1f64053879904c609c422b83a11c86042a22bc0a707e20e043cc878f08ce08ac1bf8fc10e2a042e085824487030d941bfd5c50f1e0fc405387d908ae3f04233821711361a241d087150e1e0e041bf87db0f1e0fc405389c509821e6a344c4570fb2571402e83f11f821e3c23382171136029c1318e430f361d0c477445788ae0fc4a8b4457ab8a09cc24a80a70b1e0fc43ec95c510d6115c1a8827307360924053858d0b9a10a447288f70d1222e2435c05d10d604f40898f5691ef226434f47998fb20e7c3878715074e1e3c2338799208623be47787da8b8f57a42e385e491df1c7415e805d0736098c1fd86370575239eab18dd49137410caab81648dcb1b9481b85c70b86263243fce7102ee05d473348578af237523ddc7430bfe15e432347918cea1bca1fdd34d105a00da1fad1a7288104d67968e2102ea3bb2053c13507e2029c1fd8790877b591443f40a787e204d40538691055a50ac2cc416d83fa24e209ac0a7026a0fd41de95c902d90ef63488223074e46fca9d416d814e04e40988135092a0fd48c286910646240c111878902da1c743dd839b05f2073c0fa876105f61a0431c9241249e1c3420381930d3a0ef44d384f909091eee1fa8fe6826b029c3c781350b31097e02282e3119a1eec12f416dadd6029a09ac21b026a05b2422d57b1bb51e362ea9344826f57a409b4635a76e10941e8d51d07a112fe28484f483273f84473410b9f92085c1b2961b04c61c74196837d07c6525431a86ec814f1c741f880a702160e7c1d3870f0e2601440cd91ee8217029c08588570b31042e42280a7814e0fc415e8263014e042c1f884bf0b31029e1f8810b06a2029cad68ef103260a7415c4193a95a1662053c10b014e16620adc585149d029e13883f10216490438783a1027a044c05384571ead029e08583f124821c3c1d08271027a044ca568033099209cc24a80a702b6111c56581930d13385496d92de8327385447b868882170fc47f381930e3a042c3c691a682170fc40858fc0897f1e241f494ad0f3504de2a585231bfe031c786410b84e6165c1a8829f06c6098c09b816f03264cbc3c7886b02da1254097818711de1f644e588e50f1e111c25f810b1e123752085c0a70a9657dc2eb95e90a4613e455d88db2d32226c47b8e011c46376c7128e2b1bbe18a408548f789a63cc478290f71cb112fe47b8dd5097e27aa47bc54b2bd22264291864491df0fc484348e7a3ea19ca472c5851905238e9fb866c917f24f489448b99416284c5008727264517ce2cf8fd127ee18147f1459f8cda19bc04d8638832717cc0c9859f1f920fc443fcfe9074d064e0c985f30b3e0abcb22917e8b3f064c2f9859907ea493c1f4823c87e70bcc20741938be60fcc43f819307e61e342cf951691373cb47818e5721ee388243fc5f310fe065c7e4487f8f1a08a40b6c3f302da118a0c9c3a7032645fa3ccc39f06fe1e62439c0d901c238ea013c2df004d215e1f88791a4821c3c34e8053073d0fee1f9924103361c3c1fd45f38be61d2c3c885988ff700cc010813c8f231fec1f98791108b0fcc1568fc08ff70fcc2f987fb073e447c1bf8117057a0ae41a8829c901b1c743ec837d1d891fee139826b19d91fb63408dbc82b7056c1bd85cc82db0e840b681a68fbb00f401d8e2c8f370aeca4a84608f3355f4230479183360e9a358ce091c551a7e7c48e1509ae3dfa34ec78f186d1a2e343889a8d13394496f8f1b21ee3bfa2e7cf830b9e4b5c70846119c2a3e2426a8f848beb471c8fa91f08be74fd43c7890517cd178e44c85e48b9f4afc2688e0c8b9b0e7c1d0805d1fa9167e0c9921c8977030426544a980be1264019813c88f31cdc1fc875887c34f9c3a7437583724094b778ec3064f266cb4e402f8e821b42007c00f005e2fe2007c00f0b1e0c9a1a7c24905d10c9e0178ab1064e00bc0078bd717e6110c1a7953517f62c8419e94831bde2ffca138bf6869f1c6c33f86c9242e4354605874f116e222c5f88bfb1a5e59e45f1806d17ed0c9e193802f17e90c9e007858f005e003c5f8872523da16545f1432184922dc2017c327005e003c56f813506410c9e0178bad06de1c9c8118123001e2b7c190c21d255232c2160c78112c21cf4773941d0ba2035215ac1b9090509e604c8095060d08ee33e8099012a4a24182402f805e163c00741af86fa52ea0d5d105069e586406a402f805e09e40d7872704761d3c45b800f0d622b843c0859515962a3c56e82c1151900be15a802f03550b0639e8920856b06bc0d58727001e2b6c8f9824911cd09e60d5896d001d00be017800e835f06ac007821d026a07348e581d3035e42fc1fb81a684cf09cc4734203a2b60d548a883170f2106566968195006d06be0079615035706ac54e81ab04ce08ec007816f035e2b8413c8203151906be11d9083049206ac133945d1e6a2b7456c92e923fa2b920d5c2670e4e08ec3a788b70f46003c15a9535175e4d7c2ca8ba71766251c0d581ae856b003c10e82670e4e08ec3a788b1102e05bc1b7900d024654d415a82c126be080c2b2936b16a62d34a138b4884071c9c3a788af10420dbcaee88bb107222dc3d188b1100a464c9679091067a3ee4074868b0d12080c3d042c1a55232ca15ac7270e9e22c440b900d0246) (ReplayFast.packedGroup 6 0x23de38e87bb8f7616621d0c3a11a3121fe67488ef0a95211643f88451b95215eb4c91a88fb747d4afb86e88f1b015404440c99c363e4c0648f948b3f1fec24e415b8c0e056a217d52306d5099e0078af282b718e421780990b3d014e085871d04ce056cb48837d1fce1b247f892f9275e06c40dc80d300a6150c2c5878c80a70df47f38353017e098c71a80530fb50ef69228ec30b49056e133837d235e3f9c1de810b02b6164c007826308f33afc65a43bd86fa1c7413387d925f6056c2c98479077a1d2423b927d062a042c7f382632d86545c8038271236246bc42b840b081206c416a853d081606c425e84ef010a0ab406a85071eee5bf47c3961d1e4644f47b4485799d223948278946890b32bc7e58cac877b162c0ad426991ee28e45428419148d056e23c837d1fce545c13391b1097a042c8038273049246bc1de800f25f202fc0298d271e4a09a40ad43bd86fa545c13391b1097a042c80387d925f62594242885713561e1c1de89ad19d223bc0b6854b2201215e24282672a2e04c47f382710fb218e41be91b1021609cc12484790b1a059442b805319d23dda42bcfe704e612541be82632d860aec9768856890b099ca8b81311fce09c43ec863925f6259423c837d2362042c13991af0826102416a89a313561e1c9be83bd0cc2125424244bba38e57dc2f244858eb23adc386836b097612124d5c37d04ce46c42cc49a386fa104c20482d504ce545c0988fe704e21f6431c84792362042c13982490e3a16340b2849510ae595c2bc86c290af46bc085871d1d6e0dac07f8856877b014c1de965725c111ee3c3875888f3099c08589a308f21f641be92fb235e46c423d92f9052a1aec4d586448d77034caf993c488f711e413387d925f61aec4e5415b950629d45128a4708f6056a4e5c96519691aee13387d925f6042c1be95171fce09c48d891af08f2268c4e586bb1356401c32282a32bae27c44d646bb93963f9c138837d04ce46c48d787d925f6545c23c89a302161c7435d847d0c651aeeaeb85990d761af44cd89f1081626b40d880851eb126b620581c7135927c667494c9209e4dca4e5c26706fa46c423c89a30b320df4209840905aa099c20581b11346302c3ec92fb12ca3f9c12495c3096e14f44e58645054613bc24386158e9a22c443d86151959272e3ec826706fa104c20581b108120b5429e95170386071c8d889a318161a0c7ac808502020ccc4e58751116e1e8c36c8a5c9397545caeb8268937f1914aa686b2935b382c78c8ed12bde393a4d5c4b70b3111e63c384789347099c38e87d906fa3f9ca8b92fb04e204c441649658372157427e85a892b348f465e494787ae23ee20381ce89f313e429848ef81a64e3a472d0e306624e3a435cf8f11de3e42332c0bf01821b3a217c6c70c72199432d80c5085d1fb685f81a103a51e6e3008afc8d670c941b5469f8a9e23ea260c72d0ed25b74464447b867a371a133c8e50b2a1acc1be871d0fb223943ea831508fa11eca8b826712da042c2cb819b0f3618ec15d84c129de0d4c97c44c1892a00cc43585d30982168c2eb869e8f37163c2cb87488d672394133896d0f361e2c2cb86b31fce092456d8add1f962b8a359cfe702161acc322829f052a1bac33a92f88f37239413384952a2e248c085879b0b2e21aa3cdc7d90faa00cc01a826712da0df4085871d033637546de95e90bae1fb2359c6a70d664be20b2c79b02c9248e1389204824f0af409382b89223003c7928d2318d64ddc6114905891632fa472c10b06fa3f9c13888e52a4e3f9c1389517027a24069d48ad891ef2a0c53e95fd14e923be2688f8c91cb0df4a8b88b995a246a244dccd119522ff45a88cd518920cf4b20486b91ea320a3f6c4c111b61a023edc2bb247e5b0a3cdc8f518722fb420c8c9c8f3310645584791801e2b8a372c0d323f11a2689285888ba7033c05e836a898307048d444bdaa2a4294205410b9dc2042a1f8c73f0d7e174a085c10b0b2a029a1d0cd1d0d0e34521cdcf590c890be67e28ae482170fc408580a706ca150c3c787912166550c5f3410b87e2545cae2827304d6098c38e87d90216009461a83f10d220d4411191850fb209c434e878f014e0be41d089eb039e14f427c84070bca12041eb410bab8a1f641cd827104d60fc434e878f014e04f4089810b055a118423381ef17ce103c21389eb0a7a029c27285db1d6a198432f853082170fc4ae282730fb20e6c1358be7014e09c409e8113081e0b54085853d21821a7420589eb09de12e4124845d88262b6c5708add20de2b9222bc35527f21942217c6050b3e3f8c367442d8cc2103a1ebc6050ce50e9e342937a874306c4085438188ba073a134ce151e4605d476e410b88523d5a053c10b014e0fc434e858f00a7014c0448051074d05962c28c9b192632748378c8e8217029c1f8810b02ca4614216842f0d22240cad7813106f656b438e885d04d21b9417d92fb0d3a37dc06a86050b861fb481b41658216029c1f891850d221e3c481871d0dca05b408583f10d22461419180a70b1e240c97d869d070200cc2ac80d5205605942e184bd25810e0608583f10d22461419180a70b1e240c97d869d0066156406a81650b8612f481b85891bfe1c2c24a92b886ff36e4768410b82160fc41bf878f084a11821bfc10b07e2029c2c7874706f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x282c68c8b6b183e347463392ad26ed08ce085816501920df408f805307ee423c0cad6a927e22b44040813d856e50841198408823f0a541208aec819326b4085805307f20594064811f0fb2423c13182712d6e0a8415785ff032a426c25b81b10c8e0e6c38f854509de121c65a908f0492185208fc10b06fa091c35e8aed0cbe283c123810b00a6032484782af0e3a0df413887d904c6059432f9583027a047c27790c115b21d842ec88da823f1c7425b8633023e271209ed1a92a4e04f2123c05307ee0324847871d0bfe0df413887d904c60fec45f82a102ca191425b89c502422b6209ec5ab15b103264d6805301920e640b2810b027a021415490bf09ca19143ec900726e63d6209ec165019204f41488247052a014c15283f902720e641ce810b0e3a1f640ea8965200e27c420581c7036214f408084ef1eb2035423b84750a621c7c2d68cb50ea222bc7e18cb717e64c4461f413d80a60fe4064813907320e740b2810b0e3a0adc1998233027a127423b84df0e3e191434194e3196a1d4445b87a30db232ca09ec0c900a605941cc839d027a13bc25b81d58fb207540124247896e47748838024827b042c15b89ab2c9e03fc25b9107048e0092064c05301920aa40b2808501020e641fb813d00563d7c1cd95271201091e2ff8291048e0b4ca5241d58bfe272a064c0c900be014c1fb859e819326b43ec805307320e740b2810b0e3a032427789ab1b7a0a5429e8ad9037b06f421689c081930594271805307320e7408583f90e3a032431d82b706662b8c0ea936f0ea508ce674847e8193042c06481d595ca1e6455f40c980a60fdc0b289ad0b160fe4250810b1136059426789ad0b1612dc11980c90eba014c1fb96f500725aa41ce810b0ea622bc45d882110722b945708abf15623f14349869524f6112c19e86d51f2217fc674842f056e0a0414a91dd088a07543589575076242840ba88e08193014c1fb96f5007226b41cc839d02161c743b082690816102479f8e191f223efc2d0865f01923ebc86b426999d211fc15b8295088a549c0f785e48467014c1cc839d02161c747ec863b056e174c42b416580a60fdc1fc810b074a059400786c71e4a0df4119908f1d4e0924157826b1fe209a44738e2a8467042c1d2805307f205941be83d7001e3c9436383f7073a04e480384bd1e923ccc77d8f551c564a2c15880891cba3dbc67480dd1f2d05961eb805307f20e941fb810b02ca0ac4157908f25160e6409c8fe92586022405c80c119d204e40988639092a211c508871d095221ac2cc82331cae3d1479680dd1ed508ce2458232895315e42654165892a0f5c254922f0216014c1fc83a502ca0fdc38e908f04c609c41cb81950c0a268c3dd85990bc23ea495c47bb8c0a15e4afb44a987ae014c1fc83a502160e7409c81310f76125425447bb8b0a26745088e29135e0b3c31c8679064a4fda254c3d7026204e4029839907f20e941fb871d095219e40ad87ba89530f5c1d281310272014c1cc839d07ee0fe4085871d0fb218e44d18947056e3edcb6184092c1200d447288ef03720ee21ebc05307f20e941fb810b07ae003c3638f2506fa12a4715928b05620abc1548e5d1ede423c7a48f5b097a014411796bb1df6022431f8ce91f2d12a608583a500a60fe41eb837d07ee003c5698f250d8e1c7443f8fa50952423c753824904d63fc413488e7aa2a05cc77d487f801e3c9436384d309ae3eb47d895f72a5a44921ebc05307ae21fc157908e90ff125443f416593aa059243fc05307f223d41eb805307f20e941fb810b11ce0df4af4887f23521024a8a85e1141e2114330859922662952473c71d06fa37548d289a30b3218148998583098e3c4c45cc84514a90f5e02983f702160e641eb8051011202f445c43d780a60e641fc83a507ee042c1eb88f51f6e28b4473887f0811064eb3b8192945b1fecb5484c711ef034c14e43d780a60e7415b83d700ae412a1ebc05307f20e941ce82b707320fdc08593b90e3a0f5c47ac58515a50f5e1eb88e71b7a03fc897968e87af0f5c06084c72a5a132a1ebd1a50d660dac069831f07ae131a2acc51f2bd90e9602983f707f2156415782a911ee0e948478051011202e4aa68e2f24ea16621d2d28b11ea074c1d2922f042608847ac92a691ef014c2ac82af02160fe41fb82a911ee1e4250acbfd1892106466a48f7a11e23d61cc88f69137226c52f45598ab209ac847805311ea156413583f902720e641fb871d0fb238bc9d592a28f7736f44d1455991ea15643dd810b001e014c1fc837d211e098c75f818119ed1eee2ac88f5026204e4029839902160fdc1fc871d0f75251e07f847f28de0daa3ddc00f0b32060450a8cf68ab31eec02983f911ea0fdc2cc81390e3a17fc1cc87430e2e15643ec89470522375a508c585193630e464e8bed16860cf49578c8b0b5a235a507c71d1b79282e6338c1f08323472502ca8702e636d24e5c2912d5d26b61be87d90bfe09ac4d79161059e0d645528f5891eb014c1fc8ae311ea042c00787bb80a60fdc1fc871d06fa423c15087ba93570adcb27864491eb014c1cc810b001e17fc1fc88f507ee1c7425489a31356104c20485991b7a1d0c2bc865f0c8126ae38e805307f20fdc08588f5001e17fc1cc84a9134616642bc887f1569268e6ea85790b31251e1cc83f707f2) (ReplayFast.packedGroup 6 0xdc38e927f226606ba0dfc11f049a0dec0de8fe7049204bcb3481be827b0d9c09e41bf99ca1d3445888af111e3f0c0df874d116221ec8f991b519850e661e8840a86971aac336411f823e04ba12dc48b15b50936097810b0e3a032400786a90efe19d46de86e882cf1f644b292fa825f09341bd81bd025e498c1cf825b0e8a0a5c9eb83d303f2059c3ec816084b709341bd81bd025e0e7c13182492dda04e4098926302161c743ec917306960e640c08ebf04b622dc3d18cf518ae2d6c9c09090873318e44b28eaf19ca1d344588cad10f646d4657434b8e825354a00843b12e6481a12dd015204e34420dfd16f198104be126837b037a04bc0df82970b9a4f5a0dfc1bf025e09341bd81bd1fce545c64482490226117420541bf837a093409796d1280206fc644412f849a0dec0de871d07461f647f395170faa098c097825b06961d149ce829726ce045c42183151d92000c209864b0d063f1457a43778a5e5aca1a5c24d074606f47f39517025e096c124858f19ca2b6c3a688b110f646d456e425b9fce1f641bd871d08bd09563469090849b0324085800f0e3a0df43ec81bd04aa4bec7f382692916098c138834b001e09346564255821603240de8fe704c6003c3ec827106962b620dec3df0216003c3a5871d2d2203240de896f037a03241fb837d0fb2042c6568255211e08cc1264255995a06f406483f706fa1f6408581d5049b30fc5f98cb30e4e3ef445b88af11761e8c41c825b14aa2d244d48485193e32bc4d28ffb04aa0934a2790910a9e17a414196e1082e1a3c3cf848929c1096e3c0873f0b8a3f941f8941d0d064db471c41d58fb204e40988639073a0df438e873d0d72096c0ea434b8b7e4ea446d41bd8e3a03243c083f706fa1f640858ad90b7e1d840de80bb019a162c6028abf0ea222ec41c82d3082610f429e892685a7235420442698c0a1cf435c825b862a190212cd1550372000c38b4233854257ea0cad6a31c5904f6a398e1281930df43ec80c9032a096c0648195027a1c7402983f9021625f41194247abe2372a0d7d3f102ca5a620d6c40f154a5a620cac10b027a003c02983f915c5059606782d9154904f6064811f8e3a5a42064c0c9035a047c0ca40c9819209cc847837d00a60fe40858165001e04f46398d2b185234943638f251a424ddc2f788c7111e06bca32834a835f4ddc4678839118e223c20c8d2516ea194c15f844b081e0b7416f8b0b038e39020d6c26904b104f60858165001e014c1fc80c9048e04f40d78edb023e3c9466a800f198e28541bb411f819209cc9ba87d9211e04c46ec94871db60df40b2810b023e06b20d7c13d048e1f640858165001e014c1fc82691e4a0b4c6918c9d035e2de480e8d08835f003c6949091113e342443e81af00da33ba169c1650216003c02983f9027a1f64169810b00a60fe40b28247027a09a40078f2507320e84209841911a630521d0c10b001e0fe41bb4399801e308c4888b6f08324ab2134c0c904e6423c098937506fa1f6402983f707f21c74a2f8497105a166209ec13d02ca042c007805307f22c3a09ec399032a0324139908f06fa059402983f707f2042c77882692d86124c09e4195819209cc847837d02ca014c1fb810b2cf2047c0ca4399819209cc847837d0216059402983f707f209641cc805f04d3003c568840b081e104c15f8269265a231c447943b160d0e66029825906fa032413983f71de25b0c09ec05307ee03241398ef1211e0df40b2810b0e3a521c7e787110e1619fc9088ad100a204f21bbd32d11961e8c8488b5084d3003c6634259819209cc847805307ee558ca2f42478216014c0b2800f07f231220d6c4eb09be26fc15b41659d8e0326064810b04d2003c02983f91e4a091c1a582bf02ca34946908d1918e630a4695872925250596085805307f205940648269048e0d2c15f82db001e3c94267838d073234a469189fd1a3a27ec63a8c2d0bde52a49c587311122223c43b882510fa22748da869b0c5618b4b4486d9009a11ac285822f068209643f3883f241a21340d6837702a10e66085805307f20324134824706960afc16d837d0fb2003c792839907420e9416983d708322ae21ebc72926662c1a1d2cc231a3e1cb494943a19a2a343c60f85ef28ee40d4b03434b84d6423c1be810b15da103c05f834b0602071c8674399801e31bc6358c6717be26044c18399118e232c43d888f0f4646d4a1d96892ca61b621ccd1c5265a4d644478421083e2274b44956f0db1091e1be800f1e4a091c1cc8d251a4231cc6148d2b0e5210649998b0b057e541c2074399801e33541be8399001e0e8465a81b917690e866638b0715722a4ca3b8ff900190e660078c48872f2b743468ae084d3042c1348399072e042c1cc805307f232d21ccc37d03724cac46b439781920e5c0858cb7287e1d3c45d8839115e3f0c6598bf3187e544c96a833d16990e5e1be810b04d60b3c4d7834b15d909a6064805307f2042c5728ae3287e1d3c4578fc315ba2b8455f92d5156108ce0078cbe819308cc08580c9001e014c1fc87d904d20b4e80e8cb484cf180c9d5423380a608cc1cb82a1073a03240b283f707f2042c3ec8ff12a2a0b4c35d8645096e271409081b504cd0b4e8ae8aec84d3042c02983f901921e42119c10b00a60fe40648247030208ca123c00f0742)) (q (ReplayFast.packedGroup 6 0x1d1c0af895b15b104f6a2d80532cb201cc09e867b0f1654ac20983eb2a82015415c96fb034e1784b07815d8d060be209ec1f307ba516c0f983dd20ba01cc38d867b0f163cd4389870b224e006c02a83eb027a0af4a9e815d1cd215044c4818d0bc90f762c7839799ca1d3445b87a3157e2b84572839721222a321ebc21b08cd07ce039842503e601cc1ccc3e5230907ce02981f30b2a04fc2c583d720ba01cc38d83dd07321d0483d9227216e0f2c84483250bb61b2c2fb945f000a13ac45c439987ae41741cc43dd86ca0f5a1ecd08915b10f5e039842503e601cc1f282bd2d1a380a1e9c223210d0e7e111925e87330ccc17ecadf15c2520c57242c1870610948de8241073107ce160835703e50bc62d494150b4907ce160905d00e60e0c21291bd276e5084120803128aa17f430f83e5271a1d7484381f304520f6208cc1192c41066e0cd87ec85a332cc65b9363195d0b0603982d105821882168c42507ca5a32160c07307ca2cb434e878d057909c621887411cf501ce039827117e506b624984911a5901ce03987270e9a22c440b905d001e0b0416893ed03590b460298271174d06b611181cd0f1e10ac93781b11dde17240d69036858301cc82e800f04461e3ca9a8271196632dc5bb8cb084e3014c82e8073001e09c40de427390ba06e44b290d50eda000cb168ea884e3088c22181b92936073cb4e82fd2b261a42135cb77174509a6209933484cf4cd49b18afe84b319fc0dec71b10b901ce0de807328b619ec79a952b29a60d948fb849f0bf64aac02a84e9092d01ce570825904c601cc267905d15ca2ac456f8721202a520c99c93350d0e0dbc45888b7115e107c210888f0f4620841b086d72bba03ac2868fd284c7014c54e407395c206f482e80530e96096454e8ae515622b7c5658721202a520c99c93350d0e0dbc45888b7115e0ccc209841f0842223c3d1882100e60d8429a86d72bba14dc79493f284b306f40a28ad880b72c9402d93b8846740544578fc315b22b7c82a8adc8463079c3e741d59bb23b120d7d64b023d06b629185210ef506ae2ff895e82c319f43b88773123504e6167839f07b90486b4d909a823f1b0435f80d4821719f40d540c98f0610ccaaf405f8346553a029c0530fb20df402f83df0e8a0a5c9eb9019297a04440b083d280bf0324a4f80c9023e0df43ec80530e3a017c5108121021604e41358267004a423a09cc71d00a60df4064811f00be28843ec812102164bec09c908f26ea38bc012879d05a2444c2e28ee70f020bc4203911b1c7104e63ec92fb06fa014c4e2823328790486064811f00be3a6c064811f00be1c741be855700a6545439e8fe50b8a08c208fc0530e7a0df43ec871d07ee25b43ea948b1246545c01a860104d220340d7405f80a603241be87d90e3a048402f8e2f0272047c0dc825927f5047e38e805301921cf41be81210fb2017c71787170262047c2b08315035a09ac8d794f50e7a3b9c3c08f27283a03544cd80a3039e0c042038e1f0b32175c6e241ad8e3a0df402987d907de43540d6827304d21a020d6c0530e3a43543ec83ef1fce517c0ea868080bf032409081ad00a61cf4b5487fb06fa1f643c086d10b7e1664a0e943327520b0429e8037138a0214aa7805f01f63c1a0d6c37d024206b4b5480530e3a032439e87fb1fb21c5c2ff81af058e09ac2fb87d91dce1e04a1986f101aa166429e8fed010a18dc277412180a6032439e837d0fb21c74a8b908f117e098c135823305423fc4090810b036a27146fe831524fa1e6a090d08f04e2098c3ec8053101a180409043d3830e53fa0b3c557272d042e0858af2822f11fc3bd408f90ca15d2029c08f022e014c08b808f1fed045e085808f06fa46bc7f38263022e11e408b808f0216059c65a43d1a62e1b2a05cc0b901110ef63088966841b073c85f82fd0565045e106808f022e014e1698052841b023c106437b920a237a169c73b08f5020e3a083cb2cc239a406a8549010509362948774841b3fdc08b408f86fa023c1ef837b01921c742ab91fd272d023e126808f02720f7c06483f90216083465a85bf00dd08361ef80c90e3a093486a820d06f616fc4b7915526165984340420d849a023c1ce83df01924174106837b0b7e455497f93011d3a1b42047c08f211e093416983df019216fc0db871d21aa48bc1fb83f904c609cc13882ab11b60ef434081b313325ad437642d3849a0f7c06483f707f21e04917837d211e53d413182ab05a62544b5a91710dda10244cc92851ab50b4e1ef80c9049a48bc8478271213606d44e2871d21aa09cc340810b07f20fdc2cc82d3055e22fc4228a6c874b399495a42d386fa53d4917822105a610f44d3853d0d7e12d42e484f885a70df438e90d50f02176c16943a38a7a17921d0c40907c617921cfc70b2b210486847812113890dee1fc810b19690d9e336866f0c0a13fa126c3f9022f2b8c085c1170216275c007867901921c7486a41bf9b7e39ac6f181731d55045e08b8273297a045c139810b037b4174007412f9cea39ca08fc4770945045e0de812f023e045c3538675220e20a402981658e8a0a5c9a9411f837e09340de811f025e0d9c3a39137086e0dec7f3826302ca59a43ec871d275e1e2c1f185e50b8639a41fa4367823e09340de81bf0e8e545c7f3837b1fe2044c3ec827104c6) (ReplayFast.packedGroup 6 0x120c8c4843704c2099c1ac837884c318140da863904c202949dc42c1a78e1d1c160449fa4fa141224ec4951ba9125e1c1915e8927217c2b44485806a5512241c3830876457a02ec05d04fd11e63908c5488eb4d445d6445d8502537a1f1c27f047e43721ebc1b5081d0dde1bb866a8737014c03942f9836e0e5a168c1b5025a0732126ce45049908ce1ab81f387fa0f5a039c07303e60d5c1af82fc83e701cc3a988b103e61bd417e822316425434a128b4707fa59f450d41f380e605145d3400383724604b4e800283971174696407384660bf403983571f8e494c11182f9084e07cc0e5423385f20bf403983571f8e104c9298223084e08cc2d688c303970b440e58cb685a3240c33c93c9059e1c2438293bd04cd08ce17e807306ae3f1c929842705f2182c2c282230d220ee4209874b206e14cc119859903964cec1688753073622dc250884b091613621dcd08d1ab207321cdc7430b121c449cf42338cf24f2416790610e0a58f4338407388f20e6c17e858b0b2a240c11981f3230a3f1c158836306a20e7c0dc81b5036214f41f790370a5613bca97807283e7240c2098429084e07cc461439b87720d8c17e890306a20e7c0d880d5036a0be43058585092a0e6c8c2840707c6163c0cd9099026604dc81b852b0b9d0f8e20982fd0e9608cc2cc8fc50b861a0c1f1439b8c1612541dc836305fa240c1a8839f036203540dc82f90666088c3a583fd05620a94a8a85990ea6170c458903710f614cc44c9059073648f45e1813508e90ee617e8b2d1f8e1a44213842908260bf448182230f1e1d2c1198fc51186166434185ad20fe40dc1f180c101e63be40e7908d2706101c1dc87110e1617fc34443e3a06e109c214890313d60e7c6ff851f080e545496c867285f30bf417c836506bf10ac7e342f985fa0be41af8fc712fa10a4213870907c61ab223cc18105f90be617e82f9030108ce1198bb285f30bf41b28479287e0be47e389910cea462c3828fc70cda384c203839e88f7092423d447f859e2bb222ec2d702990bf602982fc87b300cc0e043218642005a17ec01704922dc454e4017802e11720d4c78103510a0e3548fe484b713c410141a987961d0408f877503be17248a1401780a60a0c00b83d915c9005e17e805b153a2b7c8108b71151a095c12787211ece17ac4879015116e1e8c458888f10f622bc485825b157a12245658373002e432442881a915c10bf61418a9d20422a341c193b9164a46248af89af05fa00740fa81c12e0a16f427d914c88f7457c9ef89ae87f3104c19987a085070fe41db826320420a0c311800f15c22a345588abf0e4e1d3c45788bb1f86208441c890f08f61d9c572447ba1060dbc98288852a2610649888ff50d26079c9a491e48507014c5588a9d15ba1c9c7a18567050510b64908b1887f30edc007916b085a0edc02983f9001e2ecc4a58aa0885b014c2168a9c88f319d48074087852e021c15c447594f65b04511445f8916292a22ec05b15b5110e34693e488671d0475c442da79e2a3217cc2f922f90ede02d8adb076e10bc1fc842c885f0f943c7842522ad10b61db95ad15390bc621582f087f72c440a78b16876f016c1db925304c62b6c1fcd02115190ede02d83f915b6014c54e8ab1076e2b7a1fcc05b15b6098c810805315621c9c7a189ff06ae26ba1fbc36306a256c406a43f5a44a1ab42a485410bc227acad543f1812e44821f7c4531ddd0f7e0338796841f006c107438581d20e121eec38b22ed05b63ae816c872f491446d434d81823ab217ec0f118990be65d986f516a5096e12d860c85e31ae44f1427b8cf226bc9dc933f012a029413d89eb2e0a1c4c31c81b5231104c60198131180109ee16788f9081a55a4294834c84cf19e41679161154a3d644714233a0422d4a106d233258d07ce29e88fc835b37540d286c280e74ecca9d94f92255016e02d967900e6016c3a285f7035a517c14b95d0835b06b4039805b0bee417414b945f28aa4e1c16c9196835b01cc02d874528ba17dc0f9905d035a517c14b94110c8e553427086b3056d06b682e807300b61d14a2e81f3052e517ca0884732b4a553424b86b3221506363438cc2827b1e043ba913b0bc9016e02d807320ba54d43c0813c82bf0e0c845405b82be417402d807300a60634ab2953500b64174039838303e6511c029815f031a099c13d8031035a104c168418d870606342218ebf003e5adc2ca814082bf016c82e820d00e60e0c0f9944704ce08cc672874f115e3f0c458888f195e057c65b42678372120c207968705960bc43b68ec2841b07cc82e805b00e6014c1c1818d0706110c79581b91d7e10e421b86e7003e51549938241213605041f5821d041908ce02d950500e60e0c82e818d996e1d4c4578fc31162223c657815fa38a32c209ec741070610ec0ef93c51ea1016e03983d902be33940f9818d027a0b6c029805b15ae2b942a7874f116e222c55f8a9d15be2b8456e82fd04ce242c9b591590d320d0420e83711be5016e09e805b11b1063609e905d228d04f60af813d20ba01cc56f8add15b21d4c84488b1116e22bc572888f11163f0c1c186972d2a4c1cadf8fc5050213c42d684130466169c386905e82bf41740af8adf15c22b742c08ad882bf41740298ad90b76140c899413d827a0f64039413d8b2a07cc039813d072e))) (q (q (ReplayFast.packedGroup 6 0x14c013805f028a035c113822101fa03d40778403077a133c0a48e2d1d1e3a0c7428dc11cc23a44746808d0a1a0c2c0f3856f0f81052655582fd24e1045e013805f022e02fc11380fd01ea05242c685930bea086a0a4c14500a64ca208bc1ef004e051491585bf022e05246fc411783de009c21e811682cf2b1c58588371525045e7f285bf0da21c342d1914f2bb2051491580d51bfe045c0d7405f828a48ac2df80fb00be07bc4d0832302ce3f94368870d22aa168c116914f1bfe045a0b3c1ef028a48ac2df81499cfa14a42969301045a045e2ca81a10435017e07d85bf0f02387c3bd870d064a168c2948148804f05142df87812a6a009c07d92bd0d66045a013d5350e3605142df8781004e44cc2d385a30bc21c3438a855d0ef21db436884cd080e06e487a8761001e1b2c78985970b2a068c0d0861f28aa185cb6182b8804f16fc3c081670da21dec38695d9004e068421e8dc900be3ada30fc5cf1905009e0a285bf0f02059c3bd81ef0da21c34aec81af00c617840134063838a018a0d7c1b91e25009e0a285bf02ce47c402984030f021dec368870d2bb2101cad0800f1fca472c8a781b91e262aac3ce970b1d1e3a0c7428e611d223a340138e8a82cf54d491585291d3a21444cd86cb0bf213f432e81af029203d407781670b26466210aca031531059e0b3805b245616fc30f41678e3617e44b081670b7e48c49d4877324564674509812f1525052691585bf1d9637e40a495d8835f089c10a81ae90a316fc19895351d3a1e04959484b823e25a22f9c5f31655211e12480169087420c515482d8cde0e6a08dc11b141a129c5044829aa32186a406c0231cd11fee2a48d5a8fdb17242e5898c8e5f1ca43978cee8fbb016c65a47d988521192376c031261d061e0c386ec8fab1d8438484088be717cc60f47cf83721a1cb508355057e13c4478840e884707a421143f78b960fda3ddc053170d1ec67ac95988f3b2aac95044358b9210d239dc1cf2d3a03cc39d479ba516180a09dc66f1759015e02b8113038e04ea316c5f70c32452cb6943e18e460f843164799805a026400d809b04fe19e43384797806a008413f42c381c60b0c01f905a8f1755dc70b477f8e6e497497187592da6018484b4773aa2a54fca4985a48ee3266c3b6c5bf0da20cc470f43818e460e023a8c0bf064a42b23a3c58328091ceeb4580aa8d7b1b8caf445cd8f0a490a2dcc1050ade16e470e407980f242742e641838a5e0352028c11100a2060c35e46f186de4a7480646ed822254ba374c053027d1af602981408d7701940ee850d2d7a1ebc8494019830e006235ccd550ec11ac6124905c8d5b1cc420c868d28191aae1f28d9e8d371b1c7c543f383720b3c1f946998c86191c29691308d2b0cf47dd4693a32a56fa308c7370e8616622efc9b91dae5c321f9c3e725fd04c613b837d036a54941f9813089c31c6c270452787ca46ca240c47f22be0cc471443818e621ca4616434ba3f6214a11cc0531739086e24e8966841f1e040ef41fb8e46518c813412f940a0d2c09740098a3218a40048239002a001cb1a84ae81670d5c0cd81fb07fa02cc107861081670ff4059820fa30a240c4c741fba43207ea059c0b3041d03b60768480841f0ff47c2852b230a07f490c8dd28167083c059852707fa0d8c1a8836508e2086c70a82a7055a3cf47a7958f1f15086e10d83811326025424043818d2614bc10d85df08c65b3c3ae90fd1eb243fc0fb83812d3a4802349d1b721de177a0fdc21b07fa0d5c1b183510a5607ec6e9420f8a4e0ff47c340b382de0ff410d869300fe1ec43f284470166086c1fe8f2283f707f40fb81fb08c6083c82783808d2703840728f1e8a4f086c1fe835706c6026c2938dd303fa07dc2319115070101ce614807318391a3e03e852f0bc919be1c18425114a014c1f2866f230a21841388747226642d2344ccc719a24d6466a466f8f1e46f433083e51b3e1d82014c1050051197e0fe89b88ca71e0c11194368c8319dc3b0463b8e5a0ecca1490128c6f18ac841463584de016a319d47b034208f2318c7450e360e0c893462b8492016a310cb7d04a62c7a05cc01b01710eee1dd84028c3f4ea48ce46158fba01da302c30d25dd180e0e981cf0226578229fc39b001d128e29f84a28c035a6c2fec23f00a609fa2fdd1890e2659ea2f9c25300a62e222eacec52505173628488aa80271f2441f856f0a2e004c70e4591aa2a16448e545c583de07c49c445aba7de17522d0d27d2749167e7378de902e63ac22c0ca19145229049e78a488af3132c26480c12ce91586032806b1c1d15165288a7f094e29a229bc05d056514d68e391f50ee90f4e29186ce84e30f9431a878f07ca09c41e9813e84e310941f29185052e09c429a8ce50e9a22dc3d1853706660d947498f370a061b6229bc78f07ca118229ac3e5230a0fa45558e928a63226432545218062007413f450589f6168a281cf37155a1a3450643d187a247c227fc5232d65020e220808288bb1c943a688af10c622dc44584a726c61a342ba845d0c6113e68e3914f099211f42d144e98f0e4d1a270c67710b913662f79052897b59dc4958618896b1a3468b44a9aa4617ca251c6750d561ba222ec41308b90d2e7168e7505c63a02130c38306b619f4830915f23120b3c051843904c20d2a1bcc38322be) (ReplayFast.packedGroup 6 0x24c048898b136246844da43a58b26029c4a2859711da0b6c046809102524d5c4878593014e165c4d8822309c2045608a89a887434f24384915e847b0df4240420b82de082c34e917f22d20d9492790170b2608f4387824523a2007cb61420b82de550ca9a813f0415026604c809b018a031c744432f874a167a0a6c14d07b21032166c0350cf2181c166832e86bb00dc4e1961286974514322432f8cda5ba4338418383e2060a106c20d27310c9691992c8862728040948a96861723ec18042c18992132c01a88f683571d140d5427d8e82387a126c053175d091e78790d484870e445d6421b8f0a19f49d0406380c6071478941f580a6100a0f7d19f143503f62fb80fc83ab51dc1b7872d118e205c45381318aca403208fc6a7023d018e0f58062805700ac09841c381be47820d9c66f0581021e1f58086835f1c948f641a78e461cba0b0c5cb02c1059e38d81d482b717fc0ad41518e6605420a1cbe318f613a40a18c8307062b2c02d863504ca3afc63c4145807e1ef4302414389d2320ca9a8c812c9619bc2fc83830e36016c124826f04ea09947578c770e4a050c886964b0bf21c6c1c18eaf2a6a3204243863118ee19bc392874f117620e44578fc3116e1e8c0a2816718664b3c2a787a504022b3409192a9190d059e9ac868d265a473ca0485af21220c3c19f853912ee25d41a5414596824cb4545903d167d050e61d80cd168904be16787091cda11fa08fc7370f0a56dc33a8242822f1cdc33b8f530c5903f639b84730c39035e7fb869a819b1d3c45888b7100a1e8c05fcfb50626424205dc783282611940f8901e805f1c6c7f54027a59221ec44e88791f861a349968e3126b24b54ad986d8800b215400285bf0f02009c05d814521121e42002c77d004e3b9c915858d0e7a1c642c980050ee22584b55827d0d8a00bc06a80f5133e16fc3c0969f1cfa02fc2cb80bb01fa5c5c7fb805323fa258c323840705420c0406689ff048e2a2a002c0271dce16fc3c080bb12c606e401385971fee00bc38c922b0b1a1cf413e86c52a9e47f40028ee70b7e1e0405d896301aa03cc07c80bf0b265a7c4b08717080e1ba4a3082a106022a34066c12f140d02fe07d80ff2a9d00be01385930b7e1e0493485c52bd245e2013d22b0b7e009caa781c3005e02fc39a9389262e033436e86e30a9237d40fa8116819b02fc01385930b7e0514aa78533028648ac2c681c307a207bc9c495e9005e4c5c06a80f9019a035c2cb87190e6a001420985f50f024df477c80710cba014c08f8f3713fe20dc4228a031451047e24a821a819b19dc9be40bf8f02174401780272a9e48ac3fd922b005e009caa7807d019a16542c784f90286070c2df87810ec607bc08f870d0e821dbc2d195d92c7a472c05f8967034e06940b791b9092a035c55a8abb03d2059c74f8f6d1e623e7c71141678a2e16dc43787af0c2a372c2dc8dda817f16540d980bf0d9619748cc411f83de047c4b0922b005e009caa7807d038616fc3b681af01aa03cc84493a920c2059c38d87170aba467400b8ae282cf051402980270b7e1e043bc84132a9e14cc0b3422785fa2b6a10dcdcb1d32250c74f8c071d41059e0b3801705fa09245599083154507fe1f58d9e83df009caa781c30e16198c0d741b38f0246e20d3c781034e03e48dc40cda1120514029802f0286009caa7922b0b7e100c0f7832f2b9e0a7400f8031019a14f42738e5f1d2605240d981cc83df014c0a28403005e009caa781c3028616fc0f780cf019a150c273858b0d961dcc88681ff03ea3a4c0e6814883ff07fc0d9820b82923a4a0f7c02f004e553c915807d00a6051420180272a9e16fc9a780cc805f16fc3c0877b087a16fc3c0877b005e1b4438695d923e207bc91580272a9e07d429e80cc83df009c0a192a90b7e47c40a180270b2a05bc3c0877b005e0514368870d2bb2101c0fa8fe52396168c8a7870f2a9e10f41d08dff268258f406b80f903de19dc3c841ef8ec6259c24a8abb1d6607bc43787af0f961854ac58deb1bb60d746e541ef8b6e16d4252851b1f59070e2df851d0a4625520a1c14303861b0408f80272a9e589c91587812112174403e86e9033a3ada0e1c5bf028a050c4a4866312c2009caa796270f0247c401786d10ef6014c38695d9080e082c21e89471d6e067420141af8eda1b2c3684143823e009caa781430da2148c0d789628287553c2df870d0b46014c0a193a4835f009c2df87810ef21db436881f507e21b2a08fd155023d065e69b813d9b52134c6d3411f83721e04013954f0da2148c3b685bf022e21d409e41179296258a013d22b0b7e1e0401381170442070caec85a70e1a1db41268770822f009c0298197027d03f62cb86e880db467402d405f944a04a458d4027a11248ac2df802700be01b49a5858d0b265b149c485f50bc237e44b380f5093901b602f806d01fa07bc029814500be48ac35a83311ab642c44d080f5265101b6029894b0b7e01b436840fd80a6017c4a585bf1c3e01b6386910280bf009c08b805f0b7e4e240a287810ef6387c38695d903d648ac08f800f0b46393488991cb09e21a0c02980fd12ce01b4b0e81a3080501b66638bf918523024036888708ad03f62df8e1f0e1a0514aec81eb0b2a06e4116405f822e444c2df8e1f0e1a57648e587810ef6168c74e914f2712)) (q (ReplayFast.packedGroup 6 0x11de045912c88af022ca5c443f811651c2219c08b25a1105e045928087e3022c90643ef811648221ecc08b0f290f4604587c6816f022c05b43bd8116411a1dbc08b10990e76045906886d3022c3e2431d811622d2178c08b10150b9e04588ac8527022c817428f8bee4e6c9e940238bee1c6c3a28023051e0a5ca6b9299096e4672147d45f09be4f52125c6650d8e0f4c291963b2dc904e62458b9c811b094c9e1402f996e00bc04689670b2632d2046c139011a259c2a1824b120640dc1b4828e84970edc124824a851f1fb45cb424baa6a014c215942d123e0e6c6069083177904e609c808c83bf10ac329413982720e6c67a805b0492304c0299083178504e64ee891e823b54d4656408d811a0474a9a8cb2823b32b40298ba720422d22064cbc316c2408467a408d92ce0a3c046800f027232ca046c7810876120c8cb81df057e1a0c3a988b1111e432467a94a91a0100be65b839d011a032401789670f021b4c2ca858b023a083e3c087410876120c9d1815f03be1724149414d8bb6526a08ec00f03ea367c038402f874200bcb069253073630344e38a6a81930e7465a408d873a32d465b808d07422d248108967029a1a0c06480bb18ad032602d8249023a0324007411d8e820e0c21d83d5232e1c6c7fe832b0e2e457408e8bdc829b053421d820e829b4084007864d029a315c60680e981161c9c19e9021139a420c3d08f470e9e47a48f3824b063a105c09188b11176143c4028839259e080407487c510020b14173809d03a62bba0a6c00f00b60924064d08317b61abc06640bb867a1abc8f4408d996e0e841ce8967196e023465a842b285a247c3c1805b0492099413a94371fde088c0a682bf05e20b6484180c90176456460742f18e361e0c32040bb9822276c48f408d996e023467b89d3123e02ec2ca8a6a8177271c606408d877a0e6c60a836f16c6094c4f0878327324aec40d8cc7111a1cf41788d0308563d04a0b941f0eee14bc0fb868307de52a405d82bf01190ef61f284328743014c5d3439d8b2631e21b0c57b29250b7e16f82e105c6364a16fcd7505be35da1a7ce4716e60b8479c42f58eb6119485e41e1a93604fa0e0c19109c6160c0e0803303c20a6e38c859883db07b46e8427d917a0e7487041c189c61d1a0dec6ff10d104ee17a85fc822b1dec03e85e48127449407c9674812310a40d887d9039a073c901840c811b070400e814c804f009c045c11526b60234045813b088e26a41f9890e811b02341e8824900a6205c13a894513520e54a17890e811b26c4402808d0122249493680531289022e4da808b022a024c8ad408b8116279c0de953513ed06f608a808b13ce016c09d81bd13f240544588805011a0244173826f1265022e08a808b01274d74448408b837a045409d8447001e09f44d9808b07b20d84b6f89ee811709f44d989b71362045409d8447001e1d14049808d01221c6c2fb945d05360e0c045849f1eca396c179915c811719ec2fb882925e6517438d81150276111c00787450116024c0488383239a11dc7628e4915e208fc7b2427d812602441a741bd84fa1c6c0de89b3077a22c44478805022a04ec046809107420b9c8ac920f21a90e86a9a8093012227dc1a7c5ef0cad09f60de89b3077a22c444781150276111c00780930122279c8ac85ef087627b48b68658837b0ef445881150276111c007827d13ce10ec0de427d822a04ec223800f069e500408a813b088e003c1c191cd04fa16740de89d884fb045409d844704fa003a1a7c1150276111c21d800e837b223c1b0868313c504ee08a875312f622c4447813b037a0d3c1d0888f1362456c08a839b2c7e20b448b43a1822a45a41cd89d0869f04544f6882d278106f602988b1111e205c0de9297022a255c21e8970837b19bc8b4895713ee0f44124809301224e4c1c7413b916225ec08a813b073606f41a783a1005e1e0c16d920f13ce10ac16787d4874322c40de834f022a0e6c4578fc307e225ac4f389ef0e4e0b3c21f8413074110fe3b4932d0d06587c4d9443d8c564c221f8c1150c6a06f21a7c1150736223c04980910caa50ec1b089b30d060fc412c89ee837b04541cd88b1111e024c04881bd0caa50ec1b089b30d060d3c1f889ee869f045402d8249111e0d843418091287626cc0498655069e24dc1f8c7830e7a44621a7c805011a024417441bd822a0e6c1a78931241e06f21a7c3f100a60d3a1f8c115073622c4402808d01220ba412483f1100a024404682e9049204541cd8817002e016c4b5900d0372048c11181cc87e3045402d89d0869f04541cd88b1100a02340488953069e0f4602d811482770454458888f12f60f448ad83f12042014c09d43f192f622c41e8888f22b610bc1f84403908e183a1f8c115105a24ca1e8c8b107e2100c45883f10e360f44907885c87a322c44028115011a02441e84403911e0454048915906c25b7c4d943f1911e19bc4f383d906c258444f743d9822a024c048931b20290f4631582e8877b1d4c08ac90f022a26ea1d2d189059e0e2c206843f10950b3605180a507e606c40da82cf135e1ec4166815b0951045608a8593077904561d2805326fa25142cb81150402200c046809112f624944db82e729864b3a08ac945011a024449288ed022a04a433b935713610e964dd8593074a24941ded5e313e6) (q (ReplayFast.packedGroup 6 0x2f8c02d8249261213845c5427f99063ef45f1426d9122232459b423f84ea016a107d69b04fd06ae1c4919a812f0b3c33c81ad060e41841ac826d012e17ec04d83a4812f0b3c33c81ad060e09b48308359012e06aa0d6c095014602941d281ab836a06c4425402f83561654017820f035906ae01781ad0356259a0d6c02f01071e0400d874b05ca01c4159858f047e1afc00d828f010600bc3c082e500e21d9c95e874b056a161429a8da91b3e07d424a8da7035a134caad8d36856b1e04172807100361d2c2ca82b383ea367a11fc78100e21c148b041ab835600bc107c08312f2083a0d5c3eb0b1e133c3c092bd051e367c24a843b27460e0c0d585d72d561b0a0b0d217251900be002801b051e00bc35782b30e9e22c440b82b502c208fc18a930885d3006c00286af0e9e1e04810892118ad05863c0800500a6058215ac781000a2f6c4908b22847f08fc17242b3810600bc029800505ca032411fc71b056900be3c08383087650049d185ad12f21d4c4578863000a1d8c11f802f16aa153c80d828381422d7211fc23f0ea61e04002801b051e248461f423f810600146594161885a2e42041c23f051e0a0c3a988b1056611041e5828f2cc254d4029810b0476273c4cd80d502c20164b3580a307ba020c0a04283acc21e0400282e505061aa493b86750eea0d9c2e584070bbe08844868e12856721eca9a800500a60bfc5d38cb1195a0c54916428f80a600145d382b3051e0bac17480050e822f0418acbd119590bae17480050e82016c1248bc085d31cd424742c5a65e1792159c7350e7e1cf43a0800505ca431c16282e9198e0acc38f82eb12ce33dc245903b06de3052175c0050ec6133c01742e985ca00140298bc485cb006c00742c5aa6a001439a8d05000a1cd40298bc5000a1cd43a08c15000a1cd439f8cdd0e6a1cf46638005058a1a1468142c586de1cd439e8cc7000a1cfc863871f0ec600bc68184a709b10ad633b90d483e707cc937428f8e161c3c14742b38bd217bc68a428fa2be1dbc8b041df9c8e0d3c71e8e4a803708fc00d81df00b508fe0028ad883e700141118ad883571de429787768037001400d8167873632b208ac22312061e0c7e381670b92045200dc01b08620e6200dc0050356006c1cd800515dd006e029891f005a006c13f8016835758341cd8aee816702cc0f941679dde11920b2d3772622146c20c836f1072207c3d3844b089a4c247fa80e703ba10ca0aec3ff041501b62ad8df700d90486075850d06d1040634685e907521d4c1f09331239e3f2c7e288b70c0a222c3d187f325d6502428580eb07dd02be38a91a881170aa407e408786de403406588150b5a2084b6d8e1e80971d140258297267a057a025c08b0e8a10ec21c84370096021c0dc94470dce0b5c14b967106e9021e21d8413052e0574adc404b8096008c0458087002e0a5c05787c3086e10e42098745114a1bb429e859529fe0aac15784ef097244fc080820124f62afa043c1b91d7e3fc4376801f2d6e021c0a0411998d24cd463140a1852e4cf4a8e962081171d1433793b7084a46f412081188097008c7d3804b02ca022c15a84851d7d012e011804b01172a3454e902115b5012e3a58023052e1d4c45d883903723cac20784130c02012c597844b24f60ccc10081cf217e022a025cf2b0826415c011829700962ebc5d993351f8a230c5d686830b5a06ac3ae887480973cac20981b90e961d4c45d88392042012c10081cf2d3a413c85f80f1011745d4159404b889a3102011c02307061c6c3a282972a8e0c5494c402380461d14886829709be4a62011c0a10ea622c440b805b04920e3c1b88373072a008c267860b0e8a0a3c14b82af2532137c271804b0ace3e72025c1211c023884034804b01150486032803d011658cc7d0408b88da022a050d535014204840298167175e104c11f8bad266a2eca11fc5f70e361d1433b910d105211cc1e4912682cf02840908053082617dc3a28023077e190c3418fc5176504860298ba71e562a72050c053000a2e9a04ec45108960bac0ed80da8067092428e889f100e02fc04e8387047e1d042fc964b0e3609d4019919d1392484a019c66f0e82592c019838302ce30fa04ec2490a3a201c44f80bf05b6099413a866f01420afc17282e9013a1b540908c4b09e616b41cb8c3e824319bc124914908f21d3c4588817072a048c090409d8cde592c124851d113e1b5c3419411230e0274211919c813b027428e889f229211e43a788b1102e0e5409182c528124e4456442c5a7222b0a090c66f157e06d409040a184921474403889f017e19bcb2583a92b4243d434186d9066e0cfc211919d229211e43a788b1102e0e3c1ca8371058a0ba402180a10f721fcc1448f6305423d2a162c2490a3a201c44f80bf0cde43d4ad0868308461b6419b82db058a2afa211c67726d10b1633782752c961934124851d11920ea48ce914908f21d3c4588817071e0e541b88123058a1ffc41585392562108c2794539ad6e32da1c3d5a121ea1d0429485f90cee592c38d826504ea18646fd83870ba914768008cfc891f001465a408b8116123a287c08b24b113e604587de899b022c9a444b7811643b2254c08b16d9129604591fa893f022c820449d81164fca1c2c08b07090f7e04583de8907022c82244818116325a23fc08b2141) (ReplayFast.packedGroup 6 0x36206fc2b1008a08e46b88d37007e379c7758d5f03ae54746b340d982220782062cd9f01f6165438287090eb61c643af82a508b607d40ac80c52a4606a406f40c58b2a0a940ac87050e06084c06c80c50c8e12e44cd40d98e320574247815d0b2a0a940ac82130562133c11c8d3701b200fc3698e6906a6151c2838dad01ca44420aec595054a1c6422d81f5075208042678333005e1d4c6c788bb107217846d682eb06320c6c2278fc51895056638c845b03ea03ec381870903160f1c1ed40df9336037c133836a81ff1d6c3af871d1a6e35c40bb81750d72061c6af40f783fe003a06fc0d10182128a061c7070a0901f60ba82b11a6d01160ae8044808f08440484045808a1c14381807d008e1c2406188a51ba5030e022804701861c14a2c875b042e171a061c365008f011c0618d9e818b1c1438180de8187163c85e4047808e058c06880c3008a1c14384875b052e4ec4b1089a103fa49d435e85e4808f01143828703008e031406fc0d30ea1011e0238045052e486c4064047808a1c1438187090e3a011c07d8297107a08b494680d500fb130c3234047808a0a5c9d8807d0eb6011c2f2407d81fe01f4063854a80fb1c14381807d0a61011e02282970e0a1c0c8534045808e011438d875b0e321d7c38e8d9f08a6116c6d08d7106ae0f9411c82a505620ff42f98d8f1a6e297c1d681771abe1ae4088951503c1036638c86c71e4a36ca023c58f0b16367c15882a5008a1c6452f8d37004e0acc2b587030e121d6c3af804707b6036435c81771ae2160c2f0962281b31c6c38c871d09360dec6d340478e320acc1d4875b0ebe1c741e08d5f02e605d435c8d71027e088402381591acd011610180d9198a080c13780d9005e1d4c45b87a30e0a1d7ca9188e301ee0b946a3815d1b1e0ccc36c86db01be08e4022928f1e5e1fc207bc0d90e362bdc38d950519e1036606c8705005e080c137875f2a46238c07b95831b6605746c786291b5246942718dad099e00bcac18db306361c6c3918d9f0e9e22bc17682ef0472189438d871d045e0bfc3468bc927c60ac42a885531a6e039423b42ff8e361c745e582b127c634dc2a8855301ca00fc24042ef98421a3460e42ed9b5a133c1d482eb9b3e08e415892ef1a6e412401f87ab1ef503de01782030e0a1d7c13795230c9a15ac1bb96b31b5619ac28383d30a5a234407b8da881b31c14017820304de1d7ca91864d0ad603646d983d30d9e46dc29685290a0e23446d48dab01ef11c407b8841109e13d2172c2ef05c903de6d48dad2b4e59cc26796231b4e01540c780f681b3080c137935b1b3e1d7c38286830cd600bca9188e305d60bbc1768d4701b23602175c87b1b3e1d7c38286830cd60b946a391b501b3011415882a51a6e363c06c86291b524694267807b1e5e1eb2172c7050ebe23ac355839a84d709ac34b86851a3509c61728d0a84df080c01786c71b660ccc137827119850b961d38d0c84e300bc6649483198909be017826f0d2e1a14669426f805e332c3468cce84d712d46894203840608ee1588d9e8407080c11ccd810556367a101c3650b1e057412482b9217a363c0348d370752080c3718db306364bbc3f985d70bc236bc6b8851b03ba03841ce4203ae2a162c0eacdad1a6e009cb1190c309ae369a0aec2a51b3d050e20c836f0722205c085c8330216113209cc05304e1042e20c88231066231c7fa900b02a2112c98893770636039c2d784f8804f042c9be8239004e30bc7ed87630eba04e463d92bd0216503c640867718fe2cf419e93d9028504e67ed8027185e042c09c8c810e3225f4565413982722cf412986950eba042c9a38be2825f053c0974139821604e43ae93468273042c8cf8c810cf2009c5f18fdb18fe30bc2f581d4825f51dca148884804f042c097823b0272467c33c867f17d2259c63d8c99004e52b46484027932e320416d93e1004d04e609c810b295a31f41018c7b12ce04bc0ae8c8102160ffc053875d04d62fbc310925484d7080c63d836f2d7e2cf2101c12f02ba320408583ff295a08ec33b926117d21cd439c86c7192a080a11dc12f02ba320408594ad0c9a0ffc7fb8c950d8e498439c8be30407165c63b812f0eba292c8c7935482bb029c08594ad07fe05743198a4a8273029c5ce412f87d2042e641812f00a608ec63d8753116221ec0858bad02724992085cc83025e08ec63d8fdb06422dc48108b3d18f614fc63f8753116221ec932872104ae0924810888f115e2af42448c7906da0dcc4c3820309e2538c0dc87cf138210dcb77810b190108ee641802f190604bc11d860b0c6e050a11dc0531536014c5d69535190208ec00d878f044609aa11dc0530c6a2c4c5d6893f2a6a32040078b8b0ea60cf445b8def29061e8c5d08ba31212008a097cc8304de04bc2c2866f159609bc0978c81190608ec2c2427fa51655840e9423b87061d4c45d883918f6014c11d950507e6538c0258fdb08264d8c63e423b973e30c48108b7108f62cfa097c26f18f6259c641867504760e6c8c584b3025e2f8c9738b3c84772b2c641826f04fe014c59e823b04c109fe3a988b100a631ec37a8b9c84df09bc1d4860b028600bc641426faa6a320c640827f17c61c9c137805b056b0924066428fa5aa0592137cc8300a62f8c02d824904de420c589427f9906014c13f88b1102e))))) (q (q (q (ReplayFast.packedGroup 6 0xa2a06cc03d0082184a062c71b0e32346438e8baf0bd246d404688831852207c1f58bd3072902ae0228013057501e61d490bc805300a4031cd370012018c6d64077839204fa031cdcf00af004c03c40298b2a009a009c0091b5a011469b80130e121d6c3af871d01b201dc05580c51f6e0ea41f286b707d60f142058d991b0236846af82e303ca351c02b80630d72211401440c5808a36646c082dd1b2902ae03b80d9008a34dc00980ab1f6e1adc1e280450012365c0328d991b0236846af803f061e079422b8db31d3a07546d584cf0a1211fa055c0d9008a002469b8d97002636646c08d950156133cb1181d5234a36cc3278daa8157011406c8d371b0200246cb90f30f561fe40228d991b0241cc6ca407781b2011415e40139a6e011400480130032188c3af8dad018a36cc31e8da92c4602ac6cf82a100ed004e00c80091a6e004c31e8dad1b6603160628d8101b30a846cf40c58e36031426784d72c71031601f959d0f6a21646f04013808a002469b8d9705220064311871b0e3a36b46d493432c4602ac2858683090e572c74b8d81007e56743d587ad107e1fa4af58dab2cb6004c6ca8e3f0586468c12e40abac4613bc013407786123604b2d803f2b3a36ac85790a2803301146cc40138cce0902008c04505be350469d82dd1a7d00260048045002201dc26784e309ce004c6d38d371b3236a4ace87ab107e00642b584b121f6188c28b85191b5e43bc6d9401980ee133c69b800909ce004c0228d992b3a1eac41f80110bae138c6d484e71b4e11ac267875b0ebe36bc28b84af095a188c2b78d5f03f2006435c80ab0a46438c198802f2c4a14f2055c6230e12597c1e685911f6e103a03bcd37004e0044004804500ee1adc15b9495006a5154892813c80ef02ac0628d370bc200240228d991b0235c415e93431b6601dc188851b05ce357a055c0111a6e002402286b70a46009c022871b056e02ac31e91dd006a131a062c5d71b5d027e19682b6802334dc04f80110012011415e82b7052e17840228d991b4200fc6b882f503b611240b78206815b1c642cc85d711a1027e0048d8080ef1c640c8966e802300243ad8d371b0200fc6d080451b3217842328d710892027c6d4801100ed027e38d8fcd09c6369c013848b188101e602282b680ef076c0228d99061e038c6d4813d00f611fc3d985190a2220446d98dab1e9a3a746ca401381be34cc0268d30802334dc01f80451b320c3c6b881db002214446d5965b01ba351a008cd37008a366407180ff093d0026022871b0e0a1c0c3ad87190ebe1c746cf800900c202b4b1b82a10c8e0044663965f0a46004c3cc83e30ce25acc16d82c91b5236ac69b8d991b1e01ac28880e3061a01dc3bc8da1132a35c40ed8449052501de6cf800905421c0c3828061015a191c0088719198e597c38e871b00261e64b1b875f07c619c469b82f31a8e363c0228d99061a36a46d5851121de39f46d78d7103ba03fc81640138eb6367c00482a10e061c1403080ad0c8e1c640088cc72cbe1b1c29186cb0662175c3bc40119b3e002415087030e0a018405686472c6e011438d802f00221b1c6d48dab1a6e36646c78db31b36144407186290f26133c24a40118e0a1d7c27f866a801300442718011099e367c022875b0ebe34dc6cc8da71b52010423580130d7200246af8191054201dc3d6959c80ef01146cc80e31b521c6c38287030e321c743238d8f02fe36cc03b8d9521b234d41d4810321a65454a4d814880ef148c38c925103da00bc6b8817714bd004e0228d9901c61c6c150819d04fa363c45e82db2b3a040c3d68d350f6e365404f82f31a8d00266d4807700120a846c7400982e601146cc80e329b21eac0098daf0f92041400491351b6643bc6d040778e0a1c0ca3a4011804e065c6cf8da71a6e01146cc80e300ca147c01382490e361c14381875b0ebe1c741508d8f061a00446d98643234a448c89291c90cd636ac2c187970eea36bc28a8d5f05b6079c178848b00f100466c78041008a366438c871d0382357c00885e11ae205d444a884314bd00460228d991b1e0c3407180650eb61d7c0b783eb2a72068c1fe801100ee1ae46b88da10f5604140ec909f0f920edc6d788970a2615ac7f08daa815b1c6c26e407d861a0a34ace407984d60e9c685404fa8aa049a022c23b1a6e1c6c03e8495008a02b47f080d902de013c2ac8078809f01f402280ad1fc21d6c3af835b0fb653bc02740799b5636b403c8da6809f013c03e8027008a1c6c38c8b5116962d3c0d78b46815b01f4013871b0157125409e404f80fa009c022871b0e0a1c0c38e82db009e1e5c15693b5053e501c2648196809f0b6c06280ad00fa011402790eb004202ac6a340df808200fc6bd404f809e01f40138d472006065a027c2b11a86013c05540ad818a351c16d807d004e42fc056962281b301f4022829a815b03c403e80450e32413c056802121e216643ad96ca818b036416d80df018a36a418f963100fa01148758fe1113257dc01a95e929de0b62062c07d004e011438d87191b5a12546d384d706f634dc062801681bf01f4013815909a6037c6d34159847634da07dc0270e3636b4072c4d12c71037e03e962e81b336041708d94818b066c2cc407dac6216540628d9f0562037c022875b0ebe1c746b88d3700fa05dc6af86b92a3a) (ReplayFast.packedGroup 6 0xaa4b2f8ca31abe15bc6d74013800e1d6c38c859903421792008c011000e004c27585671b4d004e0098d9f002a001c00884ed00521c7438c80512bc204fc00c85db2c0632d200cc75b0032179200ac1a5000d00466cf8007034a00440098d9f000e1c6438e879b155600540144011804e004c6cf8007008a1c6c38287190ebe1c7407a819f055e3fa404480b92516007c02a83090052017c55580110fde0cac16c866703d63a946e6890501f63692009cd9f000e01143ad875f0e3a00bc009819f055e00740268fe925160c246a38d991b021ae4171803a809b001c6cf8013003a02041548057005e011438287030eb61d7c6d780630de601342728da10c8e438c36380c3196d018e7ef8006803b367c009868309e63f1400e804d83d2001c1578045055236646c08d8f1fae13b4272830f00d208bc6d38dad1b520134075850d024211ac1de903907b2370c97781031abe0ea40c4401d8d06367c7e2800700260abc0cf80f501124a2c00e82a900c606240228d471b3236046c796b91abd018e02283a91189015e2ed80128077289c0948b1c802700bc341871d002616b401d812309e6015c55681cd0afe006202bc5950076004c2d6802f1b3e1a0c00384f3034a001c38e879b155900ee0098d9f000e1c740d28029027e5784088801880531d6c3af86b88033367c00380450e061c2407696c705e90056003871d033204fa009cd9f000e1d6c2f280f909da0694157827f002d0026003871b20c5001e009871b092a00246cf80130bc234dc0038da71ae2009c2698041008a1d6c3af86eb1b5207046f38d5e802700242a180068013001c0229642800f018c0138595000e01140048d371b2e018c00c8013002a00a401e807b0f560adc032871b0e321c741248dad0daa35c46c78177061a297c51584a9005e13cc5b88a76805300540558007008a002469b8d9700c6006400987190e3a015c0148d8b1ade354c8ef81111aba22541d583af02ea297c8118a2a80531c6c3ad875f0e3a1b546b886b91b1e36cc09f91df04fa4a34a98811105e6028c6af8d9525e205d435d8da1132636ba00ac0091b5a02ac69b8063004e006400980450e0a1c0c3ad875f0e3a005431186430c8e12e415b8d8f00761ae409f928d042608846fc802880771c6c38c871d007a01f41d481f50446052200ac019000e1b540558045001234dc6cb806500c6004c38c8015007601ec3d5904900ee36446c1830d028a0ea40fa84551b4612946e18db12a06358203bc0451b2e01ec3d687b70f561f5c03b8d7300f2233403f40799ae6011438c875f0e3a58a403c88cd1a7a03bc0e28d65020e02346c2830305860b74326805f005e1b1a046c32b03064c4c6c640798e361c6438e9271155607ec5064077808a365c03d87b310221eac032871b0e321c74186807700f2023469d8d4d012a49c45558fcb14190256077809520921f5c0e28d63020e02a46ba832b1d3a060c6be8d7f03c6482a054c719206244241d48d7908aa07d2046c30d008a365c38c8145075207d4223834305b6088c38d87190e3a05240ca407980f61eb43db81c280ef01ec3d687b70f5641240e1871d027e072438c8d3b045e05141d481f508aa023200ac75b0ebe1c746c78db3002a1eacae0807b1a8e00f403b86b8802b0c3403280151b5e14342529033076e36846b381e71ab2357a00ac83b20920c34381875b0ebe07c4877852f1b4200a435c803d00f61ecc4088079075240c41448d95002a0cac9288e9d1ea236ac32684be80f307c4186871b0e321c740fa8149088e087c1a18ed705b636542908235221e18fc6af4029808a1c6c38187090eb61c643af871d027e477c13e81c9251a044418283d5065637740fa4007808a004c15d80790e321c745d78045001234dc6cb80630032004c38d875b01520c34014844707ca0ff4232834700e6104c407836f0f5e1fcc879807b000e00f4020828b07261cc440a8821076a42546b48d4b1ada4e0cb2e40298032002400980631a6e01e405487190e3a2ebc01490bd075205146d68d71016a31cc52287530252192205ac71d175e0ea40a2830d00ca009c38d8385112a112405a802f11862dc468d40b58e32162c6758d050a9e00144348d2a815301146cb8d8b1ad602d4062803d015206746a740c580f61eac3d987b50f92204442c87cd1152361c6c680c507d6427c6f08d90818b1c6438e8baf217a0ea41e08d5703b205d4451815714be054c392810d204502d622383fd015201ec3d987b5102221641a380b50a7502a638d871d007200f40208d4f1b1243040a04079808a002469b8d9700c60064009871b0e321c740558079088e0f941fe845500e602a416d80c51b0e0c3c1a3880f0f5e570403d803d00fd031638d871d061a0d1c40787af0fe643ccae0807b000e00f40468d4d1aa214841d690d31a9102a60228d970eb61d7c1a4880f0f5e1fccae0807b000e00f403f86b9011b1c7409f9043039234e431f8d4480ff1c7469e80771a9d01e6022801300f20ada01dc03d007600fc6a680a91a7501e60098d8f015601140048d371b2e018c00c830d011a0d1440787af0fe601fc3fb816f00f1023600c80ab1a6e018c38d871d05b614845d782490eb61d7c0469083204230741f588bd14e604a435c408d8e321c745d7871b1a32031406c959d00fa1eac04690490bda)) (q (ReplayFast.packedGroup 6 0xbc0364045805e01da008c011008a01ca03bcc21138e29da039c39b14ae006e00d839b00db0194458881729622fd2032d0151c65015e1fe8860808b015c3a58045000e53141fe878f0d2246142c7869d0166066c19182c5073e42642038133025a217409b868080af001c053804504461e3c008874b00ae405445888172b521d84031812300ca2ddc039839304920d5c92991d31f8e0c2c05281c705ee5822032c00702464f241cd900d1835018e111805fa552003202bc39b0036330202ac0070d910116008839b002e09248418ab28033001c9e440118736029c5d4400d801a006461f400d801a0114053878915b20044111858d0b2e2fcc5d38c9f14aa0dbc399814f2ba6208c1da8413294d01362e78026808b164c006401980a62e9c00c8597001900660088bf3001a295402a804d008a106409494b10de2205c03488330b1a050c225833d00310156006804d04a629542c986fb004d01461b7841910310136022805100222c8c4948a55009a0032028c011000e00343c38071233e01445f98cb3008a295464f812f196101462c6800c809b04a40a1858d16a901160068a55196e163464f800d00222fcc39a81290a9e021a01dc0e709390046274800d996a015c65a8011001a4f3c1d0400d823a0032008cb49000e1b24006ccb5001a18d41d08cb5005e32cc0088cb10076004465a800f0ea622cc65b8721008a520c1a08cad001a32d465b94830e421d4c4578fc3235622dc3d1945725a607a428682db1162223c5b8824f2d4226946f9404598ae316c343838304d90036008804500a201545a48cb500761d4c45d8839116e1e8c8108c5719e6508c006833d0176104c0268cf080ab32d402a80570022011465a806300be520a031ccb50076003c3a988bb107222c44028c5b16be508c7da83832385017e65a87210076004400787531162205c0288045115e3f0c447805f067a316c1c791ab07061bf4209895d0811017e65a87210076003c3a988af1f8622dc3d188b1111e2ccc4948b5f06720d048d5945725a60e0c209841d0a1a12748e2840b0ad60a0a02ac62b196901460228cb5007600443a988bb107222dc3d1805317222eb458c9423001a0cf48488413177e0136a41868313c632da022c04500a62f0a022ccb5071a03243158007007632d40088d01001e1d4c4578fc31162223c40b838f0dfa0db40228cfb238a091c65b4045800e32d401d8011001e1d4c4588817071e0db41c680c913ba17dc0368022802332d40298051008a032402289dd15b20de40038679196a00ec0228c5d13ba014467a8c130e4e43540268fcb04920042026c007008a32d401d867921aa32dc6098c5d19f656643419304808b00ec61f8cb5008a0134810805f202a22bc7e188b70f4622ec1478055164624a40808b5d070601947e286d709e61b64209841b083a03ac286840b093a15ac050405580aa2b6433c827906f232d402f80550cf209e43908763007600464d783f90021013665a805f202a22bc7e1805300762e44031807717064c1496a8683009901de02f806300a625341bc8ad880cb0a5c34195b880c7001c01d8053172232d480a88bb107222dc3d1872116320cf412a944f2122544c5df84130d062e0c2ff829707061d1438b864b21520f6c2c3815e80bf32d402bc02f196d01160288045196e014c5de803b18ae193465a8ad9012e2d6c0748c0d0e820ba2022c05113a632d456c9015115e22ec7e1805706f2011202bccb5202a22ec41c88b70f4600ec62b8b5b067a02ec12a95130d0633c4add8c0c80ab09240288053196a2e9c5b88cac80a300ec61f8cb3196a00bc3ee8265049232d40288055196e1c840668007196a17e411f964b15b218d459187531162205c1c783830dfa3abc0118b5516ba4d8c2218413004e072c248910c80ab18d40298b190ea622c445b88050f4618ac05f4051996a18d4029872700b6092402880cd21062c62028ccb50c6e2f0a026d599177d011656c8c0d0076315c65a8083196e08f496a8165177900ee028803b0cde013201dc03b00a632d400d8cb7008a40541b6838311620e6c40b8c0d177a33c4679813126d501360268cb480a332d47d3804d873600ec6564045807632d400d8cb715b2088c80a878f116222bc855888f1f860e6c67891c519e500ee270803b196a2b6402995350f1e088c5e190ab0c6e304a01dccb5003632dc56c878f04462ddc0298bad215618dc60840298916009a00ec0e705e1006666b953519b500560298bca802720bc43883d1082e01a41d84011801e0b3c33c840d27720b3400b400981ce07741784007802201143ad875f0dd600240038d9f055e001c27284eb099e00446d980071b52369c6c082a90aee363a004c0090022001c3ad87190ebe1c740c7928b0b323f942c193431b6636a407d96270bc21ae40e985028013002400985d7002a133c2ed8011008a36cc6af8d991b5a36a46b8806703b20c446f080eb0a1621641e840158e36009c6d680e51b51004e00480070e32139496e96170afa16640d28027008a3f043af80110e0a19ac38d871901ee24146ce40098022001c38287190012367c00984ed015a166415492750125004e00a8d9e8013006400e801311a2002400880450eb61d7c377871b1b6636646d68da70daa256200ec00709ca36a200ccd9f094200449a188d1000e) (q (ReplayFast.packedGroup 6 0x40544588817087a0044001801b0066008c022800c804700cc0118011202a22c440b801b0e42000c036805b04920e54032812300de01ec50b406f80b609240668bd68067008c008801b0e42000c019805b15120ad4557403380da000c00d805b00662a32011c0032a6a008c5704045a102027a011c0030c56000c00890151162205c11f806d072a048c03b401b802240544588817000601b400d805b04920994841800d15620e3c1b68ebe803701cc0089015115e3f0c458888f000654d41c1801b04ca09d40068ebf0046473456f869315b9008e80a88b70f46155c7618023122a241c47f82551231006e02d80028023000c02d8003002200bca9a801b00da01143a988bb107222c440b8805001a0e0c039824904ca0e5475f812902562b2454a8b0d067a0272022c02f17fd006e001863700d90046001805b049200bc0368003210654d402d801117fe00cc5a94011805e334a001c06d004a089c0018011008a088c2c5859500de01e400d8a3280f34054458881700964032037c06d005e009453b8c212cfa338a022c2270006003c0298161008a08741688078808b01b40128045000701b411380030252048c3a988bb107200bc029927300de08742c090b9001901be11380030097048c02f40038ea622c440b806d111e089c0178053004a0e441b6800d1b6e58fca71804b0372000c21c84370dce0afc0378cb9289a32ea036c26300a600bc5d9800d0106014c0368baf013216b42dd933126722eb405a8023175502d6041964b0cee02ec886409980a62ebc04f80991759027e11f82f904ca016a04cd015115e3f0c390864d290646ac19984131f8e3cac007408380a600945d4406d804a54d4036406f9982009603782fd004a14fc02a802f0cf20264042406f80de020c01780250cf2026404f80250cf21d4c4578fc3116221ec24b82cf08261b7c00680d90805027e0378083005e009433c809915ca021606c800c80df014c0068753116221ec0178085013e18342b18567004a183c124801709121234457888f102e058405a87210f3e0db40128753117620e4458888f03723cac2078413086e0afc16588c306ea16b4278806f22a25a749bf8c44816b0b6c66789bd17660e0c0dc8f2b0722103c21b83730596096c1ba409f8ea622ec41c88b1102e1bf42f58c4515be32c485c80530246090a042c42f0049020e02a802480ff168c0064025804a0e6c039c3e5084a21840d9402585fa00bca23818100e6182c0068003870606e4795800312ca5bdc0d5840f086e266c11283752d3a073c012859b0cd2480c85f807f016a0f3c29b407385fa00bca238181001a06e400185c123520e2c2ed807280f30034039c1b912ca06ac06e404b87065414025400383725bdc97f800305aa266a00cc31709f1001e12c91d301c6088c1ab8fc707721e3c2938447000e01cc02982230f3612541ff837b026a297a003c357044649bc00c85ad06ae3f1c20982230f1e149c02980e3000e230c1cd8c2114ee2f2cb3e858b19c5001e111878f01c6014c1ab800701063f1c18580a3003207f448180790b7a027c06a407980f2474a00cc78f0446038c029852706ae001c041801923a63f1c1ff8903206e0adc196853d1dea454c0b38cb480f30ffc65a4007800e13b481b4007810a474c15482af2192038c11183571f8e0ee41ff878f0a4e006448185ad2c0a10d404295e50826014c26782230b1613943228749000e039452f8cc71e4a01e478a81711df50396461839b00f2459c53b4007800e5782071c78f0465037e0dc906c81bb5a7401b40d983720b3c1f9840d2afe0d344f540c9835a4ee2062c4931039023624c952f0bf20232041c0832a61030e6ea8026800b00140064007800e182205fc0070b4101c600380708177001c13940b9800e25f205ac007078502b600384588157001c42e40a9800e5a42053c0070dc102860038298812f001c86a4095800e375a049c0072315023600382188113001ca0c4087800e4842041c00721cd0206003876080ff001c38b407d8e665ac203cce991cfe3a7c73c85771d4d01deb5b800c80cb04a437c93948023014c03282fd0e960044567800c802301cc032816f00fa048c0088077010201e203bc079260a1fd428d80768023001c0178011001e019417e807300fa04cc33c812d0d92056c0918083202a22bc7e1807f26ee1a0c8b0408380ca004403f8081805e1c9c3a788b1102e40345d9407f801e0bf41f98bf280f301e49ad407d85fa01ee10e805e80ef1064393874f117620e445788211f8601dc58a894124ae112ca6d80e7066a13e203ccb7f0dea2c82039c02700ca00442458073000a01e417e874b0e9a22c442d8acf043a163c61e854f253e15a203cc7210e4e2f82039c011187d0196008807300a631040b7802f00ca253c5c28bcb08323ef48f288c31f8a22ec0ee851b1072544c073831109f101960b7802f00ca22bc45d8fc310422fd40178cc100ef3d1c841804906de1c9caee8839270a4c1420c88c3243e0594a898ff50a360c440ee8625050a039c1ce83df25c901ce008804500db014c5d44045805e011403982db00da019445d8839115e20847e18a3311e64d845209311051e512ca89830d0a1d01ce017804500ca22ec41c88af1f8601b451988f326c2287c520931108963f148f281dd06760cd428d84f880db) (ReplayFast.packedGroup 6 0x11e0558081012e001c03c80170bba073cb4e92f72022011a03cc07301d61402039c0ab0126025c00380d101ee005c00687110e2a039407f85250a52102c20791a91fe24fc420982bf0142186c0084065ab2a005a02cc0eb01f60402003c005000d00ae34391ab206a0d52003c0ed000d006e1dd8c7080230114001809900f6069c999802e800f001ca23802b0036073c0e8821d00b2003400880172a5e477caf0870d0e2a03949dc80bf273613bc2cc4059800e511c00d81cf00ca088402c4065881a102c1638715133603dc00b401b800e511c05280a300ca03dc03980f1003501ce0039447014a0194051805880cb004400b80eb06b9016600383e701ee197c02c802e80570df47ab82770056103c1ae82c701d6040400b80f903fa266c9fe89a680b3104c02280ed081e1c5438787130706040400b84f12736011c84f9337065a192c04c4047881e10340fe91c0801b03b4006402586c2005a011c091004a1e3c05580231f8e40dc1118903008e109c29e8059018203b439d40598f1e011c01290371206008c7e384270a7a019434883e50446038c4f58dff04fe06d420385230ce6181c31c85ff053a0162032c02303e6019406080ed01c501963c78047004a40dc48180231f8e109c29e80730032019403c809f082614cc34883e50446014c4f580f32a763c2c02280532a62517c04c83810d1600ba03cc181000501ce0118fc7004a40dc48185490a8227aa032c019000e0212031c0bb0109009600c8023004a0d7c042402580a60064032802500e6104c00c83e50b5a018c037802f0e5a1ea480640738032008c096402580460064348808480470064011805300c9008e00c8073004602b41b1809d00c601e41b7900d102a3f0c41085ad06c6021448180e3230a07dc2098dd32026402c2e1802480f3021407181f7026201ba011c019025e008c03c874306ca1e3c7d380c7028e162c07285e50ab21622063c0530032019406380ad003201bc031872d06de403440a882101b20ed2063c073003200ba03cc0ad01ae01e43c7846308520d441d180c680f30064481807881af006409740c780321662056c01906ca01cc011835106c61e3c152845308b650b405580ad01a2031c366865b0cba035c2f2854b09c6191c386807e818f008c152845b08a650b405680d106c60d9400c878f018e035e0fb80e30109031e2f293190a9502b61a8878f1ba6031c322852b0bc501ce011878f1dce10ac1fb969e804701cc00c80850f1e008a048c019010901ce055801900a602b4032809906ae01cc1c0806f013219dc02285ef06ca01ec031900d06de206c40a879f111a3f0c2a6865109e201fc2d68365012102b600c835700a602640318065000601b42f492348073117c52b401987fe014c031878f003249843858e93027e4634b6a811301c5006606b858d0b2652b41ff805300c61e3c06e82231206001c3cd8691230a5b54056813902da1ff40718681092a374c0da84070c9a064c28380c70ac200e47458f1b1c1a3b4cb328f811ec2525c0ec8873003100e6029813d0282477ca4b801f007252547a781451c0a1e2c6f88dbb05c2224a0a2c10b1e3a379c76a413d9b82042c74640dd87fe014c031808281af0ffc02980632a86020e09f8e9280c7018c029813d028a08a404183ff02920c4c06b953501ba0fd49388a2b13fe00a410640d780c6014c0a2822901060014a568a0d07fe04f43c785031e6e054c20991ad08c20ccc36c889d10f6055c938867701ad055e01492c882a7018c02981450452020ca568a0d027a3cdc0028aad0a061ca40a4831307fe08ac3b488cb0f461b6419987e1050209120a2c0630f1e05141ff94ad000a165c0298aad141a1ca48bf846708c6140c79b8333082622843b4414980c6014c2cb88dd0b1a04e20a2c063010904f602980630b2616540414137837a4012098c78f0166240c1f286911ba6170c09c405980b20ada031c12300c504be1118084825b3f1c04241219856232208ec053172904660838f88822b16643c381118b3218443ac402789b6009a086c4d1004d042e2698026820f1354013410589ae009a03ac075004d040e2538026801b169c00641018b52003207fc4fb001903ee27e800c81f313dc00640f78b7a0032078c5c1001903be2dd800c81db06e400640eb8aba0032074c55f001903962ab800c818f034406340e3800e0e7a06fc51f22450376029820a818f031c34740d9a3b2021206ac419021503361c583d68007000c65f40bb8006542a05ac003091d027e0018cd0813b000c52f40998006331a048c0030d1102160018ae28107000c555407b80063c9203cc003123901be0018bfc80db000c5a8406580062ec202dc003195101160018ccc8067000c624402f80063352012c00319dd008e111842b0122045200dd55301a9005e2d2800c802306dc006400f84d609c2001c00f0c6a000a007c011004a295c0178025198201b439093dd0492005c036800d0252006c0088003005e014c012816100aa03640dc800f2522104c46185ad01be08048bd811918c9006e0018025000e2b6a008c0030c6a089c008800300aa163c1f58595004e014c0018161005e009465e8cc11942153c22e801b070632e465d8269267900460298003044e05840088085001d006e13083788023494c001c00300361384008800300da)))) (q (q (ReplayFast.packedGroup 6 0x130201ac5e90072093c12b80e7006a094c1b7872d007a01a403595dd104e222c317403d81ce00e40ee836f05e202dc96a87e5118e23241048817104a104201ac1dd06de1cb428d9377118e232440b88a7104a40344428171006900e62f4841906de1cb4a559311200a48547ae824f04ae231c0ec80e7102e4034842803587be1f8c10440319992334c3428cce801f00c4346818c800f01e4039807b001e04b4a9a800700a603dc06395df02d605a402b80cf06b63ada007c06300f60334003816b01a205a404b80c1019e575405e800f1d6e06ec07d400f80c6001c03995de800f044401a806300f601cc002800f0af2132c07c80071c15003e03d8053001e00e4002803500c601cc0218045009a046c7078f73007a038c0988de71e390136029807b001e04fc002911d06fe038c0984045808600e401a800f00c601ec039800500a63b54768811b01c604c488e404380f6014c007803906260014556803500c601cc0268f4f0086011476e4043801e01ec039800500863b52026d28b00a63edc15182a703be0c044ff4043a5163dcc72980e3008604c478e817103b2036a022ca0d0236040c314817129f602d201cc05300f6003c041403580a6003c03d813f000a3a4c019caad0626106400c400f801e04340888073009e04340078035006617840398045026600e2022c00f00c2033404b870f0006102430b813a8073044403d8073000a038ca4a80031e22091201ac07b00a601cc785400f8222018c039810d00f603340298035022a025c022804d0e16003c07780391bca528c02e812681df18748359530807301cc03d80391efd003e0398063022a01342eb807b00aa03c407280ef001e00e208ac073019a12ea007c073000a1b1c0078ede81df018c03d8073000a59947698f791efa15bc2a28ca314c638c45334035821a17847c4811100c601cc0028045006a034e07c84ca806b17847c482210222018c03d8073019a025c022870f0992132c160803501a6091415c8003081203bc17d82d8821b01cc03d928b00a604347eb8602821b01cc03d8063022215e494580530c0617847c4810d1efd0446031807b00e60452086c10d1f0900ce031807b00e6033408880328063332c6698697198900b607c90e2803f00c4016801f0c720b5c336413384ca439200cc0190429047600c811c80074df4001411f823e000a098c019078d045e08b8002825f086c001412d8b9a000a08cc1ef0005044e00c880882031dfc00140fd80324d8207dc0190ba503e600c88ee81ef405c00140f380323c4a078c9f3000503be00c968e81d7244c00140e980324f42072d5e30005038e00c8ce881bb0064a6440d9803246a206bc019157d03363c3800281931d5400140c78e72000a060c737000502fe3c280028177006463140b5803230f2059c01912fd02be00c8b8c815b006462040ab80323192053c0190889029600c8a3a8147006452040a18032291204fc0191731027600c8b9281370064636409980322dea04bc7590005024e00c8b348123006459c408b80322612044c7570005021e00c86e48103000c157808a80cb000c15282ab01f90166076840c802f014c00185930006163400180591f120fb400b808108021ff449d8413145601943cd832f2706528c69680ed2d39019604080170826176c03240859fc20032040c00300b23e241f68a9680b3000c00c8f89080228ac00b841907da018c61e814f00b23bda032c0ed00c9016600187872a063c5c2f240178006163400187631f1210041f68059002e3e42012c00307da10048ed95030049005e00180190f0e020407685e5002e084c0574059800600647c48401027e01cc51583ed0ec6016449e8ce9078e0cbc158928b055e0aa43c680851d4628acb7c8312810b3b3471b8ebb1d823ba4117802904bd01660018f89080204fc51583ed1d2a0c4c54f814f1dc6476c0b5836100b1020600c88ef19d207f42ed865f01020334202949a8103006447785aa80f7165c001400f8052003a03cc2d3000501ce2c9800280df3f84262847d00fd01b6274800280c71634001405b87da000a00cc0030b2e0062019c92b0065015e0188521024d011e3888088808b0114710810d1c45011608281071f3500ce0368f84804750b433c80c9059e4ee4ab489af04f6103405382cc800f24acafb8f71020a3dd2001c085000e000c369878f00462cb402b80b31c4e5b2c2ca8351015605b46ff800c805f153c395879e800f021405a802f008e00cc001806f067a001c1c18063008a016c343872b281a03b48c140038006027a037c003013e00140178007008a011c019947f00dd000e042809300061d7491d406d8232385202cc0f1002d00de076801680230dbc3968830800f000c33b80108007001c001401b817a084c0d8925e800f001c076801100b206ac00d88a50816103c19486610c02003408092fd01ee03a4112899b006e04cca4d401b81da06ac02c80110152001c38a837d0716005c080820f01ee026c3308037081a5a743f78223043a266c67c801a8007000c0038180808f001c036401181da025c00880ab288d00460408073002206ac02c80470e2a03a4205840f006e0ca419340478bb2005a008c00700221c44389870b010d00460038047001a040438a840b081e3fc40038241057e104c38680ef0126025c30d86990021) (ReplayFast.packedGroup 6 0x1cc00b401b80360cf458a401b8d5a2eaa00bc001000a2ecc000801b00da00c403180cd02de005c01b910d0cee41740808047097a008402793830119005e000801b00da00c40668017006a00de5d68b7f28fe2c5201ac0050cee17e4080824b2a4100c600080ae805f188c00881031df647d4779401b80da00043dd80010036018c066800500e6014c5ea8bb90832053c09b8aa90b5a03b401b89390e2a036200dc053013d0006036803100020014558838d02de03b400d802f01b100c607280010062153c078806d17f22fd403980290ad22204932403180c600040368bf0805f1c541c5814d006d0006002836f000200bc0458063016a053c399854f2ba61f44411886502f205ec805807d0ae615d40ee80e10632145c0be83d0805f00bc40a94b0805f1cb4000836f1042218c03180b5005e053c805807d0a9e574c2b98421083e08dc2ba87d10b5e189c0bc817b01c20c7200fd00d103a1f4c0a78179040a0dbc40a8821201610540a8807d0e66218c40f82370e02032c2ba85170c4e0c72000d00d103a217c40a882106de001403180010ad21bdc2a795dd195600768068817106620544108fc3110a1bc498893770832052c28d831b089600ec226400180c6403440a8fc3103e0dbc2b1804f00e6007400f86f10e5a4ddc14087010d0600042f386431945007e03180051955007640e87d3102a218c0a787330aea042c0bd4011803a01b400880010d2e1a3461380038cee000a00ec00100da1a340088697184e307400e80e51651007600085e900da1a3400887bb00f6007451b401180a61a5c008868301d654d4036807b00021a5c0548a351836478c593801d825248d2000c053003e0004346801d013d007e031800100a601ec515807308321a34311801f1772053c08180cd026e30ac2d68835089a08042f2802501be3bca00fc00100a6007634b801181522eb2004c5650ac60c941c84001800200f40088069003e00042f4836f0d421a34351872908320024442805d003a20cc453856d00c600c2008c00106de1a8c02484191fea00444118825102e20d4984803508950126000803d86de1ca4039802700521a7a00fd4a100031a5c3468001003e02ac05480ba804f018c05a401f80021a3434b953501361a0c33b8027102a007c41085f9230e02cc1b79369105201ec050803d016a031c04a403d8752188c341856b2016053c03e914f0eca18a4779953f1f65009e358930880031a5c346800100f6009c1b78815200220840248ff4804f54d4984824920ba52c4540400180020dbc34b86a10d1a1a8c3948683004e01a43128285007a221402490011112403402892af296215b4118405180021a0c39486a30d1a1a8434b802700924004984825100d21894142803d110a0dbc444810f0a9a4034199833b00a23d742d681e7090600dc03f846915f62be407f92c5249501460ec908507be12da024c7290d461a8400080690c4a0a1401e8885083220d4464844d08964c4419d81dd06de012480688150f3e15b424e404982e213e201ec41906de208c3d38825102e229c4678835261240340849311089a112c12881dd067610fc24188130aaa16ca013c41906de3fd44118825102e20d4225833300f6009ca588a72804f02fc37586751975002e4d7956922c20b3c08987131549000634b868d0d06000400580ab01d6024a005d53501364c84048400186de1a3435187290832009c0338001001602c4aee88c1104a097441a87eb2176112a013c6830d1a1a5c028803d08320dbc35086a30e5200247fa88850c4a0a14314805d03ce00744198835102e229c424839126120424024825d0fce162c3e483b707e2055403a846f004d0076226801d089501461b786970d421a3435187290d06014402d405d9eba00749574051aa6a106403d80eb143e24b4028405b883201ec02d805d2642288c49a805080bb01ec20c89e900a229ca02dc07b08322a044fa80518012402a01ec03d19ce2d649908ce0807b54d40758b56806302d420c836f0d2e1a34341803d089620cc40b839100a204a4018405180f604a4533403d8d4202d4394841929421a8c346805b00d20024442801d1eba0dbc2268833102e0e442f488a7007a014200ec1d9003900263d38825119e20d43b5844d0012112a02dc5e906de10643948011076618ec0ee8827104a222c41a862f089601ac00e4031aa6a02fc05a807b00a603ac5158a6514c6287433a82530dd60ccc7dd400f801e00c2003c081000d01660328006804b00940034057830a001a027c0c9000d01361588006808f0abc003404389de030a006c04300e6125400640459d4600866e581071d3d003600381a3001a01cc2f080f300c6176c03780e901860aa483c80f51bda3b2c205400d800e068c04480c1000a01cc03185e1001a01c4097804525160aa415882af23a20c0401086990e22011c7f0834a808f176c03f40458bb61784022806300e60214061400d800e011410985e100c60304039800500b600347f080c301ba0aa432286471bda011a006c5db001901160398495008701cc00280072a6a068c2fb80c100c6176c08b804301e601bca1c4043800e016c0608063022e068cb3c85f70426010ca0382950482029c02c4043acf2014c010938300ed00f628d856d03ce042443d8257049e4b242d9846f07b221b201cc2870622)) (q (ReplayFast.packedGroup 5 0x574c3e8882310ca05ec0bc900b00fa15cc2ba80e109560fbc3d796e3007e0104062839280231cc41b78a77014623cc07e8a630022500c9bb84c10072153c46388c9119e0a14a638817104a219c41c85f10c4e40340a8844d0ae204ac09280e70b5e120a00bc017001a00541b78005000601b403d8a77014603f4008900928064ddc26082490666231c4678281102e20e415b900d089a4a2c09192710402074a00bc00d002a001400180170032018c6714019801a005400b8013004d005e398836f0a9e053c08195d3011d0056036800317ea000403680b915610026a589229005200242b44013802224ba006ca9d000254d405c8ba8800754d4000c07b00020014530800d002a004c000801700da000c52d8a1b28fe28c200bc0f10025005600080a480270034002800100a628ac03680a500c6298452b8a3114a623a41b784190e5a153c06a90e9114e286c2f580e514b500360008a5c800f106480686f1102a205c7e1882110664ddc988888508961134008851b0622079c07384cd0026277c352400180a6001c0948000800f018c0038005001a01b40188098801b001c000816f000a0ea401987fd002a2eec0a7800d179e005c039816f02063bcc2f0857912563bdc6ed81051dd9005e039811502063bca006c005075205bc00380010066048c0064015800a001c1d4816f000200cc3fe8123083202d40108073005e0474006c00d00bd001e039816f0002048c00b800700be3cda003c017000a0004003816f00962ab2003c0150036053c031801702de00040918025005e017c5068019000e49c401484951dd9001e091816f000e59e402c81bf067a27fa00dc063002e00040918a9f004a05bc3cd8844802f05bc031801507523c5c0068005002e2f3c5dd814f02063b940698ef2802f001400a8063001a005c015801108ea0474072801a80570034100802b29fa0472015c16f07523c5c100802b209a02d2015c14f005d005e5ea8bcd17720044081814f024247fa00ac06d16fd0006000806d00a62dfc031805300da00040028015002e2eb401a8bb300a601b45c08ba50a9e053c43485af0b622ebc057894101e246ac9ec8ba911920d0419c802b0f7e30aa01ac0af0063506c5d9401781ca0056000824d00e601b4002803101f6044c043804d00a6005c000816f00c605ac01a8015013a2e145db84191db100d60318029006a3a64422914b0bc2011201ac16f2706126c2628135218a010a018c01700a600045d4800100a601b400b816f006a126c743802500c600c473340358052000474c8f6b00c6014c03680571dda00c6010833d07f50086029806d0132053c05a401780a6) (q (ReplayFast.packedGroup 3 0x18c008800d2cc6295c650854f003e01b45fa4001800201540028001000e047c0c04005800a01b403d800d0022002400a800b13ca29bc0098c18801700245fb8029001a002c83a9308801700340048253169a092400a807b000e0044007916b004600b4005400f8012003402a8a59001e24ba009c129002500560048cc8800f01ec0008adb002201b450380050da600340948ab1000e2b92009c1430039004600080d7017202b2004c01100e600540068009002201cc006801500520834000807b02310026094836f0011004600a8005000601b403d800d002e162c008801919c6004c05a401982521cc41b7854f029e) (ReplayFast.packedGroup 0 0xe6014c001800100f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33376 : (runProg 6 (evenMask 217) (s33376,get4 s33376 0) p33376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h84 h93 h94 h102 h106 h108 h112 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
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
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s33376 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3524,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,(R Z4736 u14 14),Z758,Z758⟩,⟨(R u84 Z1440 84),(R Z5473 u45 45),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u121 Z2547 121),(R (R Z6816 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u84 Z183 84),Z3782,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z917,Z4898,Z917,Z917⟩,⟨(R u65 Z1703 65),(R (R Z5660 u38 38) u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2821 u102 102),Z7107,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z386,(R Z4058 u14 14),Z386,Z386⟩,⟨(R Z1123 u94 94),(R Z5048 u14 14),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z1920 u102 102),(R Z5832 u45 45),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7360 u28 28) u52 52) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z573,Z4461,Z573,Z573⟩,⟨(R u121 Z1271 121),Z5318,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2223 108),(R (R Z6394 u52 52) u116 116),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u126 (R u112 Z3293 112) 126),(R Z7747 u28 28),(R u126 (R u112 Z3293 112) 126),(R u126 (R u112 Z3293 112) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u112 Z799 112),Z4780,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1572,Z5498,Z1572,Z1572⟩,⟨(R Z2612 u116 116),(R (R Z6861 u52 52) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3829,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z998 84),(R (R Z4944 u14 14) u45 45),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1765,(R (R Z5719 u38 38) u102 102),Z1765,Z1765⟩,⟨Z2842,(R (R Z7161 u52 52) u116 116),Z2842,Z2842⟩⟩,⟨⟨Z436,(R Z4119 u14 14),Z436,Z436⟩,⟨(R u71 Z1161 71),(R (R Z5211 u38 38) u102 102),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2012 71),Z5866,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),(R Z7450 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4518 u38 38) u102 102),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R Z1337 u94 94),Z5358,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2339,(R (R Z6594 u52 52) u116 116),Z2339,Z2339⟩,⟨Z3333,(R (R Z7810 u52 52) u116 116),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3644,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z849 65),Z4832,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1597,(R (R Z5602 u38 38) u102 102),Z1597,Z1597⟩,⟨(R Z2660 u116 116),Z6958,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3875,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1044 u29 29),(R Z4985 u14 14),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1805,(R (R Z5742 u38 38) u102 102),Z1805,Z1805⟩,⟨Z2866,Z7222,Z2866,Z2866⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4269 u38 38) u102 102),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1202,Z5253,Z1202,Z1202⟩,⟨(R u112 Z2064 112),Z6058,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z3057 121),Z7539,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z647,(R Z4590 u45 45),Z647,Z647⟩,⟨Z1373,(R Z5393 u45 45),Z1373,Z1373⟩,⟨(R u112 Z2431 112),(R Z6738 u28 28),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z891 84),(R (R Z4858 u38 38) u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1654 u94 94),Z5638,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2755,(R Z7043 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z339 7),Z3983,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1082,(R (R (R Z5009 u14 14) u38 38) u102 102),Z1082,Z1082⟩,⟨Z1848,Z5804,Z1848,Z1848⟩,⟨Z2913,Z7258,Z2913,Z2913⟩⟩,⟨⟨Z535,Z4323,Z535,Z535⟩,⟨Z1224,(R Z5289 u45 45),Z1224,Z1224⟩,⟨(R Z2131 u106 106),Z6230,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z7644 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4644 u45 45),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1423,Z5442,Z1423,Z1423⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6780,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3534,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z780 u14 14) u48 48),(R Z4742 u14 14),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5479,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2556,(R (R Z6837 u52 52) u116 116),Z2556,Z2556⟩⟩,⟨⟨Z189,Z3787,Z189,Z189⟩,⟨(R Z938 u20 20),(R Z4922 u14 14),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u42 Z1720 42),(R Z5684 u45 45),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2828,(R Z7128 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u1 Z396 1),(R Z4074 u14 14),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1128 u94 94),(R Z5053 u14 14),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1981 7),(R Z5837 u45 45),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z7412,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z577,(R (R Z4470 u38 38) u102 102),Z577,Z577⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5325,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2241,Z6418,Z2241,Z2241⟩,⟨(R u126 Z3303 126),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u112 Z803 112),Z4786,(R u112 Z803 112),(R u112 Z803 112)⟩,⟨(R u93 Z1582 93),Z5506,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2632,(R (R Z6881 u52 52) u116 116),Z2632,Z2632⟩⟩,⟨⟨(R Z295 u102 102),Z3837,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z1004 84),(R Z4949 u14 14),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1779,(R (R Z5723 u38 38) u102 102),Z1779,Z1779⟩,⟨Z2853,Z7181,Z2853,Z2853⟩⟩,⟨⟨(R u42 Z456 42),(R Z4221 u45 45),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨(R u71 Z1169 71),Z5219,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u71 Z2019 71),Z5871,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z7463,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R (R (R Z4523 u38 38) u45 45) u102 102),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1341,(R (R Z5367 u38 38) u102 102),Z1341,Z1341⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6646 u52 52) u116 116),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3341,(R (R Z7825 u52 52) u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3654,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z864,Z4837,Z864,Z864⟩,⟨Z1614,(R (R Z5606 u38 38) u102 102),Z1614,Z1614⟩,⟨(R Z2664 u116 116),(R (R Z6980 u52 52) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z3883,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1053,(R Z4990 u14 14),Z1053,Z1053⟩,⟨Z1815,(R (R Z5746 u38 38) u102 102),Z1815,Z1815⟩,⟨Z2873,Z7231,Z2873,Z2873⟩⟩,⟨⟨Z497,Z4278,Z497,Z497⟩,⟨(R Z1208 u20 20),(R (R (R Z5260 u38 38) u45 45) u102 102),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u112 Z2076 112),Z6102,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3069,(R (R Z7566 u52 52) u116 116),Z3069,Z3069⟩⟩,⟨⟨Z689,Z4614,Z689,Z689⟩,⟨Z1378,Z5405,Z1378,Z1378⟩,⟨(R u112 Z2435 112),Z6745,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3722,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z899,Z4875,Z899,Z899⟩,⟨Z1659,Z5642,Z1659,Z1659⟩,⟨Z2764,Z7069,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4005 u38 38) u102 102),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5025 u14 14),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1857,Z5813,Z1857,Z1857⟩,⟨(R Z2925 u116 116),Z7267,(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z543,(R Z4338 u45 45),Z543,Z543⟩,⟨Z1228,Z5299,Z1228,Z1228⟩,⟨(R (R (R u42 Z2160 42) u44 44) u58 58),Z6294,(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R (R u42 Z2160 42) u44 44) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R (R Z7695 u28 28) u52 52) u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4681,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1427,Z5450,Z1427,Z1427⟩,⟨(R u57 Z2509 57),Z6788,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z787,(R Z4748 u14 14),Z787,Z787⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5484 u45 45),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6843 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3805,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z947 84),(R Z4933 u14 14),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1741,Z5698,Z1741,Z1741⟩,⟨Z2832,(R Z7134 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4080 u14 14) u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1139 7),Z5193,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1990 7),Z5856,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z7418,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4483 u45 45),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5344 u45 45),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2277 108),Z6446,(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3317,(R (R Z7789 u52 52) u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),(R (R Z4802 u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1586,(R Z5590 u45 45),Z1586,Z1586⟩,⟨(R Z2638 u52 52),Z6905,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u7 Z303 7),Z3859,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1013 84),(R (R (R Z4955 u14 14) u38 38) u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1789,(R (R (R Z5728 u38 38) u45 45) u102 102),Z1789,Z1789⟩,⟨Z2857,Z7197,Z2857,Z2857⟩⟩,⟨⟨Z472,Z4231,Z472,Z472⟩,⟨(R u71 Z1175 71),Z5238,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2024,Z5974,Z2024,Z2024⟩,⟨(R u57 Z3033 57),(R (R Z7472 u52 52) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z4531 u38 38) u102 102),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1362 u28 28),(R (R Z5371 u38 38) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2420,Z6706,Z2420,Z2420⟩,⟨Z3355,(R (R Z7848 u52 52) u116 116),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z881,Z4848,Z881,Z881⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5620,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6993 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z3895,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1060 93),(R Z4999 u14 14),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1819,(R (R Z5750 u38 38) u102 102),Z1819,Z1819⟩,⟨Z2877,(R Z7248 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z512,Z4290,Z512,Z512⟩,⟨(R u84 Z1213 84),(R (R Z5266 u38 38) u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z6134,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z7610 u52 52) u116 116),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4627 u45 45),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1388,Z5412,Z1388,Z1388⟩,⟨Z2443,(R Z6754 u28 28),Z2443,Z2443⟩,Z3433⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3754,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z904 84),Z4890,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u1 Z1672 1),Z5649,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2770 u125 125),(R (R Z7080 u52 52) u116 116),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4014,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1106,(R (R Z5031 u14 14) u45 45),Z1106,Z1106⟩,⟨Z1871,(R Z5823 u45 45),Z1871,Z1871⟩,⟨(R Z2929 u116 116),Z7275,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨Z547,Z4359,Z547,Z547⟩,⟨(R u57 Z1244 57),Z5307,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2210 u44 44),(R (R Z6342 u52 52) u116 116),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3256,(R Z7733 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z740 71),Z4697,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1431 84),(R (R Z5455 u38 38) u102 102),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2521 57),(R Z6796 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z795,Z4771,Z795,Z795⟩,⟨Z1560,Z5494,Z1560,Z1560⟩,⟨(R Z2607 u116 116),(R (R Z6854 u52 52) u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3825,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,(R Z4939 u14 14),Z958,Z958⟩,⟨(R Z1761 u102 102),Z5704,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2837,(R (R Z7150 u52 52) u116 116),Z2837,Z2837⟩⟩,⟨⟨(R u65 Z424 65),(R Z4112 u14 14),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1146 7),(R Z5200 u45 45),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1996 7),Z5860,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7444 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z586,Z4502,Z586,Z586⟩,⟨Z1317,Z5349,Z1317,Z1317⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z6526 u52 52) u116 116),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3323,Z7800,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3619,Z35,Z35⟩,⟨(R u1 Z827 1),Z4811,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u93 Z1591 93),Z5596,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2656,(R (R Z6915 u52 52) u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z318 71),Z3863,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z4964 u14 14),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1797,(R (R Z5738 u38 38) u102 102),Z1797,Z1797⟩,⟨Z2862,Z7208,Z2862,Z2862⟩⟩,⟨⟨Z483,Z4254,Z483,Z483⟩,⟨Z1191,Z5244,Z1191,Z1191⟩,⟨(R (R Z2052 u38 38) u48 48),Z6034,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u121 Z3047 121),(R Z7512 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z4546 u38 38) u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1366 u28 28),Z5387,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2426 u48 48),Z6720,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z885 u20 20),(R (R Z4854 u38 38) u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1641,(R Z5627 u45 45),Z1641,Z1641⟩,⟨(R Z2745 u61 61),(R (R Z7020 u52 52) u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z3955,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1072,(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),Z1072,Z1072⟩,⟨(R (R Z1839 u44 44) u52 52),(R Z5791 u45 45),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7252 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z519,Z4306,Z519,Z519⟩,⟨(R u84 Z1220 84),Z5282,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2123 121),Z6202,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z3119 u116 116),Z7624,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4635 u45 45),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1392,Z5434,Z1392,Z1392⟩,⟨(R u112 (R u108 Z2486 108) 112),Z6759,(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,Z3443⟩⟩,⟨⟨⟨Z163,Z3775,Z163,Z163⟩,⟨Z908,Z4894,Z908,Z908⟩,⟨(R u65 Z1695 65),(R (R (R Z5655 u38 38) u45 45) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2807 126),(R (R Z7093 u52 52) u116 116),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z367 71),Z4038,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1114,(R Z5043 u14 14),Z1114,Z1114⟩,⟨Z1909,(R Z5827 u45 45),Z1909,Z1909⟩,⟨(R u57 Z2941 57),(R (R Z7290 u52 52) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4426 u38 38) u102 102),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R Z1256 u29 29),Z5312,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨(R u108 Z2217 108),Z6366,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3260 u125 125),(R Z7741 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z748 71),Z4719,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u84 Z1435 84),(R (R Z5460 u38 38) u102 102),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 Z2538 121),Z6811,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3527,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z764,(R Z4738 u14 14),Z764,Z764⟩,⟨Z1443,Z5475,Z1443,Z1443⟩,⟨(R u121 Z2548 121),Z6818,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u84 Z184 84),Z3783,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z928,Z4901,Z928,Z928⟩,⟨(R u65 Z1704 65),(R (R Z5661 u38 38) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,(R Z7108 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z387,(R Z4060 u14 14),Z387,Z387⟩,⟨(R Z1124 u94 94),(R Z5050 u14 14),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z1921 u102 102),(R Z5833 u45 45),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z2949 121),(R (R Z7375 u52 52) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z574,Z4463,Z574,Z574⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5319 u45 45),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 Z2224 108),Z6398,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u126 Z3294 126),(R Z7749 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3574,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 Z800 112),Z4781,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R Z1574 u29 29),Z5501,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2613,(R (R Z6867 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨Z287,Z3830,Z287,Z287⟩,⟨(R u84 Z999 84),(R Z4946 u14 14),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1767,(R (R Z5720 u38 38) u102 102),Z1767,Z1767⟩,⟨Z2843,(R (R Z7165 u52 52) u116 116),Z2843,Z2843⟩⟩,⟨⟨Z440,Z4206,Z440,Z440⟩,⟨(R u71 Z1163 71),(R Z5214 u45 45),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2013 71),Z5868,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),(R (R (R Z7451 u28 28) u52 52) u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u108 Z591 108),(R (R Z4520 u38 38) u102 102),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1338,Z5362,Z1338,Z1338⟩,⟨(R (R Z2342 u110 110) u125 125),Z6598,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3335,(R (R Z7815 u52 52) u116 116),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3645,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z854 65),Z4833,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1598,(R (R Z5603 u38 38) u102 102),Z1598,Z1598⟩,⟨(R Z2661 u116 116),Z6964,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3880,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1046,(R Z4986 u14 14),Z1046,Z1046⟩,⟨Z1808,(R (R Z5743 u38 38) u102 102),Z1808,Z1808⟩,⟨Z2868,(R (R Z7225 u52 52) u116 116),Z2868,Z2868⟩⟩,⟨⟨(R Z491 u106 106),(R (R Z4270 u38 38) u102 102),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1203 u20 20),Z5256,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u112 Z2073 112),(R Z6062 u28 28),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z3058 121),Z7541,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z679,Z4598,Z679,Z679⟩,⟨Z1374,(R Z5394 u45 45),Z1374,Z1374⟩,⟨(R u112 Z2432 112),Z6740,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3386⟩⟩,⟨⟨⟨Z88,Z3716,Z88,Z88⟩,⟨(R u84 Z892 84),Z4870,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1655 u94 94),Z5639,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2757,Z7046,Z2757,Z2757⟩⟩,⟨⟨(R u7 Z340 7),Z3986,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1088,(R (R (R Z5010 u14 14) u38 38) u102 102),Z1088,Z1088⟩,⟨(R u108 Z1849 108),Z5806,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2914,Z7260,Z2914,Z2914⟩⟩,⟨⟨Z538,(R (R Z4326 u38 38) u102 102),Z538,Z538⟩,⟨(R u84 Z1225 84),(R Z5290 u45 45),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6238,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3211,(R (R (R Z7650 u28 28) u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z720 7),(R Z4646 u45 45),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1424,(R (R Z5443 u38 38) u102 102),Z1424,Z1424⟩,⟨(R u112 (R u108 Z2499 108) 112),Z6782,(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3545,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z781 u14 14) u48 48),(R Z4745 u14 14),(R (R Z781 u14 14) u48 48),(R (R Z781 u14 14) u48 48)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5480,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2560,(R Z6839 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z194,Z3789,Z194,Z194⟩,⟨(R Z940 u20 20),(R Z4925 u14 14),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u42 Z1726 42),(R Z5685 u45 45),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2829,(R Z7129 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4077 u14 14) u38 38) u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1132 7),(R Z5054 u14 14),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1984 7),Z5853,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z7413 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z578,(R (R Z4471 u38 38) u102 102),Z578,Z578⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5340,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u112 (R u108 Z2273 108) 112),Z6430,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨(R u126 (R u112 Z3304 112) 126),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3610,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u112 Z804 112),(R (R Z4788 u38 38) u102 102),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u93 Z1583 93),Z5507,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2634 u52 52),(R (R Z6883 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R Z296 u102 102),Z3841,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z1007 84),(R Z4950 u14 14),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1782,(R (R Z5724 u38 38) u102 102),Z1782,Z1782⟩,⟨Z2854,Z7191,Z2854,Z2854⟩⟩,⟨⟨(R u42 Z460 42),(R Z4222 u45 45),(R u42 Z460 42),(R u42 Z460 42)⟩,⟨(R u71 Z1171 71),Z5220,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2021 71),Z5872,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3030 57),Z7465,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R (R (R Z624 u14 14) u29 29) u45 45),(R (R (R Z4524 u38 38) u45 45) u102 102),(R (R (R Z624 u14 14) u29 29) u45 45),(R (R (R Z624 u14 14) u29 29) u45 45)⟩,⟨Z1355,(R (R Z5368 u38 38) u102 102),Z1355,Z1355⟩,⟨(R Z2347 u125 125),(R (R Z6666 u52 52) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3351,(R (R Z7830 u52 52) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3656,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z869,(R (R Z4838 u38 38) u102 102),Z869,Z869⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5607 u38 38) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2665,(R Z6982 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z328 71),Z3884,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1054 93),(R (R (R Z4991 u14 14) u38 38) u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1816,(R (R Z5747 u38 38) u102 102),Z1816,Z1816⟩,⟨Z2874,Z7241,Z2874,Z2874⟩⟩,⟨⟨Z499,(R Z4282 u45 45),Z499,Z499⟩,⟨(R u84 Z1209 84),(R (R Z5262 u38 38) u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R Z2079 u102 102),Z6110,(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3071,(R (R Z7576 u52 52) u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z700 u110 110),Z4618,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1379,Z5407,Z1379,Z1379⟩,⟨(R u112 Z2437 112),(R (R Z6746 u52 52) u116 116),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3750,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),(R Z4877 u45 45),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1663 1),Z5645,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2766 u125 125),Z7071,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4006 u38 38) u102 102),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5026 u14 14),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 Z1859 108),Z5814,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2926 u116 116),Z7269,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z544,Z4347,Z544,Z544⟩,⟨Z1232,Z5301,Z1232,Z1232⟩,⟨Z2189,Z6298,Z2189,Z2189⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7710 u52 52) u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),Z4682,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1428 84),Z5451,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u57 Z2512 57),(R (R Z6791 u52 52) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3555,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u112 Z788 112),(R Z4749 u14 14),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1553,(R Z5485 u45 45),Z1553,Z1553⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6845 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3806,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z948 84),(R Z4935 u14 14),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1754,Z5700,Z1754,Z1754⟩,⟨Z2833,(R (R (R Z7135 u28 28) u52 52) u116 116),Z2833,Z2833⟩⟩,⟨⟨(R u65 Z418 65),(R Z4086 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1141 7),Z5196,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1992 7),Z5857,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z7420,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z583,Z4490,Z583,Z583⟩,⟨(R (R Z1312 u28 28) u58 58),Z5346,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6450,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨Z3318,Z7790,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z819 1),Z4807,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1588,Z5593,Z1588,Z1588⟩,⟨Z2651,Z6906,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z304 7),Z3860,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1017 84),(R Z4960 u14 14),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1791,(R (R (R Z5729 u38 38) u45 45) u102 102),Z1791,Z1791⟩,⟨Z2858,(R (R Z7200 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨Z477,Z4239,Z477,Z477⟩,⟨Z1182,(R Z5239 u45 45),Z1182,Z1182⟩,⟨Z2030,Z5998,Z2030,Z2030⟩,⟨(R u57 Z3034 57),(R (R Z7488 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z629,(R (R Z4535 u38 38) u102 102),Z629,Z629⟩,⟨(R Z1363 u28 28),(R (R Z5372 u38 38) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2423 u45 45) u48 48),(R (R Z6710 u52 52) u116 116),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3357,(R (R Z7852 u52 52) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z882,(R (R Z4850 u38 38) u102 102),Z882,Z882⟩,⟨Z1637,Z5622,Z1637,Z1637⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6994 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z3915,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1062,(R Z5000 u14 14),Z1062,Z1062⟩,⟨Z1822,(R (R Z5751 u38 38) u102 102),Z1822,Z1822⟩,⟨Z2878,(R Z7249 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z514,Z4291,Z514,Z514⟩,⟨(R u84 Z1215 84),(R (R Z5267 u38 38) u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u57 (R u42 Z2093 42) 57),Z6150,(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z7613,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4628 u45 45),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1389,Z5415,Z1389,Z1389⟩,⟨Z2444,Z6755,Z2444,Z2444⟩,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z905 84),Z4891,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1689 65),Z5650,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2771 u125 125),Z7083,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z364 71),Z4025,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1108,(R (R Z5034 u14 14) u45 45),Z1108,Z1108⟩,⟨(R (R Z1893 u38 38) u45 45),(R Z5824 u45 45),(R (R Z1893 u38 38) u45 45),(R (R Z1893 u38 38) u45 45)⟩,⟨(R Z2930 u116 116),(R (R Z7276 u52 52) u116 116),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z548,Z4366,Z548,Z548⟩,⟨(R u57 Z1245 57),Z5309,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2212 u44 44),Z6350,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3257,(R Z7734 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z742 71),Z4706,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1432,(R (R (R Z5456 u38 38) u45 45) u102 102),Z1432,Z1432⟩,⟨(R u57 Z2524 57),(R (R Z6804 u52 52) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z796,(R (R Z4773 u38 38) u102 102),Z796,Z796⟩,⟨Z1562,Z5495,Z1562,Z1562⟩,⟨(R Z2608 u116 116),Z6855,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3826,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z961,(R Z4940 u14 14),Z961,Z961⟩,⟨(R Z1762 u106 106),Z5705,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2838,Z7153,Z2838,Z2838⟩⟩,⟨⟨(R u65 Z427 65),(R Z4114 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1148 7),Z5206,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1997 7),Z5861,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7445 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u108 Z587 108),Z4506,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1322,Z5351,Z1322,Z1322⟩,⟨Z2332,Z6530,Z2332,Z2332⟩,⟨Z3325,(R (R Z7801 u52 52) u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3620,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z828 1),(R (R Z4827 u38 38) u102 102),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u93 Z1592 93),Z5597,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2657,(R Z6936 u28 28),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z319 71),Z3864,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4965 u14 14),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1799,(R (R Z5739 u38 38) u102 102),Z1799,Z1799⟩,⟨Z2863,Z7210,Z2863,Z2863⟩⟩,⟨⟨Z487,Z4256,Z487,Z487⟩,⟨Z1196,Z5246,Z1196,Z1196⟩,⟨(R Z2055 u48 48),Z6046,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z3048 121),(R (R Z7520 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u93 Z637 93),(R (R Z4547 u38 38) u102 102),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1368,Z5389,Z1368,Z1368⟩,⟨(R u112 Z2428 112),(R Z6721 u28 28),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z886 u20 20),(R (R Z4855 u38 38) u102 102),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1649,(R Z5628 u45 45),Z1649,Z1649⟩,⟨Z2746,(R (R Z7025 u52 52) u116 116),Z2746,Z2746⟩⟩,⟨⟨(R u7 Z336 7),(R Z3974 u14 14),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,(R (R (R Z5006 u14 14) u38 38) u102 102),Z1076,Z1076⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5793 u45 45),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7254 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z522,Z4310,Z522,Z522⟩,⟨(R u84 Z1221 84),(R Z5286 u45 45),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2125 121),Z6206,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3200 126),(R (R Z7632 u52 52) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4636 u45 45),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1393,(R Z5435 u45 45),Z1393,Z1393⟩,⟨(R u112 (R u108 Z2487 108) 112),(R (R Z6762 u52 52) u116 116),(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3445⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3776,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z909,Z4895,Z909,Z909⟩,⟨(R u65 Z1698 65),(R (R Z5657 u38 38) u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2809 126),Z7100,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4042,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1115,(R Z5044 u14 14),Z1115,Z1115⟩,⟨Z1911,(R Z5829 u45 45),Z1911,Z1911⟩,⟨(R u57 Z2945 57),(R (R Z7292 u52 52) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4427 u38 38) u102 102),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u121 Z1265 121),Z5314,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2219 108),Z6370,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3261 u125 125),(R Z7743 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z749 71),Z4729,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1436,(R (R Z5461 u38 38) u102 102),Z1436,Z1436⟩,⟨(R u121 Z2541 121),Z6812,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3528,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z775,(R Z4739 u14 14),Z775,Z775⟩,⟨(R u93 Z1485 93),Z5476,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2550 121),(R Z6819 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u84 Z186 84),Z3784,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z932,Z4903,Z932,Z932⟩,⟨Z1706,(R (R Z5662 u38 38) u102 102),Z1706,Z1706⟩,⟨Z2826,(R Z7118 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u1 Z389 1),(R Z4062 u14 14),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1126 u94 94),(R Z5051 u14 14),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z1922 u102 102),(R Z5835 u45 45),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z2951 121),(R (R Z7381 u52 52) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z575,Z4465,Z575,Z575⟩,⟨(R u121 Z1276 121),Z5321,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2228,Z6402,Z2228,Z2228⟩,⟨(R u126 Z3301 126),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z801,Z4782,Z801,Z801⟩,⟨(R u93 Z1580 93),Z5502,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2626,(R (R Z6872 u52 52) u116 116),Z2626,Z2626⟩⟩,⟨⟨Z290,Z3833,Z290,Z290⟩,⟨(R u84 Z1001 84),(R Z4947 u14 14),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1770,(R (R Z5721 u38 38) u102 102),Z1770,Z1770⟩,⟨Z2848,(R (R Z7170 u52 52) u116 116),Z2848,Z2848⟩⟩,⟨⟨(R u42 Z450 42),(R (R Z4211 u38 38) u102 102),(R u42 Z450 42),(R u42 Z450 42)⟩,⟨(R u71 Z1165 71),Z5216,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2016 71),Z5869,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),(R Z7452 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u108 Z592 108),(R (R (R Z4521 u38 38) u45 45) u102 102),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1339 u94 94),(R (R Z5364 u38 38) u102 102),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6602,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3337,(R (R Z7817 u52 52) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3649,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z856 65),Z4835,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1604,(R (R Z5604 u38 38) u102 102),Z1604,Z1604⟩,⟨(R Z2662 u116 116),Z6968,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3881,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1049 u29 29),(R Z4987 u14 14),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1813,(R (R Z5744 u38 38) u102 102),Z1813,Z1813⟩,⟨Z2869,Z7227,Z2869,Z2869⟩⟩,⟨⟨(R Z492 u106 106),(R (R Z4271 u38 38) u102 102),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨(R Z1205 u20 20),Z5257,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u112 Z2074 112),Z6066,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u121 Z3059 121),(R (R Z7544 u52 52) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z680,Z4602,Z680,Z680⟩,⟨Z1375,(R Z5395 u45 45),Z1375,Z1375⟩,⟨(R u112 Z2433 112),Z6741,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3718,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),Z4872,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1656 u94 94),Z5640,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2758,Z7048,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z341 7),Z3990,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R (R Z5011 u14 14) u38 38) u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u108 Z1853 108),Z5810,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2920,(R (R Z7263 u52 52) u116 116),Z2920,Z2920⟩⟩,⟨⟨Z540,(R (R Z4327 u38 38) u102 102),Z540,Z540⟩,⟨(R u84 Z1226 84),(R Z5291 u45 45),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u46 (R u42 Z2143 42) 46),Z6242,(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3231,(R (R Z7676 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z722 7),Z4673,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1425 84),Z5448,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u112 (R Z2504 u110 110) 112),(R Z6783 u28 28),(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z784 u14 14) u48 48),(R Z4746 u14 14),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5482 u45 45),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6840 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3801,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),(R (R (R Z4926 u14 14) u38 38) u102 102),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u42 Z1732 42),Z5694,(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨Z2830,(R Z7130 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4078 u14 14) u38 38) u102 102),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u7 Z1135 7),(R Z5055 u14 14),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1986 7),Z5854,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),Z7416,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u108 Z579 108),Z4478,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1288,(R (R Z5341 u38 38) u102 102),Z1288,Z1288⟩,⟨(R u112 (R u108 Z2274 108) 112),Z6438,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u126 Z3305 126),(R (R Z7774 u52 52) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3611,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z805,Z4794,Z805,Z805⟩,⟨Z1584,Z5508,Z1584,Z1584⟩,⟨(R Z2635 u52 52),(R (R Z6899 u52 52) u116 116),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z297 u102 102),Z3854,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u84 Z1008 84),(R Z4951 u14 14),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1787,(R (R (R Z5726 u38 38) u45 45) u102 102),Z1787,Z1787⟩,⟨Z2855,(R Z7192 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z467,Z4229,Z467,Z467⟩,⟨(R u71 Z1172 71),Z5235,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2022 71),Z5958,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),(R (R Z7466 u52 52) u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4529 u38 38) u102 102),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1358,(R (R Z5369 u38 38) u102 102),Z1358,Z1358⟩,⟨Z2401,(R (R Z6682 u52 52) u116 116),Z2401,Z2401⟩,⟨Z3352,(R (R Z7832 u52 52) u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3661,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z871,Z4845,Z871,Z871⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5617 u45 45),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2719,(R (R Z6990 u52 52) u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z329 71),Z3885,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1056,(R Z4997 u14 14),Z1056,Z1056⟩,⟨Z1817,(R (R Z5748 u38 38) u102 102),Z1817,Z1817⟩,⟨Z2875,Z7243,Z2875,Z2875⟩⟩,⟨⟨Z500,(R Z4284 u45 45),Z500,Z500⟩,⟨Z1210,(R (R Z5263 u38 38) u102 102),Z1210,Z1210⟩,⟨Z2083,Z6114,Z2083,Z2083⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R Z7592 u28 28),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4625 u45 45),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1384,Z5409,Z1384,Z1384⟩,⟨Z2439,Z6752,Z2439,Z2439⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3752,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),(R Z4881 u45 45),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u1 Z1666 1),Z5647,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2767 u125 125),(R Z7072 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4007 u38 38) u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1103,(R Z5028 u14 14),Z1103,Z1103⟩,⟨(R u108 Z1862 108),Z5815,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2927 u116 116),(R (R Z7270 u52 52) u116 116),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨Z545,Z4350,Z545,Z545⟩,⟨Z1235,Z5302,Z1235,Z1235⟩,⟨Z2202,Z6318,Z2202,Z2202⟩,⟨Z3246,(R (R Z7716 u52 52) u116 116),Z3246,Z3246⟩⟩,⟨⟨(R u71 Z736 71),Z4683,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u84 Z1429 84),Z5452,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u57 Z2516 57),Z6794,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3563,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u112 Z791 112),(R Z4750 u14 14),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1558,(R Z5486 u45 45),Z1558,Z1558⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3823,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z950 84),(R Z4936 u14 14),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5701,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2834,Z7140,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z421 65),(R Z4104 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1143 7),(R (R Z5197 u38 38) u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u7 Z1993 7),Z5858,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R (R Z7421 u52 52) u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z584,Z4494,Z584,Z584⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5347,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u112 (R u108 Z2286 108) 112),(R (R Z6486 u52 52) u116 116),(R u112 (R u108 Z2286 108) 112),(R u112 (R u108 Z2286 108) 112)⟩,⟨Z3319,Z7795,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3616,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z4809,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1589,Z5594,Z1589,Z1589⟩,⟨Z2652,Z6910,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z316 7),Z3861,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4962 u14 14),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1792,(R (R (R Z5730 u38 38) u45 45) u102 102),Z1792,Z1792⟩,⟨Z2859,Z7203,Z2859,Z2859⟩⟩,⟨⟨Z478,Z4241,Z478,Z478⟩,⟨Z1184,Z5241,Z1184,Z1184⟩,⟨Z2036,Z6002,Z2036,Z2036⟩,⟨(R u121 Z3045 121),(R Z7502 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4539 u38 38) u102 102),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1364 u28 28),(R Z5382 u45 45),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2424 u45 45) u48 48),Z6717,(R (R Z2424 u45 45) u48 48),(R (R Z2424 u45 45) u48 48)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z883,(R (R (R Z4851 u38 38) u45 45) u102 102),Z883,Z883⟩,⟨Z1638,Z5624,Z1638,Z1638⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R (R Z6999 u28 28) u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z3931 u38 38) u102 102),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1064 93),(R Z5001 u14 14),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1825,(R (R Z5752 u38 38) u102 102),Z1825,Z1825⟩,⟨Z2888,(R Z7250 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z515,Z4294,Z515,Z515⟩,⟨Z1217,(R Z5277 u45 45),Z1217,Z1217⟩,⟨(R u57 Z2097 57),(R (R Z6162 u52 52) u116 116),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u108 Z3107 108),Z7615,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z705,(R Z4630 u45 45),Z705,Z705⟩,⟨Z1390,Z5416,Z1390,Z1390⟩,⟨Z2453,Z6756,Z2453,Z2453⟩,Z3439⟩⟩,⟨⟨⟨Z159,Z3757,Z159,Z159⟩,⟨(R u84 Z906 84),Z4892,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1692 65),Z5652,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2800 126),Z7084,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4030,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1109,(R (R Z5035 u14 14) u45 45),Z1109,Z1109⟩,⟨(R Z1897 u45 45),(R Z5825 u45 45),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z2939 57),Z7277,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z551,Z4421,Z551,Z551⟩,⟨(R u57 Z1250 57),Z5310,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2213 u44 44),Z6354,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R Z3258 u125 125),(R Z7736 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z745 71),Z4709,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1433,(R (R Z5458 u38 38) u102 102),Z1433,Z1433⟩,⟨(R u57 Z2525 57),(R Z6808 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u112 Z797 112),Z4775,(R u112 Z797 112),(R u112 Z797 112)⟩,⟨Z1563,Z5496,Z1563,Z1563⟩,⟨(R Z2610 u116 116),Z6856,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z247,Z3827,Z247,Z247⟩,⟨Z969,(R (R (R Z4941 u14 14) u38 38) u102 102),Z969,Z969⟩,⟨(R (R Z1763 u102 102) u106 106),Z5707,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2839,Z7155,Z2839,Z2839⟩⟩,⟨⟨(R u65 Z428 65),(R Z4116 u14 14),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1149 7),Z5207,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2007 71),Z5862,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7446 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u108 Z588 108),Z4508,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1328,(R (R Z5352 u38 38) u102 102),Z1328,Z1328⟩,⟨Z2334,(R Z6538 u28 28),Z2334,Z2334⟩,⟨Z3326,(R (R Z7806 u52 52) u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3632,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z840 65),Z4829,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u93 Z1594 93),(R (R Z5599 u38 38) u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2658,(R Z6949 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z320 71),Z3866,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z4979 u14 14),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1802,(R (R Z5740 u38 38) u102 102),Z1802,Z1802⟩,⟨Z2864,(R (R Z7213 u52 52) u116 116),Z2864,Z2864⟩⟩,⟨⟨(R Z488 u106 106),Z4266,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1197,(R (R Z5247 u38 38) u102 102),Z1197,Z1197⟩,⟨(R u112 Z2061 112),Z6050,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z3055 121),(R (R (R Z7529 u28 28) u52 52) u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4549 u38 38) u102 102),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1370,(R Z5391 u45 45),Z1370,Z1370⟩,⟨(R u112 Z2429 112),Z6724,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3712,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z887 u20 20),(R (R Z4856 u38 38) u102 102),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1652,(R Z5629 u45 45),Z1652,Z1652⟩,⟨Z2748,(R (R Z7036 u52 52) u116 116),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z337 7),(R Z3976 u14 14),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,(R (R (R Z5007 u14 14) u38 38) u102 102),Z1077,Z1077⟩,⟨Z1845,(R Z5794 u45 45),Z1845,Z1845⟩,⟨Z2907,(R (R (R Z7255 u28 28) u52 52) u116 116),Z2907,Z2907⟩⟩,⟨⟨Z525,Z4321,Z525,Z525⟩,⟨Z1222,(R Z5287 u45 45),Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z6214,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3201 126),(R Z7633 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4640 u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1421,Z5437,Z1421,Z1421⟩,⟨(R u112 Z2490 112),Z6763,(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3446⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3778,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z910,Z4896,Z910,Z910⟩,⟨(R u65 Z1700 65),(R (R Z5658 u38 38) u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2813 126),Z7104,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4046,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1118,(R Z5046 u14 14),Z1118,Z1118⟩,⟨Z1914,(R Z5830 u45 45),Z1914,Z1914⟩,⟨(R u57 Z2946 57),Z7325,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4434,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5315,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u108 Z2220 108),Z6378,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R u126 Z3291 126),(R Z7745 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z751 71),Z4731,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u84 Z1437 84),(R (R Z5462 u38 38) u102 102),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u121 Z2542 121),Z6813,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3530,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z779 u14 14),(R (R (R Z4740 u14 14) u38 38) u102 102),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u93 Z1487 93),Z5478,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u121 Z2551 121),Z6831,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u84 Z187 84),Z3786,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z935,(R Z4921 u14 14),Z935,Z935⟩,⟨Z1712,(R Z5682 u45 45),Z1712,Z1712⟩,⟨Z2827,(R (R Z7126 u52 52) u116 116),Z2827,Z2827⟩⟩,⟨⟨(R u1 Z392 1),(R Z4072 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1127 u94 94),(R Z5052 u14 14),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1977,(R Z5836 u45 45),Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z7398,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4469 u38 38) u102 102),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u121 Z1277 121),Z5324,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,Z6414,Z2230,Z2230⟩,⟨(R u126 (R u112 Z3302 112) 126),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u126 (R u112 Z3302 112) 126),(R u126 (R u112 Z3302 112) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3577,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u112 Z802 112),Z4783,(R u112 Z802 112),(R u112 Z802 112)⟩,⟨(R u93 Z1581 93),Z5503,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2629,(R (R Z6876 u52 52) u116 116),Z2629,Z2629⟩⟩,⟨⟨Z294,Z3835,Z294,Z294⟩,⟨(R u84 Z1002 84),(R Z4948 u14 14),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1773,(R (R Z5722 u38 38) u102 102),Z1773,Z1773⟩,⟨Z2852,(R (R Z7172 u52 52) u116 116),Z2852,Z2852⟩⟩,⟨⟨(R u42 Z455 42),Z4218,(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R u71 Z1167 71),Z5218,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2018 71),Z5870,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z7461,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z593,(R (R (R Z4522 u38 38) u45 45) u102 102),Z593,Z593⟩,⟨(R Z1340 u94 94),(R (R (R Z5365 u38 38) u45 45) u102 102),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6622 u52 52) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3339,Z7824,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z859,Z4836,Z859,Z859⟩,⟨Z1606,(R (R Z5605 u38 38) u102 102),Z1606,Z1606⟩,⟨(R Z2663 u116 116),(R Z6972 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3882,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1051 93),(R Z4989 u14 14),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1814,(R (R Z5745 u38 38) u102 102),Z1814,Z1814⟩,⟨Z2872,(R Z7228 u28 28),Z2872,Z2872⟩⟩,⟨⟨Z493,(R (R Z4272 u38 38) u102 102),Z493,Z493⟩,⟨(R Z1207 u20 20),(R (R Z5259 u38 38) u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2075,(R (R Z6094 u52 52) u116 116),Z2075,Z2075⟩,⟨(R u121 Z3060 121),Z7547,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z683,Z4610,Z683,Z683⟩,⟨Z1377,(R Z5396 u45 45),Z1377,Z1377⟩,⟨(R u112 Z2434 112),Z6743,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3719,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z897,Z4873,Z897,Z897⟩,⟨(R Z1658 u94 94),Z5641,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2761,(R (R Z7051 u52 52) u116 116),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z342 7),Z4002,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5021 u14 14) u45 45),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u108 Z1855 108),Z5811,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2924,Z7265,Z2924,Z2924⟩⟩,⟨⟨Z541,Z4334,Z541,Z541⟩,⟨(R u84 Z1227 84),Z5298,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R Z6286 u52 52) u116 116),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7687 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4679,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1426,Z5449,Z1426,Z1426⟩,⟨Z2507,Z6786,Z2507,Z2507⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z785,(R Z4747 u14 14),Z785,Z785⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5483 u45 45),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6841 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3803,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z945 84),(R Z4928 u14 14),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1735 u38 38),Z5696,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2831,(R Z7132 u28 28),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z4079 u14 14) u38 38) u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1137 7),(R Z5056 u14 14),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1987 7),Z5855,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z7417,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u108 Z581 108),(R Z4482 u45 45),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5343,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u112 (R u108 Z2275 108) 112),(R (R Z6442 u52 52) u116 116),(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u126 (R u112 Z3306 112) 126),(R (R Z7780 u52 52) u116 116),(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),Z4796,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1585,(R (R Z5587 u38 38) u102 102),Z1585,Z1585⟩,⟨(R Z2637 u52 52),Z6903,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R Z298 u102 102),Z3858,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u84 Z1010 84),(R Z4953 u14 14),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1788,(R (R (R Z5727 u38 38) u45 45) u102 102),Z1788,Z1788⟩,⟨Z2856,Z7195,Z2856,Z2856⟩⟩,⟨⟨Z469,Z4230,Z469,Z469⟩,⟨(R u71 Z1174 71),(R (R Z5236 u38 38) u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2023 71),Z5962,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z7469,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z626,(R (R Z4530 u38 38) u102 102),Z626,Z626⟩,⟨Z1361,(R (R Z5370 u38 38) u102 102),Z1361,Z1361⟩,⟨Z2418,(R (R Z6702 u52 52) u116 116),Z2418,Z2418⟩,⟨Z3353,Z7834,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z873,Z4847,Z873,Z873⟩,⟨(R (R Z1631 u28 28) u64 64),Z5619,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2735,(R Z6992 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),Z3886,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1058 93),(R Z4998 u14 14),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1818,(R (R Z5749 u38 38) u102 102),Z1818,Z1818⟩,⟨Z2876,(R (R Z7246 u52 52) u116 116),Z2876,Z2876⟩⟩,⟨⟨Z503,Z4289,Z503,Z503⟩,⟨Z1212,(R (R Z5264 u38 38) u102 102),Z1212,Z1212⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6118,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z7595 u28 28) u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4626 u45 45),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1385,Z5411,Z1385,Z1385⟩,⟨Z2440,Z6753,Z2440,Z2440⟩,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3753,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z903 84),Z4889,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u1 Z1668 1),Z5648,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2769 u125 125),Z7077,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4008 u38 38) u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1105,(R (R Z5030 u14 14) u45 45),Z1105,Z1105⟩,⟨(R Z1867 u116 116),Z5816,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2928,Z7273,Z2928,Z2928⟩⟩,⟨⟨Z546,Z4358,Z546,Z546⟩,⟨(R u57 Z1239 57),Z5305,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z6330,Z2207,Z2207⟩,⟨Z3255,(R (R Z7732 u52 52) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z739 71),Z4691,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1430,Z5453,Z1430,Z1430⟩,⟨(R u57 Z2518 57),Z6795,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u112 Z794 112),Z4769,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1559,(R Z5487 u45 45),Z1559,Z1559⟩,⟨Z2605,(R Z6847 u28 28),Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3824,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z952 84),(R Z4937 u14 14),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5702,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2836,Z7145,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z422 65),(R Z4107 u14 14),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1145 7),Z5199,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1995 7),Z5859,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7422,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u108 Z585 108),Z4497,(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1316,Z5348,Z1316,Z1316⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6514,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨Z3321,(R (R Z7796 u52 52) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),Z4810,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u93 Z1590 93),Z5595,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2655,Z6912,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z317 7),Z3862,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4963 u14 14),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1794,(R (R (R Z5731 u38 38) u45 45) u102 102),Z1794,Z1794⟩,⟨Z2860,Z7204,Z2860,Z2860⟩⟩,⟨⟨Z480,Z4251,Z480,Z480⟩,⟨Z1186,Z5243,Z1186,Z1186⟩,⟨Z2049,(R (R Z6022 u52 52) u116 116),Z2049,Z2049⟩,⟨(R u121 Z3046 121),(R (R Z7510 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z632,(R (R Z4543 u38 38) u102 102),Z632,Z632⟩,⟨(R Z1365 u28 28),Z5384,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2425 u45 45) u48 48),Z6719,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z884,(R (R Z4853 u38 38) u102 102),Z884,Z884⟩,⟨Z1640,(R Z5626 u45 45),Z1640,Z1640⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7014 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z334,Z3939,Z334,Z334⟩,⟨(R u93 Z1067 93),(R (R (R Z5003 u14 14) u38 38) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1831,(R Z5790 u45 45),Z1831,Z1831⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7251 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z518,Z4303,Z518,Z518⟩,⟨(R u84 Z1219 84),Z5279,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2121 121),Z6182,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u108 Z3116 108),(R (R Z7616 u52 52) u116 116),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4632 u45 45),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1391,(R (R Z5432 u38 38) u102 102),Z1391,Z1391⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6757,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3441⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3763,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z907,Z4893,Z907,Z907⟩,⟨(R u65 Z1694 65),(R (R Z5654 u38 38) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2803 126),Z7087,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4032,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1112,(R Z5042 u14 14),Z1112,Z1112⟩,⟨Z1908,(R Z5826 u45 45),Z1908,Z1908⟩,⟨(R u57 Z2940 57),(R (R Z7285 u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z557,Z4423,Z557,Z557⟩,⟨(R u57 Z1251 57),Z5311,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2216 108),Z6358,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R Z3259 u125 125),(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z746 71),Z4711,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1434 84),(R (R Z5459 u38 38) u102 102),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u121 Z2535 121),Z6810,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z798,Z4778,Z798,Z798⟩,⟨Z1571,Z5497,Z1571,Z1571⟩,⟨Z2611,Z6860,Z2611,Z2611⟩⟩,⟨⟨(R Z268 u14 14),Z3828,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u84 Z997 84),(R Z4943 u14 14),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R (R Z5717 u38 38) u45 45) u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2840,(R (R Z7156 u52 52) u116 116),Z2840,Z2840⟩⟩,⟨⟨(R u65 Z431 65),(R Z4118 u14 14),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1158 71),Z5210,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2010 71),Z5864,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,(R Z7448 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z589,Z4510,Z589,Z589⟩,⟨(R Z1336 u94 94),(R Z5355 u45 45),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2336,(R (R (R Z6562 u28 28) u52 52) u116 116),Z2336,Z2336⟩,⟨Z3327,Z7809,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3642,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z843 65),(R Z4830 u45 45),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u93 Z1595 93),(R (R (R Z5600 u38 38) u45 45) u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2659,(R (R Z6957 u52 52) u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z321 71),Z3868,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1023,(R (R (R Z4980 u14 14) u38 38) u102 102),Z1023,Z1023⟩,⟨Z1803,(R (R Z5741 u38 38) u102 102),Z1803,Z1803⟩,⟨Z2865,(R Z7217 u28 28),Z2865,Z2865⟩⟩,⟨⟨(R Z489 u106 106),Z4268,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1198,(R Z5250 u45 45),Z1198,Z1198⟩,⟨Z2062,Z6054,Z2062,Z2062⟩,⟨(R u121 Z3056 121),(R (R Z7537 u52 52) u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4550 u38 38) u102 102),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1372,(R Z5392 u45 45),Z1372,Z1372⟩,⟨(R u112 Z2430 112),Z6737,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z889,(R (R Z4857 u38 38) u102 102),Z889,Z889⟩,⟨(R Z1653 u94 94),(R Z5631 u45 45),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2749,Z7042,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z338 7),Z3982,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1079,(R (R (R Z5008 u14 14) u38 38) u102 102),Z1079,Z1079⟩,⟨(R u108 Z1846 108),Z5803,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2908,(R Z7256 u28 28),Z2908,Z2908⟩⟩,⟨⟨Z529,Z4322,Z529,Z529⟩,⟨Z1223,(R Z5288 u45 45),Z1223,Z1223⟩,⟨(R u121 Z2128 121),(R (R Z6226 u52 52) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3204 126),(R (R Z7641 u52 52) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4642 u45 45),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1422 84),Z5441,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u112 (R u108 Z2497 108) 112),(R (R Z6777 u52 52) u116 116),(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,Z3469⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3780,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z915,Z4897,Z915,Z915⟩,⟨(R u65 Z1701 65),(R (R Z5659 u38 38) u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2816 126),(R (R Z7105 u52 52) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4056 u14 14),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1121,(R Z5047 u14 14),Z1121,Z1121⟩,⟨(R Z1919 u102 102),(R Z5831 u45 45),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2947 57),(R Z7354 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4460,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R u121 Z1270 121),(R (R Z5316 u38 38) u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2222 108),Z6390,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u126 Z3292 126),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z754,(R Z4734 u14 14),Z754,Z754⟩,⟨(R u84 Z1438 84),(R (R Z5463 u38 38) u102 102),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2544 121),Z6815,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3522⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33376 ok33376)
