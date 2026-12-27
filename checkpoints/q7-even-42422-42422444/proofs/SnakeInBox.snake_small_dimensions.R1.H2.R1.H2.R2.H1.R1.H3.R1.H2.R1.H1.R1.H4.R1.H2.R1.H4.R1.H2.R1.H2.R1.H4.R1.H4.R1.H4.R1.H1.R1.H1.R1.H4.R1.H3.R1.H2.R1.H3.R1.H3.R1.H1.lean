import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s42428 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260681) (lf 57349) (lf 57349)) (node (lf 12819112095) (lf 126452897726550) (lf 12819112095) (lf 12819112095)) (node (lf 1630345) (lf 116561923440716) (lf 1630345) (lf 1630345)) (node (lf 1603338648727093284) (lf 8559955857719852957704) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 352267) (lf 3506485) (lf 352267) (lf 352267)) (node (lf 10847144912192639614982) (lf 1026904284635775000) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7449747535) (lf 8855473095452583051340) (lf 7449747535) (lf 7449747535)) (node (lf 1925227) (lf 1044936278015803404) (lf 1925227) (lf 1925227))) (node (node (lf 5570224147) (lf 3391845) (lf 5570224147) (lf 5570224147)) (node (lf 4228243495) (lf 1144000075715493916) (lf 4228243495) (lf 4228243495)) (node (lf 117112149942421) (lf 9150621013826612281444) (lf 117112149942421) (lf 117112149942421)) (node (lf 9372022478413690945710) (lf 828759098526138390) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 101715631349911) (lf 10469212171) (lf 101715631349911) (lf 101715631349911)) (node (lf 11732696719070564040734) (lf 1026940568519524404) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 105784551419033653416149022) (lf 1103478676735262756) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 17114783975) (lf 909834889216999492) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1204359) (lf 3227925) (lf 1204359) (lf 1204359)) (node (lf 10625473221738958618640) (lf 1117021359509012586) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 99740291179273090748661770) (lf 131955623329876) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608643271) (lf 882806691161735176) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 918820095555379332) (lf 3342661) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 15637733513) (lf 9371972893730832941080) (lf 15637733513) (lf 15637733513)) (node (lf 16040845519) (lf 9150666041026793046100) (lf 16040845519) (lf 16040845519)) (node (lf 1062978719843958954) (lf 8191029990041315360788) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 29139004497941) (lf 3162479) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369155862660497424) (lf 9371981903129110954012) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 16711852185) (lf 1103466580228128776) (lf 16711852185) (lf 16711852185)) (node (lf 141303419363537) (lf 7453223280784909303834) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10671595675) (lf 116557292929078) (lf 10671595675) (lf 10671595675)) (node (lf 15235342531) (lf 1144039658134208564) (lf 15235342531) (lf 15235342531)) (node (lf 1144036915530023070) (lf 1103512761730449446) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 2007277) (lf 8781587035567761784900) (lf 2007277) (lf 2007277)))) (node (node (node (lf 4630814725) (lf 3326235) (lf 4630814725) (lf 4630814725)) (node (lf 1335331) (lf 1053925882802372632) (lf 1335331) (lf 1335331)) (node (lf 1053962173263995074) (lf 136354072559706) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 9076843046387410583718) (lf 6493920523659648335884) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1433735) (lf 3178833) (lf 1433735) (lf 1433735)) (node (lf 1044936280432214152) (lf 1080949679992504348) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 16174948559) (lf 1080990361923141718) (lf 16174948559) (lf 16174948559)) (node (lf 69826572574823) (lf 828759098391920660) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 7822122132367603810436) (lf 3375481) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466515) (lf 13690830900) (lf 1466515) (lf 1466515)) (node (lf 122610245066907) (lf 1103478675124649996) (lf 122610245066907) (lf 122610245066907)) (node (lf 974899) (lf 882806692772347936) (lf 974899) (lf 974899))) (node (node (lf 18143888187405) (lf 14630469643) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543875) (lf 15435874358) (lf 15369543875) (lf 15369543875)) (node (lf 123709890896033) (lf 134704134553680) (lf 123709890896033) (lf 123709890896033)) (lf 140204310257855))) (node (node (node (lf 1122439) (lf 3326247) (lf 1122439) (lf 1122439)) (node (lf 55528894275589) (lf 139648178307096) (lf 55528894275589) (lf 55528894275589)) (node (lf 112713566560397) (lf 139653412798566) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905372803303) (lf 8781343810401557757964) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 5436219409) (lf 3359067) (lf 5436219409) (lf 5436219409)) (node (lf 11879620749) (lf 131951865233436) (lf 11879620749) (lf 11879620749)) (node (lf 5839151171) (lf 9371981937213971415130) (lf 5839151171) (lf 5839151171)) (node (lf 132507192058063) (lf 8781587009179482718228) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 711652314142883974) (lf 9060122635) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819259563) (lf 1144026463994478644) (lf 12819259563) (lf 12819259563)) (node (lf 14832803997) (lf 134702523662358) (lf 14832803997) (lf 14832803997)) (node (lf 2040053) (lf 891813892429758502) (lf 2040053) (lf 2040053))) (node (node (lf 990879889489084556) (lf 17046683655) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 12027664488512300269574) (lf 1117015860944044086) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15369789635) (lf 1103512763877933126) (lf 15369789635) (lf 15369789635)) (lf 3195139)))) (node (node (node (node (lf 548869) (lf 3195149) (lf 548869) (lf 548869)) (node (lf 14966579355) (lf 136348502523990) (lf 14966579355) (lf 14966579355)) (node (lf 1908933) (lf 125358016593996) (lf 1908933) (lf 1908933)) (node (lf 9003074083391570215076) (lf 7010438362724686807048) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81000833945388945089052676) (lf 3424567) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15503515811) (lf 1143997876692238360) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 9372062994310682837068) (lf 6375989319) (lf 6375989319)) (node (lf 1630363545428901930) (lf 7674755338759085572108) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 14161191059) (lf 3408231) (lf 14161191059) (lf 14161191059)) (node (lf 11879702695) (lf 8634058096983858167836) (lf 11879702695) (lf 11879702695)) (node (lf 52232641470487) (lf 9372026978707803340900) (lf 52232641470487) (lf 52232641470487)) (node (lf 62129856716849) (lf 891813891356016662) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805780629) (lf 1105972) (lf 10805780629) (lf 10805780629)) (node (lf 1597507) (lf 1117012562409111604) (lf 1597507) (lf 1597507)) (node (lf 123710025195727) (lf 1103496268921569316) (lf 123710025195727) (lf 123710025195727)) (node (lf 206716307161192) (lf 999907981276201030) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1597587) (lf 3277079) (lf 1597587) (lf 1597587)) (node (lf 88521357631641) (lf 85772107743256) (lf 88521357631641) (lf 88521357631641)) (node (lf 120410416455883) (lf 15033172054) (lf 120410416455883) (lf 120410416455883)) (node (lf 135805324288199) (lf 1044936277747367944) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 647185) (lf 3260743) (lf 647185) (lf 647185)) (node (lf 12416491657) (lf 9150638986443679940632) (lf 12416491657) (lf 12416491657)) (node (lf 62128917192781) (lf 1026940568519524438) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941739) (lf 828750302298767380) (lf 1941739) (lf 1941739))) (node (node (lf 46731190509573) (lf 3342703) (lf 46731190509573) (lf 46731190509573)) (node (lf 16174686383) (lf 9372062967922403770396) (lf 16174686383) (lf 16174686383)) (node (lf 136354475966616) (lf 1103478674856214536) (lf 136354475966616) (lf 136354475966616)) (node (lf 132507057660081) (lf 8191120065332397817882) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14698127515) (lf 131948911968267) (lf 14698127515) (lf 14698127515)) (node (lf 1613893) (lf 1144040757645852724) (lf 1613893) (lf 1613893)) (node (lf 193520556818464) (lf 1103486374122078256) (lf 193520556818464) (lf 193520556818464)) (node (lf 2089087) (lf 8781695123058330501190) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000375941) (lf 3277089) (lf 10000375941) (lf 10000375941)) (node (lf 3422871587) (lf 10200989720) (lf 3422871587) (lf 3422871587)) (node (lf 44535388921869) (lf 128657893703776) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243941) (lf 7305577262904345001996) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1695919) (lf 3293521) (lf 1695919) (lf 1695919)) (node (lf 1433771) (lf 1026906483658768412) (lf 1433771) (lf 1433771)) (node (lf 132506252353741) (lf 1144042956669141078) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438324327) (lf 891813891221798932) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 954848893111279748) (lf 3473785) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 3557072917) (lf 15033172020) (lf 3557072917) (lf 3557072917)) (node (lf 999920078253867162) (lf 1103473178103300116) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 1666396739890462770) (lf 1044936279357980704) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 88521223397525) (lf 15301927012) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369609413) (lf 17046683702) (lf 15369609413) (lf 15369609413)) (node (lf 141302345375905) (lf 1103489673596534846) (lf 141302345375905) (lf 141302345375905)) (lf 1153061708849987774))) (node (node (node (lf 1122313) (lf 3260715) (lf 1122313) (lf 1122313)) (node (lf 15369281699) (lf 8633995044390051610648) (lf 15369281699) (lf 15369281699)) (node (lf 121510062301325) (lf 136355548954736) (lf 121510062301325) (lf 121510062301325)) (node (lf 16712016103) (lf 828753600296828940) (lf 16712016103) (lf 16712016103))) (node (node (lf 14026940557) (lf 3490139) (lf 14026940557) (lf 14026940557)) (node (lf 129754184630436) (lf 9371864809538799108124) (lf 129754184630436) (lf 129754184630436)) (node (lf 14295916739) (lf 9372063002007264231514) (lf 14295916739) (lf 14295916739)) (node (lf 140203773485287) (lf 7010483406417541988374) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1253401) (lf 10200743943) (lf 1253401) (lf 1253401)) (node (lf 12752142506) (lf 1035944469373550644) (lf 12752142506) (lf 12752142506)) (node (lf 53332690034775) (lf 1103478676064174106) (lf 53332690034775) (lf 53332690034775)) (node (lf 8523817079) (lf 1044936279760633894) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214846491) (lf 1053954470104891403) (lf 2214846491) (lf 2214846491)) (node (lf 13893165251) (lf 1080989262411497526) (lf 13893165251) (lf 13893165251)) (node (lf 15504007331) (lf 1103512764549021776) (lf 15504007331) (lf 15504007331)) (lf 3293443)))) (node (node (node (node (lf 286739) (lf 3326221) (lf 286739) (lf 286739)) (node (lf 8191210140627843104918) (lf 1053962166686400523) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1712265) (lf 136353133035596) (lf 1712265) (lf 1712265)) (node (lf 61029942616103) (lf 8559964864919107715080) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 112709673787525) (lf 3244351) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416508069) (lf 9150566928849641881624) (lf 12416508069) (lf 12416508069)) (node (lf 14027448519) (lf 8265123246295321624660) (lf 14027448519) (lf 14027448519)) (node (lf 130307900334283) (lf 5682272796012252938260) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 12013756563) (lf 3228009) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 9150593952646429409308) (lf 12819226795) (lf 12819226795)) (node (lf 12618104422856248672326) (lf 9372026979807314968678) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1657386792661942320) (lf 1071957876451164182) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 12416458905) (lf 119855827861556) (lf 12416458905) (lf 12416458905)) (node (lf 6644342851) (lf 1053965465221333044) (lf 6644342851) (lf 6644342851)) (node (lf 140202833862815) (lf 1103478676869480486) (lf 140202833862815) (lf 140202833862815)) (node (lf 17249018103) (lf 999913478834339920) (lf 17249018103) (lf 17249018103)))) (node (node (node (lf 872488965) (lf 3424537) (lf 872488965) (lf 872488965)) (node (lf 123705863938193) (lf 8633778871607937433624) (lf 123705863938193) (lf 123705863938193)) (node (lf 129207314784459) (lf 16107044950) (lf 129207314784459) (lf 129207314784459)) (node (lf 127008828350631) (lf 8781541966586139164680) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647199) (lf 3195211) (lf 647199) (lf 647199)) (node (lf 15637881009) (lf 9372062965723380514840) (lf 15637881009) (lf 15637881009)) (node (lf 12396644407632502292496) (lf 1026943867054456918) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 15906676941) (lf 8191075026037589147668) (lf 15906676941) (lf 15906676941))) (node (node (lf 83418980732527781374738436) (lf 3457393) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16174686353) (lf 119852807667764) (lf 16174686353) (lf 16174686353)) (node (lf 1558297154224275530) (lf 1103490769484300296) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 9445818464107210014928) (lf 999900282681540634) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 981871590655615122) (lf 13690830859) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 46734412128261) (lf 1117024657037197364) (lf 46734412128261) (lf 46734412128261)) (node (lf 123710025212113) (lf 1103496269726875696) (lf 123710025212113) (lf 123710025212113)) (lf 1720444884563509310))) (node (node (node (lf 13221666949) (lf 3227941) (lf 13221666949) (lf 13221666949)) (node (lf 12013838499) (lf 10201251864) (lf 12013838499) (lf 12013838499)) (node (lf 1495239061920104460) (lf 126459138850916) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1621357445551800420) (lf 8559955859918876213260) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 2214731789) (lf 3424597) (lf 2214731789) (lf 2214731789)) (node (lf 1925291) (lf 112160655638556) (lf 1925291) (lf 1925291)) (node (lf 15101206673) (lf 8412724223781565628506) (lf 15101206673) (lf 15101206673)) (node (lf 110621361578709332567834670) (lf 1071957876316946452) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 47832447000599) (lf 3219847) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638307581975) (lf 16107044916) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101305051) (lf 1103490770289606676) (lf 15101305051) (lf 15101305051)) (node (lf 2007219) (lf 828753601907441700) (lf 2007219) (lf 2007219))) (node (node (lf 121506572230805) (lf 15435874315) (lf 121506572230805) (lf 121506572230805)) (node (lf 15369543813) (lf 1144030862041055286) (lf 15369543813) (lf 15369543813)) (node (lf 7181475939) (lf 1103503967247908926) (lf 7181475939) (lf 7181475939)) (lf 17249067249))) (node (node (node (lf 1188963496369373188) (lf 3244337) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 15369281669) (lf 8412670144302153367576) (lf 15369281669) (lf 15369281669)) (node (lf 8707800064226900869260) (lf 1117004865827684428) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175145189) (lf 7453250294686092181516) (lf 16175145189) (lf 16175145189))) (node (node (lf 11879587985) (lf 3318163) (lf 11879587985) (lf 11879587985)) (node (lf 1433647) (lf 8855392004271011168284) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 9371972933313251541088) (lf 1744981) (lf 1744981)) (node (lf 140203773485231) (lf 8560009908611962896406) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 18143619751945) (lf 83568655269899) (lf 18143619751945) (lf 18143619751945)) (node (lf 104465551409306) (lf 1144030862041055284) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332690001999) (lf 1103472079396962336) (lf 53332690001999) (lf 53332690001999)) (node (lf 8523800679) (lf 8781541983078813581350) (lf 8523800679) (lf 8523800679))) (node (node (lf 2080595991) (lf 116554004594699) (lf 2080595991) (lf 2080595991)) (node (lf 14027382981) (lf 1117019159478976566) (lf 14027382981) (lf 14027382981)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069)) (lf 3449251)))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 1106053) (lf 1106053)) (node (lf 18143888220177) (lf 1144037459110920203) (lf 18143888220177) (lf 18143888220177)) (node (lf 1663051) (lf 123159530176596) (lf 1663051) (lf 1663051)) (node (lf 61029808136231) (lf 8191075019440519381000) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10537246853) (lf 3547567) (lf 10537246853) (lf 10537246853)) (node (lf 11879637129) (lf 8486529178191163850776) (lf 11879637129) (lf 11879637129)) (node (lf 14966972619) (lf 9150611997831264501844) (lf 14966972619) (lf 14966972619)) (node (lf 129207851638955) (lf 7231799298206673846292) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 29138736029715) (lf 3391851) (lf 29138736029715) (lf 29138736029715)) (node (lf 16040583343) (lf 9150611967044938924060) (lf 16040583343) (lf 16040583343)) (node (lf 1843413) (lf 9372063014101892137072) (lf 1843413) (lf 1843413)) (node (lf 132507192107185) (lf 8781541974282720559126) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 85232590831888008332066826) (lf 139647037456436) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 1035953265466703924) (lf 14161584323) (lf 14161584323)) (node (lf 1008928926708908190) (lf 1103490771497566246) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 9445854497302812360888) (lf 1071984267011932264) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 1409392645) (lf 3195163) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821505688) (lf 10200973336) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 129207314768067) (lf 125358956118106) (lf 129207314768067) (lf 129207314768067)) (node (lf 135805189808295) (lf 5903624713299868942348) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 3391821) (lf 1302673) (lf 1302673)) (node (lf 1044936280432230564) (lf 981870486713958428) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 14027448525) (lf 1035953265466703958) (lf 14027448525) (lf 14027448525)) (node (lf 62129856929895) (lf 7674593213570546450452) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 86321931657349) (lf 3424627) (lf 86321931657349) (lf 86321931657349)) (node (lf 3557187619) (lf 128649974431796) (lf 3557187619) (lf 3557187619)) (node (lf 122610379350219) (lf 1103509461182251016) (lf 122610379350219) (lf 122610379350219)) (node (lf 9445818464106941382832) (lf 828753601639006240) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2214830107) (lf 704519) (lf 2214830107) (lf 2214830107)) (node (lf 11953940565910645915652) (lf 704566) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 141302345490641) (lf 134702926594110) (lf 141302345490641) (lf 141302345490641)) (lf 141304358887615))) (node (node (node (lf 73735) (lf 3211559) (lf 73735) (lf 73735)) (node (lf 12013887651) (lf 126454038577176) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301387) (lf 139653278580836) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506789404901) (lf 7010456379322219577356) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 3288473609) (lf 3359063) (lf 3288473609) (lf 3288473609)) (node (lf 15906250923) (lf 123155772080156) (lf 15906250923) (lf 15906250923)) (node (lf 1728595) (lf 8486529214475047567450) (lf 1728595) (lf 1728595)) (node (lf 140203907735787) (lf 8191246162823429537812) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 84023517438318590189256710) (lf 3408255) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 1026932871938015284) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101305045) (lf 1103469879702585366) (lf 15101305045) (lf 15101305045)) (node (lf 1859795) (lf 828755801064947750) (lf 1859795) (lf 1859795))) (node (node (lf 121506840682637) (lf 16107233392) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412670172895966150788) (lf 131948912230454) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181459523) (lf 1103509465208782916) (lf 7181459523) (lf 7181459523)) (lf 17248952545))) (node (node (node (lf 1187977) (lf 3375413) (lf 1187977) (lf 1187977)) (node (lf 56628540137507) (lf 9150539907251877609496) (lf 56628540137507) (lf 56628540137507)) (node (lf 1695823) (lf 9371954907919625748556) (lf 1695823) (lf 1695823)) (node (lf 16712081641) (lf 882806691430170636) (lf 16712081641) (lf 16712081641))) (node (node (lf 1204243) (lf 3440993) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 1008892084881113116) (lf 7449485359) (lf 7449485359)) (node (lf 1531270608053633044) (lf 9150666047623862812768) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9372026984762366017710) (lf 828753600967917590) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 88520954929301) (lf 1143997877296545816) (lf 88520954929301) (lf 88520954929301)) (node (lf 69823216672799) (lf 126450683002932) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701855) (lf 1103490771094913056) (lf 69825498701855) (lf 69825498701855)) (node (lf 7986798647) (lf 936849888971980842) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375596055) (lf 1080980466318344203) (lf 6375596055) (lf 6375596055)) (node (lf 1712327) (lf 1144042956669141046) (lf 1712327) (lf 1712327)) (node (lf 57731139018789) (lf 7010429355525432049672) (lf 57731139018789) (lf 57731139018789)) (lf 3383707))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 90117) (lf 90117)) (node (lf 14966595743) (lf 128651921014870) (lf 14966595743) (lf 14966595743)) (node (lf 1712325) (lf 13690912844) (lf 1712325) (lf 1712325)) (node (lf 9003074085041039229124) (lf 5903633718300100444168) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 614411) (lf 3522869) (lf 614411) (lf 614411)) (node (lf 10847144912193109417990) (lf 1035911484024733720) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5302214727) (lf 9150621000632472748108) (lf 5302214727) (lf 5302214727)) (node (lf 61030076604459) (lf 7453340366678639755276) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10134659219) (lf 3424613) (lf 10134659219) (lf 10134659219)) (node (lf 7449468967) (lf 8265123215508996046876) (lf 7449468967) (lf 7449468967)) (node (lf 14832803989) (lf 9371981942711529554020) (lf 14832803989) (lf 14832803989)) (node (lf 1974385) (lf 8781442895090918227990) (lf 1974385) (lf 1974385))) (node (node (lf 10805780631) (lf 954848891969896476) (lf 10805780631) (lf 10805780631)) (node (lf 17114325167) (lf 1035947767908483124) (lf 17114325167) (lf 17114325167)) (node (lf 105785658228184424664121374) (lf 134702523777060) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 139654621749478) (lf 936856486981271620) (lf 139654621749478) (lf 139654621749478)))) (node (node (node (lf 1335431) (lf 3162391) (lf 1335431) (lf 1335431)) (node (lf 87046200935750735069642768) (lf 1117024657037197323) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99740291233317385855918090) (lf 136353669906516) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 135805726957799) (lf 891813890416492552) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 139275) (lf 3162439) (lf 139275) (lf 139275)) (node (lf 12416589989) (lf 8634112137980363456536) (lf 12416589989) (lf 12416589989)) (node (lf 8781650092566125297862) (lf 9372026969911710318676) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16175177963) (lf 8559964871516177481748) (lf 16175177963) (lf 16175177963))) (node (node (lf 46731190542357) (lf 3244399) (lf 46731190542357) (lf 46731190542357)) (node (lf 1369155862660497424) (lf 9371999917527620468764) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 2040033) (lf 1103469878763061256) (lf 2040033) (lf 2040033)) (node (lf 141303419363505) (lf 828753601236353050) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 120407194837147) (lf 9060401206) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161633475) (lf 1053968763756265524) (lf 14161633475) (lf 14161633475)) (node (lf 1843297) (lf 1103496269324222506) (lf 1843297) (lf 1843297)) (node (lf 2007261) (lf 8781587036667273412678) (lf 2007261) (lf 2007261)))) (node (node (node (lf 9463472261) (lf 3178785) (lf 9463472261) (lf 9463472261)) (node (lf 2617548835) (lf 1080947480969248792) (lf 2617548835) (lf 2617548835)) (node (lf 1053962173398212802) (lf 139652607492186) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9076870068535266164902) (lf 828743704692031500) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1695879) (lf 3211601) (lf 1695879) (lf 1695879)) (node (lf 1400875) (lf 1116978477548339228) (lf 1400875) (lf 1400875)) (node (lf 15101206733) (lf 1117019159478976598) (lf 15101206733) (lf 15101206733)) (node (lf 62129856897071) (lf 7674638249566820237332) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 954848893111279762) (lf 3408249) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 3557187621) (lf 14227767348) (lf 3557187621) (lf 3557187621)) (node (lf 122610245001371) (lf 134702523580428) (lf 122610245001371) (lf 122610245001371)) (node (lf 811091) (lf 891813892027105312) (lf 811091) (lf 811091))) (node (node (lf 2214830101) (lf 15033491552) (lf 2214830101) (lf 2214830101)) (node (lf 117111747289283) (lf 15704342582) (lf 117111747289283) (lf 117111747289283)) (node (lf 17248821457) (lf 134705074077790) (lf 17248821457) (lf 17248821457)) (lf 140203773386943))) (node (node (node (lf 1237127) (lf 3162411) (lf 1237127) (lf 1237127)) (node (lf 1315106069256880132) (lf 918817892639277080) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 121509793849485) (lf 131957099724906) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175145191) (lf 6272613637970259607564) (lf 16175145191) (lf 16175145191))) (node (node (lf 9731940489) (lf 3391835) (lf 9731940489) (lf 9731940489)) (node (lf 15906250893) (lf 136349911810076) (lf 15906250893) (lf 15906250893)) (node (lf 5839151123) (lf 9371999951612480929882) (lf 5839151123) (lf 5839151123)) (node (lf 132507192058031) (lf 828747003898052630) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 83573018345606) (lf 1105931) (lf 83573018345606) (lf 83573018345606)) (node (lf 12819259547) (lf 981901273039798324) (lf 12819259547) (lf 12819259547)) (node (lf 14832738461) (lf 1103490770423824406) (lf 14832738461) (lf 14832738461)) (node (lf 2007269) (lf 909828290939273254) (lf 2007269) (lf 2007269))) (node (node (lf 990878240020267148) (lf 17046757502) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12027736546106338197510) (lf 1144037459110920246) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789603) (lf 1103496271471706186) (lf 15369789603) (lf 15369789603)) (lf 3227907)))) (node (node (node (node (lf 155659) (lf 3244301) (lf 155659) (lf 155659)) (node (lf 12819095703) (lf 139646433148939) (lf 12819095703) (lf 12819095703)) (node (lf 1613961) (lf 126457528238156) (lf 1613961) (lf 1613961)) (node (lf 9003074085041038983332) (lf 7305586267904576503816) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9887797105876965343236) (lf 3506487) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 15503581351) (lf 8265123213309972791320) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 981901273039814740) (lf 7449731143) (lf 7449731143)) (node (lf 1630361895557480490) (lf 8191264172823892541452) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10403111059) (lf 3457383) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 8855419025868775440412) (lf 12819243183) (lf 12819243183)) (node (lf 47834326425623) (lf 9372063007504822370404) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129454063665) (lf 936849887629803542) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268876937) (lf 425995) (lf 10268876937) (lf 10268876937)) (node (lf 4765294659) (lf 1144034160575987764) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862875) (lf 1103503965503078436) (lf 140202833862875) (lf 140202833862875)) (node (lf 25233924214) (lf 1071965575314260038) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 1597603) (lf 3293463) (lf 1597603) (lf 1597603)) (node (lf 123705863954589) (lf 8264843990133075312664) (lf 123705863954589) (lf 123705863954589)) (node (lf 129206509478091) (lf 15301640278) (lf 129206509478091) (lf 129206509478091)) (node (lf 128108608413863) (lf 1071957875511640072) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 385035) (lf 3293511) (lf 385035) (lf 385035)) (node (lf 15637880997) (lf 9371999915328597213208) (lf 15637880997) (lf 15637880997)) (node (lf 53331750395921) (lf 1035947767908483158) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175177957) (lf 7010483405318030360596) (lf 16175177957) (lf 16175177957))) (node (node (lf 46732801187861) (lf 3375473) (lf 46732801187861) (lf 46732801187861)) (node (lf 16174686383) (lf 442420) (lf 16174686383) (lf 16174686383)) (node (lf 1794139) (lf 134702523547656) (lf 1794139) (lf 1794139)) (node (lf 141303419314385) (lf 7453277323980437848090) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671579283) (lf 139647037456438) (lf 10671579283) (lf 10671579283)) (node (lf 55530505150531) (lf 1080992560946430004) (lf 55530505150531) (lf 55530505150531)) (node (lf 1585320401457250336) (lf 1103489672657010736) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 69826438225983) (lf 8781695136252470034526) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 11074117765) (lf 3326241) (lf 11074117765) (lf 11074117765)) (node (lf 6644097059) (lf 918817891968008216) (lf 6644097059) (lf 6644097059)) (node (lf 42336231399437) (lf 131956428636256) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500755045) (lf 7453151215494289850380) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 927837191354318982) (lf 3342673) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 15772016811) (lf 1035913683047727132) (lf 15772016811) (lf 15772016811)) (node (lf 123709085556881) (lf 1117024657037197398) (lf 123709085556881) (lf 123709085556881)) (node (lf 61030076833871) (lf 936849887495585812) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1237015) (lf 3506553) (lf 1237015) (lf 1237015)) (node (lf 1387137825643986964) (lf 15301640244) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 999920078253801626) (lf 1103478675661520916) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 2023669) (lf 1071957877122252832) (lf 2023669) (lf 2023669))) (node (node (lf 88521223397517) (lf 15301640203) (lf 88521223397517) (lf 88521223397517)) (node (lf 13758931077) (lf 1117004865827602486) (lf 13758931077) (lf 13758931077)) (node (lf 9445746397716005126304) (lf 1103490773108179006) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 1153061708313116862))) (node (node (node (lf 9739988966106397196292) (lf 3309867) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15369281699) (lf 8855355973274968883224) (lf 15369281699) (lf 15369281699)) (node (lf 130306155323533) (lf 139654083887216) (lf 130306155323533) (lf 130306155323533)) (node (lf 1908967) (lf 8191102043237306908684) (lf 1908967) (lf 1908967))) (node (node (lf 10805715081) (lf 3162463) (lf 10805715081) (lf 10805715081)) (node (lf 129754184630412) (lf 8412670146501176623132) (lf 129754184630412) (lf 129754184630412)) (node (lf 14295916691) (lf 8486529217773582450784) (lf 14295916691) (lf 14295916691)) (node (lf 131407411994831) (lf 7305631311597431685142) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143619768341) (lf 10201653272) (lf 18143619768341) (lf 18143619768341)) (node (lf 12752142490) (lf 1053958868151468084) (lf 12752142490) (lf 12752142490)) (node (lf 53332690034767) (lf 134702523695130) (lf 53332690034767) (lf 53332690034767)) (node (lf 8121147495) (lf 1071957877524906022) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214846487) (lf 1080976068271767563) (lf 2214846487) (lf 2214846487)) (node (lf 15503777987) (lf 1117018059967332406) (lf 15503777987) (lf 15503777987)) (node (lf 15772442819) (lf 1103509466953613406) (lf 15772442819) (lf 15772442819)) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3162383) (lf 548883) (lf 548883)) (node (lf 1318945) (lf 1144034160575987723) (lf 1318945) (lf 1318945)) (node (lf 15638077577) (lf 139651667968076) (lf 15638077577) (lf 15638077577)) (node (lf 57731273252903) (lf 8781325793804024987656) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10537279629) (lf 3277119) (lf 10537279629) (lf 10537279629)) (node (lf 11208532105) (lf 9371927857734559154200) (lf 11208532105) (lf 11208532105)) (node (lf 14966989007) (lf 9150566961834990714964) (lf 14966989007) (lf 14966989007)) (node (lf 131407411962059) (lf 5903633724897170210836) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 14161240211) (lf 3309929) (lf 14161240211) (lf 14161240211)) (node (lf 16040452267) (lf 9371954881531346681884) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672278) (lf 9372063008604333998182) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1657386792259289136) (lf 7674701301061115166742) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 6789122479188201341064) (lf 123154362794036) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 5033746499) (lf 1080987063388209204) (lf 5033746499) (lf 5033746499)) (node (lf 140202699612367) (lf 134702523793446) (lf 140202699612367) (lf 140202699612367)) (node (lf 16712130745) (lf 1044949475108126800) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1409359877) (lf 3490073) (lf 1409359877) (lf 1409359877)) (node (lf 123705863905425) (lf 8855139800492854706200) (lf 123705863905425) (lf 123705863905425)) (node (lf 120410416439491) (lf 16643981398) (lf 120410416439491) (lf 120410416439491)) (node (lf 135805726941383) (lf 8781650052977196253192) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 647215) (lf 3244363) (lf 647215) (lf 647215)) (node (lf 15637815433) (lf 85765531271196) (lf 15637815433) (lf 15637815433)) (node (lf 12396716465226540220432) (lf 1035951066443415638) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1941733) (lf 8560009907512451268628) (lf 1941733) (lf 1941733))) (node (node (lf 83418980840616371454885892) (lf 3482023) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16174686353) (lf 123151745204276) (lf 16174686353) (lf 16174686353)) (node (lf 1558297154224275482) (lf 1103492968507588616) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 9445818464107210014896) (lf 1044936278955327514) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 1286173) (lf 14227767303) (lf 1286173) (lf 1286173)) (node (lf 55530505150469) (lf 1144046255204073524) (lf 55530505150469) (lf 55530505150469)) (node (lf 15101321425) (lf 1103503966308384816) (lf 15101321425) (lf 15101321425)) (lf 141304358953183))) (node (node (node (lf 13221798021) (lf 3309861) (lf 13221798021) (lf 13221798021)) (node (lf 15235063971) (lf 119856968712216) (lf 15235063971) (lf 15235063971)) (node (lf 1495237412451287052) (lf 128658162139236) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1621361843598311524) (lf 8781316788803793485836) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 3288473613) (lf 3473749) (lf 3288473613) (lf 3288473613)) (node (lf 15771984035) (lf 116558702215196) (lf 15771984035) (lf 15771984035)) (node (lf 16174948497) (lf 8486511200076538052698) (lf 16174948497) (lf 16174948497)) (node (lf 110620845065368920025317422) (lf 7674701299961603538964) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832446984211) (lf 3416479) (lf 47832446984211) (lf 47832446984211)) (node (lf 11437260579116744491030) (lf 16643981364) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14832853205) (lf 1103503964429336596) (lf 14832853205) (lf 14832853205)) (node (lf 2023651) (lf 855785095276511268) (lf 2023651) (lf 2023651))) (node (node (lf 121506572230797) (lf 15704342535) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377247941) (lf 119852807929910) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181492323) (lf 1103509464806129726) (lf 7181492323) (lf 7181492323)) (lf 17249067233))) (node (node (node (lf 1188963496839159814) (lf 3260721) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15369281669) (lf 8486457120597125791768) (lf 15369281669) (lf 15369281669)) (node (lf 8707854109071898132620) (lf 9150566957436944203852) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16712016101) (lf 7674611223571009454092) (lf 16712016101) (lf 16712016101))) (node (node (lf 14027071633) (lf 3342687) (lf 14027071633) (lf 14027071633)) (node (lf 3288719403) (lf 9150539909450900865052) (lf 3288719403) (lf 3288719403)) (node (lf 46734814781461) (lf 9371981940512506298464) (lf 46734814781461) (lf 46734814781461)) (node (lf 140203773452495) (lf 8781370837496880168982) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1261025489527685140) (lf 1008889885857349643) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 434205) (lf 119852807929908) (lf 434205) (lf 434205)) (node (lf 69825498701911) (lf 1103473178908606496) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523800663) (lf 8560289140584953397286) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228112411) (lf 981901276059746388) (lf 4228112411) (lf 4228112411)) (node (lf 1630405) (lf 1144040757645852726) (lf 1630405) (lf 1630405)) (node (lf 57731139264581) (lf 5534689829625983565832) (lf 57731139264581) (lf 57731139264581)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3293455) (lf 1204357) (lf 1204357)) (node (lf 53328528777241) (lf 1080989262411497483) (lf 53328528777241) (lf 53328528777241)) (node (lf 58829979623499) (lf 125358553464916) (lf 58829979623499) (lf 58829979623499)) (node (lf 108203214782563847118798918) (lf 828753600028393480) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112710479093893) (lf 3178821) (lf 112710479093893) (lf 112710479093893)) (node (lf 15637815463) (lf 8634103130781108699160) (lf 15637815463) (lf 15637815463)) (node (lf 16040714443) (lf 8855473099850629562452) (lf 16040714443) (lf 16040714443)) (node (lf 1071986469458690250) (lf 7305586274501646270484) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 46730922074131) (lf 3441003) (lf 46730922074131) (lf 46730922074131)) (node (lf 8781505959783715651750) (lf 9371972895929856196636) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 15101239449) (lf 1103458883646619656) (lf 15101239449) (lf 15101239449)) (node (lf 141303419363561) (lf 8781587010278994346006) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10404368998033204142090) (lf 442375) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 15235326147) (lf 1053967664244621364) (lf 15235326147) (lf 15235326147)) (node (lf 1144037465621479582) (lf 1103496269055787046) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 2105589) (lf 7674728344649111994430) (lf 2105589) (lf 2105589)))) (node (node (node (lf 2483134469) (lf 3244315) (lf 2483134469) (lf 2483134469)) (node (lf 1008894837821505680) (lf 918817891967991832) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 981897982156300482) (lf 126458467762266) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 9076870068535266394310) (lf 6051198665889813790732) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1433745) (lf 3440973) (lf 1433745) (lf 1433745)) (node (lf 1044931881714614408) (lf 1026906483658752028) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 123709085573325) (lf 1080989262411497558) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574827) (lf 8191102047635353419796) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 117108525703317) (lf 3473779) (lf 117108525703317) (lf 117108525703317)) (node (lf 3691405347) (lf 131948911968308) (lf 3691405347) (lf 3691405347)) (node (lf 122610379350171) (lf 1103512759717183496) (lf 122610379350171) (lf 122610379350171)) (node (lf 9445818463007429755056) (lf 7674593220167616217120) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 15944730714125) (lf 1106006) (lf 15944730714125) (lf 15944730714125)) (node (lf 11953940565911115702276) (lf 14630469686) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123710025113761) (lf 134703329247300) (lf 123710025113761) (lf 123710025113761)) (lf 141304358756543))) (node (node (node (lf 188423) (lf 3227943) (lf 188423) (lf 188423)) (node (lf 8338730055520019054755) (lf 128653061865496) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306155323595) (lf 128658296356966) (lf 130306155323595) (lf 130306155323595)) (node (lf 136904835916005) (lf 7305604284502109274124) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5435957257) (lf 3408215) (lf 5435957257) (lf 5435957257)) (node (lf 11476967565) (lf 125354795368476) (lf 11476967565) (lf 11476967565)) (node (lf 5839167571) (lf 8634103167064992415834) (lf 5839167571) (lf 5839167571)) (node (lf 132507192090831) (lf 7674755343157132083220) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 84023517546408279781031942) (lf 3441023) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503480342) (lf 1035940071326974004) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101305037) (lf 1103473178237517846) (lf 15101305037) (lf 15101305037)) (node (lf 1859763) (lf 828759099599880230) (lf 1859763) (lf 1859763))) (node (node (lf 121506572181645) (lf 16107044875) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630279) (lf 136347495612470) (lf 1630279) (lf 1630279)) (node (lf 7181459491) (lf 1103496271203270726) (lf 7181459491) (lf 7181459491)) (lf 1157564758855909600))) (node (node (node (lf 1253513) (lf 3391797) (lf 1253513) (lf 1253513)) (node (lf 56628540203047) (lf 9371900836136794882072) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465227) (lf 8486529206778466173004) (lf 5436465227) (lf 5436465227)) (node (lf 16712081641) (lf 909828289194442764) (lf 16712081641) (lf 16712081641))) (node (node (lf 1543675923) (lf 3490145) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 1026906483659030556) (lf 3154468903) (lf 3154468903)) (node (lf 1531270608053633044) (lf 9372026976508780085344) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8855513644349823500462) (lf 8191102048734865047574) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 84122774184073) (lf 85770967089180) (lf 84122774184073) (lf 84122774184073)) (node (lf 1432179319744348190) (lf 136347495612468) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 69825364451415) (lf 1103496268653133856) (lf 69825364451415) (lf 69825364451415)) (node (lf 7986667575) (lf 936849889374634032) (lf 7986667575) (lf 7986667575))) (node (node (lf 6375858207) (lf 1144030862645379156) (lf 6375858207) (lf 6375858207)) (node (lf 15638077639) (lf 1117024657037197366) (lf 15638077639) (lf 15638077639)) (node (lf 1603338648727339076) (lf 7305577260705321746440) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3178761))))) (node (node (node (node (node (lf 155653) (lf 3326217) (lf 155653) (lf 155653)) (node (lf 10671579287) (lf 128649974693899) (lf 10671579287) (lf 10671579287)) (node (lf 15638077637) (lf 119860458373196) (lf 15638077637) (lf 15638077637)) (node (lf 9003074085041039229092) (lf 6124994647185017716744) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1155085) (lf 3359031) (lf 1155085) (lf 1155085)) (node (lf 88859811120685952352403462) (lf 1053925882802651160) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 9150639015030982262860) (lf 6375989323) (lf 6375989323)) (node (lf 1630363545429098570) (lf 7674728317161321299980) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10403094675) (lf 3457381) (lf 10403094675) (lf 10403094675)) (node (lf 7449600047) (lf 8412697168098940895260) (lf 7449600047) (lf 7449600047)) (node (lf 14295802005) (lf 9150639028225121796196) (lf 14295802005) (lf 14295802005)) (node (lf 62129856913489) (lf 855785094336987158) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10268893321) (lf 9060139060) (lf 10268893321) (lf 10268893321)) (node (lf 17114325151) (lf 1053962166686400564) (lf 17114325151) (lf 17114325151)) (node (lf 105785658228184424395685918) (lf 1103489671851704356) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 2039929) (lf 999906881764573252) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1597575) (lf 3211543) (lf 1597575) (lf 1597575)) (node (lf 10625756950164884652048) (lf 1144046255204073483) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99740291233317385788735498) (lf 139652204838996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407277777095) (lf 936849886690279432) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 253969) (lf 3211591) (lf 253969) (lf 253969)) (node (lf 11879620745) (lf 8855473066865280729112) (lf 11879620745) (lf 11879620745)) (node (lf 1712209) (lf 9372062998708729348180) (lf 1712209) (lf 1712209)) (node (lf 15906726117) (lf 7674539170375017906196) (lf 15906726117) (lf 15906726117))) (node (node (lf 29138736029701) (lf 3285391) (lf 29138736029701) (lf 29138736029701)) (node (lf 1369155862660497424) (lf 9150666010240467468316) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1843353) (lf 1103472077786349576) (lf 1843353) (lf 1843353)) (node (lf 132507191877809) (lf 7453250302382673575962) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10537361555) (lf 123154362794038) (lf 10537361555) (lf 10537361555)) (node (lf 15235375299) (lf 1080990361923141684) (lf 15235375299) (lf 15235375299)) (node (lf 53332689952801) (lf 1103509463463952426) (lf 53332689952801) (lf 53332689952801)) (node (lf 1941725) (lf 8560289158177139441734) (lf 1941725) (lf 1941725)))) (node (node (node (lf 10000343173) (lf 3211553) (lf 10000343173) (lf 10000343173)) (node (lf 2885984291) (lf 1116976278525083672) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 125359358771296) (lf 1679437) (lf 1679437)) (node (lf 9076870067985174806694) (lf 7010429357724455305228) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1433759) (lf 3244369) (lf 1433759) (lf 1433759)) (node (lf 1342097980609806346) (lf 1144000075715215388) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 16174948557) (lf 1144040757645852758) (lf 16174948557) (lf 16174948557)) (node (lf 69826572574799) (lf 855785094202769428) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 954846693886673028) (lf 3424633) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3557187605) (lf 704564) (lf 3557187605) (lf 3557187605)) (node (lf 120410684874907) (lf 1103509461450686476) (lf 120410684874907) (lf 120410684874907)) (node (lf 811059) (lf 936849888300892192) (lf 811059) (lf 811059))) (node (node (lf 2214830093) (lf 15033171979) (lf 2214830093) (lf 2214830093)) (node (lf 125907840311491) (lf 16107044918) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101206689) (lf 134705745166440) (lf 15101206689) (lf 15101206689)) (lf 1153061708850118878))) (node (node (node (lf 1368199) (lf 3195179) (lf 1368199) (lf 1368199)) (node (lf 10773348927598900822020) (lf 8412634115505134338072) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871693) (lf 136355146301546) (lf 130305886871693) (lf 130305886871693)) (node (lf 16175145191) (lf 828750301761896460) (lf 16175145191) (lf 16175145191))) (node (node (lf 10805715085) (lf 3440987) (lf 10805715085) (lf 10805715085)) (node (lf 15906152589) (lf 139648446742556) (lf 15906152589) (lf 15906152589)) (node (lf 6107586579) (lf 9150666044325327929434) (lf 6107586579) (lf 6107586579)) (node (lf 140203907735759) (lf 6125039690877872898070) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 86871620378758) (lf 83571943833624) (lf 86871620378758) (lf 86871620378758)) (node (lf 12819194011) (lf 1008922871206674484) (lf 12819194011) (lf 12819194011)) (node (lf 8265136760400524181660) (lf 1103503964563554326) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 2007253) (lf 936849888703545382) (lf 2007253) (lf 2007253))) (node (node (lf 990879889489035404) (lf 17046683659) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 12027736550504854511622) (lf 1035953265466703926) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15772475619) (lf 1103509465611436106) (lf 15772475619) (lf 15772475619)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 3260685) (lf 286731) (lf 286731)) (node (lf 14966579351) (lf 1008926169741606923) (lf 14966579351) (lf 14966579351)) (node (lf 15637979273) (lf 128656551526476) (lf 15637979273) (lf 15637979273)) (node (lf 1892455) (lf 7674521149379438624776) (lf 1892455) (lf 1892455))) (node (node (lf 9887797112474236461066) (lf 3522871) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 1035923583015338118) (lf 8412697165899917639704) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 1008922871206690900) (lf 7449862223) (lf 7449862223)) (node (lf 13355938164155175485482) (lf 8781559983183671934988) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 12013723795) (lf 3178857) (lf 12013723795) (lf 12013723795)) (node (lf 16040468655) (lf 9371927859933582409756) (lf 16040468655) (lf 16040468655)) (node (lf 52232641372183) (lf 9150639029324633423974) (lf 52232641372183) (lf 52232641372183)) (node (lf 1657386792662138960) (lf 999900282413105174) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 12416393365) (lf 116557292929076) (lf 12416393365) (lf 12416393365)) (node (lf 5033730115) (lf 1026943867054456884) (lf 5033730115) (lf 5033730115)) (node (lf 123710025195679) (lf 1103509463061299236) (lf 123710025195679) (lf 123710025195679)) (node (lf 25233924200) (lf 936859785516154954) (lf 25233924200) (lf 25233924200)))) (node (node (node (lf 873787397950718084) (lf 3326231) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521223381137) (lf 8412417942723020161048) (lf 88521223381137) (lf 88521223381137)) (node (lf 120410282221763) (lf 15435874390) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407143526599) (lf 7674701293364533772296) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385031) (lf 3342663) (lf 385031) (lf 385031)) (node (lf 15637717129) (lf 9150666008041444212760) (lf 15637717129) (lf 15637717129)) (node (lf 62127843418129) (lf 1080983764853276758) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175177933) (lf 7305631310497920057364) (lf 16175177933) (lf 16175177933))) (node (node (lf 46732801122309) (lf 3408241) (lf 46732801122309) (lf 46732801122309)) (node (lf 1450129) (lf 116553870131252) (lf 1450129) (lf 1450129)) (node (lf 52232909840411) (lf 1103486371437723656) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303419314353) (lf 882806692369694746) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14698143899) (lf 13690830855) (lf 14698143899) (lf 14698143899)) (node (lf 55531042021443) (lf 1117021358502264884) (lf 55531042021443) (lf 55531042021443)) (node (lf 193520556703776) (lf 1103490772168654896) (lf 193520556703776) (lf 193520556703776)) (lf 1720444884563640414))) (node (node (node (lf 13221601413) (lf 3178789) (lf 13221601413) (lf 13221601413)) (node (lf 11208532131) (lf 112160387203096) (lf 11208532131) (lf 11208532131)) (node (lf 44535388872717) (lf 136354475212896) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 7674512144379207122956) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187857) (lf 3375445) (lf 1187857) (lf 1187857)) (node (lf 1400995) (lf 1053928081825644572) (lf 1400995) (lf 1400995)) (node (lf 132505178579089) (lf 1144046255204073558) (lf 132505178579089) (lf 132505178579089)) (node (lf 61030076833839) (lf 999900282278887444) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 30238650343447) (lf 3539321) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307680295) (lf 15435874356) (lf 34638307680295) (lf 34638307680295)) (node (lf 990912328639266970) (lf 134702523645972) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2007267) (lf 7674701306558673305632) (lf 2007267) (lf 2007267))) (node (node (lf 121506840682651) (lf 15435874311) (lf 121506840682651) (lf 121506840682651)) (node (lf 15369674949) (lf 1144026463994478646) (lf 15369674949) (lf 15369674949)) (node (lf 1859683) (lf 1103492972131467326) (lf 1859683) (lf 1859683)) (lf 1148553160883421374))) (node (node (node (lf 9739988966106397196292) (lf 3178801) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351813) (lf 9150503878454858579992) (lf 1351813) (lf 1351813)) (node (lf 8707854109071898132676) (lf 139654620758136) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803301) (lf 828755799320117260) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11879456905) (lf 3244383) (lf 11879456905) (lf 11879456905)) (node (lf 129753781928076) (lf 8486457122796149047324) (lf 129753781928076) (lf 129753781928076)) (node (lf 14698569923) (lf 8855464099248444571744) (lf 14698569923) (lf 14698569923)) (node (lf 131407411994799) (lf 7674566193072293806102) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 13745439023113) (lf 83568655269895) (lf 13745439023113) (lf 13745439023113)) (node (lf 12752076954) (lf 1080980466318344244) (lf 12752076954) (lf 12752076954)) (node (lf 69825498701915) (lf 1103490770692259866) (lf 69825498701915) (lf 69825498701915)) (node (lf 8121147479) (lf 7674701309857208188966) (lf 8121147479) (lf 8121147479))) (node (node (lf 4228128799) (lf 1144026463994478603) (lf 4228128799) (lf 4228128799)) (node (lf 15503843527) (lf 1144039658134208566) (lf 15503843527) (lf 15503843527)) (node (lf 15772442787) (lf 1103512765488545886) (lf 15772442787) (lf 15772442787)) (lf 3326211)))) (node (node (node (node (lf 548899) (lf 3211535) (lf 548899) (lf 548899)) (node (lf 18144022470681) (lf 1053965465221333003) (lf 18144022470681) (lf 18144022470681)) (node (lf 1908873) (lf 14227783764) (lf 1908873) (lf 1908873)) (node (lf 61029808365639) (lf 828750301493461000) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 112710479126669) (lf 3309887) (lf 112710479126669) (lf 112710479126669)) (node (lf 15637733541) (lf 9150593950447406153752) (lf 15637733541) (lf 15637733541)) (node (lf 16040730831) (lf 8486529211176512684116) (lf 16040730831) (lf 16040730831)) (node (lf 131407411962027) (lf 6124994653782087483412) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 7748434236364146507923) (lf 3342697) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819226791) (lf 8486529180390187106332) (lf 12819226791) (lf 12819226791)) (node (lf 12618104419007622332438) (lf 9150666053121420951658) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 132507192107241) (lf 8781532967083465801750) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269787) (lf 128651921014836) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1117015860944044084) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612319) (lf 1103486373450989606) (lf 140202699612319) (lf 140202699612319)) (node (lf 17249018041) (lf 1071971072872398928) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 2483101701) (lf 3522841) (lf 2483101701) (lf 2483101701)) (node (lf 725166411895472272) (lf 9150287705672744402968) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 129206509461699) (lf 17046683734) (lf 129206509461699) (lf 129206509461699)) (node (lf 135805726941351) (lf 5534689831825006821388) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 81605370723245044590002182) (lf 3342667) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15637880969) (lf 10469408796) (lf 15637880969) (lf 15637880969)) (node (lf 12396716473473078771728) (lf 1080987063388209238) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1941709) (lf 7674584206371291693076) (lf 1941709) (lf 1941709))) (node (node (lf 86321931657363) (lf 3359091) (lf 86321931657363) (lf 86321931657363)) (node (lf 1466419) (lf 125351036895284) (lf 1466419) (lf 1466419)) (node (lf 1558297154224209946) (lf 1103496267042521096) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 8892402629997261095088) (lf 7674701303260138422298) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 18143888236565) (lf 14228185172) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953868503918561476612) (lf 13690830902) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 17248821471) (lf 1103509463866605616) (lf 17248821471) (lf 17248821471)) (lf 141304358953151))) (node (node (node (lf 7231862348606289805445) (lf 3326245) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11476983971) (lf 123155503644696) (lf 11476983971) (lf 11476983971)) (node (lf 1495239061920055308) (lf 131956697071716) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1621361844068098150) (lf 5682272791614206427148) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 5435957261) (lf 3490133) (lf 5435957261) (lf 5435957261)) (node (lf 11879669925) (lf 10469687324) (lf 11879669925) (lf 11879669925)) (node (lf 132506252353681) (lf 8855446081551400173658) (lf 132506252353681) (lf 132506252353681)) (node (lf 110621361578709332299202606) (lf 7674728321559367811092) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 47832447049751) (lf 3359103) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 17046683700) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832853197) (lf 1103509461987557396) (lf 14832853197) (lf 14832853197)) (node (lf 2023635) (lf 936849888569327652) (lf 2023635) (lf 2023635))) (node (node (lf 88521223348365) (lf 15704580202) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111747289221) (lf 125351037157430) (lf 117111747289221) (lf 117111747289221)) (node (lf 6913024067) (lf 1103512763341062206) (lf 6913024067) (lf 6913024067)) (lf 17249018097))) (node (node (node (lf 1122437) (lf 3309873) (lf 1122437) (lf 1122437)) (node (lf 1368103) (lf 8634031073187070640152) (lf 1368103) (lf 1368103)) (node (lf 8707854107422429315212) (lf 9371927886321861476428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16712016101) (lf 8191120057635816423436) (lf 16712016101) (lf 16712016101))) (node (node (lf 14027202705) (lf 3375457) (lf 14027202705) (lf 14027202705)) (node (lf 3288719399) (lf 9371900838335818137628) (lf 3288719399) (lf 3288719399)) (node (lf 186922681647172) (lf 9150639026026098540640) (lf 186922681647172) (lf 186922681647172)) (node (lf 140203773452463) (lf 828752501456273430) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1261021641035644936) (lf 1035911486239457304) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1564735) (lf 123151745466420) (lf 1564735) (lf 1564735)) (node (lf 53332690001951) (lf 1103478676466827296) (lf 53332690001951) (lf 53332690001951)) (node (lf 8523800631) (lf 8781650069469870669862) (lf 8523800631) (lf 8523800631))) (node (node (lf 6375596059) (lf 981901273039798283) (lf 6375596059) (lf 6375596059)) (node (lf 15637995717) (lf 1080992560946430006) (lf 15637995717) (lf 15637995717)) (node (lf 57731139264549) (lf 6124985639985762959368) (lf 57731139264549) (lf 57731139264549)) (lf 3514795)))) (node (node (node (node (lf 1335429) (lf 3326223) (lf 1335429) (lf 1335429)) (node (lf 53328528777233) (lf 1144040758250029158) (lf 53328528777233) (lf 53328528777233)) (node (lf 58829979639883) (lf 126458065109076) (lf 58829979639883) (lf 58829979639883)) (node (lf 108203214782563847118798886) (lf 8191102041038283653128) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13758472325) (lf 3195205) (lf 13758472325) (lf 13758472325)) (node (lf 12416508041) (lf 8855464059666025971736) (lf 12416508041) (lf 12416508041)) (node (lf 14966972615) (lf 9150621005030519259220) (lf 14966972615) (lf 14966972615)) (node (lf 1071986469458690218) (lf 7453160227091591118868) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 46731190509587) (lf 3457387) (lf 46731190509587) (lf 46731190509587)) (node (lf 1450033) (lf 8855473069064303984668) (lf 1450033) (lf 1450033)) (node (lf 2040021) (lf 1103463281693196296) (lf 2040021) (lf 2040021)) (node (lf 132507192074449) (lf 8781695096670051434518) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10404368998033136959498) (lf 1105974) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 13624729795) (lf 1080989262411497524) (lf 13624729795) (lf 13624729795)) (node (lf 9371954918371161129118) (lf 1103503965637296166) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 2105581) (lf 8191291221909447508030) (lf 2105581) (lf 2105581)))) (node (node (node (lf 4630618117) (lf 3277083) (lf 4630618117) (lf 4630618117)) (node (lf 1008894837821472912) (lf 1026904284635496472) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1053955576194228418) (lf 128657491050586) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 9076870068535266394278) (lf 6124985642184786214924) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1695889) (lf 3457357) (lf 1695889) (lf 1695889)) (node (lf 1044936279761125512) (lf 1035913683047710748) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 132505178595533) (lf 1117018059967332438) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856929871) (lf 828755799856988180) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 117108525670533) (lf 3506547) (lf 117108525670533) (lf 117108525670533)) (node (lf 3691405331) (lf 136347495350324) (lf 3691405331) (lf 3691405331)) (node (lf 121510733373595) (lf 1103463281961631756) (lf 121510733373595) (lf 121510733373595)) (node (lf 974947) (lf 8191102054232423186464) (lf 974947) (lf 974947))) (node (node (lf 1946378261) (lf 704523) (lf 1946378261) (lf 1946378261)) (node (lf 13758931139) (lf 15033172022) (lf 13758931139) (lf 13758931139)) (node (lf 141302345490593) (lf 134703463465030) (lf 141302345490593) (lf 141302345490593)) (lf 140204310388959))) (node (node (node (lf 319495) (lf 3260711) (lf 319495) (lf 319495)) (node (lf 1351717) (lf 131951596797976) (lf 1351717) (lf 1351717)) (node (lf 114912724082829) (lf 131956831289446) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638257893) (lf 7453178237092054122508) (lf 15638257893) (lf 15638257893))) (node (node (lf 3288604689) (lf 3424599) (lf 3288604689) (lf 3288604689)) (node (lf 15906201765) (lf 126454307012636) (lf 15906201765) (lf 15906201765)) (node (lf 6107603027) (lf 8855464095949909688410) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090799) (lf 8191291198819703324692) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 87421443301523) (lf 3473791) (lf 87421443301523) (lf 87421443301523)) (node (lf 16711622809) (lf 1080976068271767604) (lf 16711622809) (lf 16711622809)) (node (lf 15101304989) (lf 1103475377260806166) (lf 15101304989) (lf 15101304989)) (node (lf 1728691) (lf 855785095410728998) (lf 1728691) (lf 1728691))) (node (node (lf 720662262378037388) (lf 16644104312) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687883331) (lf 139646433148982) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504023779) (lf 1103503967784779846) (lf 15504023779) (lf 15504023779)) (lf 3162371))) (node (node (node (lf 106507) (lf 3424565) (lf 106507) (lf 106507)) (node (lf 10846928735012479320070) (lf 981868287690981400) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465223) (lf 8855464088253328293964) (lf 5436465223) (lf 5436465223)) (node (lf 1974505) (lf 936849886958714892) (lf 1974505) (lf 1974505))) (node (node (lf 1812111379) (lf 3514795) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 1053928081825906716) (lf 4228243499) (lf 4228243499)) (node (lf 186922681532436) (lf 9372063005305799114848) (lf 186922681532436) (lf 186922681532436)) (node (lf 9372026984762365821102) (lf 8781397859094644441110) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10268893333) (lf 10469212167) (lf 10268893333) (lf 10268893333)) (node (lf 1432213954964602910) (lf 139646433148980) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 69825364418639) (lf 1103503965234642976) (lf 69825364418639) (lf 69825364418639)) (node (lf 17114800375) (lf 7674728336952530599984) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805829787) (lf 123154362794070) (lf 10805829787) (lf 10805829787)) (node (lf 14027382921) (lf 1144046255204073526) (lf 14027382921) (lf 14027382921)) (node (lf 1603338648727339044) (lf 7674512142180183867400) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3211529))))) (node (node (node (node (node (lf 286725) (lf 3178765) (lf 286725) (lf 286725)) (node (lf 12819095707) (lf 131948912230411) (lf 12819095707) (lf 12819095707)) (node (lf 14027366537) (lf 123158993305676) (lf 14027366537) (lf 14027366537)) (node (lf 9003056068993060733092) (lf 828744803935240200) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 9887580933094851559428) (lf 3408183) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745419427) (lf 1116976278525362200) (lf 11745419427) (lf 11745419427)) (node (lf 7449731147) (lf 9150666036628746534988) (lf 7449731147) (lf 7449731147)) (node (lf 1630363545429098538) (lf 8191246158425383026700) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 12013707411) (lf 3506533) (lf 12013707411) (lf 12013707411)) (node (lf 11879702699) (lf 8486484144393913319452) (lf 11879702699) (lf 11879702699)) (node (lf 9003002017000365523092) (lf 9150666049822886068324) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 62129856913457) (lf 882806692101259286) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12416393367) (lf 425991) (lf 12416393367) (lf 12416393367)) (node (lf 139650795946142) (lf 1080983764853276724) (lf 139650795946142) (lf 139650795946142)) (node (lf 105785658223678075989245982) (lf 1103490771363348516) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 206716307161192) (lf 936857586492899398) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 1335443) (lf 3227927) (lf 1335443) (lf 1335443)) (node (lf 10625756950164884619280) (lf 1144050653854679160) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 113813212455107) (lf 14630469718) (lf 113813212455107) (lf 113813212455107)) (node (lf 131407277777063) (lf 999900281473581064) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 385041) (lf 3227975) (lf 385041) (lf 385041)) (node (lf 15637815461) (lf 9371981900930087698456) (lf 15637815461) (lf 15637815461)) (node (lf 62128917192783) (lf 1008926169741606998) (lf 62128917192783) (lf 62128917192783)) (node (lf 15906726093) (lf 6125039689778361270292) (lf 15906726093) (lf 15906726093))) (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (node (lf 1450159) (lf 9372026939125384740892) (lf 1450159) (lf 1450159)) (node (lf 2039961) (lf 1103473177297993736) (lf 2039961) (lf 2039961)) (node (lf 132507057856721) (lf 7674611231267590848538) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120407060603027) (lf 126452897726518) (lf 120407060603027) (lf 120407060603027)) (node (lf 8338874188302428700867) (lf 1117019159478976564) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 193520556818512) (lf 134702523875376) (lf 193520556818512) (lf 193520556818512)) (node (lf 140753864851676) (lf 8781650087062056714310) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 13221568645) (lf 3244321) (lf 13221568645) (lf 13221568645)) (node (lf 2886000675) (lf 1143997876691959832) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921925) (lf 126458870415456) (lf 44535388921925) (lf 44535388921925)) (node (lf 1908841) (lf 7231790286609372577804) (lf 1908841) (lf 1908841))) (node (node (lf 1695903) (lf 3260753) (lf 1695903) (lf 1695903)) (node (lf 10994736874783047434250) (lf 10469425180) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027432081) (lf 1117021358502264918) (lf 14027432081) (lf 14027432081)) (node (lf 69826572574767) (lf 882806691967041556) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 954848892909928580) (lf 3449251) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 29140480991253) (lf 14630469684) (lf 29140480991253) (lf 29140480991253)) (node (lf 999920078253867210) (lf 1103464382010146836) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 679987) (lf 999900283084193824) (lf 679987) (lf 679987))) (node (node (lf 1946329101) (lf 15301640199) (lf 1946329101) (lf 1946329101)) (node (lf 14295867589) (lf 16643981366) (lf 14295867589) (lf 14295867589)) (node (lf 17248821409) (lf 134706147819630) (lf 17248821409) (lf 17248821409)) (lf 1153061708850118846))) (node (node (node (lf 1630343) (lf 3244331) (lf 1630343) (lf 1630343)) (node (lf 1351843) (lf 8486421091800106762264) (lf 1351843) (lf 1351843)) (node (lf 114912724033677) (lf 139653681234026) (lf 114912724033677) (lf 114912724033677)) (node (lf 16712016103) (lf 7453205258689818394636) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879456909) (lf 3473755) (lf 11879456909) (lf 11879456909)) (node (lf 96768433094796) (lf 9150503880653881835548) (lf 96768433094796) (lf 96768433094796)) (node (lf 14698586323) (lf 9372026973210245202010) (lf 14698586323) (lf 14698586323)) (node (lf 140203907735727) (lf 828750302432985110) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 86871553228934) (lf 83571943850008) (lf 86871553228934) (lf 86871553228934)) (node (lf 12013887643) (lf 1026937269984591924) (lf 12013887643) (lf 12013887643)) (node (lf 1826911) (lf 1103509462121775126) (lf 1826911) (lf 1826911)) (node (lf 2023543) (lf 999900283486847014) (lf 2023543) (lf 2023543))) (node (node (lf 1302559) (lf 981896874993221643) (lf 1302559) (lf 1302559)) (node (lf 98531217821735768159698950) (lf 1053967664244621366) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007363) (lf 1103509466014089296) (lf 15504007363) (lf 15504007363)) (lf 3260675)))) (node (node (node (node (lf 548875) (lf 3293453) (lf 548875) (lf 548875)) (node (lf 14966841503) (lf 1026940568519524363) (lf 14966841503) (lf 14966841503)) (node (lf 1908945) (lf 131955086458956) (lf 1908945) (lf 1908945)) (node (lf 61029942616135) (lf 8191029983444245594120) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 9731940485) (lf 3162431) (lf 9731940485) (lf 9731940485)) (node (lf 11879637157) (lf 8486484142194890063896) (lf 11879637157) (lf 11879637157)) (node (lf 14027448523) (lf 1117009263874195540) (lf 14027448523) (lf 14027448523)) (node (lf 131407546245323) (lf 8781650055176219508748) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 14161207443) (lf 3211625) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 8634085118581622439964) (lf 11745452199) (lf 11745452199)) (node (lf 65426780905495) (lf 9150666050922397696102) (lf 65426780905495) (lf 65426780905495)) (node (lf 1657386792662138928) (lf 1044936278686892054) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 10805780617) (lf 9060401204) (lf 10805780617) (lf 10805780617)) (node (lf 5570601027) (lf 1035951066443415604) (lf 5570601027) (lf 5570601027)) (node (lf 140202833862863) (lf 1103512761596231716) (lf 140202833862863) (lf 140202833862863)) (node (lf 141303956300009) (lf 999910180299456586) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 1089541) (lf 3408153) (lf 1089541) (lf 1089541)) (node (lf 123705863938201) (lf 8486204919017992585240) (lf 123705863938201) (lf 123705863938201)) (node (lf 129206375243971) (lf 15704342614) (lf 129206375243971) (lf 129206375243971)) (node (lf 131407143526567) (lf 8191246156226359771144) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 385055) (lf 3162443) (lf 385055) (lf 385055)) (node (lf 12416589961) (lf 9372026936926361485336) (lf 12416589961) (lf 12416589961)) (node (lf 62128917192721) (lf 1117012562409111638) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974509) (lf 7674566191972782178324) (lf 1974509) (lf 1974509))) (node (node (lf 83417800140907063963435012) (lf 3441009) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1974449) (lf 5771804724) (lf 1974449) (lf 1974449)) (node (lf 50033349713947) (lf 1103489669972656136) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303419117745) (lf 936849887898239002) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14698111123) (lf 13691314252) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 1144042956669141044) (lf 55531042086981) (lf 55531042086981)) (node (lf 15101321437) (lf 1103492971191943216) (lf 15101321437) (lf 15101321437)) (lf 1720444884563640382))) (node (node (node (lf 11074183301) (lf 3195173) (lf 11074183301) (lf 11074183301)) (node (lf 11476967587) (lf 116558433779736) (lf 11476967587) (lf 11476967587)) (node (lf 1495239061920104516) (lf 139653010145376) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 66528037642341) (lf 8191020978444014092300) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1140957193) (lf 3391829) (lf 1140957193) (lf 1140957193)) (node (lf 15771984035) (lf 1116978477548355612) (lf 15771984035) (lf 15771984035)) (node (lf 16175079633) (lf 1144050653250650198) (lf 16175079633) (lf 16175079633)) (node (lf 110621361578709332567834702) (lf 1044936278552674324) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 47830836387863) (lf 3187075) (lf 47830836387863) (lf 47830836387863)) (node (lf 34638307680279) (lf 15704342580) (lf 34638307680279) (lf 34638307680279)) (node (lf 999919527894007962) (lf 1103486372243030036) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2007251) (lf 8191246169420499304480) (lf 2007251) (lf 2007251))) (node (node (lf 86322065875085) (lf 15436144742) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295801989) (lf 1117009263874179126) (lf 14295801989) (lf 14295801989)) (node (lf 6913040483) (lf 1103496270666399806) (lf 6913040483) (lf 6913040483)) (lf 17249067257))) (node (node (node (lf 1188959098322862084) (lf 3211569) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1876133) (lf 9371864807339775852568) (lf 1876133) (lf 1876133)) (node (lf 8117504253868195217548) (lf 9150539935839179931724) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175145189) (lf 7010528436916257636364) (lf 16175145189) (lf 16175145189))) (node (node (lf 14026940553) (lf 3277151) (lf 14026940553) (lf 14026940553)) (node (lf 129754184581260) (lf 8634031075386093895708) (lf 129754184581260) (lf 129754184581260)) (node (lf 14698569875) (lf 9150612004428334268512) (lf 14698569875) (lf 14698569875)) (node (lf 140203773485263) (lf 8191075027137100775446) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 18143619768329) (lf 83571944112152) (lf 18143619768329) (lf 18143619768329)) (node (lf 11946770586) (lf 1117009263874179124) (lf 11946770586) (lf 11946770586)) (node (lf 53332690034719) (lf 1103503964831989786) (lf 53332690034719) (lf 53332690034719)) (node (lf 8121147447) (lf 8191246172719034187814) (lf 8121147447) (lf 8121147447))) (node (node (lf 6375612447) (lf 116557292945492) (lf 6375612447) (lf 6375612447)) (node (lf 1035941177349128326) (lf 1080990361923141686) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8634112179769926238370) (lf 1103512766159634536) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3350935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 1080987063388209163) (lf 53328528793625) (lf 53328528793625)) (node (lf 1044949476048404616) (lf 119860995244116) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 56631493189671) (lf 7674566185375712411656) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 13758505101) (lf 3350935) (lf 13758505101) (lf 13758505101)) (node (lf 12416589991) (lf 9371954879332323426328) (lf 12416589991) (lf 12416589991)) (node (lf 13893198023) (lf 8855464092651374805076) (lf 13893198023) (lf 13893198023)) (node (lf 131407411765419) (lf 828744804740546580) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1220629) (lf 3359083) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 8855464061865049227292) (lf 16040452263) (lf 16040452263)) (node (lf 103367511432038389123694614) (lf 9372063010803357253738) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 132507192107217) (lf 8191246163922941165590) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10404098780955983101962) (lf 136348502523956) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624713411) (lf 1144037459110920244) (lf 13624713411) (lf 13624713411)) (node (lf 1144037465621479630) (lf 1103489671985922086) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 16712016057) (lf 1044957171689521246) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 4630585349) (lf 3162395) (lf 4630585349) (lf 4630585349)) (node (lf 8264866511433774596240) (lf 9371648634557661675544) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 129207314800843) (lf 123159932829786) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407143297191) (lf 5682263784414951669772) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 3375437) (lf 1187975) (lf 1187975)) (node (lf 828759099600830600) (lf 918820090991247388) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12396716473473078755344) (lf 1117015860944044118) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1957999) (lf 828753600833699860) (lf 1957999) (lf 1957999))) (node (node (lf 117108525670547) (lf 3391859) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 126450682740788) (lf 3691421747) (lf 3691421747)) (node (lf 1558295504352788506) (lf 1103503963624030216) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 9445818464107209818288) (lf 828752502127362080) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 18143888236557) (lf 14227767307) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953940561512599404548) (lf 14227767350) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15101321377) (lf 1103512762401538096) (lf 15101321377) (lf 15101321377)) (lf 141304358887647))) (node (node (node (lf 1105927) (lf 3162407) (lf 1105927) (lf 1105927)) (node (lf 12013854883) (lf 125354526933016) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 136354743648356) (lf 114912724082885) (lf 114912724082885)) (node (lf 1621361844068098148) (lf 6272586616372495335436) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 2214731785) (lf 3539285) (lf 2214731785) (lf 2214731785)) (node (lf 11879669901) (lf 119857237147676) (lf 11879669901) (lf 11879669901)) (node (lf 8855446076609906966672) (lf 9150593986731289870426) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 132507192090855) (lf 7674737328758622568468) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84022336846697872777953286) (lf 3383707) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 954875276826345524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832853149) (lf 1103512760522489876) (lf 14832853149) (lf 14832853149)) (node (lf 2023603) (lf 7674701308757696561188) (lf 2023603) (lf 2023603))) (node (node (lf 121506840682645) (lf 15704342539) (lf 121506840682645) (lf 121506840682645)) (node (lf 125907840311429) (lf 126450683002934) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913024035) (lf 1103503967650562116) (lf 6913024035) (lf 6913024035)) (lf 17249018081))) (node (node (node (lf 10268844169) (lf 3326257) (lf 10268844169) (lf 10268844169)) (node (lf 30239724199971) (lf 8855392002071987912728) (lf 30239724199971) (lf 30239724199971)) (node (lf 8707854109071898083468) (lf 9150593979034708475980) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1908965) (lf 8781415867995595816972) (lf 1908965) (lf 1908965))) (node (node (lf 7674638256168252833928) (lf 3408225) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228259887) (lf 981870486714236956) (lf 4228259887) (lf 4228259887)) (node (lf 186922681647124) (lf 9371999954911015813216) (lf 186922681647124) (lf 186922681647124)) (node (lf 9372026984762366017742) (lf 8781388851895389683734) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1261025489527668744) (lf 1116976279532273688) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 69823216672815) (lf 125351037157428) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701903) (lf 134702523744288) (lf 69825498701903) (lf 69825498701903)) (node (lf 7986798679) (lf 891813892698193962) (lf 7986798679) (lf 7986798679))) (node (node (lf 4228112407) (lf 1035944471588290644) (lf 4228112407) (lf 4228112407)) (node (lf 13356277897) (lf 1117021358502264886) (lf 13356277897) (lf 13356277897)) (node (lf 55531981545509) (lf 828743704423596040) (lf 55531981545509) (lf 55531981545509)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3195157) (lf 1597573) (lf 1597573)) (node (lf 53328528744465) (lf 1080992560946429963) (lf 53328528744465) (lf 53328528744465)) (node (lf 99739700883462732043010058) (lf 128657088397396) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407277777123) (lf 855785093397463048) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 13758603405) (lf 3227973) (lf 13758603405) (lf 13758603405)) (node (lf 15637880999) (lf 9150611964845915668504) (lf 15637880999) (lf 15637880999)) (node (lf 16040714439) (lf 9150639019429028773972) (lf 16040714439) (lf 16040714439)) (node (lf 1071986469458493610) (lf 7674521155976508391444) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 46732801122323) (lf 3506539) (lf 46732801122323) (lf 46732801122323)) (node (lf 167129056133136) (lf 9150620974244193681436) (lf 167129056133136) (lf 167129056133136)) (node (lf 1745049) (lf 1103464381204840456) (lf 1745049) (lf 1745049)) (node (lf 132507192074417) (lf 6272613645666841002010) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 87421711769747) (lf 442379) (lf 87421711769747) (lf 87421711769747)) (node (lf 14161600707) (lf 1117018059967332404) (lf 14161600707) (lf 14161600707)) (node (lf 1144037465621381278) (lf 1103509463195516966) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 2105565) (lf 8781541999571487998020) (lf 2105565) (lf 2105565)))) (node (node (node (lf 4630683653) (lf 3293467) (lf 4630683653) (lf 4630683653)) (node (lf 1008894837687255184) (lf 1035911484024455192) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1053962173398221003) (lf 131956025983066) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 8781695141208057757862) (lf 6272559594774731063308) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1302663) (lf 3490125) (lf 1302663) (lf 1302663)) (node (lf 1044936280432230536) (lf 1053928081825628188) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 15101206735) (lf 1144039658134208598) (lf 15101206735) (lf 15101206735)) (node (lf 62129856929839) (lf 7674611227969055965204) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 702645114753925252) (lf 3252619) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1466531) (lf 139646432886836) (lf 1466531) (lf 1466531)) (node (lf 122610245066955) (lf 1103473177566429196) (lf 122610245066955) (lf 122610245066955)) (node (lf 974931) (lf 855785095008075808) (lf 974931) (lf 974931))) (node (node (lf 1946378253) (lf 14630838362) (lf 1946378253) (lf 1946378253)) (node (lf 14295802051) (lf 15301640246) (lf 14295802051) (lf 14295802051)) (node (lf 15101304993) (lf 134703731900490) (lf 15101304993) (lf 15101304993)) (lf 140204310388927))) (node (node (node (lf 581639) (lf 3309863) (lf 581639) (lf 581639)) (node (lf 55528894275619) (lf 136349643374616) (lf 55528894275619) (lf 55528894275619)) (node (lf 121509793849541) (lf 136354877866086) (lf 121509793849541) (lf 121509793849541)) (node (lf 15638257893) (lf 8191048000041778364428) (lf 15638257893) (lf 15638257893))) (node (node (lf 5436088337) (lf 3490135) (lf 5436088337) (lf 5436088337)) (node (lf 15906201741) (lf 128653330300956) (lf 15906201741) (lf 15906201741)) (node (lf 6107619411) (lf 9371972930014716657754) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735783) (lf 8560226080294565445652) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 711652314142883974) (lf 3506559) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16644513944) (lf 1117004865827602484) (lf 16644513944) (lf 16644513944)) (node (lf 14832804045) (lf 1103478675795738646) (lf 14832804045) (lf 14832804045)) (node (lf 1108019663920054450) (lf 882806693175001126) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 990879889489084564) (lf 16643981323) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 56630687948871) (lf 1117012562409111606) (lf 56630687948871) (lf 56630687948871)) (node (lf 15772459235) (lf 1103509465343000646) (lf 15772459235) (lf 15772459235)) (lf 3187075))) (node (node (node (lf 221195) (lf 3473717) (lf 221195) (lf 221195)) (node (lf 10847144907794593103878) (lf 1008889885857857560) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6376005711) (lf 9150611993433217990732) (lf 6376005711) (lf 6376005711)) (node (lf 2040041) (lf 999900281742016524) (lf 2040041) (lf 2040041))) (node (node (lf 1812127763) (lf 3375461) (lf 1812127763) (lf 1812127763)) (node (lf 7449468971) (lf 1116978477548617756) (lf 7449468971) (lf 7449468971)) (node (lf 14295916693) (lf 8855473108646722584676) (lf 14295916693) (lf 14295916693)) (node (lf 9372026984762097385646) (lf 828755799991205910) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 88520954929289) (lf 10470088732) (lf 88520954929289) (lf 88520954929289)) (node (lf 11732696719070564040734) (lf 1008926169741606964) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825364418591) (lf 1103509462792863776) (lf 69825364418591) (lf 69825364418591)) (node (lf 16712130791) (lf 936853188446388286) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805829783) (lf 123151745466379) (lf 10805829783) (lf 10805829783)) (node (lf 1908935) (lf 1144050653250650166) (lf 1908935) (lf 1908935)) (node (lf 1603336999258325028) (lf 8191020976244990836744) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3227913))))))
set_option maxRecDepth 524288 in
private def p42428 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x447e45187faa23b20e4452511b836608d2484c9371211205605a88b1102943b61c990eca0eb41d405a504385f6410a88cc0f52229445e45288b192a222c288ac3070195444e03f83011027016405a8813129e1fec03780072089444619880caa21f19f4398510d809a0282870c183017a08f283bc0f52215229e05a907702b1205e05a8813102e253c49f87fb114e43841f0510b80ca0c24065510583e601fc88251098b4612d2883c4930b41217e1a8885ea20b03fc881c351213d440626380caa1ff00c404550fd81b2120c3f2508b88f6016484550fb80b20f8a87cc0d90912184c3f250f7816a204c4a788c1096543d626680caa1e70164004806c903b207405a50e380b2438a878c6630c750e063d58380a1df01640b78158a1db1a0c21250eb8b4a3f62874c7ff11891f9602c87e4a1cf1fac1f250e5902602d2871c0b51026253c3fd806ea08b411413f50e1801201ba49bc953126e1d2286ac05921a9437e3ff8870a1bb24c403950db81ae436602c8072a1af06340ef50d5806a01aa869c16f01ae0bd442f50d180b241aa840c059006e01b2829c5a50969217e02c908111e2217c13e8011000e414a840c059100620ac8405075a0ea0a0a867c1b30445224e4928892a0af02d482b8226a19b209c41d505f802e02d482f87e090d723c443550cb861a1bf2864c063041a058244fc93f113d431e12782ea915b225c456485790ae02d2862c8150169418605a9061032d3f6605a84b51fb2204a861c30d0e6143068508220a17f0164067808700da42f63ff880aa17703fc0ab50b989be15a42994abf8ad233c2162c081058929d646588971021290643588f1101d28c65188a4116d6048c55f4a31946204840938aee946329d40958a30a16f137481e47f58fea23527fccff90b5142d63b48788a1672564471c95311c525164a389449037206c05a50b191be23f44af48cf92a6233a857c7730ae61ec2856c4030e7542ae3258fcc92ab255c4aa9034a153199432050a7892a032a852c4a10b39218e4a78862a147091c30c828490b724fc42d50a1908e1ffe49f87fea13f016c05a907702b542760638442a137219483d83209013254440450998cfa1cca84bc5fd209b1d2482688fea12b25444325075a0ea216a846c05d211941be0f481b7016a022442bc813129e201a3f7c043008a078a3f5c8ad016a1fbc40e47df90ae217c3ef87eb0ff622ac8375093902e02d23f2c0b51026205c3ef87e50ff6229c837d06f00dd424649f88a6a11f217c47888aaa11b091c13f508b87260f8a844c1d50469421e1c9850d07cd421607985c50479420e2db823ca10301ac0028156a0e341c405a507f810e0c7c83ec80920f725444375079891e032a839d0730169209e49f8826a0ef209c83ac93f102d41ce40c8fef02ad41c640d832310eb1fac43a506f80120f8a411c94f104541b602d803501ae05bc835c06b126302d449887fa907b249441e50699146210a827d04f10ad419e0f88156a0cb253c42b483992a220e2451c94f1145418e0cc80b520c320e482fc951102941764218222a0b7037482cc221016a415e4988842a0ab040c0af48299052249442e505382ae01ac828c823209f253c3fd481f92a2207a7e1cfc3128241364ab8934a0971fac42f504992b224664a98918a08f037c110504590be02d43f5881aa087091c13e5041863e02d44368931929e204a3f9c7f312613ef67de8786a07f12942364fc18ed23f02446c7d10dbe1f1a3fbc7f7111940f627b903b91aa1e2c3fac7f512951fe63fc8954a073086c2d45037812a11da81ac7690f6140ce4a1887b92a621ea3fcc7f912821e2a818c0c90b3d40be80f85a8a05b1da43c5502b84a600b2814c5a909b623e4813c8d109ed40963ba87b0910b255c44250238cf21cc2810c5a7203f233c4a988f6a03b137c299501b82a20d5a49cc9390e9123464a388d0a0331df43e35017822604443af48338fea20ca80ac8cd11c3255c470501391c2255c4a047f18fe222241ab50118e9223944a38938a01f233446cc95711b121f64a3887ca01b1c543d3500b804e00a42f750098ef6401e0a88512a00b157c35883d308d9400e1da80171136253c3ee50018d4e1554218846c9fff1eb4386895512ae24aa7fec7871ff7169c7fcc945128e23e27fbc7cf0f313fd626d84f484a30944127836e9fe712747f04c818ab608e263fc107027d17061ce85c098fb125c1ce844298f731ec63e86490c9e320a63ecc870c96320263dcc7f18fa193463d4001800e000417a827f1fe30c8442b894f10d9223e4a7888e9fdf24944144fed8c4218a43af4feb818600b2129c25104a61d7a7f4c49908853f9e398873b061a3f9625080ca9fc7124c7f0c2030b3123ae4a788ea9fbf05e40818140847f156c23b4239847e02e411c4fdd8d6a1e9a7edc4b111463f664a788c08b930c3437f45c1892e10ea2dcc5c90b821e9a2d8c5b90b621e9a7ebc2030469166e1cb8fd68b2f166c06385969faf115c7eac48f08753f4e35a874f1fa3158c3d34fcf88361a227e6c7890bfa3f2e4a1890192a624027e4c55b0f4d3f1e20d85369f8b18dc7d84fc38ba21d22268c4bf09a2032a7e0c7891f7f1ebc7dec9411f77255c4aa4fb98eda1e2a7dbc11303613ed63b7878a9f6713a4275802c9f630954187828c9f5f15a47d6c4df0a61) (q (ReplayFast.packedGroup 6 0x239a916c08300fa4892915c08301024872914c68b0f0e489e4a2891aa44b12a422852238f820daa910d0b9243f23944a2878aa43b1744345521b89ba14da90cc05d115642448259093001a09fa90bc0e5019548562aa854c9213242430e5213887e110c1cb823ea4230e4c907c3e3241b447c03751f3893a07f48f9854104621662905c20301e644b2904c1c1010d481e01b920581b201ba901c5e50d350dee17b881b112a0dea900c0d3089600f404551ff806e0f8c8fed11f00d947ee02180a0a3f30c3439291f7892a1bea8aac10b22a947d635a8474a3e715047db51f1817a02ec8c585e50df947be382860f0da547b60f6806aa3d707dc1a88156a337035401e844d0115426e352919aa113091484d426581e24222099c82110a21f8c1328132a3d307fc11e51e783aa0124171823902921d942dc51e5840208f28abc5ed22ad478e014810702120fbc8f0c62d0c661d7a8efc5610f4d0e7e1d0839f0ebd418604082fd20c1477684a82c6a3b7156c23651d98c2601c48ebd04f04fd42ee1a890bb105209f28eac00500e1474e49088e50a61474637287c4a39f137429851cd8ad2088a847d08f0501472e24e83eea39306dc11051c788fe23f28e2c0630416032a8e1c031089a01b48e0d0bd011146fe35386a0a37b1bbc3e251bb8bbe180a8dcc6a30db21a7a0bcc179211144f6031913ca36f1cbc394c7290f4d46d6067803100d946ce17f9092a36314ac0ce51af8abe1e9a8d6c1f3032d46ae3ff8070a35320e44228220a34f0c2c107912ea34b083c7f251a387160f828d0c6db01954576105806322b9467e13f801507c546562509194a33b0bd430887070da53f9618c8fe4a337177c3504265875a0992847d08f07c946662f28640a32f1a8c35050a1a142088a8cac7c32315464e22680888e571fec03747278e561c9c3d3446985ca1e9a0edc0e903b611a4050519180120f828c7c2f50c221c1c7f8827ea31b14340ad505d91fa41728c5c3190dfd46261ca83eea30f091c43182c6a30b18341f751838f8616828c0c03500dd45fe825880321b145f63b0835ea2f722b41f151798c2643b484651778c2645d61c583e2a2e7040c0b051718b9e3f328b7c4cf0e7545b618c912aa2d7131439d509b85e6426c16351698d4e1e9a8b3c7c306320e1a8b2c5112287237c3a451338ffe4362893d05100d90e6e1cd83990ebd44160fa88fc8f730c643dc8386a1ff1f4c7e450fd91f6169a83fc0d3007641fa87dd0e510e1419e0b79066a1f3412c401806ea1df0a0c876d08f07c543963ff806e80e70164039507f80fa41fa42bc07d10ad411602e9044a0eb017483a506f81a241ba869c0e1224d42fe04190fca1470bd487c47df80be1f7a836c1eb20d9421e06d84b0a0a711fc8294c8185ee0c924abc08321d9254e180910492a3017c851494f890a421a4a3c07d217d24fe2b18c80927b07ac8a1493b80ce44ca49cc1eb21dd24ce0f590d2925311f487d492780fa43fa037c05900dd01c602c807080db0164036419780fe065a13ec05d04f9022e03e808a833301fc0cc419d80fe06721f1c05f07c5021e03e80868843020c21043e180be0f821f3c05f07cd0f9602f83e4833701fc0cd428180ba0a02142c05d05090a0e02e828282b7016c0ad415980b605620abc05b02ad107e041841e8847020c211408980fa0222046c07d01192496254844e858f0204163442581061092490c947127123764a388dc9113251c4444831928e20c2481c947120522e64a988b88fc724fc3f14911927e2442428c93f10a1208649f882091fb253c87247dd929e1f72457c94f124122664a788ae910722644414835913220d247dc8fd11f523a647e88e891bf23f446f48d591fa235245fc8fd117d2476499891c921724cc48548bd926622f2482c93312091fb64ab87ec922f255c48b4897912e24a248ac897122923ce44b88f29197225c46548a1912e2282478c8f1124d244e478891290a723c442948ef924a23ba424c92510911f864a887e0913b254444e484f92a2213a3a4c93d0e9124d649d87488fdb24d43a440178fda005a3f4c7e9002d1f9e3f380168fc71f8c00b47e18fc2005a3eec7dd002d01ae06b805900d5410e02e9042a0cf03fc02d9066a2b307a48ac4ff78ec23fda7f9c5b71fe5458e0278c7e8c0b1d8c3024fc580ca3f12146c06505190596031816482cf018c0b3416380c6058a0b0c06302c1180e3b186028c171d8c30546078ec6181a304c7630c11141e3b285068f331d843cc4fb180ca3ec28b0c66b0c79457e3e987a6a2bb0c64853515b908e08820afc06303fe06040af406ba18201aa82ac1ff00c605e482a515980fe03f40da8196a2af17ac016515580c607fc0bf815ea0f70bdc06e831e90cb41ec43251538d6a11b285dc1f300ba0d4485d4fe38b763f8a039c0d900e545462db823887df019c1f7514f904e22428a6c6a905d5452e36c91498fa21f2a44ac8f1112922d644b88b4a28f13142365145900e20de4a78836a28703ec0b58156a28300a41ec513f841244ba89ec1ff019544ee1898700a2731c2c25a5137893a191213fc05d04fd20662e28236816b206405a5135918212c2899c0f522631244065512f81ea44b624980ca90af215c045512b893e032a894c0ed0195449e38484b2a24b19f439d5123865a032a890c081213d) (ReplayFast.packedGroup 6 0x1940308021003226244c989cf0a3a05144da939f00ce01840108019028a26d40938dfb0c2638024c9d3990efa1e5c4c4899d0b56149c033806500c2008400c86430a3a05144da81271bfe37d43e1806300c2008400c8145136a049c6f983511bf116ae293896b27321e5c3be851d1d2226d429385aa931f097418e82ba8b57008400c8145017e02dc11e806700ca16ac0938ead1d663a9c30989cf1d32190a2d5c98f1326261426d85ab1d3b4e4c8044e9980ca018c7588e931d4e1f0c755835113393a46010852700324e6428e8145017e02dc3be8797047a030c033806301ae3a8c4e793a112d605bc0b893a31d363a8420184d70b323a642228037242201bc74e87fd0a8611744048e351d220222751c96b00ce0194031816f02e23a5474d86131d454e8e0b781711d3d4e8603380650dbe190a9cfc1271be94e762ab87a6a737144c80784f4a7331df433f8ff6a72f1acc30553958bba19029c9c8d911e94e4626d938f201e40229c7c127253143ce40088a921e60f829c6c6970d3218ea9c5c2f520894e263ef827ea70f08149c2c18502c14e0e1219381860609fa9bfc4b126fb4394462537b913e22ca8e8c7d123a1438606390e0a6f31bac2f2863aa6ef02f405d87c30e014dd61cb843a94830be40699092907f20fc0cb80050022290241fc83f107a21ac40682c5000e021a9b9c52d03390e060fd8305070129061798a40a6e307c407f815aa6df016c0fc881aa6db0e943af536b8a8617029b4c2fb05091ce6028850507b11cd639a879d0e714d9e0878166a6cb07dc0ad536389361a4c1d2843c95d71db43b78bd894e348e443f4a3d923a239a43cc91710f128b651e8a71145a049c5754a71824204ac5384a3d947a2aec0918b6692f74d8c4bd812713054d8e091812113194d864a189010bf54d7e36f935d8f021f129adc76b0f0d4d663a2834aa06717442fd487f8aba172a3a0c64f0e8224142fe873d0e8a1e24819834a8e8321fc4a4834b0e821e229abc20125891cfe2b693570e861cfc34290490f594d5e2b692a326954d563a184f30bfd4d4e2188474a67b177499e5351917e241a9a7c79d0b8608fa9a6c6bb250b17449428684a69715b429853498d72174c34243d18d6a027c17543c187820f440165141803645029a3cf591ec61a0c7b55345822e0d2a8ebd1d700dd4d0e466934191b2144a99fc12325314cf632e8602911b1e04446533b8efe1e6299cc749266f235427a533588363eba999c56308e54cc64a18fb4a65f241443f532d890e1b54478881aa65717442fe532988361a12993c41b0a614c9626e84f69d233a4471a81b71d25406e3bd901aa6471dec0a881230a26403c27b532188361a2a98fc4e70a994c763d281e08c3f187c3af531b920a17ea908c48324214c663b793188fe31fc44ad47f78fee0d5a98cc357129b1e2c3fbc7f712994c5e2b68532a62b00c403690bd124d4c4e490895aa6231b6439b530f8e7a1d0c288530d9f5e15a4985c8e311ee16a2984c08105e6206a983c59f0172135a982c48307260f9c88b8424a60716dc2cf530181ea135a97fc05d04861f7297ec487072618641f352fb81fe229a97cc083090a23f297bc30103f6424a97ac7710f5d4bce07892baa5e303c4977c203019525564aa8940a5db137429952eb8c9e1804974cfcb0f114b9e2e885fea5cb11242238e46a5c71c3c970c7f312914b7e4a188cf09ed4b76468891aa5b7173c2e98be6a3fb47f41f052d9a16614ca96bc0f301ca39321adc47d241a0f921a9c3530e820d6a96ac68321114b4e018844901114b46296841ea59f013c0a24a41810e290416252cd8c6e0a32965c83d101a0222964c1f101fe065a963d0e909654b1618880caa5871a9c34e52c1900201b295fc0fb01fe38da235c46b0d5e135a95ec7e10ff94aee10080caa57300cc03648a780b6229a866c1f1032e43340ac5145a28a021a95bc05300594ad63e987c4a56702f405d87c30df94ac604b82ea90cb0bcc18f886505894abe3598608a55b0bcc12282c6a557122c30783e2a0fb41f419052a98e120c92953c2050216059a952c37505860da2951c8e912be239c48e86bb0d0a1cf43d652a18ac6027c0f2529fa53215cc466929d9f761eb294dc5cf0bf94a6626d84f6a527136c9495297a05e13da84bc5cf212d4a562b990af0b5223ec4af5293a15e13dc468895a82931da485b41438292006c0a152918d761eba947c3c90c054a361888386a5171a8c3d3528989421bfa943c0e909ad4a162fd890312354a0e3ea87a6a5031aac39d527f91ce22f4229527d8ada16a293dc3c70a0d49e646789010bf61d0c27a527789b649d646784f4a4e7139c28352718cde180a922c09f248949be2aa809f24db06a40f1526b8d6e1eb292dd25b24c149a63ec87a6a4cf234427a5265923a1a2a931c2d106dd498635d8688a4bf177c34d525d8aaa10c42a3525b922e22da92cc8cf0ae6495e47b85a6a4ab15b429a525389ba409e81388e4a4a3250c3c5524f8aae06a42a4524d827a141a925c5e30bc200b2924c4a50b4d491e27b84f5022e0ea4922c1e508ee490e10984a50b5949062738546a47f1d542a351118652444291ec74b0f4d135637386e5019648e426a85caa4771b9c0655239846208ac0655237928a3ed291ac2d10d3948ce2ef8604a4630b441b4522f917a))) (q (ReplayFast.packedGroup 6 0x86c52b544f859a06bc2aa8477085a0f2ca19802ca89b2d0ca25c37315a550cea198988a89319ac31f54478ce2182aa22c6770c1551062079440a8871f2c3e48781271151061fc863ea87f1df43e4543d8e6e1cec18986590e0150ee33e916aa87303d413682eea86f349c1a88d1ea4cf499c48d542d885210b404e8097285950d616481ad019550b6a1682c9035a032ca19c37312fd50c61b98adea85f0c4c37e542d835e50b259fc7690ede2cfaa16c989059a00b2a15c1fd047550a6913868aa6ff036c9bf483f85ee20faa13c20d02cd41860f99060a6c3192c9b053a58ee24e92879c0db21e5290603e8a40a553038495452f780ba4bda94fc773253d4c1e249930686b7036c1ad51ef891647ba85dc3012175478e24f91e2a84b120486953ef8eda4fba9ecc6a927b1508e07891e8807700ec04553b180ba4ec239fc6bb0e7d4dce0fa9372a6a715549a9446b81d211aa8c9c0d523254bce18592f2a647136c991530384064c0a866c0ff2199482601c9208a2df1f648b7516b8d5a45aa8e1c0d52385414e06f9052a843037464049578906255a4a8c2ff12a1253e02f894ea82f155ca0b540f8aa6503a9f1c47b27c54f7e10493dea83f08249df53af80724eba708c5631c214e1e0859386a83b192494d52cd862e4b328b3c20f22cd24f602d893c924f033c493525f8d4a497a9afc7d126bd076e02481daa0331f3c80c4a11814201345084a078d52281aa0dc43f087a139c1cb8506a833186470254178352152aa0ac1a9282715243ae836ea82319f420b4a11803e01249398440940f284450354098942288e18980ca940f5044a04808300fa1acc3578a1b2456246c48f8945117e114c1d789f90a3a281c7dc8a22a8231abc50f540b8952169a508c6a92816275a502c083140a3ebc508540d8eae0da23fac7f51f7140ee3b6903b271d502e3599409010601f4040940b0d16247c45f922d08a6272ca0689c4a81f06a49f3540d875e14644db540b8ba2272aa04c6b51361501e327878ca80b487c7d75403a44e1e2aa00c75b0c814ffe0b78642a7fb036470253fb82e200cc8f6538989360c4c34b86fa9c0b38149c453f98e120be419153f78942083c3e1859ca6d3091c9b453f58fa61f229f9c04f028d4fc61d792e6a7df136c28a53ed953a29ac1d78a76a7d70b541b749478062251a7f2c06101c63f929f4c243060209f28fdc0e323f54f9e2738548a7cb17a40164fbd8ed23ef43d653e3871a111c20f417983fe03940bc53e1808217e41db53df8932150c2ce53dd8aba4f6e3ec92fa8df3093414646f78dee032437c53d985a20ba27ecc2f701c21c2c7ec4133807e04ca9b0c76b0b9e4d843c453818c324e029ebc7d70f4d4f562b181e4a7a7072c05053d189ba13d29e7c8f70b594f3626e9274a7971fe43d653c98386088a9e3c85904f94f162d993c38a5616629e0c6d70c7d4efe2a181b0a77b07ac06e88a6a6130b144359308a77707e49dcc50d02b14ede0fc815690bf0bd406c885ea76b07dc32153b38aaa11ca9d7c1c1275d4ec604082470fc14ebe0688088a75b4b8438653ab86a224ca9d4d0a100d94e9e3fd806ca74b1b0430d53a18fea13d29cfc24720894e663089382a11b0bec846485f83ee217a9c9c95521694bee35787a6a57b092c12487eca53b1e1c3f68940a41f1774302506f80fe41ba8ffc8b110b1190e180885e8c7f190c3a9863e93fb02fc05b89fca05f3c1c0b78f409de3003c1f34eef8e4e46dc15f4eeb8a8e06c2774c7d10f4d3b963b487ac9d4710c434d4e118d6a027c23b4e0984864e2a6fdc781274127f60c8823c93ef0e4c20f49ef83e24bea4d2c5530f4d26860b585a88fbf23ec2d445aba57a01b21a6c67f0a3a1f7c6fd89ef02a20d340b6816f0b5612940338061082e0ea44d289a109b640bc27c49ef869a37ec3ef816d02de16ac252806700c227f428e841713de0ea42d4901f09f91f7e1a680bf016e37ec0b4823d0b5612940338061133a1f7c0b8851d082e26d41d489bb0ef6136c9a184f88fbf036c06180bf00ce01940318eef1de23bac772859f08fa184c3ef8e0513ee09fa702c015000e483a4fbc30306023bcc3e18ee8869b37ec2d584a500ce018c03091ff1c1e3a8c4dd851d082e26d41d484db133a018c0308e1100ce382c0328e050c2602fc0618e0f0b3e1dec4fb85130c82190c46f85cd0f861d241a68e08a3ff37ec4ce815113753fde3be8ff6a1fb00dc0368fab876e3e9e44e87fc9f4b173c2fd4e9980c6018474c4a018ff6228c1f049f7934e27dc50084db02a24e6a7bac6b30f4d3dce09384fc9edf43543fd827b11f93ace1c591fe9d5b437c1904ea3818602fc7514ea7913a0ed2751c77d0b3d3a667488e991bee018c0308ea182d6381a74cc0631d22018470a4e919d2205bc0b88e969d233aa40b68ee69c330a14414815a9c1b38340b58dfc9bff05bc7a345ab9bf605a42d580c3017e02dc28e859f1bfe08f470c4dff817e030c2cf8169004200640a2806300c23a44707816b1bfd3a460318e9102e23a8270cc06300c238647778e9182d202fc05b8021003205b40b7823d028a3ac2700ce011ee63dbc3078f749c0338047d286111f4d380630986191f5537ee293896a9bf34a7447a4df58f6237ce87e895e8b57149c2d5896a9327155c0d481de8b574e643cb85ab0a4e) (q (ReplayFast.packedGroup 6 0x2daaa18d4d506e650c4a4f8ad70d1a534456e54d98ed6500c9a454d78ed2487e90f949aa9ab2d3c5aa8b470d1a53445a654d3a9a22ea2a57d4c916a551a632694b728d2256aa3cc64d26b51a363b886c90d1a52bc48e837528f152be26e85d30ee21a3448d891f124223a419a94af243553461e4933ca99f0ea430154cb8bba532aa3ac6c10c9a3f0291bc205021606c2866c763083243fca58923706e65184a268ae315ae1374a3a90cd0f9a1d9c3c08ad5158e2b747d783370ba64042866c4dd06ea2b1c19b876f26321e2c4a188cf11c613dc90d8faf219951d616184190d6e126c9c486890886177448d8397128a180c323878c8e8f1d1c27b5237a9622d4ca268c7d058610645a8947518fa0b0c20c923715663ed44a1891926921a2ca678abca46f0b0c20c86b7246e1a22a3acb4728ea4d24344868b169a1adca67c5cd299951d626e891b123e23444749474a99b1e04a65c65f0c75433609390cc9fa72c2c5108a031fa553261b98ae2a98f193c38754c5a9462d42a61c49b0df95276a4e8b70a97b2e0439f8ba0a8eb486c0de84f69fa70b0c20c8fd328620dcc5708ae315b61744327868b123625143c652dd92861e327e9c419289a2d3c7e99474a46f48dc48d4fd396962d1c7e985d109ba06f434592dd09ed52ce221802525892c2e5108a03296652f458554c1875213eaa5fd49f16a952f61e49458a95f06541b554a78cb61774a554b0b8fae3f0c1618419296252bca30944d293e529c5858373162d52ce5018fc30ec2288420c87a70ab652ca929d253293552ee48c94b9925a1c32859cb9117562ebc5b58b85174615b4a4d90b3296f1dc436087aca93b2db439f8b64961717443458373123e527458554b58ad24e42a59d4a9296350c45a754a9a95252be5a48b5516a21cfc5a354ad857e0b5415e54ab8efe18eaa54d461293e0dcc56b873f15c1529e39f94a586e62b5aa51c37315c1322e2b68573191528de0958127146d528635d86c917493f0e3b0877d0f9e1f1424d844307460e947e14a21a92e2882a4fc37315c950b66248c65183e319ca168c3ca93b23a4a4dc4dd269550b626e934b0ed250b2a4cc77d23a1525e24d84bd292b0cbca1e501589ba405490d5493970a2e445d7948f89ba4d2c80ad01509e932ce8e887d124792e0e2bd8cb296f31da43c38fc112861b244718b791f5e2e0aa46c37315c62b9456e86c91f81522e0958127145150f633e873494430cbc5104fc38efa522a510cfc31406110c1cb83a5074628843b186030c120b6c81e879f08b21cdca1e948b0eae1efc1b5503d8e4e11da510ca0314420b6c81e548b8ebe0d843e45489898a11daa42c38524c9288650184431f86009420c82ef08ba025c2318a21290a084ca45948928c1522e5a48b47261a2d12a42c4191406110c0128029003e051c7e1948505de117423182c9012e032c510948f070a522ca18948d066e52461b98ac6a9170b0ca45501389ba3ed4809934aa91f0b0c1b59265066a522ca18948da8c251341b98ad715c62b9456d84dd0ed21744808934aa917522c5a75237a46e2acaa45cb47156a2d245aa8fd30ada06e40de8eb094431f64a1c87a726ae2882a44c37315ae4c3456a548781c243da7e1c32f14063f0c81e547189b651c2a42c7d50cf64a0c22c873aa87b11dc3cf943ca07b110c1cb84c520794a0e3b09282a07b11dc3cf91249fa73f4c5a14fc39406110c01481b103fa0d940ca8397074a0b0c20c82db08ba118c957903d24ca50e4a18837328c22b5c5728adb1f864952a1cc7d90b9550b68098788a4cb1f44a1c503d85862d3ca268fd3968e2d2c90d8fc38ba249944734a218ea20daa501cfc3285a027c2aa8429085a106416481a9059a49bc0f08549022e042426c87550eb21d747e9836b0402521403280670f720e1c32287cf136a280c4dd8a2125ba4a62510c9d92692273a501ca21207a280aa42c02d25e6520e02782eea903031411e542d813e155416481a903c215243ae8fd306d61f44100838692ab25543c54fc3a85a3f0a346c5d30d921a32a3fc5730b5151c6095903ca8df197c3024fc38aaa1524277875d0eb21d3c26c82cd06d61e9c1ba946f1f861f643e987d7085a50c4a19802d28d60dcc56d8ae515c62b8432786bb1f8140f63b6903c9f870b3416194711f860dcc56f841915b20dd45728ae115aa42bc8249260a8fb131ca3bc3cb08ed3f0e21687cf06e650cc5718adf15aa2b1c016876d066e51ac3c58fc315b551c61ba87d10faa0dcc5718ad915ca2b543fcc7690ff242baa37c5550a921d3c3d3875d06d60dd416684ef0eb210b4161841928e251dca3787d7169e2d545a892610d7624744ae87af0ed21dcc5bd546f885a51dc1ba946ea8f72474a3cc95d0f5d51de20c87cf169e50cc016946b28e551d655d8ac3156650a62e894291f6951ce5a58b5316a22d142e8864f0eda48a2a38c5550a921d3c3d3875d06d60dd43ec87d128df5134a36cb5516922ad45a2929303864a52a35c3d704e61822a34c9452169519e592812b1941519636092f4a8c707f4065546186e62b62a1cd23d0f9128ae093812b145550b6a169438a8bf09bc304545d8ed21b242e994030d19516e913935aa8b319cca27c26f0c1550e616681af289e10a42169433286a50e4016545784de1812a2ac9430f0d514e3a1868aa8a3) (ReplayFast.packedGroup 6 0x251485a864d29a23072346cc21183624ac61245c382920f5c59682c30832510ca6d878f1842306c9148bb682930f5c5968149059a0b242b18b6b058610645c88b930ec61e3c3d385c317562ce434692610d161cf45d48a608d1b31ac3b4868d175253445524bab987e2eac48d8945205a310a5d5d26118852e4e04f841917562ce490e8b9324c231625c9c4190ac62e4c6354bab987e310c4958c3897230f5c59682c9013e158c16184192886536c3c78b9116721a2c39e8bac972330fc5c8891b128a501c61c4b91a43a30e21ebcb2d0ac610641eb8b911842308c60b8c25171e1cfc60c4b9187ae3f0c61143d7965a0b24161841917221d8c3c783d721fe310459c8c6d24c231a25c8cb2d02920b24161841917562ebc59c8b9124c2487462a4baf987e30e462185d124c2246c5dd8c27066e1dd426d892097570b2416184191f86310459c868b0ba2315a599c33706952cb660f8b2d013e158c20c8b330ec61e3c87f8c3d18ce2e4e3b48bac971b0f247084b3382922cb416682c9013e158c5b58419187a2ccc5c98c4918ce1da45d48a5b045e170c0f08b8d10fd2e4ea738c66966730f426e8b2d013e510ca6d8c4917462ccc3c6864f1f6a2f9a599cfb517e9170e11792a1027204d42e1802d072e38423c7c2cd013e2dac59943d78ac61d8c3d382cd0592027c5b58b8f07ae384424784430052007c1d183a51756180c1b3878f0ebd2dae01294f4965b2dac61e8c1f0ac610645968c4918ca2e3e3b093d6965b13745968c6696d73f0c6324b319406288416682c9013e158c1618419078a4994a598b3116d62e3c5c98baf18360b0c2e8868b1236247c48188e917f2306426487d91c221cc41d486470bf52fe67d78c14975f1da404f84190ac62eb626e94f89753049c85b4b93984a106459c8b918d16174462c4b8f8ac64a0c6368c232966106459c868d243a158c94184191a022e3ca758cee971f13745964b6b859a0f145b58c430ed20b0c20c8c390ba22e16a01868a96d7158c9418c409663280c51082c90ac6027c9328c3d183e52cca7884dd0ac6027c20c8b3116d61da4a7c4b6b813e33dc5d18b639f6a2fe2598c4dd0ac64a0c20c8cf51a2e2cb62b6934b11ca238c46888f70b5213dc10981172541265619782ee82930b3416482c3165a0f145988b6302922d1c5a1841916721a2c2e9899524c2534a4cad4d11749052604f856308322e144ca8b6b175e49145d683c91c2205245c6c48f099653825b1c3c52986158c3b187a718fa1064a5387d7293a42cc5b18b390d121a2ca5085d317512d8e2b187630f4e1f5c04f899107ae5162598c2cd165a1d8c164809f05863f0ca7790ff16622634599c3d71c22123c22183a528bd2cc620c809f17221d8c87f8b3118fa137459c868b0b9a1cf42e994cd174e2e4c5c74b3196c62e245bf8b311f6a250c5d1891928a52cb616482c30832524c5968b4f171a40f49238919167224b45b38b6d16e22dbc3278b32a48f1a2c2e88ba124c22e7281ecb8117122e1c5c5892b8c9e4984599891712552e362b184190ec21e9c3eb949d168e2ce434585d1171a52f45ce4b3989ba027c2b184191236247c46888e9243606540f1811709f60ea4708848f08860094014801f17552cce35d934d0e1a0ea42528e108293078c08b8148965b524c16184191f862ce4a2194dd29b62ccc5b38b6d16de48a45964b33813e40f426e8b33166a53cc5c64b9397461e2a599c5630ba21a2c48d891f128a234447d924717262ccc327876f0f1140f626e809f0ac640f45cf54dd97022e245c38b3124531744327876f2451510e164809f0ac6126c9c484430f020094014801f07460e941cb8e1117560d9c1b2875f0f36510a5d5c1e303c205140798b9b8452032a59cd4931f86027c5cd8b8516d62eac5d684dd0c9e537c59c876f0f122e8ca6e54df970a13745d5809f0ac6106435b849b08860e5c70884a50e1a53dc49654938592027c2b182c324ca524ca598b4329be53c626487d91c22102439854df8ac6027c20c94df09ba53c4a738b8d207b1744345891b123e2344474903ca9e3158c5d08b970ba21a2c48d891f11a253c2a6fc563250610645c08b890ba21a2c48d89451f6a2cc2a59c09f0ac6126c2218025072e3844266872101961e9c0d0875103c208041b55493970a2daca6f9492a4cb4994659948506ca110ca5981e303c200a400f822d028953e63c5894329ef233c471903d89ee486c08b819503c50f162b187630f4e027c3ec903d078a0f5ca7ac0c3088540f63b1809f0ac6384481e848f0c060e942215245970a49145b554f39f6a2e8e2b194f287af158c1e283d7088600b405e80c7034a078c0f0813504792e462b187630f4e1f4487f809f18fa2e145b58bad17222eac26e83c91c22123c22183a5299a2e8ca3c94f39286252c46794f191f6491aa77c5630ec61e9c3e894d1271153b607981e0a9d713243ec94e98cca1cc2a73c4dd0ac6526c47288e311a223dc92354e591d2257c3d654e38fa64d72a49c419248a13243ec910ea48b2ebc2b18b912926526c92983a911c6045c47b9244a9c3068406554df89361bf42218397098a3842a6ecb9129b71f4c87f874b0f895356252870ca863174c3b5929ca19b13ec7e9c8d5120d2c2e3c086449443280c161841914422c2c7e990cd28625132a4ecb63293a)))) (q (q (ReplayFast.packedGroup 6 0xcdc49b9250a9070ebc93c521f966a05241e84ab3838e53dca7c8419087e123c24d8ab3189a315c620949b11ca239c481891d243a0b0ca418c1095672acc61b84dd188a53cc6034ab38ed2487c61c85d1180a0ebc5fc8ab2a9ef071ca7b94f9966a0524a7a54f7883231646218c1309ba53caa7ac32f07a153ce1d784f511a6241445e891d27e2114c90e825d010a0b0c1765453899210fa998d4532662110a523c123148d53c63a5874d0c7553be19a836ea9d706c41c3836ca9cf143472741c78d5e071aa70c9131155537e2b987aca9bb06b41c285490eaa1f22a6dc2a30e7542ae2e7876b2155535e19b87790fd9534e199873aa187430c39d54cd8ce21ceaa61c0c5046952f626485caa047131481154a98efa1f129a8c45326a217faa53c4a50d6e1cc2a4cc6630e6a18fc14c8416a82b155ca0a536d87464db2998c48f093619c4398524d8ba61b2434252458f320a5c399509d899e1cc25c2c7d5091e126c811453d809602820e3d09d248a2e1499881c70faa4a0c29e836d249a5234a4c843d004a444406582eb01d219ec39d548da6620e1a926c0b9018e10f400f80a12499071e0e3909d2919528619782e8a93b136c56a54978c964d6aa49c38706d1071e5c28ab7038d4cc605d80c9065210f417592b1803e028255bc32f2561071e84e92452962427492294af170a42749228419038e0dcc56d8ad1075e524a559c5fb1f9642d20e3c419038e2aec55b83af15663ed44a1890111724fc4229825d010a0bb20e3c41916962d041d78b2b038e4cc2a49c32f05d20bac12e808527e24d442295483a7e20cbc12e82e8a4cf0e942f7487990f21a2a5c2d09d24ce2e1419787d1059a514421e8025281b00a4a414b85a13a0b34933940d17095236922944ca81b1f54336948d281a0b5430283a526c610f42478730970b42745c292452961520e33783c10c06182c1d282730059511616091fb05dd2e1693382cd213a4914a22948306e62e14571548da8ba51cc01482d528a210f25c2c41905860dcca4682d528e62e12a46c41906e651445c2843d00525172a41c2cd0586491420c879f288651741b98ae3170b2b742e9876b170951762ee86590c0a180c13983971fd610f2a22c4190586499ca228b5516a60b54a2e8b4d28e7177432c8604a8db1f642a887a6a88b499c84e9245288a514421e9453874a0e5c9385451891e126c39b5445859a0b0c20c879f288650cc5aa8b5328ba2d342ee86590782180aa21c4ef035e1522a1cc48f0879071e45c88cf038d50d604282eea81b1cec399848f2275499e84e9245289a499c161909d248a1064a58837315b62b4490e83af1236247c48188bf27e2114c12e80851329501e197873aa4cf0b0c84e92450832499ca2653d7875e3fd2933d4b116822d2c9338b44838f13f40e38452a4cf0ebc90e84db24cd4d3e1ce8497087949ee3ae836aa48b155c0d4854928261d3c27783a3059a1e9c21e87d9017a031c7f5809903c6078409c823ca13b15540a49415166b052484e8b35248a49ec0638443074a42ca958c26f05d142ce1cb945e966b052459a909d88c64932809d40d0f912cd60a4924516d62cd426487d928721e9c958875106d242748594b35a89a49ec9229485250610648098b34a56307f4100836ca4cb137426d8ca8a0274994a304b35a48a49eca428149166a0dd4a364b35a90a4a0c20c8369066a2d3c5a48b350ba22d4c5a38b550ed21374808949a966b2e045cf8ba120262cd293dc14924f60db41b787510f4e491c3dc87d1070e0ca4a1e527ba48a06c40149497088549961b9949f15c6535c56b526186de495e1b482070361493619782eaa48f11748db82eaa167444485983190e6d49160a4842d08521554a0981ad035e50cc85b5229813a0baa85bd11105d20bac04e8267005942ce88892b10195427624d910e972702e45c9503d8f1e052266cc94311c63eba596cfaf15191e3e3c78b2d0abe2dac66c82cd013e3f0c708848f094a1d943d3934f05920b0c20c84c50a3a131c06581a103c2084c9ab87db06d61d5c3e686b7207a4274344891b123e251447d85ad1f7230a284ecc410d12247c4748c4d1f5e30ca81ecc2f187a4c346244fc3872e141401681a503c52cb63c78b2d059a2dac66c8fb30abe0f4c50180290886123c23b82db28892cb628c8b2c9a0315ec2984b2da9620b343c78b6b19b23ecc1618419165a3404a39946106e62b6c56a8ad7243a28f47d74d01859a1e3c5b58cd91f662cb4a5884191f8652a266cc55f003e0f5404e8b798886123c23b4b2d965a157c3b287a70f1e10643e89283175e52c41e384c5140611dc014834105ae110c1b5849b06ea1cd43238663291a2d4c5aa8b7916912fe63238bf5865e1cd25f3d45115b52ebe2af801f07aa027422184bd08ed2ce60638386965b0b343c78b6b16723ecc3c78b3916592eae61e8faf185d2e4e0d880bd0052110a5c8c57319512ce600d801f213a06c2598c55f07aa4932596c55f16591e3e273855f0f1e1522596ca03020a49ea510c7cf287d1e3e214842d09ce06a40d7878f0032280e2af83c70a0e24ae28f813e8f1f06bc16684e70abe50d4016809707aa11dc28380f529051cf647192568d1b00a400f81448b872e8c3c643d78d9233620a4ca2114060b0c20c8b31165a0f5c0a485c30d1a308461292611236) (q (ReplayFast.packedGroup 6 0x4d0aa9ac0bd0b3d3efe7df878aaa6710649a452218eda4882a98c6b70ace2acaa97c4a10b3154b608781629d3b3a742d3552b81e608f4a94c0c709ad549e5b58faea07f106481f49a1a53226842894bf991ee25645fc473d8e7a14c2a92c499087d548e247843eaa4340849e8551f88160af25fcc7730ae62fe2a8ec573296d546e2b383751441546602681e2aa2f137c2b49008aa2b0d743cc551389521c42a88c2910c81543e1b7928d06d5435e0c890d6aa1b0c1c1b4550b8d761dd43d65509893210f2a83d29d25c251e2a82c1272649540e37284c10e6154063ee889b076d53fe2ee8606a9df0b0ca7754fd866e0d5aa7dc6ab0c153fee7fd878a808f011c15d531789ba4c5aa7cc2710c154a3e33b928ea9ef0cdc3b78354a9eb18649c554eb892610a423654d18932167aa64d42d06d152ce2b99390a95303cc81b54a78c9a50c25f9c7690ede1dac5f95499a17215a439e5495887e523624c849b156552262e986b90d0d5216320863b05161bf25b9cb73171615a45be4b738ae615b45b9510f8836443aa39d40506d651b610081dea8bb50b41b55453817a1662a16c33f068200b2a14c78b281b1dbc3b68bb8a80b077c0f180e504792de65bc8474a8070e5c21e53db8d763b929d6c41b0e7d4cde2b4873d1f5d4cc69d690b4a5474b8c85a529d8d82193438652718d625342923c5731f79443e26f857b254614c281ec2930c7d3f0e0ca85369a03137c6804bf5917e11425d5c57320712e4647288dd20112dee1cb844096d723744724ab38f9e52a20a4c1490eca491c0e381490d5e2acc63292830ac252c2559cb9116d610fc35781c718922dec3e88ab296f7071c6338b91038e10643b4878b1286238c5d54b6b96f6027c356814917222daa5cac6ad25052e460a4940f16f7071ca584b3d86560ada3c7c56d1721071e0a4851d02921d949238bf5038e052420c878f17122e5459e8b7b0ad2137c7d788e511ba402428f8a448f1f1e3c3e88bf502921d9493894c88f1f071c5fa878f08820e5c21f849b091e31f420c8c4118da5264626910f18bd2ebe14c863e96d72ebc2af8b6b098a4a747084ee98af615b465b4bf5838e052481e878f087e2fd43e8935f23a21d5c2208029087e1d947748fc324e3158497d4fc3818e10640d8836f0586487499b8b4c9dd31d9477485610f4e1aac5a54ee9872e0e9401480c703621abc1b7945105aa18245a54bf5a07a071c3c7843f0936123c20c8ee916aa50345fa8b4c9dd340f40e3878f08820e5c1d28b4b14071abc938478f82921d94356855f1dd2071c3c780270056110c06480c7059a53d4a75478f8292071c2af86ad16d62ebc3c7809f1f8652223c7c149038e2dac3568baf1f661e3ca1684430052280a926c55f01360f5423b52478ab24f6a81ec1c7207a10fc24d848f292940f60a487650d5a157c774903d0292071c3568373249a491a94ecfc3059a53d2923c5d102924a742af86ad0eca10643c7924715b22b9456b940d0ada2b74a2986b717eb19945fa529d8abe1ab43b29268a07b05243568373249a1ab481e8adaa49b1e3ca7a503da07a2ada658c57b1961487e3ad8368a16f3fe43c541c78292503c0e394ae9423178c1348604838f28440e3924d0292503c2a994430d561d9420c87a7216e1f4456e8ae50ed6487a926c3730292154ca2181c70d561d9420c87a70fa22d543b490b7169a487ea01924ca16f1aaca39826b28b9071e0e38a11885210b435781490aa6139c2a481ad2886503c3c78a1106e625fc85b4a11885210b43578989216d071e0a4940f038e53240e38149281e1abc2a987650f4e10643e8949f0ed232cc1b9940d15ba199419792510ba21abc20c8919243a1a1416186b705d61cd42698a1099b3126c39a4cb386e62b6a0e3cb530292503c3b286af28da154c3d387d116aa4d3c2738549035a10645a58b491656174465981c7291a0da43ab875b21e21adca298573168932cea068b4c838f106416194288293052460f81c70d5a32cc3b087d51fa20524a264bad8d92493482492f4838f071c21f8cb30faa2eb2659c149038e4cc466c87d1184632cc0a48bb7066e4d7c60e85d3038e306c325876f182e305426f929ca21f15b49094cd9a80a1f640e3910f02923364356944d243e53ec19494b30e6133663ec8cd8a80b05240e39404a8b73fec85a54538d0a4124772542d8192031c213802d070e0d041b452e9a5d240caa02c419182e30946118c190ed2501460a540da49a4cde325945aa66305245a15213a49a41241e24907a66e241a861c4db195d32ce35593308293052465990c2a06f158c81b4cb38d5a071c5b59213243e52146599110a1871abc0e381490fa2503266cc43f175b1abc5594b8599b21e1a0a4c6af038e05243ea87610f4e484ca064b35824e13da0a4c1c702922e146338c3d18ca071c20c876929ee156c59a809f17592fe63d694a70b4d2e160e3814929f2106421f848f09362fe4a1641498292071c5c290c308b24a0a861c7d518fa19ec398873b2186126c38084430efe0e943cc82970c812e165c2843ea427158c59a510f891e514a0a4c1490fb2071ca7b84c9221e126c909809f166953ee59a84091c2153de3ec940d887e2ace1979450878b1b243b887ac82932acc0e38b6b02921104015940c82932cd40e383c50292027c13582eca9e7) (ReplayFast.packedGroup 6 0x236447d92991fea40d477285110b4e16a4095838b03da122c06f822120d20f8a717c06700c238bc30c8e32ac9f0b4437d564d820203ec27b517ba2f6005ab25c61729e5592626d8510ac8f250c4a0894b119e23ec7fa85a9006e035c03687fb0fba0cec2eb87ecac8b12bc39556438d6e4f2a9a0c95506a24d047dc564180c60d447865635a10238724bcd6350b4d25be4bc857312dd289e1e68a029413289c2b98a089347268c2b989aaa98f193ca6392e1a5c21e22395c03525fe1caa96fd2df0f0d58fe4808919253658f6aad825d05860ba2b1dc0a105dd58e693b8942ac6f48d4168921ea46b1aa491a56358752129420b5633879a4cf2879c47d21e54aa617c92a8ac6305acb1856058d465812b0ec6652c39565e3e89596ab8b027cae255b58aae56d28a3c55f228d51ae35a946aa8b31acca2c4fe5841e3f9201dc0d300754d4e3539352a413034490454138aae504a9fcc6b314214cb643893f89edf01747b744d58fa213528c3c083265941ce02d907286f707b41bd447185f6461a237c4710f4a11ba876c61921da4e02b18c1eb2be147f60b790f31fde24e4009800523f958863e985512c4158be3c086f50f8d4d7e9af86df111a19648d38732ac5b55fc44646038c0628441e0562b8b22172ab14c0f3214d589e41c92c8ac4b0b241b6523b8dca48eab11c30d25e158862c585caa04b15b4812561f817602f437e561d86561b8c39a561b8eaa1d5c08a483f81a620fab0cc1fd0479585e41c87fcac2b18d43af561389ba13eaaefd42d0ac23eccaef802cac2302eca40560f83ca078408292ceac1b01440a2560b84020772b04c02d034a5172b03c2012a1d3a8636e869c9d233a4470a8ea11bed581636b869cac0704e402a5601abb21cd2affc20f06d5336625e8cd8abfb124c2cf5413834e504aafdc307061a1a728c9c03d232557e610295f782160582afac397005957ce22085e1072e1822779cf1b0b4a3bcaaf8c0fb02b157be1d1843a8cbf177c32f55b18eba1d6cad855ed82920e9aacfc0b92b3d57aea68854cabd30c6438049ef8a1a27baaf3c42d08d957965dd95e38ada2ef2861c55709de069c86195c3aa121532861c5572b86152421e81a71fd5324e26590c3192557860d18548abbf04dc0d2811503be060ca3947f78ed21fdc81655dd83020452aedc10f0ebd576605d80bd0e01197e32f869cab8f1c0439a4fbf8ed23efa9e5c7692795322eae394049517322c5454ca789ea4f4426d8ca6abaf067c09a822903b949a62ae9268992308a41084c8d813e4cca545cc8d0af6324253eca7d151615ec53f55d59526574e2b48a889dd33ba462055d18aba2e3aae7c10702121d7aad0c7692b41573605e80c70479572e101859e973708b45cd55c983c6559496755c78406077aae2c56323e9570e2ab85468cbf177c35494570bbe1aa4350849b04de0ba438f865ea82713bc2a4465f8c0a0ba432f85c8a167177c35482d10d3a42cc0d485572826459c1b655c1841e0e1a859d0b30d520b4404f826f05d956fe04982eaab7b1efc3af50b385a2177c35486a10d3a126c859843aab77493ca0b95b989da10f2952d2a5252155663ae924e88b7116c3d34347868e13ea598c75d166206a4aac55b79786296c0a88c2e97fb1da43b78bfc974b192c3278ba48d170b0c34555b583521532aa2d5451f8d1a2e20c868aab6702ec05c8386aab31d74aac854cab630e9ca1655af888e4dfaad6c5d10d09401e2bd9006995b137426d8cacab570c2c1c352a5a54a556aad4c4dd09b6309a803c4df200d569e1d49360ab4b162c92754b9920252e2ad1c77321621eb2ad0c7730eea2f6a96cc7730af6137c96c87acab3f02f42d0559d8c320d4aacdd04d283956661c281a106d5565e1c186e70f8d132e26e84df191d12ee26584bb019528f651e8fc68a6b1a1451e8534ab2b1c2c83853e58bce4f928a3c6ad078e451aac9c1a906d556461e18506a16342c428949a1928625044a588cf11b223ec4d0558f919e2fe24aac76912a94d069a0894097a71db43b78bd2ab1b0fb4320558b883214c2ac4c38706320c5431f5587866e1dd4490550b8d5a11da824c6bb2a164124343558589b2493aac1ca75096156061d793f11fa64f42abfc7d10dbe4d7c39991a70e6155f647092ecaaf7226440355798de6128a984c2f3261155de070870905f241c2ab7c7d12add53ce3b794f2aaeb250ca14557386923f2aab8c33309a61cd27e5c7871f964caa9d0c3af274155be3568fd0aadb23644a05545aa8a4b9a5b5c77b066e1d22299c4df16d614caab5c0b511de1602ab4c77309be15ec96c87b0aaaf106c680543f8f9e50fcaab8598aacf026c9ea556583c606240f051a9a2b207a406f91a8aac70cdc3bd8920aac30cdc3bd90111f5d557e2b18b94a6174c2c7d74df98ee61aec6fc85a8aabb15b42b98cac965f1dcc3ba8b2e94fb15b42b98a7ca8f751ecaadc5d10d0d5566216942caaaf1f3c80c84a1287d555600e802702892dae5b58512aaa712642cc510189724402aa8d21b2a9f28f4342512b80ce44aa98fc56103524c7aaa6c41b089d552e1ae8ff6aa9306a4a3955478ad216a25c8c4df0ad22e4485c554591c223faaa1c73b054a105aaa0c39f07dd54fe0ef953d83c254ee0248144aa731ddca9bc4db2671536e3558a030c0a100ca6d534389b6))) (q (ReplayFast.packedGroup 6 0x5b263748ab2ad8f0ae415d807b06bd57fe10495fead8b1e04374863cad8714641ec4e0b80b2016c02f8e0a9c0707c40f48e02ad83169411256bf80b2036417980b4ad7b0dbc1a08144a0ff0bdc83f56bb8056008c00e94c8a1bf437c86a56b98c9e2c524d2c76513495ade55991a720315ad62b68ee49ffb1db42b48ffca163136c3b990af0ae642c2b59c5510aba06c29bdc38d08424dec1db56b189be4c9ab57c6bb0d0d5ab635482d106da0da43ad8111283e1a828b1c04f22c604fc0d7836aac0b1794b0256ab820a04242a451db8ac2141a7ffc6490d821dc47ff44c98992476ab54c3132c515a9e3d181dead4b1a94a2f56a386020a0ab50c6132ccd43be309830121dd506624594189f5700dc1c6844b1f565a7e067806ead3b1bdc37d84a10f91466637e91990dfd43b62458243071643b2970d2e10e2521ce112884910e55a6e013813ead3300c4043569781fe0562b4ad5cf027d5a4e07f8198ad2312642a19374ad1f14ac24c9374ad1b07ac0b7806aad1714ac0d850dfa1be0c7a82bc2f720ad5a263098e04ad0f0c0447e56858726120c1f15403891e500ab41c20d02c95a06040807f1cad59fe1228864acfb05ac721567b91422042b3cc6a92ba159de07591e8aceb177432d8604ace75014b38c1ff03bd59be0228144acdb03ac11e566b892e0e741f756698c224e0c43089150ca1599e90c83e3001f003cb32c0152089598e2b9966194a2086c56a565f989e298410d8ae4acbb0e5ca84565b891a12042d3497b8d4a25eaa37c5dd28dd596602d805d06b1595e3ce82e8acab1abc174565388624852362c5510b1615222bbc6c50aee1eb2b28c10302c5592e1058164ac8f233c9c751718ed645c2b21c0d92c7b3ab40375639862e1be23fac7f51fe958d62e694f2a97711ec25954578eb215242a683a52a114c4e98987b0a8a3155c9415449893210eaa19c55f08ed50be2f2863c8db7514436d869aa7fb242c4ae53e78872151a9a0c5d1120a2474b1e85fca50f52ec342523380a657d28c6c45d250d4396b1c902c9e9f14b47914f3d85ea4ff276cc901119e18041a484fa9d7707f407990789d3707643d34e99839e06c270ec0e1064212cc46588769bff00cc07e81b501ae28260cc961700d927ee0778061041e44b24f9c30f019526ae241839307c1268e085941e933307e48c649918d2e50ba4c6c0e9091e1174050801f0875261635286772465260e35486770bbe515a4bdc5df0d3925de36c873292df1b6434e48918aa64f9a1abc3571375222e08b899286af26744b089c311220d342b48357132225dc05f80b7047a264ca19435792d605443e78965069a159c3e48375138615a43bd833706ae221c44588cf10664e3c4bb851d13e625bc1b981731306084c4c9496f817e02dc4bd823d132522464b58529133a25843d48151138602fc05b806500c6018411e835f1d3226247738e071df2141419b8217043e3c1c4ee803726320c041be90e5112125864d189851346270c06180bf0b3e25bc4dd899912c23ee44a08fbb1d3627ea4b0cfb912823eec857857327960c144b0894b11f623644a188cf0eda0194030805702d2147c4c684db25323fd485b85a70a261444aa481eb01be11f484990730ffe4d04b1a49a3937625bc06180bf0b3e270c5048dff1d763b640b4818d0322268c70e89aa9db325bc4dd8e9514113aee4e189e30ae64f2c717c6b728913876b21806500c601842b993cb1c5e3bec79e8e1d2c823aea717c06700c618647178f4f1e2e3b64b20c0d7127a00cc8934dff92de26ec50489c31f7225047dd80c3017e167c4f18573215e4f2c35b8e9b0eda37fca24ca1d139d3a6e4b78e958f0a0d7a50ec06700ca5122504c0c3017e167c4ce89c31f7225047dd89e313f701942b99641215d265e2f2923492ef008400c851d0a4e05124b7c9bb138625bc4cb89990ae60d324b7c97712de25944e1806700ca018c504877b066e05444ee834d0ae614744fd84db024e4e3c74b8e9b1d2a23343cb87ed0b9a185c3208a1c941327744e189a3069925de4b781691386008400c814512ee14745044977869a27723f8c7730fe242ba4b7c96f0a4e27724b7c9c312ee25bc1a6527b835249eab20d6411ecd25964b29646a4471d5c3aa81a92446493ab23c9c313ba0d343be89e30ae626ea4b2c9650ace1d54b2389c3137e15a44dd5647a49e50caaa4c0fb09c6144a4d0c27b0c3925964c489bb0ece270c3c589651342278c3c089cf2a92147c4da554992c626243c5894b11f6250446c8943119e24040b4806700c2015c94c84db216e3fd408f85a7025604b4289851103d60ea41c584a501be105c1108677108e19f44e487e313b2097ca0e4dff92c6250446c8943119e05a4032806100ae147c4da929909b63fd408f85130a220e2c1a896471c3926863c2876713861ea43c1860d0a3e26844da496592d625943d480b7017e08f43c280c300c601842cf835f12cf3c346ff8e2692cb26ec4b289e3016e02fc11e896712d525d62ab954892cf1e043c2835f0eae008400c8e99027e26244b387c12b25259605b80bf047a1e1406180630b32278c3c0835f12ce2614786815112c9259e033806500c601847868f891ece389c7a3850b02de25d4b258966a0d3106434d50358d2e10f2719c7850a51268626d89431282252c4d088cf1f76) (q (ReplayFast.packedGroup 6 0x126c7278e4b25f25d2e0fc81f52e9638d2b70ce4101c200d403787fb11465d6430697551ca6128424d8e4f1c9626ac2868e3503065b82bacd08b1c96126cbac8e52af1b03ac96b8df12f1700d4bc15789806a4842bc3c1671c69539e8d294e693f712244fd8e4eaf0b004413e578381b601babc0c40b1c8e0e2c72991ef0e0a390415294e0aeff3904bbec2af1c8544e60709138aef7184c13f5753a3de3944ba397531be15d66bac8928a9c3183cb8c92ab29c21942b69c4992da54e7e040939eaecf5dd4bb357798c32122c848885b07c65dde00a9380aeeb0384bb9c30328315da6723940388ae500a4fdc47d13f63932abbc54318f91b460528611211a218444b86d10d021a0c725976918f9467638382f500ba003400a8007048e38fc1b283211c6e21c484887ff255601bc7248df1233a393c24681f52ed546760338311093a083c4fd92c51c9a03ac240957703d238e2368c7070c220bd48ce86d1091a1ea4727820f231e091c9468e3eaee31c1cbb5976f810201fcbb6ce3f06ca38dabb5c2f500ba41c2b94c61123ae5ca2bb4c1e721a61294bb592d71c7207a40f79768aed7125c03392c51c7e091c8c757679be25d861548e42a1a71c1c30880b103ce0bd472691ef1c92019c24b839d2ece5dac7229761258a38fc84688611196225c86986d3088a1a0421e576b83f607ccbb4ce4f0a8638dabb3c39d092e1c1c2e08443088a1a04259919d119323c446457619c9a0c74323870703ce0bd413a97611c6e07a40f88e391c6a05940758181057d5d8630880b10a86393c1b28e3f211a21844658897096a15e436a575d9c9a183417a91d700d20c7469e881308fa120423f8e491ca6393c03396a31c7203dc8d28e45275638d4106975ca3af000c00691d6ad47080c24e80672ec25a8c0655765810611ec40956a381d637c431b8e3d0c1a080c69e97651c8a5d7471a83f306a2391cb51904f240d5d9624e97638f864c0abb0c6251ca218dc71e82f50c1a0c4c37a86ed1c7e0204123908d208a21844658203093a167c2d185bb1c9a1c2c23d84b71c9611149a7575fa1b237c2baec16726ce04348f051dd888a34f48ee8e4503e607dc71b8e35134608c47e887b727bd477624c80a5015e1f0c8ca95e90e061a0434b84b31c7e4774461575b8f52167aba7d74f1c855d661c58e4723de102472851efa552183c17c870901c211f4438886d10ee424445788cb25560f948f786d521a612d41c483930ae61a042228e4b2a12393abaace4105f20384a0c8e3d2eaa5d5e1488e42aeab390417c870901c238ec01a963caea70be407094191c7a5d4614f8e42a3e311f42458e4d1ca646943e19363099a47c2ba7c1e72e9a38e40c08164ae9b07a4ba5d2a71c6d5d268b38e52ae8f0ad472157458e0a1c1c7268e41061624eaba1c6190716122c1f35741a0f621ce0f688728c3f188c30f573f812607928e8c7d1019648ec8e884930e6d5cf651c973b86e628a2b9cc6f905815cde7da8becadbf5b7c6114a7b946e29eaaf0c5572bc15cd626f954ead63305c60096b1182940be2b1846c9c4340bc7105733806e4df606d937d29755cc61c592aaae5f37bc6ef86191b3d5cb602983d8a62b033c98a572b8092051ab78c04d0ec61d941cb96f0a977111ca5d57298606204a8e6c1f11fde20f44248159239a066285dc24321753786b9486110c263782b94cda10c1e3662a17c18d1a5505760ae811494eb29d42594aedabfe0522562c77f0dae50ba55ec01307c1291e1b7820706d128be5178aed024e2af251bca37148e2b12813c4dd204e14c2b5bc6a30faa1b64b5b8ab30e62159c2d9834cae4f12a42d657258aba457ab91c7d1098a1ab4398554f8836553c2985721865e1ccab8fc6b51fa15c76018911f2d3d3cfe3ab875b0c753c1679f816f1e095c6e26f94d6a8031d5ca0057199c7617e472357178b3e15442a65715836e088ab89c94f223b44749b956cf8f021794b6752838d5e4a0ab88c4df0836558c48d8684ae1f0b5c185836f040e032a9a6c47708e60ea420c934cae1b5c2c16694c8ae1700b40d7945cae130f0c21691f4a137177c01482d1068248d484d836f093606bc21d570785a24f6417680e701415c163858d7eabab5c145b751258ec21d945d895d519412e9613a82b6973b1e6c3d0912497332e945cc864d17395c161d78b5eae07150c7f0570181b603646d856ffa21618f2b7ec49909421a6ab7dc0e1063d5be633e832f22d5413682685faadef34e4b7ac2ab1a555bce88f8070ade311841ec56ef88ce4432b76c5cf29ad5bae0fb95f0add3036c84056e7849e48cab72c44926fd3a863a687a11d412c9633e8b24adc704ac5884fe7818e1e6c3d084931fcd2bce3b187610eca327254ec64d15392b0e57981271585327664c8ca10c923272b70c161004e0a32a69c6e70e65326e3b1876519363256326864f1929326e3b18765192f325c3258c9a964b1e6c3d084d329a52c7e58f864916495b7e571812b16a557560938aac94fb29f4aea8a968a6b106c29a56dd8d525b6e2f2869cad6f1a8c36c87cf0e625adc39956d98bca1ba434e56d781260bbab6ac31d2681477e3b291deada70e8c29f8442a8ab49e4a2a56d1859a0dbab67c6e90c755b3633582bcad97036486a535f84de1acc30246598fa21b7c32c86ab26be1cc2b11c4a12c45) (ReplayFast.packedGroup 6 0x79c0118e392e9a07f410182011be238dc7278e4500fe390c14b82911c8238ec06c82f7006a5f4487d402380465f0287dce4d07f2392424490e28047008c0b78e351c860a4471d8035052e39041058e4521bf035c87d907a80475edc01182ff81ba03640acce392e9a37c2011ce43053a008c72282f721be37c2011d7d51046079c1058207277238d495f8e4905fe0564729802325994ee60f3820b040e083c71a92bf2772393abeac7fb2faa5f02192c2f906495f5603997b6af97080410582071c725f2c71a57d381b65f4623f90e2af9f0fe4724538b8a1a0f9217fd38b040238e417f97cd82de5f06b348df0a71759a46f8938b00fe38dc0fe8e3902de5f029c5cdf11c8a0c140f3938b02de390c71c82970522080c7208e3b1c9e036401a848d21c54e2e6f88e45060a5f0471c81fd040638dc727848d2f9a00d471d828f2716036472057cd8406393c246830500b6079c83580d92f6f539c720516daea2394217fd669041e393c24682071c6e01fc0f38df101ae45b417c82ff2f6d5f06a7397c0af97419c71b57c19c825c666f88e4505ee035c86fd75721be38eaa73c2971c850c963838324a71701fc0f397c121a145b64f7916d1c910bfe06380b9018a02fc6f880a705fe0c1417c8e3f1c8a390412a93570416081c1078e391c6a4afc727816f051e38ec01a806d0ff6200c4118913051a4eec3068e4907e65c6432883f90e0a39328b6c07f21a2442601b83f31c8d1b4603380cb258a0c541858e3f1c7a3904040824722da0364368938a8af30c0c23c849d0922125c36a8e4f1c9a392c06d97650af212d21adc0db21c5008e12a8e3f049a38ec01191090c6e0d6ca738e48a213095471f824d1c7600ac01197c71c92143472784a1234a1f0c107910926065e0407b57c98c6e5f1e24f83eeaf8702cc05382f100ca0e4cbe1860d1f620a3437c8e3f004e38ec17980351c8201bc3fd88a307c25f1471a850d2212469472757c58416059abe1c0a724225f0601a979eaf7f12a411357bd82d2055c0f581911c715eee078913caf7311ec1c68420af6f394414d8e40af6b0c5cbd8c49f0df55386723838b29c10a8614c82a11c8247bc728574d802259a614e8e42802300448bcc4011c9100468bc8e4f0816391cb348e3d2e8e394407580610c260e2c24483e31156424482588c5211a38fc18980111c6a07fc89e962909363934725977d1c820a06070870b2975004671e97471ca2184c2058e47071645e4727848907c622ac825908d1c7e22a47f7966900220d447218e4505520abc1008e3b2e9a3902008c28100222662b34c40b2e8e394471e8e532f625d84b3457b1ae8e3944383977eacd338ecb8c9668af270ac4721574d862603ac03096a91c9a5e3c065516d8c261844724916d1ca538661878e3f01020c2472083171ca6016c17880c9018a03842408709103a431444b88390da61b5434187a90f56392c72785a10a56150c71b92bf03390a160fb805b06a23864849909f10b600441424e198016003470c4ff18e1203841788315062238f471f8ff121194dc60408247271520a6142882926e1521e3849486a0db5eac113435b810218dc724805f0c4e394406680bd017202ec1ad8df101de03ac8948e4d1c72390423e870b05e65e4c838435b848a097431b8e490c4e394430680cd017a00d403792110ff61ff44018e4b10c60d6c42788751c820bcc956826306421a04b8c870b072e393422b843c86b703d4726835b08fa120472486371ca50d6e0788e3901ea393406680b9006a18340408d3d2f6239241ad906d05fa0bfc7228e530c5e18d4ba68e350a1a5ece8b38e4eae9b059caedc10d2bb541b602c906d11fa5d3471a57b181ea393401a97830c1a09743fd880320ca244cbd68e3d0c6e18ac7298e510e0a19441f99718af5b091417d827ea21303d472697b1019a03b46f880f51c9a03c471c97ad1c7a02ec8848e492f660a32884c0f11c7203b46f8816f03d6020402c80f51c9a033405e80b923fa143486a8e4f0ff620143ff88fd11965e5c17f8e451ca646543e187032212167abd9c02b017a0fbabd8c47b08fa5ebe725966b1c915eb6040816f03d60bec836864308fe120472297491c9d5eae0b4816f2f53058471a57a785e60b12bc3c50d2f0d45560fc81f503de38d471b8e3922aa5b846f857a591463f147d88e490c1a0f92875c47f21d55e8e1fc8e4c9193134446484811c99232617c85a309a2393438484b511921b4abd0c20f0f861a5cb8bd7170b415e7e72182911c755e76bb08e3aaf3722a44558fef20960564008827e8e3f183430986ff0e3e3942894c06122515e660f682f711f95e5e04082fd212506060c08e42ad4702a4058847d08f611fc2408e491c96393c729966b2c465a8c7205795830e390a827d04f0505446617a82fb1c82446471f5781892a1f0c2d9859ea56f0e6c95b517980c203ac20582031c8e10042088e491c9a0e2c23e84151ca25e0425080cb05e20c4c18b8e3f22f238f2bc9c1e703d607a471a8e37030a57dabc8d7471ca15e3e12182f508fa017c07084a10936393c72580832f1e38e40f785a5271623f430988c11ca211f4258840d25c95e3e041847d00be5e3c848909303f207d471a91551c6d5e3e1c984152eb30f8c3098e50adc3017c72080e1006a01bc3fd96e11c7a0bd4bba8e530942))))) (q (q (q (ReplayFast.packedGroup 6 0x1740858e3700fe02b405a881b212620f482590912c2e394cbe084971c921864bbb847907c55f060858e3700fe02b423c83e51c7a017405a883d2c2e394c849909101f2392c9b98e4f093a392430c839307c5585e07c84a10936585abd7c443087a15542a457a1804200440668159019612547265665acca0f9abacc48b090e5eba907c10b06ea4476086836a975f00a4010801108f2120421e91011c9918e624582a11be25d5414d87e50c1e39421f2c10f021a009c69e828d07ca3924318c6310c721d7a1f2cd3d021e0434013828d2306394c306810b1c6e02b41ed83e52cd237c488e920f03ea393c24c84931c9639345d79754a23b122c07c81591c9a123c2498e4b1c9e0e4c88e83e2a41f34f48c196691be2394c245860d00fe1f921f2cd3d021e0434013828d2306394c010801101960f946f882a101de39321f2c0210022032c0668d3d021e0434013828d2306394c245860d021638dc03f80ad07ca1f92211ce51052a38ea1f2c0210022032c0fa81e91c9e38e496b92f12ea902b60138d3d05e202b4bac8e53051a0f9471a810d021e460a1f2c2f10042004421197591ca6009c056828d0dd6032c374860d2f42392405980af01f2483cbe080791be25f2c0a8816f07ca390c71c88ad05222014bc68e3aaf9700449dd8e4f0b3e16dc2d994e701ed5f06008899902ae393c2cf85b72f9a38e2907c2f10022108cbac8e53004e02b414686eb0c4e1ba430697a11c9202cc0538029003620b47f788ad10020f8c9c5800907260e2c727806f1c96391c2d0859f1be21a3c29f85432ca65b0c149920eaf13393496b80ef1c7237c40b790d8975f3924146828f0c1a2ebc71d97891be15e8605697912eb2394abc8c0292f915d66bac80acaefb00840779130884702b42118e532eb30be4bdb56179c9e58569b98e4a884702b41788027051a108c24f8e490936392c1c984a11c9e02b405980f90052006c0108d3d0c1a0f8c4528839285a4dcc8c181131c6d108e1788021015a00a400d80271a7a50b421192b3851a460e3179614884700a4010801b285a02b417880f9004e004408784ef022638d42218e371c960a3430686371c920dacb8991831c9d02b605382f101f200a400d8021002238f4181830105ea0bec7298e451c8238fc88c8e4d015a4bcc06591291c7237c4a1683651c6e108c9f591111c764acc37e86fb006a393c3df85a52eb2043c2778e35088605bc72590d52c2e4dcabacc60d0166029c69e875f23c23924908937f1c9611149b144239c7a0bec71f83011c8a0d9405683031ca600442118e4f2e531f0cbd084ef0b41108e71e82fb1c7e0c0c72986971c961a041808e4506ca38dc01091191c9a02cc07c852d26e6210445a842508460e4c97292bf87e63922056ce3d0606394c24d8e4b093e39241c984a11c9e008417d8e3f05ea39041808e45016602b405580f90052006ca1683651c6e4dcc41d909127d638ec12187e3006a37c41599758a2330c0c7298011092a44628bcc7c50ea61a6a875c1ef21d515e6308830304fe218446588970af120a6181850d0c3220a28bbc4810916393449d8e48a24f12041829092a227184c15a8e50a1f70c3485350ef90c2419445687fb07c6002403850e7830642125d7c2b3175d254e71f827b810241c2011d04b26d100468778e4d02b2004423f8e4f004643ec6f84011802237c4011c95322f100460088e3921de39340ac80231c7a09ec03f8003001638dc10282071c6a39140b7912723d509ee0088e3921de39340ac827b004638f40f390fb1026393c1808e450416081cb948e351c6e4afc86c880103724732008d0ef1c9a056413d80231c7a079c00881fd040237c471b91131c89056606d80df02b109ee4a98e4904f610046f8427ba1ce008c71e830104f63914b9497c12f95439e30689531c92079c1f98e47006e438c041966b1c95254e0118e3d12a638d41058e45060243bc72681ff1c72037c8738df108fa381430c8e5321de39344a98e3503fe38e406f847d040a38dc03f81e7004638f402e820b1c8a0c0447e88c1041a393c2d290e71be212c422290eb0e0602d447780c7018a183437f87a90b0614ac2968e4b21c64dd401b8e46a1cf43bc726847d12a638d41028e3700fe079c0118e3d00ba07fc71c80df041639141809093212245da4a9d0ef1c9a11f40118e3d00ba079c4a98e3901be439c2868e4f041e08247228e37257e0c041a8807f212641cc848816f1be245de20a840b1ca245dc72350e7a1de39344a98e3901be11f40118e3d00ba079cbea8e45040e38dc03f979121ce008c71e82f51c8243bc72689531c7211f406f91fd2ef95e468778e4d12a638e423e80df23fa37c401197911c795f568778e4d12a638e423e80df23fa37c40118e3d06020a14bc8c6132f21254e8778e4d08fa008c71e801103fa080c1008df11c6e393c72280db0a1a254abbed77d1be143be87784111be15f461a893e8a7735d1c6f850efa1de4b362078e50a1df008c71e92cd2772035c71c81ff1c6a080c72782011c8a5f3c847c3510c2614348778015211d4ee696680231c7a079c1fc8e490c26599c1808e452e524ee4be0d05121b15ca6100820b1c7205bc71a53ff86065ca2966c0a921f6393c24497cea1f7008c71e81e7041a083c1018e3521f639128d8d1b1088543ee9ff8e388047) (q (ReplayFast.packedGroup 6 0x2b469e86d1097e0ad471e86370c56394c72884231c6e01fc0f88813103621d4a7383251c81204e36882b51c7a0a2c0108011019a056406584911c99108e08881130c610ad615a8df10da21834211821d1c6a0d444098e45014a07c40a68e3706ca38fc8bf908c9027087471a842306a2391405686d10c1a12fc15a8df11c1200444098e41127639340ac939f202e38fa409c2b51be212fc368860d015a0bfc8eb8812a02f0d9471b807f1025382618583111c8238fc17f939e856b108c10e8e3526e64b0400886d1097e087471a974d1c7207ac9b8977d1c9a05643068d3d1c860abc15482b51c8238ec7288e092ee201fc7298e370c6618b480b53718c1a0c2c14583111c8238f471f82ff26e14dce7228351258359a471e44bf8846087471a83f91c9a120423f8e531c9e12fc71e920f86a246768b38e44a217087471a80210022469c07a8e4522160d4471e46d180521b441f751878e061c248ca8e52a30b00dc0ac937d0966392c222936aa1a7200486c4fed86ca38fa478c0ad1f6238fc04090e28da3087471a8027019211e424e8491093e0a347278e4d1ca638f40fc8159080237c49ff83ff1ca1108e10e8e3500b602b42118479093a125c248849f1c9e392c7268e5303f2020c0ac881d11960fcc1ff8e471ca21c14a5d44238da23fbc40084011be223c471e84231c820fcc5d7d2071c8d26a617f90d8897f120425f44238022108c1849177097d23c62008df10da23fbc400882b209602b446488f11c8202a421148f1815a225e44b806e9193481444bc00704f91b4610e8e350052004469e89a91c8a23c405280b103f207ac0f88e4f1c7238dcba68111022637c44648e3d07de225c8f08e4d25ae394c1fd86d11ca1225e2118e41015a00a40088d3d07de18348f082831ca6218438488cb112e12d436a85a32eb5232618a88c891e326a4722821d1c6a02b407c80290042055c20083ef1be218340b783f307f20ffc71c8e471c9a3944979803702b25a8c47849a9843a38d405680f9005200840fb815707de18342008df102de0fcc1fc83ff1c72391c7268e512d4600dc0ac842311e323c47208e3d0e1618dc8718735135123c68eb90748847087471a805b015a00a4478830906160c1c71e8e451c7e07dc040842321260564bd148f1843a38d405680f9004200440659129019a03c46f88e3902de07ac0ab90731fde000c96048c980420044065821d1c6a00a469e81f903d607c47278e391c6e47cc088863107dd18a6a738e3c897f5e44729442390b646149b443e59076216c123837186a209f210ec21d07ca394c189831902160dc21f2c21d07ca3904085830b060e0dc6086837087cb108c72483e51c7a0874064802905160fba211c3e51c7a18a46f88059021638dc10e830f1c7e0bfc25f807f015a122c40d887505fe59fc19284228c5308741f28e3d061e38fc17f967f052638ea310c2ff0c323824bce43e585fe02b41f284810916393472483f107fa0fec7238df11ca21c1c209cead240d0f9602e82ff097e08740858e3700fe043c08680ad0052206c43a904b07ca39143108df12e9a38e4a1087070e1239442098e4c8c4312fc02e810b1c6e01fc0569093043a032401486212ef23922310c3ef0c1a204a1f2c2ff019202ec18897711c7e39441239747270237c41f28e48897f087406480bb021638dc087810d015a00a401080a5016207d40f481f31c9e38e472291a52e9a0c547298df11c7a0f94a0c8e4887cb004469e86d11ca23fb41f7421d821e04340148021002234f41f28e3d043a032c06684bf1ca6188472591871c9218a471c80f32f76390446483ef21a63fb472848c98042004410e80cb0c5238e496b84bf1ca65eec7208709090203341f28e3d021638dc03f976a8c53461c72486211c9612fc72980210022087406580cd07ca23c4314848d090245dcbac8baf1c9e393472085e50d020fec46496c52202134c98348f1a30e392431086d38da6392a314c10b1c6e07a48c38e490c42392c31486d38c1a59aa314c3e51c7a01740858e3700fe02b40108011043a032c066881b11e202d441e91871c92188472584bf1ca6483c722810f021a03e40148d3d273e38fc0ce852b08861a0434c86d30ebe5d14728862907dd461e25f8e530042004410e80cb019a0f9471e810b1c6e02b430c848b230d188625f8e530042004410e80cb019a0f9471e810b1c6e02b424386211c9218648c3d1871c7207a4b335187819a2c1eba694191be1188658387a9097e394c24380210022087406580cd241e39141f28e3d00ba042c71b810f021a02b40148d3d07de18343c0875f0c423944ba291870daa07a44918e3910b65eec13f919d1c812c1e25f8e53090e10640108011043a032c06683e51c7a042c71b810f015a03e458397171c9d12fe25f8011241e0e1c7224b0780ba01fc58344bf8042004410e80cb019a483c72283e51c7a01740858e3700fe043c08680ad01f200a469e87bf0f861d7c72781f526e6392c24284bea6e71a4cbd7421d843a585a583c1f5097f02d441e9372843b0f94085810f00220564bd08e4d0926123c2a7821d1be2035c8738e38843b38dc0ac8e4d091e392c2498e4f0a5a1244729974d1c72077406e8e41043a0acc31f421dae9a38e471e81591c9a12447248619160e087425f8cd2ac2f5d3c23c83e51c7a) (ReplayFast.packedGroup 6 0xc5c7298081015a0c2472082ff043a38d402d83151c8a07dc40e88b5102623f4421881b112a424c41380c901f200443f28e3906fe229c49c967d053a37c21bfc1f70b3216842d187a9044e05441bf4813864a38dc15a8e490a56150c4ab8e4a8fcb0a841878e3f010202b41848e4105fe087471a805b062a39140fb881d116a0c5c72980c906f6393c1928e37056a39242db862b1fc2392c29589568b0f05a484142a1864a38dc0898111004e34f43f28587054237c415a8e4929ce5d523f2d2b31ca50a8615a82a11c911c7625097628c571264b81458786f6393c1c083251c6e087471a805b015a00840088e4d2416124c71c80cb03d616cc2cc85431c96020c47e87fb2f110e060108011019a056406584931c990dee1bd8e3d043a38d40fc82b51c92143405694e71c82390c17f829d052237c471d803500de201447890e3115a1834778437b86f638e42c38e41056a392438e8e530c32087471a80ad1c860e0406b862a870307e4286800e86f71c7472985871c820c9471b82b51c92087471a80f9034a0dec1858e4506a20e048a7899886f7161c72080f1056a392438e8e530c32087471a81f90a1a0c9471b80ad004200441bd81591c9a3aec725894f046a05a4bcd471d8b0e390410e8e3503f20ad4724850d064a38dc05680f900220c34bd083e5114e1c740b48e3901e2069411a43e5864a38dc01483e48e3b161c720830d2f42087471a81f9056a392428680ad01f2229c0b7967d0c570abc6f846218c32003a2c3c2ff06f7087471a81f9056a392428683251c6e02b4014800f0c32184c7298e5106f60f9604080831c7e392c24d8697035e110a1bdc21d1c6a02b40fc8e43056a392428680f9114e05a43cb835e801f486400783e6864b0ad4724821d1c6a016c056807f03e20c9471e88131c82161c17f860d06f6393c2868489103a22b4b32437b86f639144098e4100420bfc31585870c42394c192821d032a586c15a8e490052006c3e183e5090611f47258e4d23e2190438e89910fc90f963108e5306f639143e188131c820f94010801105fe18ac065821d1c6a07c403f805b015a03e48628839033a14acacf437b902639041928e3d043a38d41a8837a9027188472983251c7a087471a81f100fe0ad472480ad01f20084008830d2f4218ac065912901e203d46f88e391c9a05bc23e89ef20e6483c727462b8c42394c10e8e3503e201fc15a8e4900b602b423c849b094220747258e4f115a18aa2c3c6211ca6087471a81f100fe0ad4724805b015a390417f8813103a22b42c3849b0942392c727862b872614341f04587832a00a400d80210fca0ad4724821d1c6a00440ca86211ca639041f2862b064a38f41a88e451052393c286802101960bfc0f880ad00fe016c409881d11e6431441c80f9005224cc3d485870a5614b47258697088524ceaec86972c2920a601080cb0052006c9bb942d2e520dba409c21d1c6a0c9471e862b06a2391472083e50c42394c0ca82b51c9200a400d8021002211e424484830196393c72593770d2e1f96a16836e8c5739041f283251c7a0ad4724821d1c6a0084008837b1c8a18ac23c847d13f6032c96b8df1126638e2315ce4106f6391417f86211ca6087471a81f100fe0ad472480ad01f20084008909f0a1a393c25091a5232a1f0c9bb97810d46167c98180f70b6a5d1c39d437b87ca0bfc1928e3d06f60ad4724821d1c6a0084008847908fa032c72680ef25ae37c49d58e3887cb0bfc3108e53064a38f410e8e3503e20ad472480ad01f200a400880c906320c4c7228e3f06a20f941bd819d0912120c23e852b1c9e392c72684430de216cc8524621864a38f410e8e3503e20ad472480ad0c32122c31087e51c820bfc31583511c1239123f2c62101920ad472483251c7a087471a81f101f20044183830b1c7e39141238351105225443158e4f10b2056441c8e4d278a0672310c2b51c920c9471e8619043a38d407c802100221884066815901963934249848f1c9e5c4c7254621856a392424583251c7a186410e8e3503e201fc02d80ad1036207482588ad0c561f947208621270237c400a800707ce054483547e5843a38d41928e3d1c860ad4724848b03e202b403f805b1036412c30c82a3270638ea315c2b51c92122c10e8e3503e202b403f83251c7a186483a4325804e0c9431582ff1c8218e6184828c8c570c9431c821d1c6a07c403f82b51c9202b43158e531c860a7c14e8e511be2183c3f2462b864a009c3154639856a3924013848b1ca618ae18b828c88471f0cacf4325832a087415a84232ea20c92211c6391c9a065421183150c56087471a81f100fe0ad4724805b015a03e40108011092a58a40658e392f1203bc3fd8df1104623f40b784892f961f0c7274639832a108c18a862b0c1a087471a81f100fe0ad4724805b015a11f431c881d1ca622b4368d38b2f6518ae15a821d05fe5e84720829b0649108e211916c86f70ad4724821d1c6a01fc0f880f9015a427c2868e4f20e605a402d90c5107246b40d9837b22a238e2211c195056a392410e8e35004200443238325062e108c23c847d0196393496b80f501de38e472084bf9be205bcb8c4423843a0ad40ca8647064a0c5cbd0860d043a38d40f8807f056a39240568e43053a1f946f84325ac363cfc31d875902290ad610e8e3500b6))) (q (ReplayFast.packedGroup 6 0x69c72641578c52056472984911be200441818579222a032c71f8157211a41943fd881d1c92122c702481d892237c4884806e8af30c0c2488df10022032423c881d1c0a392449d849d092e39347278e4b0e0a5d942bc81f503f6091c71b8fed1c892076248821d1be105662488df1002205541868e4d0196056423c849f093612847248e4b1c9e422c04188ab2122412c90880351c760a3c71e92f7211a391471f836506c24faa3f2c2f921251246bbf97610922394c71d92c12e8e394417f8243231d124603087e51c9a03bc008881d0922032c17f83131c7e5d84b3f8e3a903b1f9472680ef2e9a38e403080111c9220744128e53092a032c18b8313063238f471f8e45211a216c438907a904b39243f28e4d2e8e39443839761080e538240ec0ef2e8e394403080110c26183c71e8e53062e429a3f2d2c1004600443f293851c69204e17a847d0c2644e4462909110b6467a3f2c2f505fe5d1c728974d1c7207ac2008e4908fa5a8238fc47d22e91a667248e3d0fca38ec34c8e532eea47bc38f47e585ea017c0ac847900460044bb38e53093612847258e4f01060e4cba5909321225e1c1f0469985ea0c7424d8e4b0942393c041815908f20324008978f1be200d4b7090e303de38e22cdc31d1ca61284727824100be056423c824d04aa38ec71f9309019200448aa44bf9c821c2c17f849f092e394c725828d049a095471d92d51c7d0f9602c808305f211e4a4390e325ca00bc1ca8fea87030fcc723966b07fe00dc7258e5129ce3904385937c86ff0334037437ba0ca228c9c0801525550c9625282ff2eb90c1e72886251ca50ad6bc98e508543060c0b0421d81ae38e410e81911c850a1645488ad1fde20148ea93ba843b0564726801101ae069e8428e388303100c72341579be2035c71c81570302008c008816082af035c71c81591c9a004471a815702d242120abc2ff1c820c2471e830b1c8a0d441868e530c220c1c71f908d20ca1fec42e8fef014a47540ab415b83de4be20aac0f521f502b671c8df102de02b48ce80a901620194089c6431c7902b600880ad061a44ba056ce391be239040aa8e3d097e38e46f880ad02b60044089415b802213420aad3ab2339044e3e184790b3d02b618b83191c7a4eac72240239a7a00a415a8e49064a38dc0888113004611e42458489090611f47298e4f1c9639342a1844308761a4c3af87bd09864f7a011c3251c6e087471a80ad01f20084008837b1c9e0554011815b1ca60f9425080cb034e393496b913f01de38e47208df102de4ef20d3c02306f6393c0ad8e5307ca0e040aa82a11c7a0ad4724821d1c6a02b407c81a71c7207ac8fe800f114e37c4889967c834f008c0ad8e5307ca0dec727838102aa0a8471e82b51c92087471a805b015a0084ba696231be2390440b81a7115622b482588051192053486c41a7856a39241508e3d0042056c729837b1c9e588c720974d1be23cf43098e510c1a087471a80ad00b60554011838107ca205c0fb8e45232a1c5400884a101960c9471b802913560f8472580150a86477421d415b80460dec72782b51c920a8471e86190702055410e8e35015a003c0f58b071c71008e0aa82a11c7a0ad4724821d1c6a02b40d3802306fe394c30c82851c8a0c2c1888e411c7e3fc48468e4d10c222b497e97431c96166c7234023819205541508e3d06f6393c15a8e49043a38d407c80a502b20bfc7268e4122160c34183815b1ca638fc415861900450dfe0aa82a11c7a087471a80ad01f20c641898e451c7e07dc1a89120834f05541508e3d06f6393c1928e37043a38d405680f90a86392c04181a706fe394c18c8e4503ee440a1bfc1a7064a38dc1bd8e4f0a86392c2958155054238f415a8e49043a38d40568619050a4c147228683062238fa0d3c0c902aa0dec727821d1c6a03e4052815905fe3934720910b061a0c1c0ad8e531c7e2094458881282ab0a8471e837b1c9e0ad4724801102aa056417f83811c9a390406485b322160c3418385991ca638fc30c936923fe204a0aac2b51c92087471a82a11c7a0dec72783251c6e03e4010837f03d607dc0aa8e391c8a5d342db871d1be218ac7298e4b0c320e4c0d3920b1c9a5dd44948e4111524bc47f795cd2f7a390a0d3c5b7017603247f081a728550dfe1508e3d056a392440e8e4506fe0c2c18883191c8238fc7298081048e53d21bfc37f07ca1a64729437f843a38d41508e3d06fe054440e8e45056a392402d80ad21261ffc3f282a11c7a0c9471b80ad273e3fb23f2c61321b21c7e9dc8e5086ff207472282b51c92087471a82a11c7a0dec72780ad01f20084008837f0fca394c1f284a12f021c743e191a520e620a471c871f2cfa444c07b481d856a392410e8e35054238f402d80ad06a21f9472983e521261ffc42d88290c2639449f48897103a38ea414c0ad054241d471e481d855a37c23f2c37f054238f415a8e49015a186483a8699856a39241508e3d0c321adc1bd8e4f064a38dc01480210022020404189d11c7e392c24c85430886032cacf869916150dfe1508e3d06f6393c1928e37056a3924014801101920dfc04080831c7e392c18985430886394c2d086990c322c2c4e8437f854238f410e8e3500b602b4849885b06fe394c18990431c7d0dfe15a8e49015a186414142a186f6393c150830f1c7e) (q (ReplayFast.packedGroup 6 0x424c0a783f31c924644bc1400f804a166c71a84911be2044c0b78e3925ae0c1c3fd85791c8e0dfc13e837b02a2003c95f437f892237c40039782860f002c2488df10b3638d40898025019a0164832976f11fa0dec0f890432ed9044e10e8e410016166c71a8025092237c4bb7811303f207ac7278e3925ae0c943fd880520ca232c1838e492eea5d22183c0250b3638d40f58e3925ae07e472781f11c6e002c05e80b7092237c4011837f1c8e46143858709060e461a1bfc053072a00b4120827f0c1a4622192c025019a1244baf41138226009210ec00b2ede055e2cd8e35004a03c471c81eb022703342488df100b24372005c59b1c6a009406684911be239140fb800b1c8203c471c816f02265edc005c025019a12446f880590b3638d472281f70016424c42d88fd0ff6055c71e83511191055e2cd8e351c8a07dc2488df100b20094066800b11fa1fec0ab8e47043a00bc01a82ff9c76093401280bb016e12446f88023051a183401695f5072a392c85f8e48843b166c71a8e4503ee12446f88059004a033400588fd0ff60bfa0abc4911be200dc0ab400b9c8a166c71a8025016e008c04080830006003471f8e4b001638ec12792331c8e055c3fd906506e25d5c71e4157804a03342488df1004600442bc806d25ae0872005c31d0b3638d472281f7004a03342488df104ba002c71c92d7064a38f41a88157057610247234325804a39140058e3925ae12446f88003019a390c14f8e510e1658f2005c4911be201fc71b80831c96002c001859b1c6a07dc01280cd004600440b791ed21aa06cc3fd8801283e223c41188491c9e24e4836857306f90c3e2db862a85ff12446f8828586fe00920c0c24d256d055e01b857921c61fec006906504f9003e01280cd092237c402c800f0302393440b80032f05009618780110b3638d40fc81eb1c9e38e42c380251c92055c1428e3d061e166c71a81f71c8a019c0fc8e4f234a394c1928e4d0e120bd417f8ead0b09166e011801102cd16162488df11352055a187c30f004a39240ab82851c7a0bd42488df105fe1614723803721c6475c04186d28b0b166c71f830f004a39240338157050a38f417a84911be20bfc02c80110b0a424c0418e4b092e032c1898e530c4218348eb4621804a39241428e3d07ea27443088e508b370c3c0ab82851c7a0bd42488df105fe016404090930b0b12446f883251c9a1ffc2bc8e47004a4afa2bcc0372f050c9601297ce861f009472497a3092237c405880251c92055c1428e3d08f6392c192966a804b008c008830f01620094bca8160861f0a1471e830f1c9a06040ab82f5092237c417f8e0486f7008c0088169029a5ea20a7c169004600440a797a88303184c9664025861e39340ab82851c7a0bd42488df105fe38d472180250c1a06047298e05217e12247258e4f015a0c3c72685bb1fc618ac29c819103c63f5a0c0c4911be2055c1428e3d05ea0bfca0c40259c6a055c1428e3d05ea12446f882ff00b200947298619091618844e8904520ea23f40038151274d009671a830f1c9a055c1428e3d05ea12446f8831d00224b34323861313a23cf485f90a31c96393c05680251c7e423483287fb240e0602012d6a927121a5c012872122d65422187c3db02ae0a1471e82f5092237c417f80112eea1a6423e8e531c0a18343098e51061e38fc18980cb00c638d41bd85790106392c33e93888af3016447e909321c6205c3fd885b000e43640a8827c86f707dc2bc8e44861f0a1471e84911be2055c17a847d05fe38143098e510c1a5dd472983db0d320c3c722831906f615e48e28e348af3008c0088d3d03e207e40f58e371c9e38e48ca871b0e2a1e9c0e684bf8a7606c21bdc2851c7a091c040847d092237c40ab82f505fe0164011801111fa424c40b87fb10b6436413e816902a25ea2187c2851c7a091c040847d092237c40ab82f505fe01640118011061e23f484987fb10b6436413e816906a25ea2187c1f72e9e38d215ad7551c910a1614283171ca6055c15a8e4d062a39142488df100460044ba98e49070218340b38e3503ee386215ac285061e38fc18b8e5302ae0bfc2488df12ea2394438397571c76422415a86810d0621c472587ff28062eba142c06500220a1472690791c9612fc1bd8e48897f0a147268065002244c21bdc2851c9a0194008837b225a393a1f2c44508410dee1428e4d00ca4b340ab84911be2004406584951ca6183c17c974b217d0a160328157063a0044ba88e5101960a1425f8e4923de166c1464285892237c4728815705fe008c008837b1c9218dc24e84971ca6393c725828902ce0a141f2437b8c1a11e42488df102ae1c2c17f801123de394c250849b1c9e392c8459091115a2314402913920a643642d18e3902d208f215ac2f306410a160fc8e3482af39040ab82b4843b5eac71c415984c6214c40141578c52055c00886110c26394c724830d2255055e2488df102ae018c03280671c6a087471e8e4902b2269c1a88e451c860a8c71d8243006a01bc3fd88a320ca0dec13f8e5301661b420acc15702b2019c03286470c7e12446f88e4900c638d406080230022459c727838709124e2cbc381f90f5222a414288ef02d216140d3c5a306ad05662488df100ca38f40338e4900c6087471a80230022391418081f71c0a190c23e81692f56) (ReplayFast.packedGroup 6 0xc4c37f4cd581e208f2669c15106b1333679c8ef902de386a664c315051928f620d8a3d0d0932ae47188f7038616a2646c25d215531e63538fd0868f233c1a3893698eb11f42594baf807a0ed4b3d80888fd7017c3f54b6da2ae465a5b4cf511ea60d4477a487390e6508239cc739082d1c8e10787c30e46078425081a90b412d8e23e91fc965307ac11147238aae15749fb47198e461c643d34b2782e237fa591c121024e2b4a2f7c71d0bde402c00e813e96431f54b904b1b8f02163c37987c4947f02eca614a2f945e2c6c091812b147d2c6e539812116d12c3635d955a87cf122428683e696171e043e44b078bf201c47d383b896030c041ad4af1890a4b42500d78308fa2802574c1e10092077a560c04f0096078a555d20d13552a4e168909b216649824f7d13b2bd20da24d4c1050361254608281fd03612516072855980920282290c9450a4214746674521928a2544281855f0aa615642cb89a918ea322463c85210ad227ba4fdc8dd11f2551a4f7cc7914de086c5b0812104723ac24d4c5590aa626a44a2895113de106c28e8cfd0a3e2ac42b4821b261527be28e8ce89353251428e8d16928b25442a98559135233dc671851f1556086c4f788f9128a2d8a4f7d547199126a62af89a91826106c2a98c42935326a42ac8c4e9353154c4a889a90ab2147c5498a892cbe4c324d4cc350436154c9868c4292a32c8c4d48b1b0ba2156428e8b290abe2ba42a98b0d08362c4c3cf87a51602137c2b493372a9e129425486b712a22c9ca748b209353156428e8b290abe2ba42a98b0d08362c4c3d2963316022c8426f85690ba62544aa749a78fb24a2a4cccee919f926562c695e092eb01ec33582c092af1a9c75149538cc258b24a8c76d09be3ebc2b488e5128a23743c3860f0a21253e3278fc08fd75cc424587ea927300f406881b7259606623efc77329be568c94f895f02d61f7a499d24b0c0d23c635482d105d92326254870c916b5acc8af45fd920221ec9ac85fc91571ab43ec8fc887af337c1eb8cda914f1abc1368994912f1b643e3488f8fa20caca6948538c06284492583c129f11b7636e91a090830ebc2fd482b8f3e11da414c78d02e620cc4a54825865e2076357916e8fcb1ad4177471d8052007c09f47158e2a048c0938ac08e2b2bc40908b6c8da7126497746d1898608fa34ccf0b1d9605b471246838ad23332321ccab0ae6334a318ccd52aba339a315c2092aa5060603281808c530bec9cf462187521064ae2459b85a258122c3c3a921c9161620191da8703493c1c095b489231744a794381abfe53421bfc20f0b3d0dee35482d10d410c9621891be860f02dca5480f3246611ca181c6b519190bfe359826f28dd0ad623f81fb11f90a1618c92ba84fb05a40a18e9084f7041474c421d81ba1f920abc1c120fd053e23f80d5089214b40cc8841107a22d4406841f00120222059c79f03c902b6103960a804b037c8e34023809a57d2008c6f70dfe126c350400f8d4e480a005c00b004638f40078e4505ee5eda007c0231c7a539c0118e3d0b3638d42488df1002238e40b7800b016600940668e4101ee0be4179800f1ca638fc72492cd1f625f0c323860d0c6a392c759938d2ed1008e721800b060239141818e53004a02dc88c8e4d0b3638d42488df1002238e40b780b3015e03340118e3b006a435440088051092232c8b38e4f0b4a414cbdf937e8047002c17a82a31c810046005802501e2390417b8e4505e638fc17c8e5305ea38f4059859b1c6a003c72480110ff65e94286871d1c9d004601280f11c82002c17a8e3d2f1a5e7a007c00b05e638fc17c8e5305ea3f1471e400b804a02dc005800f2d464b5a007c00b0922004401280f7001e5f3a008c00b0162166c71a8025019a02ec2488df1002203d407891771c9a38e4729847f004605bc7278e3d22ce190c7224023801e39242488df10902394c31b8380801f166c71a8025092211f424584891c9a4b5c72980ad1c9d002e0078e3d0016166c71a8025019a12446f88059004605a40b78e431c720a4496b80f11c7656cc720814f02ae393c1af821d053e2acc7248e512f1a143438587fb2f4a254a10ec1570016003c71e8023029e00942cd8e35092237c40b78e3901e2390472195b325ae05a4066805906be0a7c5598e511f8a1c2c4a941578016003c71e8023029e00942cd8e35092237c40b78e3901e2390496b8169019a01642db91670472394c384827b1c7e0d84baa89751fe639220a7c4911be2166c71a802502de38e407892d703e207e471b8e4f06c6459c0a782b51ca5053e01292d70b3638d40fc8e4f03e238dc2488df11a7a0e048f986308047008c19287fb10c6166c71a81f11c6e002c0078e3d2ede055c72083651c7e5e7c089c2452f4d008e005800f1c7a5dbc0ab8e41004a03342488df100b241ac0178037006a0bfc723400f892237c40078e3b04860094066800b00461fec832827d0226218c10e8e412f4e38fc13f859b1c6a5dbc1b28f6f03e238da089c00f1c76090c01187fb20ca09f40058025019a12446f8805906f65dbc47e4023801e38ec2488df1006a0a12007c59b1c6a009405b84911be2008c089816f1c724b5c18387fb0af2391c007886110b622b40a78081010638fcb738e4a829f12446f880250b3638d40b78e3925ae15e472380cd00b2)))) (q (q (ReplayFast.packedGroup 6 0xcf638180c101861bec2b388c90ad226bc4df925d09ce26d47fa83a929aa4002031c76b0c9a1e244a487f31216250c467896300c6015c19e89bb0a4a270c464851f136a4a647fa803f13fa0d4c78e840f1de50d4e7fa850d2c9a186c2ea893c867b1dac3268789128222142b3857f13c6258c033806300c225ac2c387d30f9626ec1ba899d02a2406c78e83531c263c6419e82b1081e0aac1ee8f031e363bdc070872a8b0f1dac326878912921fcc2b389c3119226bc4dd8569137e38cc273907324ba1064a6c89d48aff49044dd85870a4627743b4878b12823eec7178519136a161c29189dd0ed21e2c4a188cf0a4a25ac99f897f12c6159c2bd89bf0afe273c2c387030f52030c060806700ca19ac50e91990eaa493a2bfc57d0afe1c0c3d480c30182019403180610c1a1b0432694750dfe38c42868f1d1dfa384c204840f06023c549598f1a9c63019c03280611ee23ea471883010812103c7cf8fa3256700dc1ad529f87520f347fa89b49c5f52dc71787ac8bf7173c32485faa4c3250c46784cf00ce0184292851912d626d426d8989024e5304a084587937627649208523099e019c03089dd0a3250442c389b4a4831ea44b0522985a60dba913c0512a31486635482d124c60db43a8875b041e1e9c3dc9234a41f0d9c3af4685ad06592c51046058d721a1438645e38bc609343024b138892249a57ccb0315f215ec5894b978f421e6c3984b7f8e9e1d4408a4b7396e62e5c5bf520d83d607dc7a64e5d80fa020c72e51ff8a7e1264af74cf18b4a33c236ac48105f21c2436a51218eda44828fecfb30a0d47ce26f8c16a3e31db47e551ef8fa658ba8f6c4ef09da00b28bbc75922ed1b4635a86d0a3bb120438484b4a3af174c35c954ea2e31dac35c9497233e45c471c89492cfe1fcc070870ca2a30dec24d923485f745445a04247848e0bec16351d585b65b1a8e3cfb10d394536168914ca06b126c81a51bb835e13bc08a510580fe4412831c07f20c544d6121977a99e311ec06f815b2269104e06c8412972f2e5c2bd8b74996332c467851af8cf25ada342c4470d0946863b291aea33f51e491394889a3305248394a43826a0772519c715146604ac52146918eb21a442a64d138902521a685cd131a321924685519da85a543a8cbc4831f1946463e396230f91463e1de8ff0a31b00cc06b817100d9462624491869a2f020417990929a1b343468b5187a34600dcb79511793ee445c4d549778fa225da429c6b310a525ee168897a8c7b1d5c3ad863ca30b09bc957517f8b9a4ce28b7c67d22dd442e254871296df199480b4a0187162802426c7dd109a098a57ac49b08752b0e137832f29f6442c82582ee94f728dc53d8af502422dc253cc029003e051a522c26704da00b251aca351586048c0908b6e946b29e451a812b148945de08a93e4a2eb035c9da4ef59e1e3bd42fc8f06a2db3eec97a515b8bbe19d49af515586020bf47ac515186e62b42891c32722452b7e56f8c48a29f3ec4146831712f544c61379446a25f19c413794faa25b0434be2512b89be15ec28851218ede1da45ee5119ab421dec5ff4ce99dd233a27a9c1e91ea533de3248cf68a4315842904b218cf62c82593c1e9164d444e1079780a2171aaca66437186020dc2884c4892715440e3b994dea1f7154cb8450e781025afa36dc6a30db5408e0139022a02f405c446483f83e620fa4fbc48313ed437622397b89c6f1ad471b50c388fa468a44bc7d1112d42fe31b97b4a14f12749814ac58cc22b12852c1ff21cd0a860ff82a0a147157cac844c98d5a132284fc5e52d89326e2ef96a495e7326c579508980625a7a83fc17f2ced41f6247918c9323126c4c850758cfa55c24b7c6a312dd27ce03289f29f931ab47e44b1b8fa62c6a839c553248125160ea894492a307244a8506d8d4a46ea835c07d2d01412e07496eea087037499644d58aba1352815c66f29b5408e00d90c2a00f1dcc8034b318abe2cc280bcdfb2afd3fe606c92109fe31554af34fed8aaa53aa7e9c7d12a053f462ca94dc956f1acc55b4fc98faa408a0e3c681038d3f16048947c94471a6c350849f14453f06b9c82be9f4f03948864f7581ca4f4a315c5430c553dbe027902a9ea70344b8a4f4b83e25a5a79ec2f52ef5216e413885b2f0a47aa788c207258912fe104810503a212fa782c0d320fa021a778c13d026e4f9256fca5b04362b7a758c3af28a9214e33788529d47169c29884a5083240ba5d1c4db17453a662e793d70c923f4c4204e538aae4bea6fac5731be9394635791de9c9f0dd480d493d8b9e175ca80427983d60e2c01f88471086424441387e311fa1c7c49e82790bae1b0c30e4e4d82a220a2725c6b506ce48a4a164e499ff23ee2723c56d1be93916b0c81e29c87136c3b6878b216e250c4a0894b119e236447d92991fea144caa485a7007e07ac0b5812f01be20848ad4e4180ee024c07b4e3f8fa24bea71ec67710a538ee2ad87d31fb938e697187889c6f0f2471ac677289d38aeb0782ee9c3f1d8c7ba4e19875e4f5c7e985fa9c131f642ad94bc9c0b0ebc872487381ba21ca6ffccc91a1f3ec41b44d0d9a1a343c3648d149a1b1aec3608d0c9a2f344c68c86b91a2d37c67828e1e9a7b3d2c788816f1c5533f6267852899ef173ca5b93fd2749339e35d94b92065338e350869b19b7) (q (ReplayFast.packedGroup 6 0x137cb7652398f0246943af523381b6484290fc1ff02c9485e05e80c7046939e690b921f0892111c73c521f9f02113473d52179cfa3e342258f82a41757e4b3951fd840e51b200cc01923f947b600c9408a3a30064a3151a7803247b28bbc01922ed3dbe00c8f6ea32300648c84a4580322912891c0192245214e00c8852a33b00648ce4a238032288a301c0190c053bc600c8ef09e2300647884e4b8032392a499c01912651b4e00c86d294e3006453851a580324f924a9c01912a51b7600c86dca0f3006483c40238032008a8bcc0192465055600c8154850b00641425157803247428a5c0192e1d44fe00c970ca22b0064b8551118032492a7f3c0191fcd196600c8658a2030064b5450f580325322879c0192c513aee00c8ebaa16f006491d509d8032588a71ec0191c79423e00c9608973700645cd502b803256c2814c0192bbd400600c95f48977006425d4b3180322cc27d9c01922013ea600c942c9f470064a2e43c180320f027cfc01926ad3dde00c91149ee300649784f1d80324b1278dc01925e53c6600c91109e2b006490b4f03803248e226ac01909a93bf600c920a9def00648d24ef38032469a71cc019227d032e00c80ca89a30064268402d803200b2718c0191f6525ae36c82d112d538be36c87d1246a0b443ad875323720dbc31587c49c471abc80b4e13888e3fea4b5c96b0f8937ee4c79234995715a47244b6d8b161b14adc854a964348fc4bb499d8db2162c4bb899d22961d544b783650d89290e2e787772b35287632789ce90831d0c4204897875e49e447b892d281654c446446db80321b6435687d10e961d3419788970f8a25bc36d8737041e0c4487a49fd813e57140f184191f8506f62b481bd264a40a446681b92af906f60de8cab25d9278e35a809f05d927763f996d50e1d27663578b2092d746e44b5896e93ab106c942496580321a8c36c87d10e6225948bc869b234e1d4c44b453188360ebc26e93d111a6233448e88e12b5a54c429849cfa9064b72048c0192ca606bc92e84310d460d945b6869f234a133404893b293930b4490f837a938700640d4931f087251724dfd27b2b6926ee3ae95b4864b0c941b29652864b1a9c21883250d3e17948ca49b5a4ba1d642aa8431064a0d942a549af803247b49f3802c933b15442c587590ea6151c3498976931f00648ab49898a1a55aa4bfc6e9132d25de2c592b492d717aca2449658d4625da4b1c6e926b9258635487a68b5700dc06b85aa927b069452148b58032505492782cd23d920a60fe81c904691f963ec909c8e53576c0b045d587160ed22c3c213279d15fe223853088e33fbc87943578d521a721a9c55324e50d3623e83e0867b1414b0640bf8c9a02fa13cc52b0875069e244908e817f1dac05f40c18d722d3a05fc6b91c7102de2b4940a814b027c3f240678d665742030c8d30c920182032c0a500d901862e7931a804307bc1114019803200844ee867f034d008613c89cf0ed602dc4ec864d1312006405f806700ca018401080c10cee272419e825d04c20adc18e935b129225043f988850e1e1c4c35b86c10d72278c4ea86a9133a0cdc91a82d10eb61d341b4926306ea22d41aa89c30c3212bc7118f7700de11c43fd433d816e0cf44ec40c1816e276413c89cf0182097413789c9067b5074482894928f109e605b89d90032019c03280610cd618fc35b82bf063a0bfc4e481a713ba030c4ce41a78a463fdc4b040c38c9e1dbc71c40c18032019403082bc816f006403280610cfa0cbc15f40198afe278c00c89d9034e273c4dd80c10eee02dc4e1852313ba49843c340b78afe278c00c89d9034e273c06180b6834f198c6fd40c38032276403380610cfa030c4e485cf034e569c20b41a78186272400c89d90cfa26ec7dc8943119e1db4060857f13c61f440328061094a13144d793d71f9a26d47fe825d0eca26fc15d85530e51030e00c89d913763ee44a188cf0d564a7c89840c18186030428f8356818700644ec857f13c6191c6fd89cf0fa2133c29189dd0c9627241979280818302dc4dd89b509b600644ec857f13c6191c6fd89cf0fa2192c4e4902b133a58d44c440638d721c3202bc3cd1935006600c806313ba015c4dd40638a460d3202bc0190eda3ee44a088d900ae270c292851912d626d426d85870a25015e3c280190b46069c02b864d12ca018c4e740578a3e270c4ee89bb0eda1e244a088d91292242c4a188cf12c6015c4da852909b64b7c85b8ff502d23fec28985112a9207ac06f84a704f2070c1104019803202de4ee835d0a460d5a00cc019139e19ac00c89cf0afe278c3c0806300ce0194030863f272a190435b89c90b9a26ec3b68fcd131e38e2031c06700ca191c3279395139100662b3857f13c61dac32687891282221446c80630d6e00644e187d30f9626ec1ba899d0a4a14644b589b502a256749f7401980c61ae44ea86c3091a1adc3b5864d0ace069c0b489bb0ad215d44df801912ae1d6492e40198f12252c47d8963016e015c00c89af2e4e12a497080dd063a23f44218221036602848a640639376183438180c10186018c37d876b0c9a1e244a487f31286233c2b3833d138614944b583530b0f05444ce435386a614644da43538afe278c3e9933f12fe15741a989af27ae27243b186a522bd0d4e2ae84c30b96084c4c481271051) (ReplayFast.packedGroup 6 0x2d3c5b08fcf17151156323878506be011c19792d721ad0e6602381a10c8e13040ae836b1f461d743a887570eb60fac31d87211ca610fc198c403074d057604c88a6808f1abc02380bb017202f426993090f3e1f441c3815d1f8a025c23b8473077a44fc221415d808e02f426980b926121f443238331103a02ec39a87010a9e11542cf912102ba01e435b83870f3e05245828acb05b603dc3c589411f762b0c1cc94be95871cd4a08819107d65f2415f439987520f641cc854715852b2e02380bd09a602e498487d10c8e0cc440e80bb0e6a1c042cf815d00f21e7c56594be960b0da41b6875d06823baa565d1210a9e207439a86b70f0a5b1c31b94110f160ea41ec83991282151c7dd8ac3a4ea56a4772415d811e229a023c04702ba1abc32384c1065e5be466c879f08da11cc1de83cb0982191c19787350dc2031c06486af1fa60e1c3c290f515773ec48ea40478c8e057426086af1fa603243c2832f104a153c22a873b0e6a4f3c03d879f0d6e1b84250849f09360a345f994112d8e0ea402383d9073209743c5854726ba52fc4a1894124ea24047dd944d26aa4b8a0aec6470a9e1abc0ae90170fa25be4565878b12862464480832f0e661adc4478785279e4d6414682c32d8e0974a2682fb29624fc4343929f0ba62c522a7c2ff1c6e2b0a0aec32f0c8e057422a84c50e6a1abc702815d065e191c22a84c50e6a1adcb7c879f1576099c136854f297d2aee0ae81430f0a0d7c197864708aa131439a86b72df21e7c41282390d5e5b1c17782c1051202742a7965f1d523cdc2058a2d0bf23d022a7c4c50d5e3efc9e583750ace06ac0a492bf005911563238785065e1abc1af944504ba52fc3b4902d12862404a2682fb29624fc4516929f0e8e2aea0aec6470f0a0cbc357815d279e4d641648455051a5b1c12e8bf30f16250c480944d05f652c49f892b288ab1abc197815d26b20b2406582c3279e191c412845504da2c1435b94bf22421e2c4a08fbb128624649e585670292153c971955b2961153e0d6854e960b1154357832f02ba4d6416480cb0c8e209439a92d7160a52fc890878b1286240452281ab06ea10f4568825d12aa513417d94b116e64fc43c79460960b191c2f383eb21e23cfc3aa95ff080657b222ac6af065e05749ac82c90196191c412807b12ea0aec17780a1009a007c21e8b050d6e18dca0881870322129439094bf22421e2c4a08fbb12861abc17780851f7e4f2c1ba8567042206b42b28ee516e64bec22a874706e635c49fd8d24960b44843c58943297e22e44808647065e4b5c5688735094a1abc177808508aa513417d94b127e2114494f841b16092b460d691bb0a961d74aff445591720bec22a85f9253e2b428ddc1ad0a99057619786af0c8e131439a815d1c0b57a4380913b035603141b683690362463c725415dadf21e7c262807b0d5e3814b0e80cb02ba09b47d48a472bfe0b6c0a4847282bb191c262807b1c0a0cbc39a86b7104a1abc4ba82bb05de0a2431b809d28223ea4016818d030e0ea48dd815d09b249d4a5f4e05898a38129e7c01d04ce58ea9e2c385035700a400d90f51f460b240d580ca9f831f4435786471e3242dc3994bd786be3f0259bc64b15012b2e3b7876b15960dcc59b4b838ed62f5a321c6430ada2e0a993c4dd264d4ef6b5a8c3aa7733ea4ac953698c8e18fc39a828b25e138161de83eb28212b4656d8ad115a6381456a5131809e00b2870c3af18252f5e3b6876f17ad3e7e0d2908f03c60dbc0ef81150126171c8708f9e95871abc197913104de2b0c17787d126d12b0e3578ac2a6b34d6417453ab8b164eaa4a6c94d29ed4eae1b193f49fe30f0c2368ff10b2e05229d3c0e90a794e9666f8569197d05760d5815c97db191c80b873317da1adc3b487aea73f050c005449189b61242711c6471c454e36093878b0e8e250c2fc88cf1ee54e2e08190c896eb5f1c8e587c496cb2dd494c8b649c7b1acc71e53858dca1cc29c1c3cd1c6b1acc71a537d824e1d1a138c5cd299d09a6138826900591d1e3c58943119e21ec3a3834aa6e70424b0646038d66180a9b8c0bb0192135a9b4d04b221a039cb00535d8f16250c46784fd289949d681693cb128649d4545535baa1205229acc53d05d54d5e2b48cf29fdb3fb42cf44bd899a12f4065533f817a031c11d532d8ba6553a98fd00b2b9d4c6e07e819ca61b0cbc9ec454fa34e153a985c32f05a20f42984c6470d5e3c6439d53058822064a668c5731ff532c66588cd087af32c41eb45ef8bde5a5297ec68d0286155c81181a32a794bd605c95349de31d647788584a5e7035c75952f18982134c0655277a4ee25628c1d1830e694bbe2a387a30ebd39065cd80cb1e323902772ca8b1dc94b9616682e8a5c73114b5a8c38a307460c3d0879b0e753bce7798730a5c3167c96fc2090a994b76785816f1c494b5e3d2879f0e65011e0298046a5ab083c06552d18c9e4b2a966c64f16a2193ca5152cb8c963172962c4a1061a032a960c23305094afe1de846ca5771bd437980caa56f04dc00c52b585ee0ad2959cadb253f0dcc5a552858ae64f2a93dc09f0ac607823f8c1510fe149e635d89dc93fb158c4fe46eb8dd61bb406552738dd64de424b920292d71f444b54d19933a162c68c52618db21cc2925c1511e1d4906b4e87c6a47f23fc48b955aa477))) (q (q (ReplayFast.packedGroup 6 0x2d744fe8b86823f005c0238c54802f193c13d8521188a1b844e58c53138e30ac7dc89431296233c47d851f18362bb426d8ff5022e04b408f94f30bb6176400b88a1076e5c9ca0582130ad2264c61c46e184f6193c5bb8fb91286252c46788e311f6147c5b384db1fea4a641d481170dc22e044c9926f04265c9c5ac46e18ad227f4a058b588a43011c2908b1d0dc114863c285210a512cee3b78b5118424e3452e4521808e2c7413d878506be1dbc3238b170f1625044428b5114ba318c61883370ba2054480d87ed06b20dd426f82750a4230fc09e959327720faca004b1d84f6191c3c2864f0a522c5e52b8b158ede1e2c4a58833128222144a1887b0f0a0d7c5a58c2b066e05441ac901b04ea0dd42908117166605d412e8b0580d20af2290c56124163a5c1a48b6904da099c290902895db30ac94c8c1a9597308494c8c3095871aec8814abb910a054480d835904860c0413f88590fc2176427087ec92eb34243258d10929b2cec81d8bd88e031c045a847b98b162c6c3e994e30dea29c2380d03b18611b869658c548d1332ec3258cc08c7b18f432696b884b70b3412d427b8d12193419882ff04f51a260238b51008e528a31ecb1d0c962c5a1dcc01711420ee22c2cbe90c962fba22ac3af0fe90f5e3b6876f17a909ee023827a86632d341b98adc84f74b349594181892a1bf2023c64704f61e143578047065e060439d873506621f44453826d04ce16145f986b7104a11541eb45859c621e7c31e900b0eca0d043c1875e83030cbc13d80470d5e1e14323818102ba229c1338e310b0a147c1af8411057e3ec466482eb039e0db20c0c6470d5e09ec19784c509a64d647d881810c6b104415f4181808e1e140c0462f85ea590a1ccc2070f7109ee13d84c52c3a0cbc3238047228e33642af86af078e11dc04b80cb013a388c412855f02923fc47d495fe84f70cbc32383990e6a1b84357873b0f3e209471180470e020574317864704ce09ec8148e31234a0fac1df8417074e0a4c21f9401070118be023864707321c04711912102ba0cbc39a86b70d5e20943c2876505d25b1c16182cd0c6e18bc31a90291c621d7c1df902b083205243c5856712864f2c48c868918cd1c06197864707321cd437086b70d5e1cec3cf8e23008e1e14380826d04ce38c428f835f0c7a0d048c182bf00f206ac1ba8fbf297d18f628f813f005a14861df8018873313042698647104a011c290815d1de239441cc87210c7a0b341338289067e096a31ec647205238c41f583bf074e3cfc5764521808e1abc269832f279e25d4260935915760b24978820f0a3e0d9444883750c8e388c412832f0c7a1d9435b87211f7e148497d463d8f0a0d7c31e82bf04ea52fc890895516e62534af24abb84da38c40d58a45234a0fac1df83a72a46147c8b1835292eb0cbc35787850c8e1c06a2281818a3e0d7a023c647008e060438084c506060cbcb7c83d10e6a33643e8913a8e03060402384c51c220ef471183030c8e158c19780a519b2099c13d8a448dc71e3c658427b8052006c84795b30052006c0d581a5068246741b7820105b607820c0c0470d5e1e14323832f02ba0cc413d80bb017202f42698093164a01e483a8e4126120bbc175835f0f3e1f441c38267057e576484786350c6e00a420b95c906ce0602198c32f0d5e0bfc13788a684f7011c0ae8647104a0cbc357827b0e761cd43e886b7066211545f983d787ae1e2a22ac8b5035212848b3913b06d90f5e4a08fbb07ae192c9718c5887af311c9de8c6086630cbc323827b0e6a1b84b0e86af0e761f443cf8047104a0cc4023832f0c8e1cd4370961d01960684357873b0f3e057445a86e304064d3c21e839703be504403d92fc8663032c0d086b707ae2d3c198825d0e023efc1ba84548e032e2c5b88b612b022e821ebc0cb03421adc1eb833088ab06ac1b682db2b910f5e12e87852242165c294878b12823eec5cd81df08aa045c1ba87470f5e3092198c7850a52435c4ba427b808e0cc4260827b0aae191c3c286af065e229c0ae8825116a0f5c7e0859e87af083c561427b8c8e20941988b830f0a1abc023832f114e130425287011f8209ec1ba83d71ff6255462743d787ae192c3218c6087af31647df878f07ad09ee357832f0982032c16482eb03560db41b4816704f6074c0e587510f4e1c8418d8291260a14a2380cb830f16250c467887b0c8e1e143578047065e229c12e84a5104a068438087d12b320e1419a875706da1f2455d85671fc607747fd811706962d92380c047034203145c1878b1286233c43d86470f0a1abc19788a704ba130425288250e024b5c561820123fa078408b8abb148e0cd41a58b731ff62d92561c1a10f0a191c0d5836d1576078c0f08229259d229eb63881d9f620ba2371c55715a20e6231ec3fd207911560ef817d19210cc6260804706620e6619787850c8e032c371828b05924da431e96c707d60dbc0d28a448663388c8908647008e057419781a107320dd41078201116a052422a825d0662291c16182db015a078408b92d70d6e1e2c7df8943123220743a38c2486631d743ad8fa907d60cc222ac399041e011c0ae88b506ea0684208832f0d5e0ba416187850c8e5b1c13a8e2322420b043c589431282233c48c8fbb110a115435b87211f7e2074a7b8bed17a22f749eb8bcc903b) (ReplayFast.packedGroup 6 0x34408b80170ede27343c38943119e240457685d12656187412e94f314663054600814d0cd61e1c4a189012656097481983a9129623ec4a4817d031a0404453940b0a123bd2519c7871286233c75892991805273628f80d0938f15a475149a189ce570c448497da66a30e2485cb17035254fa453c7871286240481983a9265609742e889190d1630847588c0e90673fa40a447e9a9162c8c5274715834a47f48ce47018eaa4fd2365ce1120020c0a30ecb4516824f5c5a1461ba9222caa1a1ca330e2a29da162c26f05fe0b120a6c785183a45c41628c2081a3005c0a6878d12862d3c06883428c0b28fc78a45fd9f96174497484fd84ba0ea434544e38126032a270c55d1c3d1246978873a829b503400b87871286233c068814d176e29245dc938f16550536a0680170f0e250c48c88cf01a205344be8491182a29445a2812705fe30ac27e85fd0ba2520c1d4825d0d16300a248c0d1029a25f433582ff09c2293c51c849114ad13863c2801706be14a42ae81511e1e096e0b292a72ca259c20a6c4e1281a005c3c389490fe6242c4a1891901a21e141af825b0a423c3c02d84e3185a29444de8c3113424d2405f8063029a11ec070904089c70544271452182c64a9cb25911c84b71e1c4a4890b1286246433b841504b630546168a51168a30c461594830ba61ae49a48ba9222e186a12dc7871292242c4a189191282138c302825b1f961744974922b04ba010429086b9017e187418e8ba48c0b1c0461044e3949e28e452e84db066e529c52c44e1904a034471942158ce253ea068d383042a03445c1801717822f0c96d8787128624045df932b04ba40cc4a487f312321e14595949107522f043458bb50c0a2f14162c6af065e19f44534215a706085406880170a321b2c2b08b830f0e250c48089490f0a271c1af8833058a0ea48198a5708122c52162c78712822364442894312320b145a58c5114ae311419b81512036545c7878375187219f44df953318a90b163c38941110a25243f9890b12862464480932b0ba240cc915825d00821a2c29089a1139a0cdca6b825f0692596427184e122e21fa44358895058a556c3648ad70202297256bd01b1c9a07b41be49cd94722d040a886051e1e19f45a84521969a29644e68520906730b461591711862040633e81008d97146410a80d11706005c3c3894118a6316c2e789d7185e56dc6248561110a005c3c289c706be2d3c787833729ae19f4207841521560d6427184e118c63c2cb228e06842b4e0c5c080d11706005c3c3894b1066250446c89491216250c48c890129622684959932b206648ac02083a9170e1b2c28c973d15ae0dcc10a8b49022e545c1a98b46970f2d1410cc37315a908560a88e4d02ea085410c90e295af054456c951715ae0d4c08b8e4d02ea087c10b90e28d97174c36583df0c3526862e986cd13412e06068833096ef1f447284b7197ce31125b4c0e123b92d9e3b6911896cb1dcc8954b63819e5a623f1c0df0fc52d7606b8b6291171d5c44545018a024dca412c67d10492cee2ab926c8d231e943484b1d817a3f9a58bc02920452c1e03f8e5c960313a48514adf8312075c2818142902f017c40b4adb806a2c02183c095060d2b2e01a8b06957703fc8e64aab85f2344a51bc037155528c606e9798804b07bc0124a1d81ba5d020a7c1f5029d1f9e35497068fc707bcb60465f8d52197a1a1cc1f14b6591c61740d185fe25f40688b2b002e1f8c3c2835f0cd614642b089c71e1e2efc33585190f1a252c47d8943123224044a089490ba240cc9958101075209743458343281a2ef45e28bb9176a1fb4284940a81a30bfc06847e3802e1e141af897d0cd614642b095b7138e3c3a080c32f0d5e4cac9a0825d0d6e0b04208873481a31dbc3c2835f002e19ac28c878d128222144a18919120225f42b081b3143a0cdcb2c89c7162e3c3cadb85d120664cac91594f300820d2412f838f02023b3c3f387e3107a202c9648f330392073c7a48e8101a2021a50ec78506be005c335851912fa15844e38f0f168a054451c49c7aca2482a345c9e30d1657124bec78512fa19ac294882512fa1e141af8143002e19ac7678a3105fe1e344a189010f0a0d7c0a18ecf145a4cac1a4878d12921e141af852902863b3c6e28b51289a287417d855b0d6a49e48af8a3692fb005c335878506be146411c8f490c1a0bfc56f8017138e1e344a08373281a2b5456d897d13022b1c51491f10ba20984290c3370a4253ca4e3cab51472086c5a4494d85160c9c15b493d948e524a445c75d27561b122f9c39b0bb301441ec452189c62aea1e0c38505130e0c065427b870a57fc5854047a3e6305200bc0170c8e1e1413d826f27f24d7c17f8e350d661d643ad83c1114e37fc0d2836f05ae011c03d8135127a577415e40478f0a0d7ca8f4017802e011c1448aeb04f617cc28f822f184214846188bc50f16250c46788e32532222c2ec45f3808e0a2400b8a5d0a3230842908b3b129914860238c550513005c292864f1856005c52b851904b7306c81d8b4a823f0a2412d4017808e005c5e280170c9e2efa00bc521002e047c13d80470be51b861d489fc8be71dbc28f8c4b18421e2c4a1894b119e238c47d85d90bb6045c56545db8aae264c9368213013216a42b388b48bb332b427b84f5022e0ea41d785f329e6)) (q (ReplayFast.packedGroup 6 0x1f148fb887e9c471adc8344e0d841a2242703cfa90ac238c401685051f3d3816169902897eb2fd448f4d718fce01344784d138412032a5e6c9ef179934463d381e5045e1f6a3f2c6a30dae198c3f24d0b817254a2684c09329d9340e30f91e1082d33ee05c945299e700fc9bd4c97a47e4caa4b5c2d1192e25aa674cc1118ca106c6204ce18de21bbc0654cc38ef6330a0e1c6af0385337e20d935099b31d6c8bb4cc3a286545a5f8ccc317b61ddc5f84cc38ef21dec6614cc58c8e41b400b414d8d5a1f4436c84bd029911d69b68474998315a467748a7914e321a65dc49b0f8932d69d18e0c996313442e54129851a33240944cad875e551264bc75312dd324610087c898e71f449454c5b879e0d4a606c69d0d3e17ac21d4bef8fce01244784bed930a02fa031c063207e53625f3cbe90c9a2f925eec67d2e452f6633e87e4878b0f14364963f12b1277652f89dd15c52f5635684c517a30f1ca194bcd9e321cd25d2d5f92a1e082c1b54ba3abf2077a5d0c4a10b412e2e2af916895cf0ebc5734b81a34e15225b6c1a90aae13b421c854c9673032459c4b23ab9a4c0a58ac40b0c712bb633494aa95af00d49194abf817602f437f4aad89124bca313c627058129de64b8ca08c730b0431c82bc92eb25d46854a338d4e08fa4eec21b1899274e3248aac939b0fac3358f3e92eb25d4326864f1a051e3e55f8cde89571e3c25549a183f23cc24cdd07d082d266621791be930f102c20482be92fb57ac2a448a7875e3282432c411081611da3c7c865114e19243c793a4914f190c6708569198921964328649196121963218cf290833ba44cc8ce90ad2333a3fac49526011c5682895f08e271a8c39d46278c4e0ada370cc71191215ec63946bd8abe11d2345c35b21c6033c73e46838d0618443098f8a8d073d843078f6a8023004434e46318c3a172400885eb1fd518764c7869c8bfb1efc3c145db8176031411b45c3806600c4005450981ae089a255c4ab0a1115c62a88b6c8a1332d467d857b0c6112aeaae86830c610b1607984d681a3139c4d083970a99014e05283d11c220c0c1278053072e423a05fc0bf01a22f0a094c3170f8d03460688525058a38dc09442c5825202fc00b878d128624644808bbf0ba240cc99583a904ba1a2c30d4129817e2ef430d8017017e04a406881b30f1a252c47d89490fe605a43c2899b133e2ed409d82c5178904a605f80d1002e2ed45df89cf0a3e2eda05fc0bf025252c21d6c5570352515a138c6af16dd08664208ed8827712a4464972728161c4cb2d82f903de416a094c0bf185e04ec0948c48827702fc09d8c6313ae274c0d9876f01a205a400b87871292252c3f988fb0432303435a809f1746273460f4219ae4e12a4a0588c903de1c4c2b882f920b504ee05f80d1185e149435780bf0ede034400b8c490f0e0864606809f02762e8c60f413b8ede005c3c3894b11f604ec5bb92a118ce084ca3f42198ede02fc00b8c490f0e250c46789d713a606cc068816904e2319c5bb8c1f139e3fd410c8c5284e31dbc3c3894b11f625047dd8573215e440ca2d85a906f20ddcb2d84ab20b1071e99293d1022e1b820e1cf192dae032a0ded08f0e2a00b20a6cf190e6d02fe05f81298a4a0342023d5a9008d04762c594e28203174482640bf82021dbc0688017037a1e244a487f3023a04a40a6927103862d245a28b4316a22d3426d8063233e02fca1884af067621920e1c337289a0cc41b9949d286105363b78789129623ec4a188cf05f65134359814d156a2d245a28b512532070cb93414d8cee071a094c0d1020206f49c1811d8ede005c3c4894b11f6250c46789490a3e14242ed8ab516922d144c5898716962d0c0a68b5102521fd408e85d109b61ad41d6893703860cec4ee8e490b5a1f8435f86bd0aea12bc86241bd8202034400b81bd0cde147c3b7878712861aac0e38b4516861fd410cc3a9225d071e3b78337289609c410c41bd82021dbc00b85c30d5a13144e687871286240428485db156a2d245a28b4b168640cc1d481bd03862d1c72485550ace071c23645db8bb632ca284c8cf25661744284833706e624dca4e944c8b8704043b780d1002e147c3c38943119e05342e1876f2ae632ca2edc90106924caa2e1c7871286233c959861d1466512a27ec02b065e291435792e484e3233c26d8ff504e224da080c0d10a4a04044e684fd183230a426d80170ede1e1c4a188cf1fea0ea400b8b49066e1acca18933d188d13f608085c3002e1dbc3c3894b11f6034427e8b8d24864a822e1c101139a034427e80170ede1e1c4a588fb1286233c35985c30bfa2d1419b85db2b5213d4a1883a9267a30b22fec6b30ede1e1c4a188cf1fea136c1d4933d114e0cdc2fe94311815229e3b78787129623ec0d98e430ad2176c5a345fd8d664cf43b78787129623ec19b94f32862173450185db18ba02dc61d45c3929623ec4a188e3182a176c60b85692d6113f609a8e3c8203273408080170ede1e1c4a18919120230646228eb10ba240cc99584fd180d04063b789cd0202005c3c38943123217f404f86b5183630ac26d85c28a132d0c94c8b44820304044e680170ede1e1c4a588fb1286238c2848c2b1812176c4be45098ede1e1c4a588fb1286233c48085d1265618741a494f31466305426f85db182d053630e8b4a8203) (ReplayFast.packedGroup 6 0x2c422d8c2e50b61409607493a708d6135c3e8939c9fb711347ed871e959b250c4a088e31f762b32069c0d31a2d408e06c82f52d11408623d8447210d407e0709070957b208c451850d09122af49dd4f3b806e01b4b7480d71e751e3e371878e88b7116422d50178402080c510500fab9a2afca4086fe873f0e7c5ba500bacc229fa7fdd36d28713fc6b03836a9ddb4db421d4e179d5e385c0b68eec9fdb05c47a34fe9881600627f3c4a1226d3f3e7b084891ecd28be1a18a7b0d8228ba32dc65b0f313f3624c859c9f973c541774fc58ada40849924fc1a4fa407c9924ce3892a338a7cfc7611f3d1b463688e109f3f1f3cb8f4f8ba5e23cfa031c78712921fcc0314f49a01e4c92318d5fb0c613cfe35186dd0e613bae708830307521064a474ce7878e3844ae284a51dd518866738621250d2eae94c901f175517ae2f581a5131e291404c88f09e6f1c745804f33a6da1102248c67d0921316e09e8c5a9c1b57e4706897c9e6343342fd4f0f89be474a5d3cbb10c922e9a778d277220533de2b98cf69dd7106499b44f991aa13e2772c2e10579329664483af194925f62a9897c9dc713f4016497d89ce25f2750c6eb2585392e30e86a109360a12239d1b708e538a625087349c470b34b5d43cf813209b403a83cf027a0152217c32f22990b2e16584c50596053405f832f07a20c0c34b943c877b1a9c21783bd205d2fbe3e89260971743a486c46d1813e158c9508e2303c10f2e2b1809b28ed0b2e1e58519029a02fc1e582cb0a4a1b42165c22b0b8a0c0c2158f0322460b2c1e846d1813e158c95081e1020a58343684865882a371225cc1a506dd0f2e3c2814d017e1a9c432864725a20f2c8ef83c70fb63bac70843cb817e05341e5809f0ac63a840a680bf013e23c21e5c14d017e219496885e50972392c1e5494d8fb65c7a25cc09f04ce45341bd832717dd0f2e03d809f13c602944a68b8b059e2fbc18195c5097241dc1de83cb1c512fbe04f842b085e2e6c8918bef1c53575c0164bf3885e00b2432ce29029a1e141af80bf0d4e158c77191df078e1f6cae28e11085e3b945f988651dd70fe4b674ee584ce09b495b8a449dc71e1471485289d4309b4b0795cd05a245344cc8f1b21e9219604f86a70ac6278c1678bf310ca18e2740d0bd211138a60a6807b17e6027c0b484451c52392e0c8818d254138a671493151d0126be2ab9413135d392626390369c6717e45994cbb8da632ea4d0ce3313423b8a719c1f103ea3c32711c1052c193236346960d16f12fce204840f1c212fbe09c956697bb040ca9f4b0f929623ec4a487f3128622e4916813a95df2bbc84749c38ac206a44e1813d244e0d4a584c36b068254fa3a2d02b06dd05360a68b0925991d0e28c87448ddb0b4457e87430dd92c2605f859b029a192c198474393321d0a0a6c0bf05f605344bf861b191a0cc23a1c3411489186e35382d111e2027404b89991f5243d452383c119c210ac34f414d85f602fc0a687430c352bf616893d911e2266404e8fa921ea2ce47244743a97e1dbc3c489490fe6531416889990e86253c3878375063a48c4725836c8e871adc36089970661053617d80bf0e861f441688bef23720e141c1842b02991d0e57e8b090e860bec5879461017e1d942af8b3f06ea52fc9c9856d29492cfe16889992c6e48c41b687191c952c3e59f878912823eeca5f8b49017e2d1c7208b2a8e872c2457e80bf0b362fcc3c48943129623ec3a194bf17e61e244a08fbb017e5294a30856d2d6a38cc9c9474391c6233c5aa8b4916862d1c3a18ab496130bec04880be95fb0bec05f855b0fb20b4497d8ea10ea224f257cc2d112792bde36c8bdc95df0b4c87a4ae58d6e265a566d6b51c464d2a048c43106f627243ac80908e8b10c435384e7078e41ccb2982091fd91d0e9929317036a49f2376c2d1132e1bb449e4601a53645b447f42fb85f61d0c1b986010c96193c00b8b510b362d32300c74306e602fc3008e5d04ba2d54855897f169918063a18e5d04ba02fc1b990b521562d344a1894912021fcc2cd89970c02531435b83af1192513428c8b488e871d0c72e825d017e2b94855897f15b91d0e3b48e5d04ba1d1400b90b51f9a250c3a185d1120221ec4718b4f159a180459982190752045c57783530a322c2457e8b0f1ffa111c9a547459cba097485587450c9e53142cd8adc8e8b397412e8769216a3f344a185cd0e861d14480887b0c020ea41d78ab50696045c56983530a321ea485a894311c62be41bd923508321adc9a5928515ed2c0e20c934a95f32c0c57c958b06f53a8e3e88ea29cbb2fb472e92b29db315ecb9a4ea38d464c4227dc3af09f5397617d80bf0d524f6416887e7063a51341d7936106625b64b6e859b297e1adca628769298d394e29585c09c9b338491a4b8b80f65b32348c6912b9d2e063e9962a8bd3155c5c040d18aa6034208fc5e9023d216e1a8885a936b1d945c549998bd626622d5c0590b550c9606f90ea860f158c183411f867e047a048c091064a26d26fac7731be9216e180885a927307a449c4e4981ce452a6b8c1e70b312fbe16896ad2025242e2ab890a8fcf0b443f38d7117de006c00f83531c921d6c92b92629c930dec8a8843a8433240410c4e43abfe167a720d0252d6a38ce1ba86b72c6d08661d782189c630264b01487f8fa6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x386cbc58f5087ef0e4c04181ef00be03bc7b2847f019a02f405c80bb1b261fec4008805114628c442488cb21160f847ae84b50c1a14343818abf0df63be411387bf0d2a05a439443f581ca3ce40f780e71eb6017c0778f6508fe03341fa87fb100a1ffc45188cb1a2e0fdc2588b691eb20e2422290351ed50fd60728f3903de039c7ad805f01de3d9423f80cd1b260fd425884b522722da422287031ed23dac3118f591a2e189484883f68c4740d49c4862326d918961c584091ebd0fde0778f6501ce3d6c5b48f6b08fe03342588445096a1c0c0728f3903de038c70d80bd01720f84494850d0c1a3be49c48abf1eb21ea487388ef0b0614ac21d802902cd0fd60728f3901c6386c02f80ef1eca11fc06688c5118242448ea80e71eb6038c70d80ef1eca02f46c982f705f20bcc7ae8f6b1eb21a5c1fa843d07124db449487bf0c1a27ba1fac0e31c3603bc8988f64849f03bc7b28f6708fe0fd41fb8f63073a093c73480e301ce386c7ad82f905e618947b58f59118a40d43ff913188c247da127cf6707ea0fdc7b180ef1eca11fc127880b10221ffc46586251eb603c40768f391c3646d48bb81711d6d093e7b383f507ee3d8c1ce91cd1c3603b40758f5b1e720be41798f6b1eb240d434b844518fa00ec9d785551ea23adcb55824f226147361fb8f63015e03bc7b2847f019a48fc7ad80f11e72473475b81710382428685091b4a47f1894462920b8ffe42228e6c0ef1eca11fc0669177100a232c8e651f1836e3c8a8bbc0690172482c8da43f781de3d9423f80b923e2231446187ff116220241fb8f5b01ce03c40768e691e72386c22493af22ee46d2905c16922e633321fbc0ef1eca0bdc1798f5d1eb2482c734923f1ebe42241fb8e1aa47f4f8c296923386ca3c8a905cf5901de3d9407192099c365e2c16d8f50a3ef15e47af51f181de3d9406684b10892111c7348f5f01ce47c47ad43f581de3d947b3847f237e39a407180e701ca386c7ad91f7227218947b48f6307ea40847af51f79c36016479c80ef1eca11fc06688c123ab47548828169199a47ceafc8f22a3ab016446288c10ffe0094001806c8c4b03bc7b28b6922723dac7b486252cd546fe0778f651ece11fc066807d237e3be402d81f911fa47528dfc0ef1eca3d9c23f80cd017a02ec8df8f3901d65eec70d8f5b006201bc9bf8805089a232c7af91f1a2720fd47b451dd9c3600c40778f6508fe5b928dfc07d01de3d947b3847f23ba46fc01251dd81de3d9406691d59182473625891c9889a0fcc7af51bf80b201e470d461f80b63be2263ceb7090e3d8a0c2c1851df10ab634b83612da6187c9bb40f580760ab47a840ef81d203bc7348e1b098e03d48da4487836606dc7918105277d03d62438f6b01e63ce40748e69148246fc75b83f901e946fe3fe8809241129060f781ed1ece444c7ae40f59ec2200442484c7090e3dac0778e1b00b203cc79c80e91cd203d47ad80cd017229042418fcf1ec616cc31591c91e4529063fd807d14623d748898f67157a3be40be9172898f03bc70d80f31e7202e4263448781de386c0748e69006203cc79c80cd14823d9c243806d21a305a4666817127163ada243c3f91ec2122c5208f6701ea3d6c17c80ef1c3601640748e6900fa03cc79c80cd0ff6121c47e81e91e4529068688f5f01ea3d6c0778e1b00b203a473480f31e7212340f78a410ffe481a8cfce1b1e72268e8da84c782d2467a243c7fd10121fec8688f5f01ea3d6c17c80ef1c3601640748e69006201f40798f39019a121c47e81eb1df2022c2258f63134606cc5b144878916121c7b08f63098e4daa868c3f11ec2122c07a8f5b05f203bc70d805901d239a4018807d01e63ce406680b9237e29043ff90d1231a45de0b49177199946fe0798f3903d207ac8ddcf2323734a9c77c51b3a75e3ada8d3cf391c36467e666918382e245de8b98eb69aab35543d346218ba2027c9a684a50c4145c63698efd0605458e0d482d122c545b61378bec80ab01d402a4a3fa02e08f24d7c267135d045690b8a3f23a244f408a4add95ba29628b4d46717612e365c6916908ae38d28b4c3c92b89458e90c9414a2bf0b241754fb38d6a3ecc1e586caa2973ecc181505d81ae41728a1ca2d059628d289fc6f7062e3ec4008513b8ef21dc45ff4df38ae637cc8814a6f94de2abc2548a96a26f150ca24512b871a112c578957b0111448624992d4a23b1d643ad8114a233062c19e4215842a4a0212bc28704ae24f210ac4030429445e9fc8128974f2e9c5cf50ef803a5a6a00ac48b0c3243bc9c08015000e5bcc1f150c1810246ca7f2c0d72182436a391cfe50e451b363668420a1d71c1425950d78a56165a641cc83190e52dc644473d894a1cf2866c53b0b2d42f692f85c12995428e1078f1ca0ef137c2bd91d28cb71dfc32d46018d92180283ac0fb276d41a62e1806ca0b712248115059a0b2280c33785e10bbe50e420b5059a69e177c501505181be089a806c05f0106120c849482b8f3a20aa79fc649076d32fe0f281e1020a59ba56ecadd0436311a389c7132b8d1e3e2cd80be8e371c6c80646e38f1e1b8c65f44c189823cfa81fc19106bd40f61008cd4a0670dcc5674fb7a4c61d6c1bd47df8ae6136c3ef497b8ec602442ef897b05a251ac4cc90f51f520c649318a4715f23edcade4b1186e6) (q (ReplayFast.packedGroup 6 0x3dac3918f5d05ee0894110832302d2129c394861f10ad066e0cd86958816386a311c1ed03d63d748968ef881ef070407b4259964e3c8a0cdc53f1e72188c77c81eb00d2150402c80d301de3d9406683f31ec211f40cd80e71eb6436c3ff8d171eb2096434a808300fe3d8c791811100451a5606980690a7e3ce41f98f610336039c7ad80590c463be40f580ef1eca11f4066854121b61ffc68b8f590d2a0d847ae469580d214fc79c83f31ec2066c0738f5b01de3d9423e854100b228c43fd84228c47034c05c810d02cd150629f80d30eb61d5c05c8d9302d21ca4666453f81a61d6c3ab80bd0172364c0758e1b0a7e3d7c2a081690e523be40b693030b6e3adc282852908123fda2a0c53f1ebe02f405d8f711eb602e478a8e6901d6386c06987570eba03bc7b28d93236a1fec4319315088a11247b18397226e54247918681128e06ec75b810700a200b47b782591ea24ab47ac453f817202ec05e8f151cd203ac70d80ef1eca0fd622683f4890f14ac9f18f6288df0fcc7b04423a1b6386a0a3c1b3028d0b1e0839118855b11ec7b140f7890e3ada07ac9a91e45034e06980ef1eca033407b8f6100be11f41568e69058e03b40758f5b1e7214fc7af844d007a03d47ae84151ed21c2c63a88c51186424445888090e3e11bc341852b084503d60758f3901da3d6c03e80ef1eca033417b81ed146243dc403870b01ea3da229fc40b058f0ab47348e1b07ea034c1568e6901de3d942268f5f017a02ec07b8f6103363ce47b88986833739a470d803101de3d9423e80cd04261b1c163880b1076211c45988c507ee3d7c0cd84b11ea6111422484c79e465a447b1419b81de3d942d18cfb0a5611bc2248f630a863c8c0db81e9033511be06680b9275e02244fb84c687ef07148e142ad81a6038c0728e1b1e720b1c86d80ef1eca034c07b8f6101c6039479c82c702a63d7c0738f5b08fa033405e87fb10062014457887511960ab425a85a308123da4a108f5d06fe1ea43e18f6b0d061b52156c0d301ee038c07282c702a63d7c0738f5b01de1a547b2415381ca3ce40738f5b01c6386c0778f651ec211f402f80cd017a02ec01b81531d6601b430687fb100a1ffc44c88cb055a1c0c3848f6b232a1bec7ae868103da5e5c86e8f590d2e3d8a156c0ef1eca039479c80e71eb611f402f80cd1b2652ec25a8f630b4618ac791807f03d228c410e8d171eba3dac1568f58858f3ce48688e1a81ef0ffc07b8e6902a7038c07382be81ef364c05e80d307fe3da41f98f5f01de3d94066844d01ee3d6c07880ed1e72386c163824f1ed6054cb3595411ec61ef4a5d87030b91093e24090ea82a73d7c0778f65089a02147b480d3019a02e46c991e1049e3d8c237847b0962168c97a8cfb1fee1ba42958541002e3c8c6389367179624e40a98ef8858f3ce446288c30ffe20248bb91b2849f14fc8ff96d3146633ea07bc0d307e63d7c0778f65089a02146c980bd07fe3da418e870b0802386c07b83f70b6e3f84b9984811ec63dacb35853f23c1034e0778f65017a02e405d8f6708fe093c2d28f3901d63c540788e1b1cd23d6c0698f61058e0ffc1fbc0ef1eca03347b490890e164b1a163c24f01a63d8405c80bb017a03bc7b28f670b4a3ce478a91c91cd1034e05c80bb017a03bc7b28f670b4a3ce478a8e6901d6386c01880f11eb60b1c7b183f70952034c7b5840d85f2590a1fbc0b9017602f40778f650b4a3ce478a8e6901d6386c1face81124d0b1e0778f650b4a3ce405c80bb017a3c5473480eb1c3611fc1c984491626202c4039091113226ac2b4841e849f3d9c1278f6107ea39a42068f3901d60b1c8ee8f62858f03ac70d803107ee03bc7b2847f26fe034e0788f5b01d6386c03e805f01de3d9423f80cd017a02e4222844d13463d7c7ac839705e610f434080d310ce425443587ff218a4dbc8da81f51df205a4afb8f2281a70bcc02f82c7255a09047a891792416034c0fa81f91e46042c77c440d80fa017c0778f6508fe03340f78623064a009484988c10d8e12c470d844d01da3d7c7ad870b081a3da2311c3f701de3d9423f88ef1c3603b47ad82f705e63d747ac8623118622c44048abf1ec60e4c2248af124652afe0778f65019a268c1b291f10119268e222844d206a0e5c7af462381de3d940668d93096212d489c844508921c0c7b486231ec523be06680310d8e202c366c1c5010d1b1e03482130172268a1fbc05f01de3d9423f80cd1ed60fdc7ad80f101da3ce470d86c71ec60e4c22484b119e223144618abf11621b32363cf6b07ee3d6c0768e1b01e23ce402f80ef1eca02e447786c720a623144d1c7ff13451b1e1fb8f5b01e23ce40f780ed1c3603bc7b2847f019a02f436186c71fb63d7c55f88c511da12c42c184450a564dd255fc0b921221ffc88491b51df205a48c148ef9e7201f40778f65017200943fd919e87ef01f402f80ef1eca11fc06682f90e122da419288c511823ce43ff88fd220a03ac0fc8f231c363be48da81692bf10fd61278f6100be3d9c0778f6501ce03947ad8f3907ea3d8c04183f71ed60be4384832487ef3d8c0718e1b01de3d947b388ef07ee3d7a477c47f006e56ba1fbcf630106039479c80e71eb6017c0778f6507ee3d6417983250d2b1c2c2048f6887ef3d8c0728f3901ce3d6c0718e1b01de3d941fb92088c4b) (ReplayFast.packedGroup 6 0x126c89e447782060cf21fac0d514ea02221dcc0d3130e3d7a069ce6901a60fd470d40e39142038a1adc2a11df1034e20a8f6901a639a41528f51089a0d6c44f93e10716129a1adc44d007a0354405808a8337120423f8f6b213a3d9a069cf691cd211341d480d5012a3ce40b480771eb61c2c0698f2303fa066c25988c31012446c8c9419b894a025479c8169090211f423d847f1ed63d847b18f67073a44dcabb893f0d1e11da069c70b089a035404a8f3902d201dc0698281284a12dc2598f631ed6168c23c847f050a3d9c7ae86d30bb60c4c0d9883f1eb1034e226803d01aa230c404808a812b05a40698e1b012a3be40b58eb70802102c02284111ec23d7c7b2838b08fa105406f8f6906b63c8c07f819b1cd206dc226848723260b1c49c83b90b4a20448138f5b11960a020cdc0951df205a40b58eb701a6386c022840b1ebe10447b284011ec20e2c06f835b1e4603fc03f841508fa07ac02d83b103360ee604a8ef902d205ac75b80d31c3601142058f5f08223d942008f610716037c1ad8f2301fe10547b4847d03d60a947a893e11136227c41b88c50962086c0cb43b19ed2066c15282d707723d447ac83af07620914426419b83363da21dcc2a505ae3d447ac80410bf209141dc446f9ed23d6c38584b3118620e40cb435b820a04fc0a281b3039e13c473482c7889a2eba04ac1692bf20252113c4111ec902560698e1b02d20254b41814788023d8402f84111eca11f406f84151ed2102c7af8f231d6e03f40da81e91ece16942438e69028e592c7ae419b9eb60ae4385901f05e60b6c7ac414780fe3f648308f5b01ef0b5c7ac40f590724562077c38b2e3a0f82071c8052111034e034821302e23adc666809582d25942046c2f705ae3d6a03bc0b901ee023473480e30336023473480e31c36039c7ad80771ece03dc79c80ef1eca033406980951eb1034e02c81ef08fe345c3ff90da812b023473480e31c3601640738f5b00ee3d9c07b8f3903de03bc7b285a508fe034c3ad87570eba03346c9920f06c23c8c7ae807f20ad023603b8f6701ee3ce40778f650b4a11fc06681470962230c404808d044e3adc07b8f39012a02e40d981b701e9051e0778f65089a051c7af422781de3d9403b8f6701ee3ce42d2847f019a00e40e084871ebe051cac18088828f02540778f65017a111422493751ec503de07b880b017202ec05e8f151cd203ac70d8031012a03bc7b280cd23362c4c0458f5f1ec611149ba40f781ee3adc05c80bb017a3c5473480eb1c36034c3ff91b502da11bc77c40f7812a01dc7b389511e4607d406980b9017602f478a8e6900fa03ac70d803101e23d6c0778f6500ee3d9c23f868b05ee0bcc7ae83611eb10256295809501ee3c8c1138e69036e06ec79c8eb701d603c40a3804f056d051e069852b012a03dc79182271cd206ec75b810700ee22440a3422780ee034c29580f711223c8c04a81b301ca3ce40da8eb7020e5caa07bc0ef1eca01dc7b3847f01a602e41b18f5d06ce07ec7ac80f71cd2038c07380e51c363d6c79c90e70b4a2124284819b82d2469a07bc0d3012a06cc1b38f5901020d8c7ae915500ee3d9c0fd80ef1eca03340cd8e1b01d63ce42d280f70382089c75b8169008a31fa0cdc0ef1eca01dc7b3847f00620d6a04ac0ef1eca01dc7b380d3019a0254734807d03363ce407580f11c363d6c02c8031058e11bc77c85412d263c8c29f80871eba4ad44034541a41620ea29fc36301a511be08682a0858f01dc7b381f503f246ea0cdc0951cd203bc7b280771ece11fc06980cd042616940f7819b1eba44b477c84871ebe11bc2c088ed11e6209c425963104463adc1638ccc88df01dc7b3850d08dd121e22695832325066e03b8f6701de3d9404a8e6901ee1f8a088c10d02c103de03b8f6703de03bc7b285a500fa11fc0668843109623ac465858320a612c43d487ab0e0611247b5961f1ec61a5c8aa91bf11fa017c7b0409581de3d9403b8f6708fe034c06680e301ce039470d8f5b1e7201642d28095225a3d7417b87e310860ad488289c51e461494afc409581de3d9403b8f6701ca3ce42d280e3019a3be46668b29108e1ffc211407781a614fc79c862303363d7c03b8e1b0a8200dc03580f71cd214fc79c81111e4606d475b804901a6041c04a892b2e5504460cd8f5f01de14fc03b85411c363cec3fd8899012a034c7b280b9022206c4a0f848681ef066c7af80ef0a7e01dc2a08e1b1e761fec44c80951e72034c7b280b9036e03dc7918f63022206c4191c52b27c501de04a853f1e72034c0718e6900ee070475b8045031631fa03bc0ef1eca038c734819b1ebe464c4068849012a034c29f8f390c461d6c3ab80cd0172364c03b8ad504421ca477c8151158d02560cd8f5f0a7e3ce40778f6503660254791832301da038c7ad8e69263a00f42269193206e204446594251ed61c8c7ae82f7135a41bc23e84a788023d82191c1b303363d7c069853f1e72188c70d8541044b00dc0354153833203fc77c40958366066c7af80d30a7e3ce4311875b0eae1d740778f65019a364c1128e1b0a82016479d91c30ffe39a40738153012a3d6c907936b1eb23d8c23d8d16844b06cc0cd8f5f01a614fc79c86230eb61d5c0778f65019a02e46c980ed01c63d6c734803d089a464c406880f1022212443a88cb284a))) (q (ReplayFast.packedGroup 6 0x1dc222844d0ab239a2112c095046e3d7c0348f390366470c73481cf1e4607a411242379e72089c11b84771df108de1f98f610816386c20480df01a602545ae850d0a523d9c7fb90d30b2e14ac0f581b3107a5a4c0d48f22844f034c0a140519eca034c04a8077044e3d7c028840b07e6386c7b082371fae05047ef8f6701f23be42868471277508de7b28e1b01b63d8404a81b303aa07247348f23006246d43fd87fd106e202404492d3088a3d8c19e847701f23be40f88abd03325a3c7b3422781a6089c70d8401082a3d847b4838b08fa050c0d981d51cd200f4226919307ea0ed4405871f113e3cfa113c239012a06cc0ea91c31cd1089604a82251c35075e1c9900d2d0a27dc21082f10d8614ac3408f6b27ee5a720a9ca6514da192c53340d381a63d9427880951b26141427f85031ebe147c28e8153088a089c70d8401082a3d847b48e35076a1c7c341838903ae1c6415c41d789e2034c7b284ff0a0a3d7c0a98445044e386c20084151ed23d8428f83b50e3e1a0c04a851d1c6a0e248a3849b0d5a183486195430fa2075c8c78236876b0e2c4529091113a23149f08f51054a3d6c070870b18e90e261718a9d153d0b8e32589d2844f02546c980db006e5ba43fe8805113a232c2ea83b507763d841c4838d07fe3d8c7b4966b049e17e47b58f5123c618cc7b7415382a6025428f8a5082a714147af80d31eca13c404a851f0a3a054c7b0838b05c629b43b6878b128621ec1fe8e1b006e089cb7443fd812a147428f8a6d0a0a3d7c08b84151ed2005c51d906d149638cc53242e38a0a3d7c0a98f61071611f402f851f00ee113473489450ab23ce40d981cf1e4601fc0f482e31c3610541d880ff2ca23be2171c1e901be0254b7487fb100220dc42482230b4a3d9c9c592c91df1054e28e851f0a0a3d7c278809500ee10041ff8e1b1ed2036c01b96e90ff61ff44028837113a232c171844d088e39a47b189450ab2170479c81b3039e04dc2958f23112243240f4815285c7025453683bb049e005c325864f1ed6299c36b8a6a844f3a9c3fe40ef9ec20ff470d40d38a0a3d7c1138f63071a034c2788095082213fc281851f081e147470d8f6915963d44077846f20da0b8a237cf63012a364c00b8a6d1552112c20d8e69152241cc2c9902485c73da47b18965213e31ec15f844b05c239a2077c1d701de41ca113c5051ebe034c278809500ee364c24784d70822140c28f840f07f2147470d90591ed23d841c58acb1ea2089c7ea9439278205e4639823789fe01dc6c98e0d1df214347b3837f0f0606ac7b74227882202540698077091e103c7b484d70a3a147c20c8227002e2a54554823715622a1c28e84a50ae637cc90986b72882317a11bc7d11ca21c72113c3a50872075ca56896e83af02542cb8a7d1ecd03be96f95fc81a7111406980ef1e7105e65418b37150d03be27884110a0a386c7af80d7006e02541fc806d1ec21ff444e85d481a711142788095078e3d7c82a8ef90822103c1fc8e1b1ed23d8401b85d5113622844518abd100a5cc47b380731ed642747ad4095844e39a40bc8e1b01a63d9404a8f3902d201dc2e281d7046e3f5c0ff8f671df20fe42018f611f9e3d7c28680ee83af06cc04a8f3901a63d942e282271cd205e470d8031019e364c17181d708063d7c777840f07f242247b482bf1ec21fec3fe838b1146202495580891ed611143fa42e3812a3ce40bc8e1b1d6e05b477c80d3214a3d92113c0d31eca025479c822703aa3adc0bc8e1b02da429477c422781a63d9404a8f3902d201dc40c81791c3601640698f6520963d7c04a8f3902d2079c0fe8203040207fc7918f671eba3be403f816d1d6e479c4a28f5b088a117406c82f71ec60e34242881515e105e611380d382f2025479c816900ee0b8c11a817901a605a423791fb0a46146471b914302863ada237c0951e7207fc77c817902d2386c0b68eb705cb14640a142e382f2025479c8169047105e606980951e7205a403b81d51d6e11bc70d816d1df207fc11e80d3012a3ce42378e1b01b6072c79181d902f23d8423e805f1b2616dc2e38f670f4e07d417282e30c4a3d6c16f87ff1a2e3d62237c0d3012a3ce40ec81791ec211f46c9846f1df2102c20a8f5f1ed216042d185b70b8e3d9c3d3850d21864244462913905c63d6a2c0c16902f23d8406980951e7207542378ef908163d7c0e58f2303b206cc6458f670a1a430c284d627114911be04a8f3901a6075475b81cb1e4603f403f81d9036605e47b0847d00be364c83f840b082a16dc2e38f5f1ece1e9c1c581f507620b8c7ad80e108dd05e620080d3012a3ce42848eb702f2034c04a8f390a123adc0ea8e1b07e63d7c01b80db00b205a403b8ef91fae0ffc7b38f6908fe07e411a81fd04023c8c7ae807f0b023d6c17b95948b030b5c29fd1552fa514260b480951e72386c0b6921f1df10ee678d82be81a7034c7af84091cd2025479c853f03fa3c8c2c085091df2034c7af8e1b02da3adc28280ff04023d741dc819b00b603540b4814303664184a568f588b03034c2a0c40b1ebd14fe0698f5f0772142477c8e69012a3ce40b480771b26102c70d816d1d6e014429f823519aa20a40d985b71e463d9c07f814f1ec60e5c7d1453f86160e1c11a8cd510520cf4b92810705b20dba284c0951e7205a490f44b7861a) (q (ReplayFast.packedGroup 6 0x1f4c7b582d70cbe126c86542599f520dba07ac49d073a110c2e080211d6e01dc8e58259044a082410188451e4603d479c42598bca032c2cc85a11d423c748f7412f80423adc0ff820504b23ce201cc2f90e0e3c12009c0131c3602544a3401388163d947af91931016208404a91c31c36008475b8039002613cc163812f094e464c405889f2122201c226807d00be0e3c1c590c30e3e0edc3ee877704be192419c9096858f008475b80fb01fa3be49c38f228027464c405882101aa00e4163801302610e3e23e844d07e90e067918e1b012a46d43fe880900423adc0dd8b6286471f54332933a85c3076c1918f6100423adc04a80d707021fec40088a310920b840d981c11cd226342a18f67157a46e2170c48f012a01dc2018f5f071e135c2078f692e623dac3928a4105c10e3e04a85a30b66088c0f78f66870300848c68eb68647104470d80d700423adc0198f23012a01b43ff80211d6e20ec8ac42e19eb6088606e8220855b14340c295f91df106162868184844b008475b8095041a080c1048ef91e723c8c0da8b2882f75ba4874902082831274b3595770a860ffc84f85a08043009428c802100a314940a14021804a168c04a81b3004239a40ea81cf1e723c8c03f81e902823d7c0bd8f6501be088c42387ff2dd2386c20080511ec2105477c805f071611f407f83ba82f705047af80211cd2075479c81cf1e4607a401281b30b4602542088e1b006e035c9d44141804239a40ea8f39039e3c8c0f481b3004a05041f8817b080e386a0bdc5a3012a035c111884710921ffc0bd90d51ea105ee6c982e105b616c47ad8f591f9e439a0a0c0211cd2075479c81cf1e4607a40d980250b4602547b280df0446211c3ff840b084503be2228461055a12c2010c0250366168c0778f5f0282386c1128f3906463d940678095236a05ec4008f6710920082191c0ef08063d7a112c14103660724791822520aa3be2112c18b1c3602543fd91b4831720dc96441418a8203be07780d5019e076c7b240ef836600942d181411df203bc20884011eca3d8423e848681df06cc2d180951c36470c7b285c51e7203bc5944141804a06cc2d18095020605f48648f6700a2386c8e18f650b8a3ce40f790a081df211c069c7ff2369014628c8050804b0254012818b1ebe050406981b301de111422e8e69007a06de0db81db8822386a0dbd1b5019e4702077c0250282123c03b84d701de39a406981b3012a10444a38e1a81df1c0c06980250282123c0c58f5f1b26076c0ea81cf08d63ce439387a7236e3c8c0f48f690e423d6c03f8f6b01ba0be420987eb01dd034e0a0802500ee034c22e855881a7034c0db8e1b00f6050a0dbc025036e39a404a8141091e01dc33e84d7088a4c520dbce6900d200940a0848f01a601dc11281051e460afc0a181b7065e135a0dbc095236a1ff440480cf03163d7c01e8445011206dc0c48f38844b034c9f98b048283062c7af802501a63d8c112810300a2386c207817d1ed20e040a08049009e0c8c734438183163d7c069822500a2386c01b8f63012a06cc1c08e69236a033c22591c087030894081817d01a654ea112c025081e3be41128f6286473d442fc8faa844b062c7af8025012a10441fc8e1b1ec2120c8c3802507f23d8424184111c36016c041818b1ebe034c2868f67092608940d982371e720624ae58ff70a5108de249805b012a01dc06b81eb21021fec41b88fd05e2032c10492c91e450896012849307f23d84241818b1ebe104470d80371ed20e340418077043a1fec45188992d0a183434191131eba089479c8a311eb647e4392868107ca135a112c1891fad087670d809500e1062e201802482f7037c04a8031236a1ff44008809109202249698f53088a131a083c0df012a2e2a028c103008a05ec0a240259eca025403b80510312062c0be8f391c363be40838f6107e60ffc7af8f692dd21fec40187ff113221d410e8f6702123c8c0128f5b0e1650847ae90431dee3daa10ec0952dd2201446588011092037c2d2847f1652421c0d982368213127431582091ec60c8c2cc4025812a5ba43fe889d0ff6208c01b8f6103d6016406f80771b2601fc07f8f4b20ce1dec084802511fa3d9c240847b1ed63d8c77b91e3073a3d741a7821d0fc20904016804f02723d4411b93e0843b0e3c1c8916482130254b748801109200dc0f5807705e204247ae90510b4a3d9c24e92d482134554b4681b70211041e02881891e7205f477c81eb0316386c02c8f6501be025423e8b5d0a1a3d9c0838409044a3c8c03f8227212608747ad83811cd206dc4a3421d80ee087417b8f6b1dee3d721c0c0510316041c2048ee4844f386c04a9132844b3da470d8059012a18ac1048f63226611f403b88c5201a0bc406584a11ed6093c86082f908923d647ad810985ae39a2083c05102fa3be40c48f391eca062c70d8b5d0a1a3d9c23e83db01be025403b8f5f082e00dcb74838b1d66191c3fd87fd0ffe208c1fb8e69020e3c8c0e784bf0c56454c2ac410796ba142c28781eb00b2037c03f80ff20ce1f8419d85d7126e2424443912706a901467b280d3012a014479c82251c36100420a8f61028659bc0d981070212040c77c82271ece14a47fb83810b2d0eee06f80951652121c4258e6911960ec4258422781be169455e8843165108961128226846f) (ReplayFast.packedGroup 6 0x4a07ac10701ee008475b81071ebe00fc0218f6301ea3d841c98483012a168c2d985230a4a3d9406f844702f612c470d88c5082a424444f8f690e3e0edc30685f105c613240a9410780863d8c07a8f610726120c02f80211d6e025403b8403081610247b28e1b1ed2037c019806d044e1fec41d88a307c61a0c77b8f5d03da5e5c7ac91ed04120ce207bc0431ec603d47b0848300be020c0108eb7012a01dc7af80f7092610442078e1b1ed2035c75990810d061fec52088fd05e2032c104820d1e463be40da823681ef3d7c0218f6301ea3d841c98483012a3d9406f844701ee105470d96e91d661fec40287ff0c1a228c44c88cb27c6108463a852b0e061ae42cb8f6b0f7a1edc2508d7103ad03de7af80431ec63d9422380df1ec23da407b8f230412041c63a88c511864244458871f27c61a0c295952e820f01dc38587051eb64b147b540f780863d8c7b2844701be008475b848300be025403b80fd036a004c73481070502093c7ad8f6b1dee3d7483080f6820f06d40f488c71092411a07ac0431ec6008475b809507e63d7c1fc8f650802386c0bd96e90b461fec41b889902120ce2046d2e10b2d010e0108eb700863ce40468e690382004c1fc808d1cd2010c79c80211d6e070400981311ebe00fc04a82e1088a06da046c19b08ba3d940218f3901ea3d9c2d2847f011a3d8406f8445096210040838e1a81eb02347b080431e72066c22e8f6501be008475b814108020ffcb358f231c362c9c2958c7d01ea168c84f8596828308240a0408d80863ce40cd845d1eca037c0108eb700be11f41638f2300fe07a404680b5107a4562046c1bb044a01dc17880cb041e3d740469154858f06ec0cd846508c6364c3d385b50c5506ee0cd845d1eca04c47af847d00863ce406f844500423adc04a8f67037607bc2d28223096206d446281071e46424470d82ad218508960cd845d1eca11f40218f3901be11140108eb7012a12642148f67037607bc2d28223096206cc0da88c11e462af491b8ef88337010c79c81311ebe008475b809500ee066c7b280df044a031c23c84970932126c7b08f6703763dac0f785a5044606cc0da91fb01423c8c70d801b2dd23acc08381b10ff6414c29588eb0d82160a112c2c700863ce40108eb7044a3d842e0936b0a5610047918b271c35089616380430042364c1128e1b23f60d6c2da85af03be25842a1952486b7089470d91fb0366066c7b2847d00be0b1c0218f3901be008475b862b1e46077c03f80fd03d2155c2cc843f041e3d748308f590d2e0b5c7b58f5b060a1c24838422583363d940988f5f058e010c79c80211d6e0254b7487fb106e08942d1862b067345647914225812a066c7b281311ebe5ba4400884908fa017c16380431e72037c0108eb700ee089406582f106723c8c2a191370b4210fc1d28e4c867301fc0f481b520b90b1e0218f3903363d9406f80211d6e02547b381ef0b4a4f240ddc1311ebe025442387ff2dd2386c2538843012a04c47af88470ffe5ba470d90911ece010c79c802121860ab40c28abd028f051c77c419b80863ce41fc82e08087008475b81311ebe00fc03b8d93037639a4021848f08ba17141fc84d71ec210442078f690336031419c8f6b058e5cc219cc45d091e1c8438b86dd1d364ac421e42c79c360254b79419b8086123c1fc8f6102623d7c0108eb7012a01dc3698ebb227a3d9c7e78f231df2143407e83392775010e0988f5f012a01dc7b280431c36016406d96e90ff620dc10e82c71ec2125c1ce819b01961b4c8e881e704023d9c7918f5d08fe441418291551ed61a5c8d8430f8a56110a0cdc0951eca010c1638f61092e0ffc1878ef902623d7c70d96e90ffe03147b28e1b01b6016403b83b91eba07dc15f819b1eee5e5c7ac42c7858e3be4187c183243d0b1e23e821d012a04c47af80431c365ba43fd88230ffe036c02c807727763d9c2db862b0da63c8c178807f03e2424a10ec0211d6e03e407d835a808704c47af8077080210547b08f69071611f402183b5058e0f8c341849b050a08747ae8823061e3d6c38582f71c390c3e04a8077096e427477c93bb1ecd08761c580211d6e00fc44d88c127c20edc7a88649054a31d40708f5a8087063c0dd8e69008610047b0847d02623d7c1c5805f082a008475b84451eea3c8c03f80fd076207d40f88f672d063be20ddc0211d6e087479181bb002610441c0421d82623d7c0108eb7012a042c77c80fb061e3d9c10e83f91ec23f3c1c7421d82163be41878f6703f2008475b80fb00b601f40988f5f007e025403b8f6501aa0e4423f8f61092e474420082f1126208721c8c47d071f4eec2868339905a22b48d1413180423adc04a81311cd20fcc7b084031eca004c06a81c103763ce4791840b1c3641a43fd810b1df22af41878f668217042c1504131872e008475b809500ee118402680a10366102c70d803308063d9406d806d0ffa207c19c83d909e2147c09880fb01fa47cc77c433988124fe4011838f067210242018f6508160fcc7b08e1b01b6089c491847d1ed2013403b84610142126424d8f6728263dac341863f16f61c1432186810d9d0e3e03b8461009a02841cb90b308790ce620484031eca102c1f98f611c36036c11388c508fa3da4026807708c202841cb8d930b4615749ee96c3096a44e470f87051eb6)))) (q (q (ReplayFast.packedGroup 6 0x147452f8131001e147c52e413183ea04c428f8a570c961e3c52c41f583ea147c05f817914ad07d628f80bf05960bec3c7878d128228e40fa8a4914a2296491d8a5283eb15848b141c5803620ca031c51f00c505e62ef8a26821f0dcc51c400f8a3e003c031c51914a9003e28e851f017e018c0078057021e250c4808a57283a2962007c51d00c6147c12e8bed001e043e3c68fb902f1003e12e8bed0a3e295c12e851f017e003c32789490fe64f6430d831d22162932007c00f0a3e2982031c0bf00c61db4087878712921fcc2f2800f0e06146428e851f022a48d435b87db0e1a26d4537411592fe02fa087c0bf001e147c327813112fe2a82031c0bf001e147c4bf8a88801f147c3d48769021e07143c389411f76003c08a80631586547453492711545018e1e6851f14c62a142af86b124e2018c5414115801e0f343b481c50f0e25047dd87a9021e147c836865d03ea177c923951d0d6e299c4ab8115151d07d63d485190a3e298c541874314fa51a2007c00f0f52043c28f82cb1499003e3b481c50f0e25047dd894311c61ea4087851f14ca2a049238ac32a3a1adc54d8a99001e1d0c20c8b2c838b1ea408787690a3e005c326864f0262299454c86a70e861794546878b159a137c540410f8ed2146428f84a9021e07143278cd11501071625487690f0e516c4a189491296159c53e857311721fcc47d907312e225b4b93841908a2071409d410f8952541c28f83cd198a516c0878573150a2a0c32e906c83b74d4c27383530216594a0ebc55b1fb9071e286918682fb2e848838736812f031c05c80c504064744bd7409182fa11da00dc01b0d5a15540e387a70e9e56d40488b95012d071e3cd801b0aaa076c0488b95013e025e05f94ae8037071c35685550a8610a400d809703ea1e9a04bc751065e57fc1b5836f1e3a025c26681d683eb0cbc00d842d0d5a29141779657013a0b34016401b838e10b4214802700360d0488a95ff1e3250ec3e887d906fd071e0e385552886151c3a784ed03b6027477141db8aaa2b4435693b308e6457c25e41d78d5a0bac177950b059a45e20e3c091029106ee0d486bb161a56b41618419036f26ec1b7419b85923eca0c7c6bb0ac61ad4310418b8ae637e20c2c6eb132d05fe9a1938e82f728d49cf415397f619245f541478bbe0dec1358273213610e4016414189ba2b32098c3cd198904be35b8c96822b1db41e98cc51ffa2e1425284192009043e35d93308217012408281cf027d042619787d12875041e26e81c681eb2e645d340ef81320baa06fc55b171d034e9788f19250102562ab916280ef57e4b41952d0a9101b62ad855d1cb90196781804d8b1625dc18c93f480871dac89d402181760c34b7f401380423adc0328e1b006601340098f3900863d8c041809500ee0fe41ff83f31eca3da47af80db2dd205ec223838d21fa1fec40285f91132232c7a893e30502093c2958f5b1ed60b547f9849f050a3d9c7ae856f0a7d0196200804d80ca004c79c804d004201dc1508183021e043408a406580263ce402681ff00863d8c0108eb7012a06cc0328e1b0066060c10e810b1e4601b42db85c51ece3d940fa852d01b62822036c0131e7201dc11e406580263ce402681ff02fe0592026cf6100263ce403b8ef900ca01342868f670406063c841404d809a3be40218f631ec201b44d540a789421f0caf4406d80423adc07d80431ec60e4c241809500ee229445488b11fde10849dd8f4b2dd63d9c7918f5d1dee0d949a340659df23d840218f6300423adc04a8e1b006601b403289aa80db03bc70d804d1df23d842868f6700263ce42db820300423adc01980431ec63d841c98483012a029c7b280db00da1fec40288a31132232cb4289f70842037c25940a79ec2004c79c80431ec602547f180a70a56119c4fb8e6901a622ca077c0211d6e386c019804d1df203ec0218f631ec2120c0098f39012a3d7c1c78f670b6e03bc7b28fe30a5627dc8d588b281df004c79c820300863d8c24180952dd2036c3fd88051d66226446590dd27c652ec06fc6b90a5654bc7b540a780263ce42db82031ec2010c7b1807709263f8cafe84d7081e14ac7b489f7116642dc84886832d0901360108eb71df203ec0218f631ec2120c0098f39012a01dc6c98445009a3d940538f5f089639a4208838f1ece080c24985bb1dfa135c7f095fd204a2cf201fc03f2346019645488ad1fde201403295f0814f3be402684031ec9013622280431ec6004c79c8449088e39a47af804d1f4e3dd40d98f23014e036c34a40a780423adc04a840b1c3600cc036818b0ff5004e07a80a71eca16940218f63012a037c7b080131ebe05ec2008e1a81bf037c0098f5e81bf010c7b1839301ea029c7b285a501be121404a844702f612c470d88c5020e42441a64013814e004c73480f51eca169406f81ef012a01dc2058227108e23140778222814f03d40f780431ec6008475b809508063d7c01f80a708220fe470d8f6101ae01b43ff900c814f029c0ed410781ea159c01082ad0a1a06140a340a7814e008475b84031ebe00fc0218f6301ea121404a806d0ff60fe47b08eb3157a3be4207810702123da47ad81550d0504260218f63040a3d3c097410780ee0bdc17c8f5d22ba3daa077c1b301de443207ac0f51ecd03dea108a3110d9004e0108eb70382) (q (ReplayFast.packedGroup 6 0x26e44de897f1c5e30b461885cf0c964d84855940b11921fb41d983ab04be15ac36184e520bd104eb93927d186238fc61a400f86da0dbc1ba83352036003a203c19508323eda1fec64f16a1096662d8b6d0352381412c43f78d821f7a1f2ccb51c2d0f4e86382ee879b52bc1ddc14d25650b3e01586a90bda0b3c1da43b9805a3ea4b6843b79ee207821dac69d15ea1a821d8cd4d0f4d0e96ad08b67199d0e7ea96810d0ebd0e4e3b0877d073d0e461d4954c871f0174b4342879e36464208cc119050d0e265c881310a5e330a143cc570243317c3248c68823304641ad80f5024e0e0408b812502420a1c2c2864f17cd0a1e96882870d12193465c4287a5a20a1c3268c50850f4b4407a833706b604945c18cff06be487c28c8ced0f1632ac4a08cdd110a0d4c1ac83f30c263c22092c2870c9e04942c24287850e2f9c0a88cb8850f192c3268be7024b05443444121822e0d6c07a81270702048431e838902323a54773411986b603d40938381024a0464090811702d605c428c82870c7a084c1c48b8306b60e3c1a983910c9619345f38ced0d1233743c5956d2a2d0e461c4856106b6274474a8e911e0e01d420084111fd23c24785824100be0e2c23e917a871f084c2058e951d210e262b08ba2850f084c28c83890ac22e8c109856106b60a1c1a9840b06be3a42143cc5f071e07d403a840b080210447f483910c8e0a64143829d0df23c047858ef50e16341a1c8c59709563c5c3098efa871f07d42cb84ab1c1d0e2658f8b18870329dc64a8c9c86b70e245528a99069b193c62f43398fa616446488b80865342dc06587c706161cda186d1a51fcd0bee0e4814285e7293c1d78b7085e31f54357867b280d0b963bf90bc85c74a0c0a485572a4906de0d481b685c306944cc8c79131e1a9c87a83990d3909ae13581cb242d0b1ea46843c811b10c4046925c855b137c2bd8fff296e256448088e30afe17ea140c8d516d5047636b811c84e71dbca7e426b83fa09aa0e2c1c526b5093e0b69640844307b411042158cde0852086c10d02c508d60f8969284671a8c5f7422797062fc2112c02709f9047e133811e842b260c2a741a783a64532026c26f0099068e2e993288313233c4718106828f2e344bd411d8efe1f5456286a30cc2491205dd39d03522cec16f836c80ef1abc323938526110196194915e80a3051c4c2404d8cda1f541978214808b1b0432692a2803b162c3e9801d12c602fc29194af008a00743c08b1b00ca264a022c5510b165aac00e811d00a20cf403b80bb111604fc0a180450eca139c0268d02817701dc2c587d3003a258c3c087b9009a1d3c3ae84c31ff501de02885510b1641cc2a581a9028501462a8858b2d56007408e86f50fa62c2c58d81890a365884028854b040e0d94065815501d206a49f982e680a300740c496210b161f4c4b18781009a1d3c3ae845b1ff5013600e811d0dea162c3e9896316161b1410384bb2b4a089a00ec5230a4a089402680bb2c42162c2a8835f00a20c5cb1c828d003a009c1198519099e1344201841107f224cc03b8e91049e05840d181de80a302ecb10840f06be004c11280bb2c420144026858b0aa208d40628519099e100c20883f90df601dc8368e91034e081c12781df02c1093e7678ecd1bee3b1c7648ea907122ab20d3c211034605847678e971d9a3b240d38ec4846b089405d962102aa0d7c05d86352c4108962c587d30f960e0c2c587d30f9625dc3aa86c501760894b1042338176103cb1040518b161544247849516410136026851900a1089ea1c871d0a3629e2026d223009905ee20782be809b02ecb10804d02f62654268417b81765884026858b0fa61f240bd8225840e13420bdc74f017658844bb8495009a162c2a8854b02f621fc347972482f7162c4ce8e090ae102ee2c587d30aa202ec0bd823103921b142a58755009a32ec032417b8176062417240bb8a4602ec0bd8225040202ec3728319216e089c9608f1b01d6191c5eb417b933a162c2a8817b12ed089e100899d017e162c2a886e509aa4b041af8d19146a353438d8ece844b02ec4ce858b0aa24fd40bdc7550292151a05dc0bb02f6162c9fa87550d8a07f429281a9046905ee05d858b27ea1d5436292a70fa61f2c2a88547271259ac5108225044e0334119823101e603ac072835f0a3205840058ecb1d7a3b046fb8e971d9a3b2403e847f05e607e4286881682c328d40a68a2c8177089c2c585510402093c05d80bd019a08cc11880f301d60394a2181610a46162c3e985510b4614ac1af828112ee1d543a985470d8a59ac1b28e0b247a48d435a80bf283605ec51a807d1d963af47608e971d9a3b24768848104e50a068a686fa84e70bcc0fc8988849f08042c5824f05020a12127c201070625dc3aa86c501961494127422781e2089c1008f1b055a25dc9118272855b08042c582818936505c139c5250469089e078858b0fa615449fa87cb0eaa0c342a3849b044d09ae0e58604849f06a490b42378fd22ad2113c58b23a20a1438086c4844b1f4c2a88e1e84471aec6f940c181822ec20fac51d188207d428e800f044630cc4fd822483eb07d400785190a3a147c11189dd18d230cc26f856919ce30442548e9d178d08966199517178d088e28e8519189908766708dfa83eb2ddc28e94ae8263549ca8b400f8a3e) (ReplayFast.packedGroup 6 0x4f4446988d7117a20d4229844f01aa06fc042819518d252bc4928c4d0a4a157452f81e103c6084c08b817702e600c48a292c88313176473c40ad8952088a055c1891dd623dc92440a39082380462f40838f0633842fe82108103186c57e405180a22a4a03fc5390291000e4c58003017e01fc4e590b306e6260203fc003133e1dbc05f808113b601fc041814d0c9e1e244a188e3012a270429b84df137902064128081017e000a040c0030102003c4e54081810242cc4c0400393160dcc001898081030dcc4c5407d92d61f4436d971e8007277c17e80028047049c60c40038146000c0118f9f015601f47e680ac80fb02ac2b1807f00fa020406381a11cae49ec0f182d10452110c28e868c815b000c05180231f3e557c055856300fe01f404080ad1cae397c93d81e305a20b244c88c7d1cc2396c1c390551cb239543d5850d141502b601187612e3e000c03e8081015a0d943ca8e6c815b388c01180ad05920c9c1e840ad834a3ecc01140ab810601f40408e71160e0b240d0914a8047149c05180030ec202ac011877d291a525477682d1048e0d8c83540238156008c051800300fa02040e88259015a0a2473a81e5087e56ac8a641e5800601f40058081091e573473981e51cc616942b08c1912e6049c5a4428986ca0b440ee95cd087d096600180a3015607442e0807d0046002c3b0824716f610fc1cc849b2b9a27940ee825906ce3ccc3bf89d11f620d6453e8a8b024e2dca12cc07d010239dc73a87ab1cdd091e8a682d12c6e41ac24d824683a301fc03e80812a4a4f7c1688e568157000c03e80230146020c0408e71160e0d940d08e83287e02acae681e51cce27940e890cd1d150746041807d0f563a3424a8e890b4a2712055c00300fa020c58381a10146167474589e5138215b44e240238156000c58381d1010601f43b08a0700461e9a055c0a3000602ac12c948d0512110415681e10ac21a32156c0a303a24a0c15689c485130b448a885eb20d5096621f914d05a241ac123c1a1224502ae03f807d01022544ae68e5705a210fa051c00300fe01f4040855703522cec04a8b0703c2395c16682c901562c5c12395cd0a3a06a4583807f010201f472b82c901562cec0d48b070aae078403f808100fa395c16682c9162e091c503868d2a12028a123cb9b027210cc7f540ab8aae06a40f086b51f3e10a45cd800d2b96028e2ab81a903c22ceca098549259e1d741778f1b06d5008e3ca8e7a801b155c0f08891040625f2001c2470f9e008c0498099013e1d84051800d000602ac03f808301020b8c14494951e4a0b6c16b82591e423cac2f8826310a221c418f42598ec2008c12387cf051209644e54289812602642ab8fd1273a22d416f859305120db212cc09901260b8c3e7809f00fe020c04094951e4a0b7c8ef825885c7498c168834106da0e1410e4259936227044db853113ad091e011809f048e1f543578e5128a2279417189b104b2272a171c7d50d5e027c03f8083010219b485982e31e4a0b6c16b90ad272d096603f808300fa09645068c1924360ebc93f4259938201fc041807d24aa239c45e8453075e26da123c09f048e096450c840713d90966011824713b6024c04c809f138a01fc040825924c61aa47db82d10eb60d0483e861d1e4e0db47258ef71e3e16947944259810609644f3873f13d1091e01189c5013e155c1238a250132020c04a88b5162e515c50f85670772484c27689d10a9a1dfc33383eb09325212123c09f012a26c44eb824713c9008e0d48023013206941d583b3931e0dea1d5c3ab0faa1f3c03f83b3142a285c50c8a0d0d764b644ff43b3813e0ab615683b2880f01fc041807d144a284c5059225245e42e2011c3ab0faa1f3c04f8023138a0ecc0d482ad93ca276c12cc08300fa489412388b711c22812011c25907561f3c9ef8099135e0eac3e7825905b6197c12e87d5013e0b3c0e781d3012602640d081a5030a008c4e88019139626c44f2808300fa173c9a883af13f227c415689f484b30eac3e787d50f3a096412fc0930132027c04a81a1034a0b449ec8185059e263c318425987561f3c3ea879d039e027c4e283b3010601f40d48b7b2be60e6412c88b7245a114c61083af14350966470891704b2097c50243b3810627ac4f689e90e7e06a44f343ab83a61d8450387a68733476c1a984e908810d667358e8f0c323a1a17eca072ba109ce0918a3884bf48ac507425980fe020c90d8faf13e1091e041807d0102496c912421785a21aa44e48fb707321a7a007c00f042e50a44a1824711c60b2c05f814d04b2025412f8c0484b3238c05f814d08aa025412f8c16848f003c10b82cb180e115460c400fa8522504442894311c6085c05f814d048e2ef428f8a5502a22d2413983751392270c1688419186e003c26f8fc2848f053405f82591286238c4a082170a3e097c5dd824714a5097e91084071f5d091e0a68785017e147c1af856104b60b4412c88d9110a085ca068681001e0544a8b8eff168e0cdc139835906ea0bf412389c92c6e21a431586b711263c34942857506f9085e05f814d042e025461342178596300c2958217182a011c9d09428842f30a45dc80bf1f6a25047dd82171c8230d210bc14d017e0b2c28f8a511852300c3b2856117723ed44a588fb281a2d142098217043e25243f983371282))) (q (ReplayFast.packedGroup 6 0x2f6c657833729ae1d2499c88cd11d20ea427b8117025627f457f405f8efa1e0462f80610106042402f8bc68213173c2e98d0480bf131c3be806119262dac46f9563123623e4472833701061e0462f87670f5201b42b48cc31f5e42e4288851314be106407f83db00be0f7408482610d6a12aa130c445098e1df43c08c5f0ece13341c08260899b01ec3b38979267112ae5b588d52ac6246c19b84450c8e19f4207840904c240bc94c91690256133458c42619942326464f94891486040412282610955020e3a984ac80c31d4c353928f00c21a9c3be8c93098e1e0462f87670ea613cc57b8cf917f6332c6838ce5066e173c2b4956316d64ce466191d311ca235446f83a914be106485c92990a261a6c0ca946702961ef437786f11c922e6c04144f380c21df457b8ca080c31df461180610efa30ca272c3370b9e1924a6b84d5a12e23341a484f680c31df43c08c5f098e324c03086a70ea64a3c3be8c5680c31ea42e7806100da0ea4083856906e6133456795c51c22106439e44cd8b9e0cdc5b58a4311aa0d2494c410797c2558c5b588e511aa13dc08396e289931d4c3aa89570f7a4972263c77d16a501860308ff489871d4c25fc67726bd12f691887bf246912de3a9875727b20b445239151224512be65592212a2e46a47fe44ad8d624a3a23ac7c909421f1a1cdc39b08e9070e10095aa814719c4256867101a6028c35995ff05fe44bc55b832f04de0b2417781c31c522f320e1c4930386412a256c75b26bd085633882ff009a2adc197826f1f625b1a051c67126be085405185e10ce24fe40ae908e884f578c5f140a381a62ce43ad85dd0ea61d640a480d30ce24fe4412876313de5504213879f0faa151c05f8dff0145109e2ee80d30eb627bc33886b32e410e263e887330f8e3bcc3e24131803607140a484272bfe166208ac5df2136180a061c56d1ffd01160618c230712308425b80450186308c1c48c2122b638f471b8c1f1802148c60c93ad182e2c5ca2640c3a2da011660d80bb184602fc08a8c25008a30741c48c210c9e2d0c0618ae51f79030e60d80bb184602fc1c48c21022a30940228c1d0c9e2edc3b7878912921fcc0618ae50e19030e05d8c2318360e246108bb7066e0454612864f0ede1e244a088850596300400789b308fe12b42928a4f0186406c60a40c386ee0de43d58433018501161c48c210c9e2edc3b7878912823eec4a487f313664a74a5b9465008a11fc07081fb06ee10ca08ac0bb1846306c1c48c210c9e2edc3b787891282003c00e8b43008e0cdc3f685cf022a307205dc4af183a148c60d80bb184a2edc5a183371832149c5278c1506e604c43f88ad30aae0dd40d49593137e0db43ae83410592493ca9f92f50da502ee333838901763082257c389184212bc25bcc250cfe02eeaa580ba895f30545db8b430712308460d89b30a4e293c25e83370d821924a8e857319ee1fc44ae8fff07be0ddc1bc87f3095e10cc3874389896e0e2460d44b7a2da01346114389904a003c61184b7183a2edc2e78c190a4e30545278b4306e60cdc5698389182e155c94144b7904a12dc32c8c1b001e308c3578952896f12dc2cd8c1e896f1a0425b80bf184512de6128c1905e2276425286b71be630521cfc77b02a2221446c901b2a36144a05dd44d0f9e1d843c2971f017504c660a8b43066e305c0988389083217342e8837b183d02eea268c2318021ea405d839f0a46306425484b6897b148c60c44b7949e2edc60a8047096715a474e40bb98461df43e78761149e30045a187a9003a155c9ce81a918322edc60a8fd1066e501405d821312161a44a9f40bb82a25c9c47c8831111223740b9901b2a2e045c1ba80bb073d02d60f682f70442212405a42338bbe19bc5018403046512c63ae8335268a141a1c7c44f278d000e001838e81ef000c07b44ab8006400a09dc0030275129e00185aa890f000c56d447780061faa15ac00305690c96001832488e3000c555446f8006417a235c00321c5116e001872a8267000c099445580064bfa228c00325ed113e00187e0816b000c05a444b8006206a221c0032089110600190708867000c82041939d22064c52f442d836a2aea214d6db18bd108e62c90e11849108659c837e882b32246388c6f252631da209c65b0f3a59d2203c20704122882073c7a900db01b461f8c4300da039c20391af1881101e33e86af188601b407380d3188230f4209851d168e309c6028c17008e30e45b793d70ba2101c61d44138a4e147461e97230dbe2d1c61d8c2714a6305c02385d3271e101e46694d71775034e355866f111e3f4c3e8885301a602e49e24359806218ba073c0e71c6e039c1ac82cb19b90d6657b80be86731a8c36c8bd91c5d039e05f896b187d01b61cf916d18860d641cf83ab17a630e4327878912862404036825d21564cac61e897f187501b6036864f0fa6149405f835f0d5223c49ec89611b8a48f4073874d081e0ce472643ab801e30e202ac09900a90e7e621835918810e66711908e86b314743e7877d0cfe54540238b47184e305c5dd8a53166a0cdc9c888cd0ace22147278a2085fb54fc0a142ad83fe4402108c17104210a260c38259a2fa0e7a123c7030c1a1b5c00b8654842307044a341e5830e57e20e8cf970c263e220dfc00f029a168c86741778926344a06acc41202a) (q (ReplayFast.packedGroup 6 0x32ec37085d9089a36ea0e0c01122f906e63b08c5f0ec612d43248c56821305a43d1879b0f4234e46bf8d451b8a251c0c681c11aa900463d1874d0e961e6c3b087a10e9e06e406480bd018e149400883ed07020fa424b849d093e2dd45118547017e1332008c109017e042408381b901921d343a5879b0f4249cc1a280108243031c05e80c90e9a1e841ee410983721494084843702410f760aa83dc886f1d343d096fc82431e6c1a2874b0f4249cc3b081c7024237ac8de8840868b031c05e84c0838f1d343a587510e9e10dc977410983721d2c3cd87a10212126c24c848f0e6253c43e28121095d04260dc876102122c7425094f118be04846f78ddf0c3212ac6cf41218ec61d840908c56821301ec0dc8525018e03243d1874d0e961d843a7854709ca105c25183a9021255e43208841038d042619787630ec2317c084876519261bdc3d4806d068a13840908fa5120e308a090c76102410d163b08c5f0ec637ac07a8af3044e4ce463483451e62315a272c74b0f361d84978815529e21f14266c8411a1a37b20dcc5250372448a0e3c2971b8506e605c80c500f605a43d1874f038e0a5c15184cd1e36471410782070a9206e41c284c689c31d8c3b08cc1197906e6107820703ce35f46b28d371ade436c07f87fb106e06e40cb44cd82d213243a895ff0ea2374469b8d9d1b1600d4121836b00e24a9c3fd8d6520ca0dc2263c7630ec2131a0e3c0b9018a1e8c3b1874b0f361d843a781c7050e3dc48e88549098e13320e3c1c7099213363a895ff1b8513263b1874b0ea21e6c3b085670f920dac0d684c79082003c37141c78172031403d8169238a083c26183f9080634ac6b08dc31b7a36ec24481c68987083c10387610eca34ac6bb8d611b8635ac6e080d721b616943fd8801169230644118abb1e9606cca388b10895b12b46b043ab8f461d8c3cd87610eca1e840a183aa80431d343a580c900410c2e3a8830b2a1912f6207840907fe36f46e08a011b7512be3b086f71a1a37ba256cd2b02de35da008c2d1002112ae14b8dc487bb41e434d43ab82c20ec21c0c93b093e2e5a19cc123175502ae2b680aa85c7246c130c4dd2b0d08ce35d891b12b64a92083c0bf0f0a041c4c183cc843b0cfc9144107817e039e16886a9020e0bb48a6832d04da039a083c0930132039e17181a50342087203ec09500f9035623a912281830cbc35795bf22ad007600e80e6810745b4959405f810602fc0838051003a1df4649878118be017c3e987670e9603543818233173e2e245a780c101ea0ce4aea89d516bd08ce05f8c57017e317c084801d0c92098419b904d075e0e041198c8487031f4c19cd71f0799098605f8bc681ab01443a58e3b00a202fc3be801d020e017c1308d151a0e339464388a708360352130c82500a1041e3be810700a108ce2e98337126a24746749348820f1f4c27094ae80bf017c8b6810680bf1df402f8c2280c315744b0405f983601443e980bf029a15743a5896080a3011402f800f00a22d2c02f800f00a2311402f800f00c201443b3878b1286238c467823304c24f42119c05f001e01441b982331952488c57d423380be003c028837304661d9c3c5806118121c0c3d4903b00da0ce41c0922315910e064a08885066e596458743398f02488c31e405180c2017c05f875700a108ce02f800f017e0e0419c84db075608cc61843ab89b630aa1c0c0bf16a208cc5a5433980be003c03083812aea02fc46784f702560eac19c8c54875702fc1198c3f24462b821c0c0bf0ece13741c0823317da2d4412e878b0e8e0dcc4a18941119e236427a83a9198a312c61884af17890e0626e87670f16250c46788e309ea3114130cc09185615a47098fae80c3017c05f86a70992003c3b380610f16250c4a588cf11c623ec130926509ea0ea41c08c2b138e4aca1c0c3ab00bd098602f8147017d018602f80bf09921d9c3c58943119e329c1d480610ea64612030c00f1889017e3be8753098e017c03084c90702041c13083dd0efa30cc3be878118be174c19b87670ea654dc1d4918518ad0f762568d0484c3041c1308381098e1df43c08c5f0ece139426d8c3284c31df41308c688703017c263877d244640ca030c77d0ea601845e78bcb070212fc5f543818efa2f6c3c08c5f0b9e0ebc9eb8e191d32234c3238bfb120a17fc12e82250d5e0cbc447828d2d8d098602f84c70fa21df43a583730d5e4e74571406180c2131c19b805f0efa1e0462f84c3020e488c041810906e654e45738b18820f1df461140838ea61d5c25e4061898e017c3be837324462bfa02fc4c70efa1e0462f87671926017c0308c8f17b60cdc04193390b9e174c65e8983198d020e63883a9075e38d465e406180be1df4649878118be1d4c0308bcf17c22f7c5e58569020e13d446688cf11c223dc7d79327281610645fb808317f5041e1d483af17d6326c5018bf723ae2fea030c7a900da1df43c08c5f020e173c03084c7066e017c64987670ad25c6c8e988f504c2169c63484a91821098620c877d010633a2083c77d0986315a041c67d12c90186263805f0efa324c3c08c5f0ece1d4c60c8cd718ee01842e785d319de260c67a4061866e4ce41d483af19de280c64d8cf919ea1ae4b88405f8efa324c263878118be1d9c03080830212098402f8c19020e335a130cc93191e) (ReplayFast.packedGroup 6 0x349207ac3f1080a00540088d391b6a36346e98ddf01b200d407a8efd0b764dc4037844508ce1ff46a28809007503d669c8035002236d417b87a30ec61e6c3b287a11afe07b407a84831bca5bc41cb84571a8a17640ab8d5481eb34e40088db501b211aa00ac403002903b66f0972e810f1d343d08ce30d35005600a8087024a005c1ba87512461021e04380ed025a04940af8169002a191c3b1874d0e961d841fc81870322190407a8af318be04ac0a9817b286d054e3b1876102a5059e3b18761079904b614880ec824b03b4148808701da061c0438015024a05a432380111b22365c6938d5b1b2a01cc3fd88a303060fe46cc8abd2e6236748ca8da0824b057c04380150c8e1d343a5812d02ce00446af82f51a3e00cc0b4876107f2358c30991d918be0494124931883071d343a58166825b0054323874d0e9604b40b3c3f90c8104b60af8087002a03b43b1876101ea2bcc1fc81910a4a04b462f8c2d020e003c4ba87f919d504b6095812d0c2634c4b468d7882bf03b4148808702be059a0bdc01102f6357c6ba91751b2105ee06c8073100221241108d59276a35ca0b3c169002206340c38d1d1a9635246a7885f1a8d057e04380ed02be063468e415f81da057c14880870022059c8ca83f9031a35446a58d491aae0364bb94167810e03b400a829100220fe40c68d511a96352482d8d5282bf005407683f90c8e060a043d17d01d900561fc80ed00221e8c3cd87a102ce05ec6da8dd91bbe00dc1c580871aaa00546b381870522057c3fe920482bf00446da80d91bbe1e8c3b1874d0e961d843b286411b3e5dcc6f781971b4a4ec407c815f2bf254fc0b04197892a1d8466d82ad020e35fc0b88a5e810f00446da80d90eca0a440c681431b3e4b3c0d9920501f21ff49d888091b4a021c16d8d44802b377c0c180150522367a00ac16d002236d406c92b90ff62af46f5882301f600548f58def232a374a0c1c74d0e9654420bdc2ab01d9059e07682ab1a7103b607684031b75049617a904f240903b607680111b4e34ac6e381251b8a481c3fd88a32e62053e1fc8dbc824b34ac076829500260fec0088da701b2371cbb98dbc81db00440bd83f9092a1d343d08317024a03a406582db03ce053c35080ed0df5053e83e85250b8a34ac09081b91aed049618b824d07f2049400887510f361e841758991271209ec83c80cd21e600446d38d2b1a8635dc90380370ffa20243664125851a03b630680111b4e34ac6de8dbf006e3fe2010c037006a3612008c011054e0a6c010807b056203b40b4852508120ffc2078125029e35dc0098d2b1b0636e46de8dc103da11f4243414f9aee004c6958d831b7636f46e08243071643b423e9187094e371c07c916702ce370c2868d60824b053c0b48125041a08240098d831ad636e485d8d60829f01ec0b4820b098504962648dc281db00840b48011056201ec14d82a71a56004c6c18243006a01c43fd906501da070c6dc837103063582076c02102d20044158807b1a560a9c6c1803500e21ff4427829b0026090c335867d01e21d2c3cd87610eca041c143830b18be031c2928cbb267e098c8a58c11008a30cc74c8c6880430084078801105660ac414d82a7029e34ac0098d83047a00d41ff840f081216dc25e8dbd1b8236ec6e1850d01b60e2c6b0845b01f20a82010c01100420ac415982a71a56360c01a80ec824306fc0cb40ed9a5635dc0d987a30f361e8409283b101da0482092cd7703661e8c08b81df2bf20486b468d608043004401082b1056634aa010c01105361d940a180110c8e1e8c3cd87610f42008452f812105620ec2090c765020e0c743a6874b14f60cbc1a192a30d6e4584517402180d21d940a180110ec20484010852882430ac4748402180221e8c3cd80210b96083415881968043103c008c01122fa0082076c7a30eca57e45ee402182421d8400887631aee00840f380ed1a56035c09281bf9a5635dc3d1879b0eca1e842568171040a0ec408182fc8373035c3b18761024b297c86d8801109206fc52b40ed8ec237143b1874d0e961d9414c82a50026360c2008dbd0c26190462f8c2d01da041c54c8a73154e17e487240ed8f461d8c61683ab04b6102c6b08dbb02a217e45f240218ec200446e28121004206e40cb80ed0532004c0928c5f0702071a092c0110242371401081b9032e1d8c3a6879b0f42005c0b295fb1ac244a41a28124837300443b1879b0ec2297c1ad801706560ccc7c5402182421d840088dc50e961e84010819714be005c9399122804300843a6874b0532563489441979aee1e8c3cd87a11a5612b40b8917307610486008874d0e9603c40e0814f038e048430683ed1b7a1904a78828f0532125424d8d831a56370456b8dbe824303c40e080110ec2053c6e28121002e071c23c80c918be0e04009828f0532360c695819725e208f46e085a32f16036c87481b8832f1e8c3b1879b0ec21d943d081190762099417d90550286350c6b58d61036607c407f90890ff620dc0cb43818c2618446de849f1b8d071e18580ca829f1e8c3a5879b0e9e031c10181fd050e370c2a483ab0456131a090c74d0f4257ec3b080110382371407887a30ec61d2c3cd876501960d1493984370242071c08c835b1b8637041d8826505f641540a1868d1a8635ac6b081b301fe04940a78dbf0856))))) (q (q (q (ReplayFast.packedGroup 6 0x22e691866b01d2008400a8d35010e349c02e808905ea0c9469b80e108fa31d407b88c51a5a5de48ca8d3a804300046978089010e349c17a805d002a34d407087a30eca1e8438587091a7234ec335808b1a6611b423d8447004205a40768d1d01fa348c6788d37232a34b405a804502562d0207ec02101eb064469540eda85e008600a8d35000234bc0458d33088e0e3423d87a10f4611b4044870b1a7219ac3848d3b010e349c17a805d01c234ac15580211a4a03d468e80ed1a4633c469b91951a5a07b421940f5848601743b187610eca0d245ab8b59147257545ad811b020e0e3c2378b6106f251d2076c01500021e843d1846d0022251417740e987fe34c2045c089002a34d43858d390cd61c2469d93890116036e00887a105d1022e04480151a6a1c2cb7b4001802a34d404480010e1603a469c400181b603b468d80151a6a1d8c3b2826700021114224914122f234ca000c0110f4203b400a8d350112038468d80871a4e0bd4190886f101221dc46582eb1c3a022ca12847b000234ec699860d271103b606d96f7002a34d4b788d3308f6036c04480871a4e0bd407087630eca1c2c70e8321088a21c4b969091072a34c4309968481d35bd406dc0870022102415d4089802a00446d88d292e02021c6c8808901b6369c0c6876114be004474a8da681b700540088db11a52021c6c897010112036c0b380111a8206cc4a340db8022352c00a8db11a52021c6c8970101b6059c0088d290022369c0d98033030e357c0c8968d1ae9036e0088d4b01121d8c3b0876502c200446a580db100221243fd8837104603a46af80ed1e9658c46b481cb1ae903b600881b30eca1d8452f81070a52168c5948d75039616dc5308d691b6615ec11a40e98022369c0f281b30022352c41b8d6901fa592c8d68da88113036c3fe88090ff6016400887a302d2369c0448d4b02e205b46ba8d5f03ca03a4072964b1b520c0415a8db31fae16dcb3940e98022352c3d187630ec21d940f18160811305a400887630eca1a340a181b301d235040189193011236ac22285d881d305a43b28143002254ec0ea81031aea05bc6af40db80221d8c3b285791b56422403790d91a8200cc0b48d4b0d1a050c04f85d8810f004404380db052203d206dc0151b82021c7d880110f420ba404380110522369c14882951b8a0234385876118d1021e06d80870cd6004400a80e901b618343d08de7021237bc31b8ddf082e371414880ec821304246c682911b89042601a8709081903b61778d8d2de200d49028de5223e422a074c0db002219ac6da40db81b6004407482911b4d036e06d801101d234a400a8db10c8e18346c0978b10060b04489812481b700440748d29002a36c406d86470c1a1e843828db70c6e36b420b80ed0522360401a9211024236ba076c0111b4e03a6306801501d20424383870b1bd218dc6e080150c8e376c20b80112e021e8414880ed006a48446f18121ade20bba084c0e90c1a005408482f902420a4409280112e0218344868915114620140379181001203b46c789290c6e361a090c10905f218340748015051637040908dc7121a245431b88a3100a36f4bc180091251042630680e9002a0a2c008970102120484488887106410486323860d002a1d2c3cd87a10ca219540838017029a003c93981b31e06168c2928a711aee04842b3887312aa2aba084c7610212049632a8651001e149474a4109922a2014039816906bd03b66c482911b8103a600a8d350e162d44070860d04ea1d8c074810717fa03b43288be912221e2c4388941110a3204a7b40ed801e14948be8d2a81d3005469a870b00221d8c3b087a10caa341c48688a31a560a4409283f305de34c4b7896851a6502363a687a1020e005c89f91c6807719241a64015802a00443d080ed011a00ec24a831705de0ba4074810905a20602092cd250bf234ba084c74b0f360f043e4403b87f203b401d8647002a0422046c3f901da00ec00a808d0c8e04263a5874d0c76004407ac7a1103902362d980ed22260c5c07a808d00221e6c0768493002a1d443d082ef05d203a413d89f2811b124c3d1874f03024c1c046859681eb1d4468740ed8076191c00a80f48077103c69c8015080600840088db5240a1fec45180d907f2377c01d87610eca03b42d991130a5237bcbb98d9f062a3bf489080e9021103b61fc840f1bbe100c6ec838b0ec21d946f5848907c60f842868d67041603b418c84d10a52061c6e240ed8c1a1d4407692a71f620dba01dc03b081e34e2043cd39053e34aa01dc03b0c1a00443a6874b010e0fe4201840f0c82377ca788dd91b6a0c5c1c580d923021fec40188a310ea0f8c2448deb1dfa04b46bf4087802a103c6c6403b802a00ec2078d391b1a00d46e985c5024a35fa01dc79b0e9600ec3e4801500221e84177907d010e1e6c3a5803b0f921bdc00a840f002234e46da8d8d1ba637ac6f780d9006a0bdc0fd848d08d5054e6978d311a4a43b469340f580220aea01dc4930ace005400880f50042103c6ec8d391b6a36346e980d905ee054c07985bb09ae111403787fb0ffa1ffc4518899101200ec6a2907d1bca0fe46ef900d146e5a144fb81f703e61ddc29941538022103c6da8d39002a036407a80211afe01bc4018875025b00446da907b1ba5049600890df1b6900860108d2f0082) (q (ReplayFast.packedGroup 6 0x84007855d134d01ce85980a2802b310405f8c3f188201cc0358087002a253ca3a86b7132e30ea00ac7a918820dd400a40878042039c621406b80d630e2039c02104ba01cc2b08c4100d62d1c61c87412156045c61d85e5023e0dec354826d05a200641cb82cb076901ce620810718861da40358c39008a4bac85583af18761bb4602406ba2da310202ec6b70d8210a201fc00103ad00860108373168d0086a528ab8802b02fc16886a906da2bf4478825f1cb900461078f1123390006008800100f645f2008c0010ec21d94008807b0a51004600088650022369c0108dc101c200542d180010ec61d843858401081636f46dd847d102612d400988c5052642446c1871f0bf218340468d0680431044000401580221e848b74001802a008400080110f361e845ce867d164a124c01f8732802b1d441b58021000200443a5879b0f42082400a84990a860174b78862b02fa133c75183292a4a39245c9405d800200443d0805d05d50056000801500bb19f4010800100221e6c3d0873b0e66134c1898176802b00843a8800100ba1d343a5801521521e84350806b014e0da200ac00100221d2c3cd87a1002a2dbc0948fb1049a0ba200ac0150002133c01084930ea2390a02ec3f9002900fe18c92d4804301740108059002a000438180110f361d843b287a109a6103c1fc84030e6600fc6d98dd71bba37ac06c80370716481c3fd87fd10061ffc41188751226091c0398d6519fa06340c88d531afa03ec12781eb284258c42278dd10ef6142c120833b06320a349788d9d040e0bd41258d6f201a474c5934073802236cc8ae8dd1284242946be403f8ec21d9467e80110f421e6c207873308060fe43818169030e06340c8808701b200fc0398801100621d448982470112358c6a88d792842372c18c92f1040e10b46b6408980e61ffc3fd80d900b2122482d8abd1ab635640f78d171f62357201fc7a30f361e846ef8dd91ace00fc6aa4087802236ac6d68d5f1a9600fe244850d007d01ae00880010f361e8484c405d80420054000805d1b8601ac6bb84d30022369c02c87030f361e8420783f90e6636f4244915d01ee36e2035c015214a01766e18d61002a0174286814e80bb000400a802100ba05a41fc84031b7a46246dd405d8ec21d9467e40219a6e017468f81f9002a00043b0876519fa05a41fc84031a6234bc2868489234622a47f795f10041017600a80010ec21d9467e81871a55005600080111739000604580e90322000400880152e0203a40b490d9100621d404480870ec61d84292805d01b600d41e681b3063e02bc17a806b1ae5036e3b08765008a036c5a98bc71666220446a92991865036e3b280450ec6041c0078c5916961da43a3405d811603a400a852502d201740008089010e1d8c3b2803301b60aac07a80ed020e003c0228c5916962efc095833727f65a343fb40ed80225c0407640f5ae0a35ea076d0d9100621d43b08765008a2d4c18f812b015e0bd47f28d7281b70054074800100225c040b490d9100621d402e8089010e0aec33580ed01b635cc17a96fa81b7059c384811700225c040b490d90ff622643a5879b03665a9c9fd80db06ca375418993892d3a373434090dd08123722076c0110002045c00a970101d205a486c87fb10c602243d08d7b01da03d40d996a727f6373c1b282e881eb1d843b296de81db36243b180bf0d024ab46d183bb1af6045c0d996a727f60d946e740e9a2fa022e074880310ea0054043808901160002074c015010e00040088dc10af2261c6dd408b80225c0400982f5063d0176008801500025c04044808700ba0adc15f825d0cd6004c045876116a21d94634804514ba3174093876b0e8d01768be8011002a0004b808089010e0174074808b85ea022a074c0112e02366c6b980ed006603a40c68d4881db01bc401880510ea232ca1090531b2a36748b392a91b4103a63b18765005e00cc01b80311a92365c69f81450286042c93d914080bb01740c8917c80bb004400a80012e020224043801305ea0174045c1691d5a436202ec7a30f361e8402e83b1006618ba02ec765028607541ac8d42800300040458021a85e3472000c08b1a3a00840008d2f0112021c69382f500ba005469a80e10eca1a340a181b301d234dc07a8d3b090203b42228447089a34cc68d9449226e54ec0ea852b1a4203e40818e0320c503d600a8d35010e349c02e808905ea00046978021011634743b2814301d234dc0d980110f461d843d085290b4616dc71580931a46287477b8d2c81db008404480871a4e0bd400a8e1d1a6903a60d9847f064a348c0ea8d1b089a00f41fa408b80422d4404480871a4e0bd402e80151a6a03843b2808b224a041c07680e908fe03d47df81fb088103d60458d2b0002021c3b1874d0e961d8435b916101e903a63b280210ec22d440459125020e03b46958001010e1d8c07493cb01eb046469c83ff0556054a076caaf024e328a074c0210116449404380110cd63a5415f408b81ea000408b8021002a34d40438d2700ba022417a8d23064a34dc04584451a5e111c69980e901c20ffc2928d310c5611f469081e9088103a6043801500220aec15f8417030e0e749b58b7f1489022e01080151a6a021c693805d01120bd469183251a6e004404582bf030e347c0f584711a76459c69683511789) (ReplayFast.packedGroup 6 0x5405f86a905a2053c07382cf042e01ac1eb87db0dc640a420c843501164c341df8c0d1286097435b887b096206c2083d16d0282003c0838a56828f025405f4107801e041c0a392b2820f041c0078c58828f003c0a38769017e025400a8ba9183505068b6800f256602fc0228107001e316404a8015028231540a685251889050605f800f012a00540838c590d520114292930b188a06040a0808a8107003c041414d8ed240b44a08fbb0aee252c47d894311c6233c007856d264a526c9e8940b27b633ca0a3c00f22da2d2a0a0c75b028102d606e80b480c31a9c1e583bd15dd003e0bc82cb001e053408f814700c2193c6074061808a051c0a680bf001e018408382cb182642d44a188e3012a085c00a8419239e15ec6014147808a02fc0a6800f00c2085c08f81070d52025400a84190aba13744e7864f07fa2bac5d49251075e1e1445c88cf08a613ec52e8085022e051a023c3c3008d070609c86ca837f005c94c80448377158c0d281a91919066e0d081a5013e1ad41e883d3033506e60938044836325047dd894311c61eb47d68b7c832f151c00a418d912200520c1c2011e363f2a0c0c09500d505ee809836d0a76101c0e981b082cf2fec5fb93ad1795049626f910325b225640ca88e316063eda08ec4df203a1ddc80840f593260052061c5eb06f5022644687c90f8e317c2b386b72659015e3578124808f0f54703403989f22202017cf851f0214b47964017968a00e46178017005e013461586af0faa015c601837315aa049407a8e51002a30a4022841b075e14c4a478c348073005c017804d18561abc3ea80571806047461685cf168a0dcc56a812501ea01f41688e51002a011c6148c35008a15b43b883af0cf20d1460686b70f5a256448083470bfd00be5c38bb9002e00bc2918c28805f2d140bd8c2b018630bc2e88c3100ae005c0448181058600bc61a81bb2092246c2b395852b0d00be164817b1856015c60185a3002e30c428e8045075e06a40618b170aae12a40d987cf024a0b6416f931d16765594ae6952b2c1a059c0a286fb1d0a3df47d08897005e00e20c0c1a90aae168c0db941506da4d3c24c965d06fe083c1c180cb00f2342433f84168113015c6018c3102f630ac6178017002a4eb461a85310111030e0bd8c2b1862015c60180172cf230a42548095002a039c61a80c3185a149c28e816682f705ec8598b8682f72e1c6178c3100ae300c00b817b185212a45a2851d0ce601140c080150a4e2944a8288d328b222f41c84181962e0eb4301417b8d66574400b405780ae005c5a2837315aa1ad404f856301be05f4617817b002a06a40f085272b9a3fc4ae5955882fb027c16888f1229a266413683271f522be20bdc017168a1ad406f8c2906e62b54aaf8c3100ae30d439f84190606012425280450a4e05845284057802e1f3c5a2837301fa2b5200bcc3300ae294428f8c3302f630ac00b8b45008a041c61a90b5128608641658c0282f745b4619405782f630ac02b8b4482f750341658017180605ec758804482f71e140bd4057a81a02fc5f6825d00ae4df4022417b986605e628c800e82cf29445a28445008a0ebc0b38f7306e600544678ad5012a161c485416782c230d44bf8531185d05860938fc4802f005c327864b001e30c43f28c2c800300041cd4061800201820afc0010e35055e000847282a7000459f414f800225820a3c0011a2104f600085f2825b00049b6412b800238fa094c0012e490496000939c8243000487f411f80024f7208dc0011fb9042600088aa81fb0004b8f40f78002573a07ac00124d103b6000956e81d3000497d40e3800211a2070c0010e4d036e0008252817700042dc40af80021e9a04dc0010ebd012628e8048812f1dec66940498092025c28c80af078e1ad4724855f0a0e2c043ac84eb0136006404f93d516f22bbc1698e4a8137157c1e386b51c92147c04d8e452acd02be04b809f0002025c1e385190d6a0124057813d026e5c7c5ea86bd17e61f6c05f81f4815f000409e83c70d6a157c015809f16f20b4c170821c812f146435a8049012e165c05788410a3e0d7c4ee82391e8d02be000855f0f4e02bc05f8179077502be3ed8097812e02fc0a383ba812f07d4024c049012e02bc93883cc815f000427383c706a6316c09b8b312471025e00d80ba8093012404f8bd50002012404b85191299012600080970f06038c1e383530a3e3cdc87780491c6a1ad498f8bd1015e2914207835f0c7101260008353009238d42f74097878e38d407180bf0a32139c28f83c70abe038435a91f521f62f441af809701b627740d4927a812f025c84240e18002038c1e383530a3e139c02480e10216224490a84651c2217bc3d989a481c7147c1e381da81c3139c1e383530a3e157c22e810b0a99036e1e38f4109e211145e88e6508220fe401e8e151e86038c2ea40bb8d6a14643ed91a0815f10445e840a783fe0772046c5550029022e816973680db1a942f1914e8043136c140938e802b0054010851d00da309c022808b186e02343ef852714a5023600a804d187e01b435b86c10d7630ec61e927105c9022e291801480430054291806d002a309c61b8b47177615cc0108a532722147405d40898a3a0112043d58f27ad01ae16886a906d224f459c831918190086293801580d6000462080bf002a))) (q (ReplayFast.packedGroup 6 0x8ec45f841b063a50d4912407fa16601cc0d8807f0479091e20d81d680ff2e340eb86b302520bfc12981dd03e212a435c807e848b08ec0eb419f833e3e32120c41b03ba07948e788e703e222f4492423d838642cc0d88b8d025603b470f814902ae05643dd87b70f660db41b582c305921d7419a875b019606dc0498419269e59740f194cb255e045c129825d0696174c43c414981da04ac098808b002a1d641d18148847707140d18919125a0774a8981f082a7159c0a981c58d7207720a9c5d32e6a005a0a4c6b3077209a49138608826304ac07681bc80cb03f43ea801b0ac6054c7118051013e019411d8131029207141a093df003e1b2c77e927a8477027c35a84c5266508ce07e809f0ac61ad409581e324f608bc2de80bb002a1404708422587da4de210bc49903a1051e0e986bb028d0816785816b1e89067e7c8852d1e5d029e8d2819f014e3362100c52b0b410746295843e802b152400a41bd8a9600520dbc54d002906be2188014835b06b400a41a98a8a00520c9c4390029057e2c4801482bb163400a41598b2a00520abc593002904be0d78014825706a400a412189da005208ac4ef002903b62ab801481cb154400a40e18ee641da02ac26d00a9034612a82568193014492040c18f9e0e4a051c523147d01963578064812b0144389403d807a44aa044c61303f501fe0d1891f117e0e4471a407d894a1064181407b8ba213d499c88d1066a08ca006c051023e003203bc1d3028e15cc8818ac3049e1adc4cb81b080af00d4b65824502b1014603b80510fa239440f2805f01da075c02b801b00fa00540d884dd0111014602886710cf60f3203bc67b00a31f4402886af280d0146028827100ee1d5c1128dfe80ef1abc447805104e20e243928fb10df20ba2028c8250fa2014405c80c7070a38bc09581ab00ee01ecacc875d0eae1d6c3e3872508220fe420182bb074e291203dc07b104a38bc051851d079901ee4128051070a04ac3e8805f0f8e1f24392859522d61592028c82525e203243739597070601448a485990aa604aa03bc07f08b2548a023d4270325009635a8120803701dc00d8b7703fd006e03b8025104a006a012c825008e01dc71780490d5e2ce4ad9842f00f6394404a8217004a10ea03dc53d0fcd0096b02966b084256cc129802b0052007c274839708723324050861d0a3e476c120856102be0d7c0e8802480ef011c35794a1008e209403b83850706014406081fe80ef01ec023882506ea01dc0688671022903460a6960504a609ec2e7825d0ee2075c02283af0bfe07fc47f80951f7608143d8407784ba01ec023807706ea06c4051827b03fe034412980e5032a06a4070801481cb06c4072814d04962eb2072c5d1036e155c20c81e1175a02140a3824d26a1034603d81ff008e03440db9415269e083c332958881a301ec12e81b1014609ec00a80d1032a03860f281d709ba32b2068c04701a20dba069c3410971034600a81b1014609ec2e8882504ba01ec02383750d5e0cd419782eb010a034400a82410432096c98940d18ba2051c1268cde80f7011c412807703fe49ec1e880fd06c61cbc11d4047865e0d9403b804724f607fa023c1ff0cfa0b440d880a304f617441b28311104a01dc1ba86af00f60b6c0f0879f0ac2155c96b84910e761adc1c284a5008d01ee0ae867d05a206c4051827b0ba20b341b282c3104a01dc1ba86af05de0214049807b001a034410785e9002a091c12d824101a61adc39a92d7094a077c08b826708362fd499040d38ba251ecaa7814681a3209435782ef01264a3403dc38502ad01de197903f03fe03841ba86af00ee0e0c18c831100ca1cd41e8965501de08540ec89450396191c12e825104f606f4332802904a618740d88601029901de07080d104021abc03d8281047a5734072818305d6453412e82c303620a2c3e8807701a61cdc097827a8517453435782eb06c208ec97a81b103661c0c0a495bb002a09047c78f911c4e39fc20e841b00620fd2140c0d1040208b45cd8157167108ee9858131060501ee10080d100f659b2070c0d1040203cc11e807b04020344079823b0d5e0a0418a806503b2038415f428184024bc20abc6af07062ddc028915681a31f642df80e8808f0054120825b048e553c0e38e47028d006e0ff800d8d5e1584006809f003639442cb81492b8a055c1e98046801b394412d81b1014609ec2e8814d038605e400b83370502003400a824b20ed003658b81a9281e147c068800d08424324132835f06da054416d8ef48503005c0f885730d5e191c39683c50cc6094a0b3d40f0029003e007816684f7003c62b4089801e022202ec00f00b9099e00784148327003c0c94265801e297a12dc00f0749094e0078c5e849f003c641424d801e3292125c00f19d1092600788a6848f003c6494241801e210210ec00f1a19086600784ca840b003c77441ff801e52ba0fdc00f0ca507de007865683eb003c66541f3801e32da0f8c00f189907960078c2283bb003c63441db801e31c20ebc00f1821074e0078c86838f003c63b41c3801e2d4a0d8c00f18c90606007865482f3003c5e3414d801e31b20a3c00f191105060078cce820f003c5ff40bf801e3282041d6250195003e00780828117504c00a406b89ce0052007c1070a32041c9c1800f079e01242b08785028e) (q (ReplayFast.packedGroup 6 0x1fe052809f0592066c2b1836b03c61d5c1a087cd21e608a402492ce80bb158c35a82cd059204ac1b5927b15820d0418391710035010e00c82c90586003c00681c300e609ec021805d00fa04ac076836b0eba0cd43ab8015036e1f1c0ab815908321e74065921d0126246c17781e310fa09749a2407d80a201f43e68781038a094a03ec27b0ace01de2e8817903ae005c19b841b0ef63c3a032c1d7008a0ebc120405d80e609ec00785d100320b0c3438919125a246c340800d038601440ee817903ae005cb889563025603b400e84d906d607c400a81b71192055c21e89cd0075010e039827b001e17440e186b700ba010c095405d808e01cc13d800f00321adc1648681001a070c1b587570f92032402e80ed02b202bc95d82df05ba4c7411680eb06be189a02ec5d10085011e039827b001e174400c82c30d6e00340e1879f0f6e00bc1b5875d002a010e0bc81d72e22005a017c00d0fa601cc13d800f0ba21a1c48f88e9032a04ac0f890b9002d0066039827b001e1744006805101a60db41b496bb032a068409583350eae00bc1e880430f3a1e7cb2b80ef05d609740498f75039e011c3e686b72576094c02e83a90032092401d82270432425a02ed2e711fe245c0d181d6808f01442b387b7008e0c6c065830d04a604740a981da808f0a44149804680871f243e385670d6e093a017c3690eae0db40d0800d005e1e7406a402f86d21d5c1b681a12d76034c006802f052e0c24147829922460a344f182ed0de602647ba81cf008e1f32017c00d00a204a418e83690eb61d5c19a836d02560684039827b001e17441939123065a00bc3e692bb093605541298303048900be0ca80510ace05dc24c8fe70606094c11d811d03b5003e00680e7036100064f180011489003600b800d06ea003c09581952ad20532006c00d0a32003c095802f24620da40d882c9043201cc13d85d1001e04ac0d08195001a047c0f2807f147a55440eb841909760c0a017c00f02560864006800f06ce04ac0ca811f005e239402181b10186106490d8044808724bc4728fc703ae0f4418e81dd00fe14dc03e8710805f01cc0e1827b008606c42e8802e8087240c43e800d00e6070c19a800f0342157408f827b008609741a5811703ca0774093941d04ca094c117973f0309010e354825f11e100be0a6958702f1003e006811f00e609ec007802f06da0dac16182d1059a0cd41a081b10ba2010c03b891b04b6248426f80168087157435a809f24f602ec0f1822f047e1b2c926960c805f00bc107800f16720802017c00d0a32010c006855d005e1ad404f927b0176078c117868d047e489c8ce402f805e0794039827b075e075a017c00d00ca08bc118804306ea003c2ae811f00e609eca878b39070e0d7c19a87570eb60d041b08285062a0d5c0d881d1005e489c1ec839504b6086432281010232017203bc6872642051a032c00d0aba077c08b8ae900860dd4a87834100b9010e1ba800f001a1574063822b23fa49ec574806504f20ee47db8137008501960148117001a1574574851900bb096c039800f04f6086402192631bf60cd40e186b7029a1ebc4ac887b119e24dc1a585f72c260792021c00f0432096c006811f00e609ec0d885d100860cd449b895903ba4a440a6404380e609ec0d885d1001e086412d800d023e0dbc16181c300861a1ca3d891b0282558c083404380fe06c2007c00d0aba010c0f0822b001e00543ae950e801f00342ae804303c20174118800e80bb15741b6836b05921d74781815f0029010e006855d0132024c00d815f008605740414043801a157404c801b0126003a00dc08b002a04841dc400f801a003c2ae921902be428c021814c801f08cc006c14900e609ec00781b1001a03b4095814d00ba006c1b6836b05861d743ab875b036e005420c934f0ace484c90e8253123a05e4878895d0eea49aa02ec00d01da04ac3ed80af00ba0db41b582df0eba07840db80150932572a02ec00f001a03b4095814d00860b7c1b08ff103c1010e1ba81b101da04ac1b7875d0eae1d6c0db801508324d3c1269167175a0c543228252801f0034076812b05a2053c1b6801b0fb500360078043001a0b441b6801b03b900360a4800f029a01cc13d81b100ba006c006824703860db416185d1243a05e4171804480bb0774021c70300ca05340078043036201740e3910f03e501760d8807304f617449d681db275a1c0c26f877300ee256448c893729de5aba021c14d0d520b4402e81f1024a005a007c1f1008606540a6807304f6070c0d381b10ba201940d8800f066e03849d686bb25b2076a070c1d3083603840fa41a7829a15b40ca81a7139258dc20c86b724aa23a44af95a10f59069e0218149029a06840eb821d2b56069a10ec7db03ba053c9d681b080cb1f6c07e4043832a01940eb814d00e609ec0f880430362174410e88e5038600340f2826102f1010e2b6801b0b362724b1b825308321adc02194e524a9087620d92551a0207ca0a4c0fd00ca1f6a039c2ff00e501fe0ee86bb029901ce0a4807f00e642cc0d88b8d04a608740eb85d3029a3b6400b424f8a6a075a126d5c106d9052603f8073025603b40a48e1f0fb605740af85bd15d2078404980cb0592034c1b791110eba0cfc0db90012309092e24d81d0847b1adc0d885d30d0e07740f8891f03ae) (ReplayFast.packedGroup 6 0x487c785869903f207240ea8f2f1cfa14741f980ff00621a347c1969f07de00f43fd877f1f1a20dc3cc81991056394a020c0191c4a01a47a24005800219fc00c8e25082e00147a2817125ba0244765400580023e1c33f8f93000a183c7ca861300260c5c30685230a3a02147fb81692b9a403c3ea804d012a0104bdd8f0a801300647128169019a033c06b8e7d1e8a47a40ea8698800b000429180190cfe14740428f87082e3e4c7128169008e17c41e481fb121a24544518805000a0f8c004969f00de39f406680d71e8a38f425f91e9128a072c88e4005800219fc7c985230032147404280470be207ec48a8805121e20e420b83c903663e1c7fb8e25016202a4244848300de3e447c6800521ae5a440cc8f2e810b006471281690472050c7a281711d95011e00080190cfe105c712816900823c2c0488ecb02e2487c7a24041800206cc00c867f0a3a38940b4814b02de1a647a281d50d1a1ce473e8445019e00c48e0969e803300040b480bd1e8a02fc785820503d63b2c33f8523081614742008f9302863e0cb37868d1f0e03e40828019008e39f494180411ef6037404282930026184c17a84771f2a49ec07182db0f223de407b862926c6465a042c0011e5e0e2c0d9867f1f263fdc2918f55057217e4042860d0c1e3e5418b86ff2512126c0cf808a810b07ec487890d1072228c11a83e700c90106000838b0cfe3e4c15282991eaa004c2fc80410c26115448681fa808f000433f8523017a02fc1028ecb02d214740a1868d08023e1cb3781050032021465f401980023e4c7fb879f01da158c3cc90d70efe3e440cf80470032183c7ca40bf800205a405f8ecb029602f47a295f91e5e07a4061867f0a46102c2008ff71f26008c7c18f87043e011400b812716aa42c46f9830508ed030e28e8000817f0004081851d2cdd02f6000852301d605a411c95cd2c2259b483f81b323a2080c7858f2f1f22102c2008f831f0e0e2c28684890a120f82034c06902d205c496e96511d9502ee29180008173023408d402581da0092059c7710ee630b203bc07721ae03b4095836b0eba06da052c675000101f603e8fed1c4d008e0118b48814304ac1b5409d9832049c614938f11ae20d40b981511779024e04995d3152d024e2bd856d14fd023e3348000810719ec000407f8cfe000203ececd22e6259a03bc05f0da501ce729863a80cb435c7c8405f818a40c202ecf49200d014e26d87730fd9013e9e1847521ad012610793c2808f30b42bd9356808703940ae8014807706dca848014803f0b441b4833f068258dc4e4849b06da00ec02181ad003e02745f9401f8142007c13c404385a20da41a096371392126c1b686a9030a5a2c2e481af26b100ee168836906820db44e480b9011e5a2c0c98fa8800300040ff402b82222e92012c12b002900762b381bc8033126c13c400f89be12ca006c29105dd00060068019003a1ad404f856301fa1ed400781a506ca0d8c000400f803a0124012801d0ac6027c0f1927b001a006407e87bb0d6a0e141c1800f0d02060c0658b9b009e03cc346801b061e4cca012c01d24f6158c04f81e30032003401283850706573409a8139077200ac7d9401d801a00641c28383008e1eec029856123be00ec00e81e115d2077c16f84e3026e0dbc24c849d07720efc815401d803a01cc13d800f0ba2070c021812a8077014c00e8047001a00641c2800f038601cc13d803b278604ac02e403b8076055a02ec00d07063bf42b087c1070a003c34081c300e609ec9e184e301963dc403580eb036e59749a79509082e04b4323836105ce0974995932f0961014e0068019003a011c1c2838300e6003c34081c300a2014c09580ed02ae138c0f081e3058a2e6c1af868d03ae54240c4401d801a006402387c1070a0e0c039800f0d02157400e858f042e017428c80cb01265cfc0f08363027a16cc292835f1cf2075a02ec58f1e05011e02e8519008d01760068073008e1f4c094801d00320e141c1827b001e1a04028805f0f8a1adc125805d06be01941188f030b8a4aec24f825303ae068c48d890311a201dc1d485fb27a202fa03bce7901323dd416f874480cb003400c80470fa615741c28383196101762928047801a003c34081c300a201cc0238053025603b400a8131011604841dc843d15822ba43f792271c625732029c27b03ae106c0ee81f1008a13741d789251176240c46893f1069213ea023c07304f6003c0e1803b02cd010e00b81d70836137c0bc956103e100ee03b81f1005f15a400b401980e609ec007800d00a2006416182c9059a010c16c82d7025200ec01780470ace017402980650255014e006801900860b6416182c905ae0b3401d802f008e159c039827b001e070c03b80ed00a501762b3800f001a070c039827b0ac201dc095805382ae0eda017c01905860b24166804305b20b5416b803b001a01440948073001e1a040e187570f02017c1b5825323be04ac017823d00f9011e00c82c305920b3402182d905ae00ec00687c9008e1f3201dc00d00a20c74039827b001e1744340804900be014c3e686b70d0e24640ee892d0e1e1c4401d84a5065a1bcc1e581ab0d95014e07e805324f602cc0d28e39038206ea029c0f122e1010e00c8043014a017400680250592020c0299171040602f49e1405380fe014a041c19b24f5)))) (q (q (ReplayFast.packedGroup 6 0x423475f82c92c9d004e00080031d8637f406c8059000e3b5c002835d0c1a1dfc1f683eb0f2a0fcc76a92070ff6200c832891303f606042fc87071d6a3b84148862d1d72096417a908d1d3e0a0c75f83511da6459c76e81f925f23b6c34b9035061e02e2003c0031d860f6c00380031d86001414e82a91d723ad417a8613226a218448a81fb0bf2102c76a40038002148c0008005052e3ae41518eb505623b7c02387fb20ca4e64770803d04860abc1ae803102ca058cb41964b03ce009c76e8ed300060c04242827f0f26004c1448edb0c1a1a4c93340318002001414b8eb905463ad41588edf008e1fec83293991dc2090c157835d1d3e0dc47699167006240f41f240318002001415880470ff63a7c14b8eb905463ad4121906506e23b4c76f835d1dba00c40268ea506ca0d8c75f97ad0c1a184c0608ed6809b3a7c76e81f9106e208c07f8f4b033a15a452a4031800207e400282971d720a8c75a8243008e1fec83283711da620dc1ae95ab0126081c0188ea4808f00f400282af1bfa0a8c8c08eb4807b000400282971d720a8c75a82af1bfa0d7406680d71d5e508c66a82392b9a58448f291d101463a7c10181b31da63a9476e83512fa203fc42c885d10723fbc11a93650ad2109a003c0010cfe147400980050f2a3b7c20b8ed71bfa0c7406c80071d720aec17a905b0c26408c76e848b090600f47708edb1d3e459c1cb8ed32e5a0d4423082830b8643e2003c0010cfe3b7c76b800701b200141488eb5006a01bc3fd8863002a18340c092110e0e3b6c770839702263afc81a845f023500560028291002a3ad2016c001000a0a4475a867f1dbe07ec30680159f62044c75f4013800200143cb8edf1bfa17c402680131d86011c00a8ed7000e07ec044860d1d720a447d8802c808f000402680050f2e004c76185f11dbe1e543c98dfd008e3b5c00381fb011218343078eb91dc201b488b86f6800f0364002890d122a4194402806f000e00d479e8eb505223ae2023c001009a00143cb80131d8617c41ae8edf1bfa0fcc2918c9b1daa481c401891303f607dc30687071dc21bdc24f86850df658441f2402d9d6a015c75f401580020fcca2c401380260014000877f052e0a8c9ca83f329fd004e2f88edf000a004c6fe82a3130a001414b8eb905463ad41218035064e098c42a891503f602243088ed72f623b82009c2af000900460008009002201145978b2b002e15cc6f984db0b4e1adc47c88dd2c92144c1ed834f1242173430a8aed16990046000802d002a004400480051da63c4c009805b01f6168c002816902da05ac7168f4d08160aa414e82392cda3e6c7ab8f6d0366080c0fe824302663e7479a883b0ada08d2016c7a9005a05a40868ba4807b061cb41401580120dd46fa8016802300040028013002a045c00485a30f5205a43468143007a56cc59c80ed02564794574953f2d7a00440454015805a05a40a18009022e00f407695550d1a168c3d4908f02560dac574875d002a05a4591403d9f8a0112016c001000a004e1ae8a38801302ec5a44005800219fc2918ff700320024016807500f20014ae6961104724744ae5808b01da06340a280150eba51ca002c001002600147c885230cfe3fdc00c80090256147401e4013800200147c885230cfe3fdc00c8009031a00f404580ed2a7d00160008f45008e00b4291867f1fee0064004800514720dfc2cf8f7f03ce08241068f2f1e1603fc0ce883b106e216c421801305323dec1b98220808f000401680750a4619fc7fb801900123e4c0028b3914aa01940238f2f0256597cb318f91093a12847c38f950c1e2b748d28aec808f000433f8ff70032001459c8f7f008e3b2c06381651e1603ec02d81ed08f200b42918009033a06d441d80b510b63dec14c8012808f000401680750a4619fc7fb801900122ce4032813f028a03b4095806b008e059a032c029025e3e8a023c499036d0106095953e805b0004291867f1fee0064004851d000a28e401684210066050c3f48eca80674bd4076812b00ee2c22016c0010cfe00b420b8f870a463fdc00c80090a3a38940028f91007a022c19e81631d963c2c01981f90a1a1c54038403d8002001400c8a390cfe3fdc291823902863d14765900b149e597c2b98a2a805b0004291867f1fee0064004851d1c4a00141f98f83006e01c43fd8899005a1e643aa87570ea61dfcb358f8d071a00f47c88197090a1e94076841f28be08e41798f44807b000433f8ff70a461274721402d8002001471285230cfe3fdc00c800907e63e0c01b80710ff620dc016968325ea429c210849d00be3c2c90680cb04123cbc018c0ff033900b600085230cfe3fdc00c80090f221e7c0028e2507e63e0c01b80711006244c3fd88370a3a3e4c018966b073a18340fd85f91eaa00f400a80db025e04ac01692cf0472012c7658f45042239f201ec0010a3a148c33f8ff70032002408a952d03524b3c79789a126363b2a018c0011f221f543cf879d000a3894291867f1fee006400483f31f0600dc03887fb1132208c3fe851d00b23e3423681bd032e0e3424295f90eb2107c2128f0b28be39e434093ed021609ac7658f4501f641d406b815b089e1afc13b8f95217e004a00cc52700010026002809300c9001600080191c4a05a433f85231fee001402082392b9a572c0d980091f22) (q (ReplayFast.packedGroup 6 0x30c2b4804527224c8c07e8ab4801f030c00c80bb001e297400b804516a22f14a5a8c4a801f030c00c8015002e011426f800f147229243bd83370041003e00b80bb001e030c26f804501762cd446688cf11b223dc01e80b7177a0cdc000403d81762ed4a8b8c06804338d49af83a922fd005600c80bb002a28e4007cb49002e2cac02f800e802b030c00c803d0176005c022804714aa2ef404280150041011e06180450ad2011c52693911769011e1d78046807b02ec622803d0ad230aa01ecb4b0186306c00b8a5727222efa00ac0bb002a08943748069009200f2014c0290d821adc0368bc4805300a436086b700da2d42014c04d0c3200a42e783370ee201543d58351009e24dc46d8517002d01560268611005201544438959066e016c02280170b9e0cdc3b884db00a6135202dc017203642bc03140558052173c19b877100a9013601485cf066e1dc40268355110e015649b804f8186011426d8016809b1b2436086b700da0dd4b1b8c6280774f64b1b923505a256ac3ad8a4680531b2436086b7005201b462a4029842a260c631400580520012017c2970009009e151800480230aa40024007800e0012006c08f000a064400680bb0471003605d80050322573401780ed039a003400880a305a20db2008c075278601a2006c00503220bfc0108005005e158c17f800d011203b40c895cd03a207640e68adf0f4a030c109803b2b960042006c005032200bc0ec856315be1e9401383f908064214a958055014e0cbc0068640807700140c895cd000e487c013821300ea0a1c02693c305d60bbc02d82c306c20a4413686b719b2026c32084d907b6005c2b4954711ee23e448c88dd0a224c3c3bd8687178500be00282ff0186001c0c895cd0426053c049806b00ea0084022803b005e13742d488f7119e238c27b92ed022e0654a02403b8256501408b868d087a00ec09884d90ace4a5a010c04f14aa2d246148c4518922ef42e8802080d701ac002800703225734ae580a30126053c90f82ff0186584410986fd2a5601f41ed83f307d64d3c04c8011813a01142d688f7119e004445c81311826319c211954c8023004400b938f016902660278c4f0732015408b8131264a233461488d916c901f60028007029e030c013863b0c7e1d642f3829d087a1ce420b819700fa0ea40ca8099189e30a46258c490d764b6204cc09d0b5a526447b93cd1829024e002800701f901f60f1809919b1017e02f8b40809b02ec018804c809f02ec0618c18809b013c026405f89522d42023c4a92a41001600c8521000900ae105802a80171dcc26d857327350016002826f000a0294049804700be1e7400587530c0e102c15e80d10c71017e0028093014a284458a860a800b0064002402381da01aa002c0bb0186008c3d4800500be01f400b804502a20214a598573067242c47868ab506ea435c01940859692311c62285cf004101f605d80c30046001403e8017178a2f045de83f7008901f606180230176005c5de80450fbe1adc036405f8176030c0028023149228e403f80b3066e017c52b8a5900e3173c009801714aa011426d9539126e0ebc5fc86ad1499017e52c8a5d14ae1ea432486c11f32005c52a805f0ae63e5a011c017004601c400c8a608047008c0388bc880470014011807180fe011a011cc6116aa31642e780210037030c0224005811e011c061807d003600145aa8017008a31645e4833709b64e3c3bd88cd0dda1fb42e88c66800b006c03e80c3004602140228005002e2f14a598b50800b030c02280170fbe1adc26d857306721aec00284a507f23a7403885e5178500160618019011e011c05d80050e0a02c47cb8ac716461b4200dc07d018602ec00c8023004e023c005879f0f3a011c51c80b9094a02f4022837314520f2c3688eeb164604ac00d40bd8032023c0238a60817300640478047000a0fe45308085002e29741118df314b61adc2f2807080fb023c02380bb010a008c00c80c3013a00141fc8d0b2b1254ac9838411080602e46f8807d1c42108c748827d0f5615b469e808b02aa4b3c31340b994c2011405ac01714ae29341d7805c813b02742548a4d09522d046098bb5002e52cc022409d96a231ac5e28017008a52cc52e405da4b23fd2011c0bb1692518405d80c3183200645a48027011e002c3cf8047185229545de8c4f02a21dec011809d00ba05fc109812b0ace2ba400d40b1811e492c00b40a98fd208dc139804480bf017c94440a3ab664792000c39f00010256ae880008127104c0004091858e0002044c2f100010216191800080f3037c00040779f3e000203ad017000101c6576800080cf019c000406d93b20002035d283000101a6b64800080cb59e4000405b9566000202ccfc90001015e5c78000809b288400040479fee000201ed019000100c63e78000805b1f5c00040298f260002013c77f000100563be800080271f54000400b8f320002003c7950001000e00080030cfe3b7a001c0071dae1004000801300063b0c6fe80071dae00143ca83f31daa481c3fd880310c64194489801500163ae4148802d0bf23ad2005c00100063b0c6fe92070ffa20240038ed72cd63b6c32382750c220aec770849f2f8e00a41d082f106f6480437b86fb00160e0c189817b01c500560038ed700063b0c0c087030e0e00547708eb9093e) (ReplayFast.packedGroup 5 0x30c1ba81690152006c5a88b2b002e2d2426d8b550ae61f7c74e86bb094a017c0308b4e800b000c00080bb1692030c0228b55002e42c40b59294800702ec00a8b51000200540018b4f169200140078011003e52fa007cb4900360dd45a78169001e00947e08bb306ea0082012c0c3004900865a7800f16922d5400fc18b002d003e061816904262d445aa801f01ea003c05083412a75007e061804516924eb40558b40800b00540008005018605a4000801f0056028c00a8b490286004400e8e92803f005400f8001000b2d44002802116a9007e0618b4902d2050c11c8eab0023086c55a40038186000400a816900220c9c0178027065a2be404088f1007612dc3ae875b068245441bd953b2246466472981ad00862d2426b809d0005004616886a900024534008807900ca4d64ad9801e80234f64008914d00960b44000802d0062034c52283b3072e0e744cd4031a29a0b44354801f2b662ce49ac86ed231500b69ec914d00960b4435496370d3e1874ad980d326b2118c00380ae8043030c02280bb1692001c00b87df0d6e1aec0148b4f169a1aa40a785e5240603f403980ec803b2cac0a88016802b030c00e8021002e1dcc02284db005a00545e2949100ca00fc5e18067176a2efc1d7807a8043007400a800100422f140618169292200c401e8375004b02843ae8033004900f606180452526005a018c0c3008a02ac7e284a91769008600a8bbc803b00540008bc8802b030c0008337008a00544f0801702a21dec26d9647105e221c46d817302ea406c04b85130a2a07bc06b83010912112c44a837c802b00544668046802b030c3ba8045066e221446c801700a6054480d809709b6591c289837906ee4af428a882f0afa185c0b9817501ae110a007c12b01da0782000c019001e0084018801501860cdc00b8045271e136c0004015818602ec00b8045178a2ef49c788cf11ee524403b80e701da00540958bb50d1a502c048801c80632cac06180bb169200c4010800f0032005c02281512532136c46688d711b220d480481730ace084c10d8ab501da022c0204031818600c40108117001e006400a8b4302462ad2018c0c30372008600c973d0186008400c8a39001e00c405d81b301da00f408b8077002e0114524896914aa011c526877b09b60cdc46988cd11ae233c3f987ed110623dc70f8b33027617d452b4047818606fa01ec019001e0052010c01914b9005607680bb01ea04ac03a9404801f006400a8a39001e01dcb9d4015801e030c05d8017008a137c00a8b49177a2cd419b80018002233200ac0c309be01140188569002a2cac59a88cf11ee01dc81c8ac6802b))) (q (q (ReplayFast.packedGroup 4 0x108c6038bf90032233c9c78a4c801f0144001400b80163164028800d001e3142005c00b0032295a005c00d18a2002c007c08f0001002e00780070015003e60480c3001a31442cd8c53008a00240938cb301861abc02280230836494c04a8c44801b0044006807f0012003c06180010ef20cdc028801914c22094038400f801a002400d800f002d0046061800d000a00640048a57002e0114007c1270ef20cdc26d81512c8e20bc44388db02ea05cc80d80970a26145406b83df08a21ffc0378035006e00e4599400d800a2efc061804500fe000400996f900fe00045da800f075e0032007c0511791003603f80010052005c4128ef11779002e07e92b28013002406180051696006451c804500160ebc03f8b410002016402886b716aa1f7c00b400b8006006451c805116aa030c0228017003a002a002c215014a0002001c07f000300640028001000628e45308a5d0d66260c52d800d14aa005c06186bb008a3bc46f98373015a0ea42528a291c222932006c05700f2005c072910f14990016061800f0006295c00886b5000a027c0008a6102fa296c0c7864914b2003495081bb24f500460018001001e030c0228a6114ae29341d780bb14aa12a402e8016801f000c52e4005800628a40878003818600140dc8002800b001400180010176) (ReplayFast.packedGroup 2 0x24357801128c2030c0038017008a3fd4467808317f2527a005c0c3000e005c041800b0176003c022800d0d5e008c00880131816311c0438c608027030c00b8083008a166c7fa88cd119e23840098c07189e555c6244013800e2fe47d78c130836319a008c0c3000e005c041800b0176003c0228009075e)) (q (ReplayFast.packedGroup 1 0x24047800100a20dcca4f8109011203a400c8ad9094a02340b08a288017001c07e800380161c0c001400b801a002c000808f18b9002e00580bb001e) (ReplayFast.packedGroup 0 0x14001800d00160cc40618007008a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42428 : (runProg 6 (evenMask 217) (s42428,get4 s42428 0) p42428).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1500 := (m.sepC 29 (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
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
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h64 h69 h84 h86 h90 h91 h93 h96 h100 h107 h108
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s42428 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3355,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z739 71),(R Z4602 u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5598 u32 32) u96 96),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6746,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3569,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z941 u20 20),(R Z4870 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1987 7),Z5744,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2719,(R Z6999 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u1 Z402 1),Z3776,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1146 7),(R Z5028 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2171,Z5855,Z2171,Z2171⟩,⟨Z2877,(R Z7238 u28 28),Z2877,Z2877⟩⟩,⟨⟨Z578,(R (R Z4071 u32 32) u96 96),Z578,Z578⟩,⟨(R Z1579 u29 29),(R Z5391 u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2423,Z6358,Z2423,Z2423⟩,⟨(R u121 Z3055 121),(R Z7742 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3415,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z779 u32 32),Z4714,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1894,(R (R Z5614 u32 32) u96 96),Z1894,Z1894⟩,⟨Z2642,(R Z6840 u28 28),Z2642,Z2642⟩⟩,⟨⟨(R Z295 u69 69),Z3641,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1006 84),Z4893,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2023 71),Z5786,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2770 u125 125),Z7050,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z452,Z3818,Z452,Z452⟩,⟨(R (R Z1205 u20 20) u22 22),Z5050,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u108 Z2284 108),Z5966,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨Z2912,Z7314,Z2912,Z2912⟩⟩,⟨⟨(R u93 Z628 93),(R Z4330 u91 91),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1701 65),(R Z5407 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2453 u107 107),Z6446,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨(R u126 Z3204 126),Z7811,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3449,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z811,(R Z4795 u90 90),Z811,Z811⟩,⟨(R Z1922 u69 69),(R (R Z5630 u32 32) u96 96),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2663,Z6890,Z2663,Z2663⟩⟩,⟨⟨(R u71 Z328 71),Z3689,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1022 84),(R Z4949 u90 90),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u100 Z2062 100),(R Z5808 u107 107),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2830,(R Z7118 u28 28),Z2830,Z2830⟩⟩,⟨⟨Z488,Z3858,Z488,Z488⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2334,Z6058,Z2334,Z2334⟩,⟨(R u57 Z2941 57),(R Z7445 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z663,(R (R Z4439 u32 32) u96 96),Z663,Z663⟩,⟨(R u100 Z1741 100),(R (R (R Z5438 u32 32) u91 91) u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2495,(R Z6550 u28 28),Z2495,Z2495⟩,Z3256⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3506,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z884,(R (R Z4837 u32 32) u96 96),Z884,Z884⟩,⟨Z1957,(R (R Z5646 u32 32) u96 96),Z1957,Z1957⟩,⟨Z2697,Z6931,Z2697,Z2697⟩⟩,⟨⟨(R u7 Z344 7),Z3733,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u86 Z1114 86),(R (R Z4988 u32 32) u96 96),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2097 57),Z5831,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2857,Z7166,Z2857,Z2857⟩⟩,⟨⟨(R Z541 u107 107),(R Z3911 u90 90),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u93 Z1484 93),(R Z5372 u90 90),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u126 Z2393 126),(R Z6194 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7590 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4465 u32 32) u96 96),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R Z1787 u36 36),(R Z5492 u91 91),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2541 121),Z6650,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3373,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z746 71),(R Z4614 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5602 u32 32) u96 96),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2611,Z6755,Z2611,Z2611⟩⟩,⟨⟨Z269,Z3575,Z269,Z269⟩,⟨(R u84 Z947 84),(R Z4875 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1995 7),Z5752,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7022,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z422 65),Z3786,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1161 71),Z5032,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2202,Z5861,Z2202,Z2202⟩,⟨Z2888,(R Z7250 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u108 Z585 108),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1659,(R Z5395 u90 90),Z1659,Z1659⟩,⟨Z2429,Z6382,Z2429,Z2429⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7751 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z785,(R (R Z4738 u32 32) u96 96),Z785,Z785⟩,⟨Z1899,(R (R (R Z5618 u32 32) u96 96) u107 107),Z1899,Z1899⟩,⟨Z2647,(R Z6846 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 Z306 7),Z3647,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1010 84),Z4899,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2044,(R Z5790 u107 107),Z2044,Z2044⟩,⟨(R u126 (R u86 Z2807 86) 126),(R Z7072 u28 28),(R u126 (R u86 Z2807 86) 126),(R u126 (R u86 Z2807 86) 126)⟩⟩,⟨⟨Z458,Z3825,Z458,Z458⟩,⟨(R u86 Z1212 86),Z5056,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R u108 (R Z2291 u107 107) 108),Z5986,(R u108 (R Z2291 u107 107) 108),(R u108 (R Z2291 u107 107) 108)⟩,⟨Z2920,Z7340,Z2920,Z2920⟩⟩,⟨⟨(R u93 Z635 93),(R Z4359 u91 91),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1712,(R Z5411 u90 90),Z1712,Z1712⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6498,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3211,Z7832,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3472,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z825 1),(R (R (R Z4800 u32 32) u91 91) u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1928,(R (R Z5634 u32 32) u96 96),Z1928,Z1928⟩,⟨Z2667,Z6894,Z2667,Z2667⟩⟩,⟨⟨(R u71 Z332 71),Z3694,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 (R u86 Z1051 86) 93),(R Z4960 u91 91),(R u93 (R u86 Z1051 86) 93),(R u93 (R u86 Z1051 86) 93)⟩,⟨Z2070,(R Z5813 u107 107),Z2070,Z2070⟩,⟨Z2836,(R Z7130 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R Z492 u90 90),Z3862,(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u30 Z1305 30),(R (R (R Z5345 u32 32) u90 90) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2344 u125 125),Z6118,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7451 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z679,(R (R Z4446 u32 32) u96 96),Z679,Z679⟩,⟨(R u100 Z1750 100),(R (R (R Z5442 u32 32) u91 91) u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2500,Z6570,Z2500,Z2500⟩,(R Z3260 u125 125)⟩⟩,⟨⟨⟨Z141,Z3522,Z141,Z141⟩,⟨(R u84 Z894 84),Z4855,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1965,(R (R Z5650 u32 32) u96 96),Z1965,Z1965⟩,⟨(R u84 Z2701 84),(R Z6961 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R u71 Z364 71),Z3739,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u86 Z1124 86) u94 94),Z5011,(R (R u86 Z1124 86) u94 94),(R (R u86 Z1124 86) u94 94)⟩,⟨(R u121 Z2117 121),Z5837,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2862,Z7193,Z2862,Z2862⟩⟩,⟨⟨Z546,(R (R Z3997 u32 32) u96 96),Z546,Z546⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5377 u90 90),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2402,Z6250,Z2402,Z2402⟩,⟨(R u57 Z3019 57),(R Z7595 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4539,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1792 100),(R Z5496 u91 91),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 Z2548 121),Z6686,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3380,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z754,Z4635,Z754,Z754⟩,⟨(R u108 (R u100 Z1862 100) 108),(R (R Z5606 u32 32) u96 96),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨Z2620,Z6762,Z2620,Z2620⟩⟩,⟨⟨Z286,Z3609,Z286,Z286⟩,⟨(R u84 Z998 84),Z4881,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2010 71),Z5761,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2751,Z7037,Z2751,Z2751⟩⟩,⟨⟨(R u65 Z430 65),Z3795,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),Z5040,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2210 u44 44),Z5867,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7256 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4282 u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u1 Z1669 1),(R Z5399 u90 90),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2437,Z6406,Z2437,Z2437⟩,⟨(R u108 Z3103 108),(R Z7760 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3434,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z799,Z4747,Z799,Z799⟩,⟨Z1905,(R (R (R Z5622 u32 32) u96 96) u107 107),Z1905,Z1905⟩,⟨Z2655,Z6868,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z315 7),Z3663,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1014 84),Z4903,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z2052 u36 36),(R Z5796 u107 107),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 Z2815 126),Z7079,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z462,Z3829,Z462,Z462⟩,⟨(R u86 Z1224 86),(R (R Z5319 u90 90) u91 91),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6002,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z2925,(R Z7359 u28 28),Z2925,Z2925⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z4427 u32 32) u96 96),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1730,(R Z5415 u90 90),Z1730,Z1730⟩,⟨Z2482,Z6514,Z2482,Z2482⟩,(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4829 u32 32) u96 96) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5638 u32 32) u96 96),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z2689 u20 20) u36 36),Z6899,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z336 7),Z3710,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 (R u86 Z1058 86) 93),(R (R Z4980 u32 32) u96 96),(R u93 (R u86 Z1058 86) 93),(R u93 (R u86 Z1058 86) 93)⟩,⟨(R u100 Z2074 100),Z5817,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2847,(R Z7136 u28 28),Z2847,Z2847⟩⟩,⟨⟨Z503,Z3868,Z503,Z503⟩,⟨Z1358,(R (R (R Z5349 u32 32) u90 90) u96 96),Z1358,Z1358⟩,⟨(R u126 Z2377 126),Z6142,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u121 Z2953 121),(R Z7491 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z685,(R (R Z4451 u32 32) u96 96),Z685,Z685⟩,⟨(R u100 Z1754 100),(R Z5472 u91 91),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2512 57),Z6590,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R u126 Z3292 126)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3547,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z906 84),Z4862,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1973,(R Z5723 u107 107),Z1973,Z1973⟩,⟨(R u84 Z2705 84),Z6976,(R u84 Z2705 84),(R u84 Z2705 84)⟩⟩,⟨⟨(R u71 Z368 71),Z3756,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1129,Z5018,Z1129,Z1129⟩,⟨Z2136,Z5842,Z2136,Z2136⟩,⟨Z2866,Z7200,Z2866,Z2866⟩⟩,⟨⟨Z557,(R Z4015 u107 107),Z557,Z557⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5381 u90 90),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2406,Z6294,Z2406,Z2406⟩,⟨(R u57 Z3029 57),Z7617,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4555 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1845 100),(R Z5501 u91 91),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2560,Z6713,Z2560,Z2560⟩,Z3333⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z769,Z4671,Z769,Z769⟩,⟨Z1871,(R (R Z5610 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2632,Z6790,Z2632,Z2632⟩⟩,⟨⟨(R u86 Z290 86),Z3620,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R u84 Z1002 84),Z4889,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2018 71),Z5777,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2764,Z7045,Z2764,Z2764⟩⟩,⟨⟨Z443,Z3803,Z443,Z443⟩,⟨(R u71 Z1175 71),Z5045,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z5872,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z2908,Z7277,Z2908,Z2908⟩⟩,⟨⟨Z621,(R Z4310 u90 90),Z621,Z621⟩,⟨(R u65 Z1694 65),(R Z5403 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2449 u107 107),Z6422,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3119,(R Z7768 u28 28),Z3119,Z3119⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3443,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z807 u96 96),(R (R (R Z4786 u32 32) u90 90) u96 96),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1914,(R (R Z5626 u32 32) u96 96),Z1914,Z1914⟩,⟨Z2659,Z6886,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),Z3672,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1018 84),(R Z4944 u90 90),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u100 Z2057 100),(R Z5802 u107 107),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨Z2826,Z7102,Z2826,Z2826⟩⟩,⟨⟨Z477,Z3837,Z477,Z477⟩,⟨(R u57 Z1244 57),(R (R Z5323 u90 90) u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2323,Z6022,Z2323,Z2323⟩,⟨Z2929,(R Z7413 u28 28),Z2929,Z2929⟩⟩,⟨⟨(R u30 Z655 30),(R (R (R Z4433 u32 32) u96 96) u107 107),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1736 u36 36),(R (R (R (R Z5434 u32 32) u91 91) u96 96) u107 107),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2488,(R Z6534 u28 28),Z2488,Z2488⟩,Z3246⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3500,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z854 65),(R (R Z4833 u32 32) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1952,(R (R Z5642 u32 32) u96 96),Z1952,Z1952⟩,⟨Z2693,Z6923,Z2693,Z2693⟩⟩,⟨⟨(R u7 Z340 7),Z3716,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u86 Z1106 86),(R (R Z4984 u32 32) u96 96),(R u86 Z1106 86),(R u86 Z1106 86)⟩,⟨Z2083,Z5823,Z2083,Z2083⟩,⟨Z2853,Z7155,Z2853,Z2853⟩⟩,⟨⟨Z515,Z3882,Z515,Z515⟩,⟨(R Z1365 u28 28),(R Z5367 u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2386 126),Z6174,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u121 Z2961 121),(R Z7568 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z693,(R (R Z4458 u32 32) u96 96),Z693,Z693⟩,⟨Z1763,(R (R Z5478 u91 91) u107 107),Z1763,Z1763⟩,⟨(R u57 Z2524 57),Z6622,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3563,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z932,Z4866,Z932,Z932⟩,⟨Z1977,Z5737,Z1977,Z1977⟩,⟨(R u100 Z2709 100),(R Z6993 u28 28),(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨Z387,Z3760,Z387,Z387⟩,⟨(R u7 Z1139 7),(R Z5022 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5850,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z2873,(R Z7217 u28 28),Z2873,Z2873⟩⟩,⟨⟨Z573,Z4046,Z573,Z573⟩,⟨Z1572,(R (R Z5385 u90 90) u107 107),Z1572,Z1572⟩,⟨Z2411,Z6322,Z2411,Z2411⟩,⟨(R u57 Z3033 57),(R Z7647 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4579,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5505 u91 91),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨Z2576,Z6739,Z2576,Z2576⟩,Z3341⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z740 71),(R Z4606 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R (R Z5599 u32 32) u96 96) u107 107),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2607,Z6749,Z2607,Z2607⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3570,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z942 u20 20),(R Z4871 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1990 7),Z5745,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2735,Z7003,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z415 65),Z3778,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1148 7),Z5029,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u108 Z2175 108),Z5856,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z2878,Z7247,Z2878,Z2878⟩⟩,⟨⟨(R u108 Z579 108),Z4082,(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u93 Z1594 93),(R Z5392 u90 90),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2425,(R Z6362 u28 28),Z2425,Z2425⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7743 u28 28),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3422,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z780,Z4723,Z780,Z780⟩,⟨Z1895,(R (R Z5615 u32 32) u96 96),Z1895,Z1895⟩,⟨Z2644,(R Z6841 u28 28),Z2644,Z2644⟩⟩,⟨⟨(R u7 Z302 7),Z3642,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1007 84),Z4894,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2024,Z5787,Z2024,Z2024⟩,⟨(R u126 Z2800 126),Z7051,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z453,Z3821,Z453,Z453⟩,⟨(R (R Z1206 u22 22) u32 32),Z5053,(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z5970,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z2913,(R Z7322 u28 28),Z2913,Z2913⟩⟩,⟨⟨Z629,(R (R Z4334 u91 91) u107 107),Z629,Z629⟩,⟨(R u65 Z1703 65),(R Z5408 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2454,Z6474,Z2454,Z2454⟩,⟨(R u126 Z3205 126),Z7826,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3469,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z814 1),(R Z4796 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1923 u69 69),(R (R Z5631 u32 32) u96 96),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2664,(R Z6891 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 Z329 71),Z3690,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1023,(R Z4950 u90 90),Z1023,Z1023⟩,⟨(R u100 Z2067 100),(R Z5809 u107 107),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2832,Z7123,Z2832,Z2832⟩⟩,⟨⟨(R Z489 u90 90),Z3859,(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R u30 Z1293 30),(R (R (R Z5342 u32 32) u90 90) u96 96),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2336,(R Z6062 u28 28),Z2336,Z2336⟩,⟨(R u57 Z2945 57),(R Z7446 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z4442 u32 32) u96 96),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1743,(R (R (R Z5439 u32 32) u91 91) u96 96),Z1743,Z1743⟩,⟨(R u108 Z2497 108),(R Z6558 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3257⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3517,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z887 u20 20) u22 22),(R Z4850 u107 107),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1959,(R (R Z5647 u32 32) u96 96),Z1959,Z1959⟩,⟨(R u100 Z2698 100),Z6934,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u71 Z361 71),Z3735,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u86 Z1118 86),(R (R Z4989 u32 32) u96 96),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R u57 Z2099 57),Z5834,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2858,(R Z7178 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R (R Z3923 u32 32) u96 96),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨(R u93 Z1485 93),(R Z5374 u90 90),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2394 126),Z6206,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7591 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4466 u32 32) u96 96),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1788 u36 36),(R Z5493 u91 91),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2542 121),Z6654,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3321⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3375,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),(R Z4619 u107 107),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5603 u32 32) u96 96),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2612,Z6757,Z2612,Z2612⟩⟩,⟨⟨(R Z270 u22 22),Z3578,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u84 Z950 84),Z4876,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1996 7),(R Z5753 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7024,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),Z3789,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),Z5033,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2204,Z5862,Z2204,Z2204⟩,⟨Z2897,(R Z7252 u28 28),Z2897,Z2897⟩⟩,⟨⟨(R u108 Z587 108),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R u1 Z1663 1),(R Z5396 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2430,Z6390,Z2430,Z2430⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7753 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3428,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z788,Z4744,Z788,Z788⟩,⟨Z1900,(R (R (R Z5619 u32 32) u96 96) u107 107),Z1900,Z1900⟩,⟨Z2649,(R Z6847 u28 28),Z2649,Z2649⟩⟩,⟨⟨(R u7 Z309 7),Z3649,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1011 84),Z4900,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z2045,(R Z5791 u107 107),Z2045,Z2045⟩,⟨(R u126 Z2809 126),Z7073,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z459,Z3826,Z459,Z459⟩,⟨(R u84 Z1215 84),(R (R (R (R Z5314 u32 32) u90 90) u91 91) u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2295,(R Z5990 u28 28),Z2295,Z2295⟩,⟨Z2921,Z7347,Z2921,Z2921⟩⟩,⟨⟨(R u93 Z637 93),(R Z4366 u91 91),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1718,(R Z5412 u90 90),Z1718,Z1718⟩,⟨(R (R Z2479 u44 44) u64 64),Z6502,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3231,Z7852,Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3475,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z827 1),(R Z4802 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1931,(R (R Z5635 u32 32) u96 96),Z1931,Z1931⟩,⟨Z2668,Z6895,Z2668,Z2668⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3696,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u86 Z1053 86),(R Z4961 u91 91),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2071,(R Z5814 u107 107),Z2071,Z2071⟩,⟨Z2837,(R Z7132 u28 28),Z2837,Z2837⟩⟩,⟨⟨Z493,Z3863,Z493,Z493⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5346 u32 32) u90 90) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2345 u125 125),Z6126,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u121 Z2949 121),(R Z7452 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z680,(R (R Z4447 u32 32) u96 96),Z680,Z680⟩,⟨(R u100 Z1751 100),(R Z5462 u91 91),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2504,Z6574,Z2504,Z2504⟩,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3524,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u86 Z897 86),Z4856,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1966,(R (R Z5651 u32 32) u96 96),Z1966,Z1966⟩,⟨(R u100 (R u84 Z2702 84) 100),Z6968,(R u100 (R u84 Z2702 84) 100),(R u100 (R u84 Z2702 84) 100)⟩⟩,⟨⟨(R u71 Z365 71),Z3750,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R u86 Z1126 86) u94 94),Z5015,(R (R u86 Z1126 86) u94 94),(R (R u86 Z1126 86) u94 94)⟩,⟨(R u121 Z2119 121),Z5838,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2863,Z7195,Z2863,Z2863⟩⟩,⟨⟨Z547,(R (R Z3998 u32 32) u96 96),Z547,Z547⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5378 u90 90),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2403,(R Z6254 u28 28),Z2403,Z2403⟩,⟨(R u57 Z3020 57),(R Z7596 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4543,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1794 100),(R Z5497 u91 91),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u121 Z2550 121),Z6702,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z758,Z4647,Z758,Z758⟩,⟨(R u100 Z1863 100),(R (R Z5607 u32 32) u96 96),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2623,Z6763,Z2623,Z2623⟩⟩,⟨⟨(R u86 Z287 86),Z3610,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u84 Z999 84),Z4882,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2012 71),Z5766,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2757,Z7038,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z431 65),Z3799,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1171 71),Z5041,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2212 u44 44),Z5868,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R (R Z2904 u54 54) u64 64),Z7260,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z593,(R Z4286 u90 90),Z593,Z593⟩,⟨(R u1 Z1672 1),(R Z5400 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2441,(R Z6410 u28 28),Z2441,Z2441⟩,⟨(R u108 Z3107 108),(R Z7761 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3437,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z802,Z4748,Z802,Z802⟩,⟨Z1908,(R (R (R Z5623 u32 32) u96 96) u107 107),Z1908,Z1908⟩,⟨Z2656,Z6882,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z316 7),Z3665,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1015 84),(R (R Z4937 u90 90) u91 91),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z2053 u36 36),(R Z5797 u107 107),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u86 Z2816 86) 126),Z7080,(R u126 (R u86 Z2816 86) 126),(R u126 (R u86 Z2816 86) 126)⟩⟩,⟨⟨Z465,Z3830,Z465,Z465⟩,⟨(R u84 Z1227 84),(R (R Z5320 u90 90) u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6006,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z2926,(R Z7360 u28 28),Z2926,Z2926⟩⟩,⟨⟨Z652,(R (R Z4429 u32 32) u96 96),Z652,Z652⟩,⟨Z1731,(R Z5416 u90 90),Z1731,Z1731⟩,⟨(R u108 Z2485 108),Z6522,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3243⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3495,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z847 65),(R (R Z4830 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5639 u32 32) u96 96),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R Z2690 u20 20) u36 36),Z6900,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z337 7),Z3712,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1067 93),(R (R Z4981 u32 32) u96 96),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u100 Z2075 100),Z5818,(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z2848,Z7140,Z2848,Z2848⟩⟩,⟨⟨Z509,Z3875,Z509,Z509⟩,⟨(R Z1362 u28 28),(R (R (R Z5350 u32 32) u90 90) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2380 126),Z6158,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u121 Z2955 121),(R Z7522 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z687,(R (R Z4453 u32 32) u96 96),Z687,Z687⟩,⟨Z1755,(R (R Z5473 u91 91) u107 107),Z1755,Z1755⟩,⟨(R u57 Z2518 57),Z6594,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R u126 Z3293 126)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3548,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u86 Z909 86),Z4863,(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1974,Z5730,Z1974,Z1974⟩,⟨(R u100 Z2706 100),Z6977,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u71 Z369 71),Z3757,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1132 7),Z5019,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2145,Z5846,Z2145,Z2145⟩,⟨Z2868,Z7201,Z2868,Z2868⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4023,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5382 u90 90) u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2407,Z6298,Z2407,Z2407⟩,⟨(R u57 Z3030 57),Z7630,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4558,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5502 u91 91),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2563,Z6731,Z2563,Z2563⟩,Z3335⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3388,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z771,Z4683,Z771,Z771⟩,⟨Z1879,(R (R Z5611 u32 32) u96 96),Z1879,Z1879⟩,⟨Z2634,(R Z6808 u28 28),Z2634,Z2634⟩⟩,⟨⟨Z291,Z3632,Z291,Z291⟩,⟨(R u84 Z1003 84),Z4890,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2019 71),Z5780,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2766 u125 125),Z7046,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z444,Z3805,Z444,Z444⟩,⟨Z1177,Z5046,Z1177,Z1177⟩,⟨(R u108 Z2281 108),Z5954,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z2909,Z7286,Z2909,Z2909⟩⟩,⟨⟨(R Z623 u29 29),(R (R (R Z4317 u32 32) u91 91) u96 96),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u65 Z1695 65),(R Z5404 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2450 u107 107),Z6430,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨(R u126 Z3200 126),Z7771,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3445,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z808 u96 96),(R Z4788 u90 90),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R Z1919 u69 69),(R (R Z5627 u32 32) u96 96),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2660,Z6887,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z321 71),Z3674,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1019 84),(R Z4946 u90 90),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2058,(R Z5804 u107 107),Z2058,Z2058⟩,⟨Z2827,Z7104,Z2827,Z2827⟩⟩,⟨⟨Z479,Z3839,Z479,Z479⟩,⟨(R u57 Z1250 57),(R (R Z5324 u90 90) u91 91),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2325,Z6026,Z2325,Z2325⟩,⟨Z2930,Z7418,Z2930,Z2930⟩⟩,⟨⟨Z657,(R (R (R Z4434 u32 32) u96 96) u107 107),Z657,Z657⟩,⟨(R Z1738 u36 36),(R (R (R Z5435 u32 32) u91 91) u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2489,(R Z6538 u28 28),Z2489,Z2489⟩,Z3247⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3501,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z859,(R (R Z4834 u32 32) u96 96),Z859,Z859⟩,⟨Z1953,(R (R Z5643 u32 32) u96 96),Z1953,Z1953⟩,⟨Z2694,Z6925,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z341 7),Z3718,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u86 Z1108 86),(R (R Z4985 u32 32) u96 96),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u57 Z2086 57),Z5824,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2854,Z7158,Z2854,Z2854⟩⟩,⟨⟨Z519,Z3883,Z519,Z519⟩,⟨(R Z1366 u28 28),(R Z5368 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 Z2388 126),Z6182,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u121 Z2962 121),(R Z7578 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z696,(R (R Z4459 u32 32) u96 96),Z696,Z696⟩,⟨Z1765,(R (R Z5479 u91 91) u107 107),Z1765,Z1765⟩,⟨(R u57 Z2525 57),Z6634,(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R Z3315 u96 96)⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3564,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z935,Z4867,Z935,Z935⟩,⟨(R u7 Z1981 7),Z5738,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u84 Z2710 84),(R Z6995 u28 28),(R u84 Z2710 84),(R u84 Z2710 84)⟩⟩,⟨⟨(R u1 Z389 1),Z3762,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1141 7),(R Z5023 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5851,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2874,Z7224,Z2874,Z2874⟩⟩,⟨⟨Z574,(R Z4058 u90 90),Z574,Z574⟩,⟨(R (R Z1574 u29 29) u32 32),(R (R Z5388 u90 90) u107 107),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2413,Z6330,Z2413,Z2413⟩,⟨(R u57 Z3034 57),(R Z7692 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4586,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u100 Z1850 100),(R Z5506 u91 91),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6741,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3359,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z742 71),(R Z4607 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1856 100),(R (R Z5600 u32 32) u96 96),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2608,Z6751,Z2608,Z2608⟩⟩,⟨⟨Z247,Z3572,Z247,Z247⟩,⟨Z943,(R Z4872 u107 107),Z943,Z943⟩,⟨(R u7 Z1992 7),Z5748,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7011,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z418 65),Z3780,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1149 7),Z5030,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u108 Z2177 108),Z5858,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2884,(R Z7248 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4254 u90 90) u91 91),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u93 Z1595 93),(R Z5393 u90 90),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2426,Z6370,Z2426,Z2426⟩,⟨Z3071,(R Z7745 u28 28),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3424,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z782 u32 32),Z4727,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1897,(R (R Z5616 u32 32) u96 96),Z1897,Z1897⟩,⟨Z2645,(R Z6843 u28 28),Z2645,Z2645⟩⟩,⟨⟨(R u7 Z304 7),Z3644,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1008 84),Z4895,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2030,Z5788,Z2030,Z2030⟩,⟨(R u126 Z2803 126),Z7063,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z454,Z3823,Z454,Z454⟩,⟨(R (R Z1207 u20 20) u32 32),Z5054,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u108 (R u100 Z2286 100) 108),Z5974,(R u108 (R u100 Z2286 100) 108),(R u108 (R u100 Z2286 100) 108)⟩,⟨Z2914,Z7337,Z2914,Z2914⟩⟩,⟨⟨(R u93 Z631 93),(R Z4342 u91 91),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1704 65),(R Z5409 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2463,Z6486,Z2463,Z2463⟩,⟨(R u126 Z3207 126),Z7830,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3470,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z817 1),(R Z4797 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,(R (R Z5632 u32 32) u96 96),Z1924,Z1924⟩,⟨Z2665,Z6892,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z330 71),Z3691,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z4951 u90 90),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨(R u100 Z2068 100),(R Z5810 u107 107),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2833,(R Z7128 u28 28),Z2833,Z2833⟩⟩,⟨⟨(R Z490 u90 90),Z3860,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u30 Z1294 30),(R (R (R (R Z5343 u32 32) u90 90) u96 96) u107 107),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2339,Z6094,Z2339,Z2339⟩,⟨(R u57 Z2946 57),(R Z7448 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4443 u32 32) u96 96),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1744,(R (R (R Z5440 u32 32) u91 91) u96 96),Z1744,Z1744⟩,⟨(R u108 Z2498 108),(R Z6562 u28 28),(R u108 Z2498 108),(R u108 Z2498 108)⟩,(R Z3258 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3519,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z888 u20 20),Z4853,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1960,(R (R Z5648 u32 32) u96 96),Z1960,Z1960⟩,⟨(R u84 Z2699 84),(R Z6936 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩⟩,⟨⟨(R u71 Z362 71),Z3737,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u86 Z1121 86),(R (R Z4990 u32 32) u96 96),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨(R u57 Z2102 57),Z5835,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2859,Z7189,Z2859,Z2859⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z3986 u90 90),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨(R u93 Z1487 93),(R Z5375 u90 90),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2396,Z6222,Z2396,Z2396⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7592 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4467 u32 32) u96 96),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1790 u36 36),(R Z5494 u91 91),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2544 121),Z6666,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3376,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),Z4623,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1860 100),(R (R Z5604 u32 32) u96 96),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2613,Z6759,Z2613,Z2613⟩⟩,⟨⟨(R Z271 u22 22),Z3579,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R Z969 u91 91),Z4877,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1997 7),(R Z5754 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2745 u61 61),Z7026,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u65 Z427 65),Z3793,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1165 71),Z5035,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2207,Z5864,Z2207,Z2207⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7254 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4274 u90 90),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u1 Z1666 1),(R Z5397 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2431,Z6394,Z2431,Z2431⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7754 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3430,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z795,Z4745,Z795,Z795⟩,⟨Z1902,(R (R (R Z5620 u32 32) u96 96) u107 107),Z1902,Z1902⟩,⟨Z2651,Z6851,Z2651,Z2651⟩⟩,⟨⟨(R u7 Z312 7),Z3651,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1012 84),Z4901,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2046,(R Z5793 u107 107),Z2046,Z2046⟩,⟨(R u126 Z2812 126),Z7075,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z460,Z3827,Z460,Z460⟩,⟨(R u86 (R u84 Z1220 84) 86),(R (R Z5317 u90 90) u91 91),(R u86 (R u84 Z1220 84) 86),(R u86 (R u84 Z1220 84) 86)⟩,⟨Z2310,Z5994,Z2310,Z2310⟩,⟨Z2922,(R Z7354 u28 28),Z2922,Z2922⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z4425 u32 32) u96 96),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1720,(R Z5413 u90 90),Z1720,Z1720⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6506,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3488,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z840 65),(R (R Z4827 u32 32) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1937,(R (R Z5636 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2671,Z6896,Z2671,Z2671⟩⟩,⟨⟨Z334,Z3707,Z334,Z334⟩,⟨(R u93 (R u86 Z1054 86) 93),(R Z4962 u91 91),(R u93 (R u86 Z1054 86) 93),(R u93 (R u86 Z1054 86) 93)⟩,⟨Z2072,(R Z5815 u107 107),Z2072,Z2072⟩,⟨Z2838,(R Z7134 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z499,Z3864,Z499,Z499⟩,⟨Z1352,(R (R (R Z5347 u32 32) u90 90) u96 96),Z1352,Z1352⟩,⟨(R Z2346 u125 125),(R Z6130 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u121 Z2951 121),Z7456,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z682,(R (R Z4449 u32 32) u96 96),Z682,Z682⟩,⟨(R u100 Z1752 100),(R Z5463 u91 91),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2507,Z6578,Z2507,Z2507⟩,(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3545,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u86 (R u84 Z902 84) 86),Z4857,(R u86 (R u84 Z902 84) 86),(R u86 (R u84 Z902 84) 86)⟩,⟨Z1971,(R (R Z5652 u32 32) u96 96),Z1971,Z1971⟩,⟨Z2703,(R Z6972 u28 28),Z2703,Z2703⟩⟩,⟨⟨(R u71 Z366 71),Z3753,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u86 Z1127 86) u94 94),Z5016,(R (R u86 Z1127 86) u94 94),(R (R u86 Z1127 86) u94 94)⟩,⟨(R u121 Z2126 121),Z5840,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2864,Z7197,Z2864,Z2864⟩⟩,⟨⟨Z548,(R Z4013 u107 107),Z548,Z548⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5379 u90 90),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2404,Z6266,Z2404,Z2404⟩,⟨(R u57 Z3021 57),Z7600,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4551,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1797 100),(R Z5498 u91 91),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2551 121),Z6706,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3327⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z759,Z4659,Z759,Z759⟩,⟨(R u108 (R u100 Z1864 100) 108),(R (R (R Z5608 u32 32) u96 96) u107 107),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2625,(R Z6783 u28 28),Z2625,Z2625⟩⟩,⟨⟨Z288,Z3611,Z288,Z288⟩,⟨(R u84 Z1000 84),Z4887,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2013 71),Z5774,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2758,Z7040,Z2758,Z2758⟩⟩,⟨⟨Z436,Z3800,Z436,Z436⟩,⟨(R u71 Z1172 71),Z5042,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2213 u44 44),Z5869,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z2905,Z7271,Z2905,Z2905⟩⟩,⟨⟨Z599,(R Z4298 u90 90),Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5401 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2443,Z6414,Z2443,Z2443⟩,⟨(R u108 Z3116 108),(R Z7762 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3439,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z805 u96 96),Z4749,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1909,(R (R (R Z5624 u32 32) u96 96) u107 107),Z1909,Z1909⟩,⟨Z2657,Z6884,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z317 7),Z3670,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1016 84),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R Z2055 u36 36),(R Z5799 u107 107),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u86 Z2818 86) 126),Z7090,(R u126 (R u86 Z2818 86) 126),(R u126 (R u86 Z2818 86) 126)⟩⟩,⟨⟨Z467,Z3833,Z467,Z467⟩,⟨Z1235,(R (R Z5321 u90 90) u91 91),Z1235,Z1235⟩,⟨(R (R Z2319 u46 46) u61 61),Z6010,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z2927,Z7365,Z2927,Z2927⟩⟩,⟨⟨Z653,(R (R Z4430 u32 32) u96 96),Z653,Z653⟩,⟨(R Z1734 u36 36),(R (R (R Z5432 u32 32) u91 91) u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u108 Z2486 108),Z6526,(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3244⟩⟩,⟨⟨⟨Z87,Z3496,Z87,Z87⟩,⟨(R u65 Z849 65),(R (R Z4831 u32 32) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R Z5640 u32 32) u96 96),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R Z2691 u20 20) u36 36),Z6901,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z338 7),Z3713,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u86 Z1103 86),(R (R (R Z4982 u32 32) u96 96) u107 107),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2076,Z5820,Z2076,Z2076⟩,⟨Z2850,Z7147,Z2850,Z2850⟩⟩,⟨⟨Z512,Z3880,Z512,Z512⟩,⟨(R Z1363 u28 28),(R (R (R Z5351 u32 32) u90 90) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2382 126),Z6162,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R u121 Z2956 121),(R Z7526 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z689,(R (R Z4454 u32 32) u96 96),Z689,Z689⟩,⟨Z1756,(R (R Z5475 u91 91) u107 107),Z1756,Z1756⟩,⟨(R u57 Z2521 57),Z6598,(R u57 Z2521 57),(R u57 Z2521 57)⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3550,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z917,Z4864,Z917,Z917⟩,⟨Z1975,Z5731,Z1975,Z1975⟩,⟨(R u84 Z2707 84),Z6979,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u71 Z370 71),Z3758,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1135 7),Z5020,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5848,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z2869,(R Z7205 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4030,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1553,(R (R Z5383 u90 90) u107 107),Z1553,Z1553⟩,⟨Z2408,Z6306,Z2408,Z2408⟩,⟨(R u57 Z3031 57),Z7631,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4559,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u100 Z1847 100),(R Z5503 u91 91),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2564,Z6735,Z2564,Z2564⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3390,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z773,Z4706,Z773,Z773⟩,⟨Z1885,(R (R Z5612 u32 32) u96 96),Z1885,Z1885⟩,⟨Z2635,Z6815,Z2635,Z2635⟩⟩,⟨⟨(R u86 Z292 86),Z3633,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R u84 Z1004 84),Z4891,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2021 71),Z5781,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2767 u125 125),Z7047,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z447,Z3806,Z447,Z447⟩,⟨Z1182,Z5048,Z1182,Z1182⟩,⟨(R u108 (R u100 Z2282 100) 108),Z5958,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z2910,Z7292,Z2910,Z2910⟩⟩,⟨⟨(R Z625 u29 29),(R (R (R Z4318 u32 32) u91 91) u96 96),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1698 65),(R Z5405 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2451,Z6438,Z2451,Z2451⟩,⟨(R u126 Z3201 126),Z7788,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3446,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z809 u96 96),(R Z4793 u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1920 u69 69),(R (R Z5628 u32 32) u96 96),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨Z2661,Z6888,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z322 71),Z3675,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1020 84),(R Z4947 u90 90),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2059,(R Z5805 u107 107),Z2059,Z2059⟩,⟨Z2828,(R Z7108 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z484,Z3840,Z484,Z484⟩,⟨(R u57 Z1251 57),(R (R Z5325 u90 90) u91 91),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2330,Z6030,Z2330,Z2330⟩,⟨(R u57 Z2939 57),Z7420,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u30 Z658 30),(R (R (R Z4435 u32 32) u96 96) u107 107),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u100 Z1739 100),(R (R (R Z5436 u32 32) u91 91) u96 96),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2490,(R Z6542 u28 28),Z2490,Z2490⟩,Z3254⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3503,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z864,(R (R Z4835 u32 32) u96 96),Z864,Z864⟩,⟨Z1954,(R (R Z5644 u32 32) u96 96),Z1954,Z1954⟩,⟨(R u100 Z2695 100),Z6926,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u7 Z342 7),Z3719,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u86 Z1109 86),(R (R Z4986 u32 32) u96 96),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨(R u57 Z2089 57),Z5825,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2855,Z7164,Z2855,Z2855⟩⟩,⟨⟨Z520,Z3884,Z520,Z520⟩,⟨(R u84 Z1440 84),(R Z5370 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 Z2390 126),Z6186,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u121 Z2963 121),(R Z7588 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4462 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1779,(R (R Z5480 u91 91) u107 107),Z1779,Z1779⟩,⟨(R u121 Z2535 121),Z6642,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3317⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3566,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z938 u20 20),(R Z4868 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1984 7),Z5740,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u100 (R u84 Z2711 84) 100),(R Z6996 u28 28),(R u100 (R u84 Z2711 84) 100),(R u100 (R u84 Z2711 84) 100)⟩⟩,⟨⟨(R u1 Z392 1),Z3763,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1143 7),(R Z5025 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5852,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z2875,Z7226,Z2875,Z2875⟩⟩,⟨⟨(R u108 Z576 108),(R (R Z4069 u32 32) u96 96),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R Z1577 u29 29) u32 32),(R (R Z5389 u90 90) u107 107),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2418,Z6338,Z2418,Z2418⟩,⟨(R u121 Z3045 121),Z7707,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4594 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1851 100),(R Z5507 u91 91),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6743,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3372,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z745 71),(R Z4611 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1857 100),(R (R Z5601 u32 32) u96 96),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2610,(R Z6754 u28 28),Z2610,Z2610⟩⟩,⟨⟨(R Z268 u22 22),Z3574,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u84 Z944 84),(R Z4874 u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1993 7),Z5750,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7019,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z421 65),Z3782,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1158 71),Z5031,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2187,Z5860,Z2187,Z2187⟩,⟨Z2885,(R Z7249 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u108 Z582 108),(R (R (R Z4261 u32 32) u90 90) u96 96),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5394 u90 90),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2427,Z6374,Z2427,Z2427⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7749 u28 28),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3425,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z783 u32 32),Z4730,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1898,(R (R (R Z5617 u32 32) u96 96) u107 107),Z1898,Z1898⟩,⟨Z2646,(R Z6845 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u7 Z305 7),Z3645,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1009 84),Z4897,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2038,(R Z5789 u107 107),Z2038,Z2038⟩,⟨(R u126 Z2806 126),Z7069,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z456,Z3824,Z456,Z456⟩,⟨(R u86 (R u84 Z1209 84) 86),Z5055,(R u86 (R u84 Z1209 84) 86),(R u86 (R u84 Z1209 84) 86)⟩,⟨(R u108 (R u100 Z2288 100) 108),Z5978,(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z2916,Z7338,Z2916,Z2916⟩⟩,⟨⟨Z632,(R Z4350 u91 91),Z632,Z632⟩,⟨Z1706,(R Z5410 u90 90),Z1706,Z1706⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6494 u28 28),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),Z7831,(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3471,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z823 1),(R Z4798 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1925,(R (R Z5633 u32 32) u96 96),Z1925,Z1925⟩,⟨Z2666,Z6893,Z2666,Z2666⟩⟩,⟨⟨(R u71 Z331 71),Z3692,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1049 u29 29),(R (R (R Z4953 u32 32) u91 91) u96 96),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u100 Z2069 100),(R Z5812 u107 107),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2834,(R Z7129 u28 28),Z2834,Z2834⟩⟩,⟨⟨(R Z491 u90 90),Z3861,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1296,(R (R (R Z5344 u32 32) u90 90) u96 96),Z1296,Z1296⟩,⟨(R Z2342 u125 125),Z6102,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u57 Z2947 57),(R Z7450 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u30 Z669 30),(R (R Z4445 u32 32) u96 96),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u100 Z1749 100),(R (R (R Z5441 u32 32) u91 91) u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u108 Z2499 108),(R Z6566 u28 28),(R u108 Z2499 108),(R u108 Z2499 108)⟩,(R Z3259 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3521,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u86 (R u84 Z891 84) 86),Z4854,(R u86 (R u84 Z891 84) 86),(R u86 (R u84 Z891 84) 86)⟩,⟨Z1963,(R (R Z5649 u32 32) u96 96),Z1963,Z1963⟩,⟨(R u100 Z2700 100),Z6940,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z363 71),Z3738,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R u86 Z1123 86) u94 94),Z5010,(R (R u86 Z1123 86) u94 94),(R (R u86 Z1123 86) u94 94)⟩,⟨(R u121 Z2115 121),Z5836,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2860,(R Z7192 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R Z3990 u91 91),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R u93 Z1490 93),(R Z5376 u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2401,Z6226,Z2401,Z2401⟩,⟨Z3018,(R Z7594 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z705,Z4523,Z705,Z705⟩,⟨Z1791,(R Z5495 u91 91),Z1791,Z1791⟩,⟨(R u121 Z2547 121),Z6682,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3378,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z4627,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R (R Z5605 u32 32) u96 96),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2619,Z6761,Z2619,Z2619⟩⟩,⟨⟨(R u86 Z285 86),Z3606,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R u84 Z997 84),Z4878,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2007 71),(R Z5759 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2748,Z7035,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z428 65),Z3794,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),Z5038,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2209,Z5866,Z2209,Z2209⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7255 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4278 u90 90) u107 107),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u1 Z1668 1),(R Z5398 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2435,Z6398,Z2435,Z2435⟩,⟨Z3102,(R Z7756 u28 28),Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z35,Z3433,Z35,Z35⟩,⟨Z797,Z4746,Z797,Z797⟩,⟨Z1903,(R (R (R Z5621 u32 32) u96 96) u107 107),Z1903,Z1903⟩,⟨Z2652,Z6866,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z314 7),Z3661,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1013 84),Z4902,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2050,(R Z5794 u107 107),Z2050,Z2050⟩,⟨(R u126 (R u86 Z2813 86) 126),Z7077,(R u126 (R u86 Z2813 86) 126),(R u126 (R u86 Z2813 86) 126)⟩⟩,⟨⟨Z461,Z3828,Z461,Z461⟩,⟨(R u86 (R u84 Z1221 84) 86),(R (R (R Z5318 u90 90) u91 91) u107 107),(R u86 (R u84 Z1221 84) 86),(R u86 (R u84 Z1221 84) 86)⟩,⟨Z2313,Z5998,Z2313,Z2313⟩,⟨Z2924,(R Z7357 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u93 Z644 93),(R (R Z4426 u32 32) u96 96),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1729,(R Z5414 u90 90),Z1729,Z1729⟩,⟨(R u108 Z2481 108),Z6510,(R u108 Z2481 108),(R u108 Z2481 108)⟩,(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3489,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z843 65),(R (R Z4828 u32 32) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5637 u32 32) u96 96),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2677,Z6898,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z335 7),Z3708,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u86 Z1056 86),(R Z4964 u91 91),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨(R u100 Z2073 100),(R Z5816 u107 107),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2846,(R Z7135 u28 28),Z2846,Z2846⟩⟩,⟨⟨Z500,Z3866,Z500,Z500⟩,⟨Z1353,(R (R (R Z5348 u32 32) u90 90) u96 96),Z1353,Z1353⟩,⟨(R Z2347 u125 125),Z6134,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u121 Z2952 121),Z7471,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z683,(R (R Z4450 u32 32) u96 96),Z683,Z683⟩,⟨(R u100 Z1753 100),(R Z5471 u91 91),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2509 57),Z6582,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R u126 Z3291 126)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3546,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u86 (R u84 Z903 84) 86),Z4858,(R u86 (R u84 Z903 84) 86),(R u86 (R u84 Z903 84) 86)⟩,⟨Z1972,Z5715,Z1972,Z1972⟩,⟨(R u100 Z2704 100),Z6973,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R u71 Z367 71),Z3754,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u86 Z1128 86) u94 94),Z5017,(R (R u86 Z1128 86) u94 94),(R (R u86 Z1128 86) u94 94)⟩,⟨(R u121 Z2128 121),Z5841,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2865,Z7199,Z2865,Z2865⟩⟩,⟨⟨Z551,(R Z4014 u107 107),Z551,Z551⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5380 u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2405,Z6282,Z2405,Z2405⟩,⟨(R u57 Z3022 57),Z7615,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4554 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1817 u107 107),(R Z5500 u91 91),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2556,Z6710,Z2556,Z2556⟩,Z3328⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z765,Z4663,Z765,Z765⟩,⟨(R u100 Z1867 100),(R (R Z5609 u32 32) u96 96),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2629,Z6788,Z2629,Z2629⟩⟩,⟨⟨(R u86 Z289 86),Z3613,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R u84 Z1001 84),Z4888,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2016 71),Z5776,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2761,(R Z7043 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z440,Z3801,Z440,Z440⟩,⟨(R u71 Z1174 71),Z5044,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2215,Z5871,Z2215,Z2215⟩,⟨Z2907,Z7275,Z2907,Z2907⟩⟩,⟨⟨(R Z620 u29 29),(R Z4306 u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1692 65),(R Z5402 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2448 u107 107),Z6418,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨(R u108 Z3117 108),(R Z7766 u28 28),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3441,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z806,Z4750,Z806,Z806⟩,⟨Z1911,(R (R Z5625 u32 32) u96 96),Z1911,Z1911⟩,⟨Z2658,Z6885,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z3671,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1017 84),(R Z4941 u90 90),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z2056 u36 36),(R Z5800 u107 107),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨Z2825,(R Z7097 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z473,Z3835,Z473,Z473⟩,⟨(R u57 Z1239 57),(R (R Z5322 u90 90) u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6018,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z2928,(R Z7401 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z654,(R (R Z4431 u32 32) u96 96),Z654,Z654⟩,⟨(R Z1735 u36 36),(R (R (R Z5433 u32 32) u91 91) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u108 Z2487 108),Z6530,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3245⟩⟩,⟨⟨⟨Z88,Z3498,Z88,Z88⟩,⟨(R u65 Z851 65),(R (R Z4832 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,(R (R Z5641 u32 32) u96 96),Z1951,Z1951⟩,⟨(R (R Z2692 u20 20) u36 36),Z6920,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z339 7),Z3715,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u86 Z1105 86),(R (R Z4983 u32 32) u96 96),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2080,Z5821,Z2080,Z2080⟩,⟨Z2852,Z7153,Z2852,Z2852⟩⟩,⟨⟨Z514,Z3881,Z514,Z514⟩,⟨(R Z1364 u28 28),(R Z5363 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2384 126),Z6166,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u121 Z2957 121),Z7534,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z691,(R (R Z4455 u32 32) u96 96),Z691,Z691⟩,⟨Z1757,(R (R Z5476 u91 91) u107 107),Z1757,Z1757⟩,⟨(R u57 Z2522 57),Z6618,(R u57 Z2522 57),(R u57 Z2522 57)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3551,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨Z928,Z4865,Z928,Z928⟩,⟨Z1976,Z5736,Z1976,Z1976⟩,⟨(R u100 (R u84 Z2708 84) 100),Z6981,(R u100 (R u84 Z2708 84) 100),(R u100 (R u84 Z2708 84) 100)⟩⟩,⟨⟨Z386,Z3759,Z386,Z386⟩,⟨(R u7 Z1137 7),(R Z5021 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5849,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z2872,Z7214,Z2872,Z2872⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),Z4042,(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1571,(R (R Z5384 u90 90) u107 107),Z1571,Z1571⟩,⟨Z2409,(R Z6310 u28 28),Z2409,Z2409⟩,⟨(R u57 Z3032 57),(R Z7645 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4570,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u100 Z1848 100),(R Z5504 u91 91),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2570,(R Z6738 u28 28),Z2570,Z2570⟩,Z3339⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3413,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z776,Z4711,Z776,Z776⟩,⟨Z1893,(R (R Z5613 u32 32) u96 96),Z1893,Z1893⟩,⟨Z2640,(R Z6839 u28 28),Z2640,Z2640⟩⟩,⟨⟨(R u86 Z293 86),Z3635,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R u84 Z1005 84),Z4892,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u71 Z2022 71),Z5784,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2769 u125 125),Z7048,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z450,Z3808,Z450,Z450⟩,⟨(R (R (R Z1203 u20 20) u22 22) u32 32),Z5049,(R (R (R Z1203 u20 20) u22 22) u32 32),(R (R (R Z1203 u20 20) u22 22) u32 32)⟩,⟨(R u108 (R u100 Z2283 100) 108),Z5962,(R u108 (R u100 Z2283 100) 108),(R u108 (R u100 Z2283 100) 108)⟩,⟨Z2911,Z7295,Z2911,Z2911⟩⟩,⟨⟨Z626,(R (R (R Z4319 u32 32) u91 91) u96 96),Z626,Z626⟩,⟨(R u65 Z1700 65),(R Z5406 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2452 u107 107),Z6442,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨(R u126 Z3202 126),Z7802,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3447,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z810 u96 96),(R Z4794 u90 90),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1921 u69 69),(R (R Z5629 u32 32) u96 96),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2662,Z6889,Z2662,Z2662⟩⟩,⟨⟨(R u71 Z327 71),Z3677,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1021 84),(R Z4948 u90 90),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u100 Z2061 100),(R Z5806 u107 107),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨Z2829,Z7113,Z2829,Z2829⟩⟩,⟨⟨(R Z487 u90 90),Z3854,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5326 u90 90) u91 91),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2332,Z6050,Z2332,Z2332⟩,⟨(R u57 Z2940 57),(R Z7444 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4438 u32 32) u96 96),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u100 Z1740 100),(R (R (R Z5437 u32 32) u91 91) u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u108 Z2493 108),(R Z6546 u28 28),(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3255⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3505,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z873,(R (R Z4836 u32 32) u96 96),Z873,Z873⟩,⟨Z1955,(R (R Z5645 u32 32) u96 96),Z1955,Z1955⟩,⟨(R u84 Z2696 84),Z6929,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u7 Z343 7),Z3722,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u86 Z1112 86),(R (R Z4987 u32 32) u96 96),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u57 Z2095 57),Z5827,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2856,Z7165,Z2856,Z2856⟩⟩,⟨⟨(R Z540 u91 91),Z3885,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R (R Z1443 u90 90) u91 91) u96 96),(R Z5371 u90 90),(R (R (R Z1443 u90 90) u91 91) u96 96),(R (R (R Z1443 u90 90) u91 91) u96 96)⟩,⟨(R u126 Z2391 126),Z6190,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7589 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4463 u32 32) u96 96),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1782,(R Z5486 u91 91),Z1782,Z1782⟩,⟨(R u121 Z2538 121),Z6646,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3318⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3568,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z940 u20 20),(R Z4869 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1986 7),Z5741,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u100 (R u84 Z2712 84) 100),(R Z6998 u28 28),(R u100 (R u84 Z2712 84) 100),(R u100 (R u84 Z2712 84) 100)⟩⟩,⟨⟨(R u1 Z398 1),Z3775,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1145 7),(R Z5027 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u108 Z2166 108),Z5854,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2876,(R Z7228 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z577,(R (R Z4070 u32 32) u96 96),Z577,Z577⟩,⟨(R Z1578 u32 32),(R Z5390 u90 90),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2420,Z6342,Z2420,Z2420⟩,⟨(R u121 Z3046 121),(R Z7736 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4595 u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R Z5508 u91 91),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6745,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3353⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42428 ok42428)
