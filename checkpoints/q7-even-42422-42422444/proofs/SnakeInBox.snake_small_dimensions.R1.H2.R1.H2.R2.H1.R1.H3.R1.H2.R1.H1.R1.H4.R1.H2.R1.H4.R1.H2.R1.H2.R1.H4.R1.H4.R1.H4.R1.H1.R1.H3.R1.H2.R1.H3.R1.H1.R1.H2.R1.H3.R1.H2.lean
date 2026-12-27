import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s34393 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 126456052375714) (lf 837764092583575592) (lf 126456052375714) (lf 126456052375714)) (node (lf 13490495625) (lf 1053958869493825620) (lf 13490495625) (lf 13490495625)) (node (lf 2040037) (lf 7231871351402665394188) (lf 2040037) (lf 2040037))) (node (node (lf 81000833945388945089052676) (lf 1053947875249963072) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681310224) (lf 8486322028001467220020) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 12396644407632502259728) (lf 1130496974353940492) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8523817079) (lf 7231952423892539605018) (lf 8523817079) (lf 8523817079))) (node (node (lf 10182981046450943836164) (lf 117659824472116) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 31339772813353) (lf 918834387998048310) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526426865737) (lf 1130507971483648042) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 7969903274725300846660) (lf 3260687) (lf 3260687))) (node (node (lf 990878240020267148) (lf 119860995244116) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953575609) (lf 1008911878103760960) (lf 12953575609) (lf 12953575609)) (node (lf 123710025162911) (lf 7231790284410349322248) (lf 123710025162911) (lf 123710025162911)) (lf 3227973))) (node (node (node (lf 1335435) (lf 14227767307) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 981890277923356712) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385788735498) (lf 8486529214475047567450) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1126030764498763978) (lf 7969687075554907602964) (lf 1126030764498763978) (lf 1126030764498763978))) (node (node (lf 253963) (lf 1117018059967332363) (lf 253963) (lf 253963)) (node (lf 12148170915) (lf 7822338320538517733428) (lf 12148170915) (lf 12148170915)) (node (lf 48933972369477) (lf 1130507970007253012) (lf 48933972369477) (lf 48933972369477)) (node (lf 1117028512710705334) (lf 828753596270444582) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 30238650327059) (lf 125356540198966) (lf 30238650327059) (lf 30238650327059)) (node (lf 1116998273120780468) (lf 1053942376819408950) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 1117015867454570708) (lf 1130525564072607792) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3244315)) (node (node (lf 14966579351) (lf 136354072559706) (lf 14966579351) (lf 14966579351)) (node (lf 42336097181763) (lf 8412679177889687191624) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101305049) (lf 765686708812726280) (lf 15101305049) (lf 15101305049)) (lf 3375445))) (node (node (node (lf 13221568645) (lf 918820095219302428) (lf 13221568645) (lf 13221568645)) (node (lf 97318390292621) (lf 1053962166686400552) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 1117018060370149476) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411994831) (lf 7969903248337021779988) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187857) (lf 125354795368476) (lf 1187857) (lf 1187857)) (node (lf 12148170901) (lf 8486484157588052852788) (lf 12148170901) (lf 12148170901)) (node (lf 121510330671253) (lf 1130514567211335702) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523604031) (lf 7010591507102250238000) (lf 8523604031) (lf 8523604031))) (node (node (lf 50031738724379) (lf 12483280954) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998013082) (lf 8634058113476532584506) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 122610245001371) (lf 1103500668712976446) (lf 122610245001371) (lf 122610245001371)) (lf 3244331)) (node (node (lf 2886000675) (lf 774704900767809564) (lf 2886000675) (lf 2886000675)) (node (lf 112713432342661) (lf 9150539935839179931724) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 855758701360300040) (lf 1876069) (lf 1876069)) (lf 3490139))) (node (node (node (lf 109960827576452) (lf 837769590141796359) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702695) (lf 9150485875051465343020) (lf 11879702695) (lf 11879702695)) (node (lf 7449747535) (lf 1130504670667014152) (lf 7449747535) (lf 7449747535)) (node (lf 2056439) (lf 7969849206241004863510) (lf 2056439) (lf 2056439))) (node (node (lf 1812127763) (lf 15301640232) (lf 1812127763) (lf 1812127763)) (node (lf 135802102669463) (lf 9150422830154240180278) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967038163) (lf 1130534358689366042) (lf 14967038163) (lf 14967038163)) (node (lf 3350935) (lf 7453367412465659838520) (lf 3350935) (lf 3350935))) (node (node (lf 8043618171440365453450) (lf 123158724870216) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691405471) (lf 8043735284817523802176) (lf 106115691405471) (lf 106115691405471)) (node (lf 8265136760400524181660) (lf 138003608223824) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3522869)) (node (node (lf 15369412741) (lf 8486367050803601473564) (lf 15369412741) (lf 15369412741)) (node (lf 14430101699) (lf 1117004866230616140) (lf 14430101699) (lf 14430101699)) (node (lf 15504007335) (lf 6272559594774731063308) (lf 15504007335) (lf 15504007335)) (lf 3441003)))) (node (node (node (node (lf 286727) (lf 3539321) (lf 286727) (lf 286727)) (node (lf 26940786663433) (lf 918833285130780712) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270277) (lf 981902374967394390) (lf 14564270277) (lf 14564270277)) (node (lf 136354878750920) (lf 7453250294686092181516) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 112711552868493) (lf 981896878281670732) (lf 112711552868493) (lf 112711552868493)) (node (lf 12953460911) (lf 7527136372163099492404) (lf 12953460911) (lf 12953460911)) (node (lf 6107619411) (lf 1103489670241091596) (lf 6107619411) (lf 6107619411)) (node (lf 8523800679) (lf 6494019617145101828134) (lf 8523800679) (lf 8523800679))) (node (node (lf 117110136283283) (lf 126455917625396) (lf 117110136283283) (lf 117110136283283)) (node (lf 66524279136297) (lf 963870384271835190) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709622509781) (lf 134701583564842) (lf 123709622509781) (lf 123709622509781)) (lf 3195157)) (node (node (lf 6375596059) (lf 128657088397396) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1035933475868033088) (lf 1597507) (lf 1597507)) (node (lf 8265145767599913156766) (lf 6789095448238279049224) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3195211))) (node (node (node (lf 1597603) (lf 14630871130) (lf 1597603) (lf 1597603)) (node (lf 129205167022243) (lf 918844280247222312) (lf 129205167022243) (lf 129205167022243)) (node (lf 120410282221763) (lf 9150639022727563657306) (lf 120410282221763) (lf 120410282221763)) (node (lf 9224444022773874507946) (lf 7010555462912068419604) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 81605370723245044590002182) (lf 128652189614186) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 9150503893848021368884) (lf 12282388627) (lf 12282388627)) (node (lf 1531272257522515988) (lf 137998642053140) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 16712130777) (lf 7231979452087373643814) (lf 16712130777) (lf 16712130777))) (node (node (lf 10256777044238822162438) (lf 12214845494) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1531963) (lf 8412580091001303466042) (lf 1531963) (lf 1531963)) (node (lf 1794139) (lf 1103492971728814136) (lf 1794139) (lf 1794139)) (lf 3440925)) (node (node (lf 15101075615) (lf 128657893703776) (lf 15101075615) (lf 15101075615)) (node (lf 55531042086981) (lf 8265123239698251857992) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181475939) (lf 7453277314084833198088) (lf 7181475939) (lf 7181475939)) (lf 3490133))) (node (node (node (lf 1220741) (lf 85771236130844) (lf 1220741) (lf 1220741)) (node (lf 1433647) (lf 1117019159478976552) (lf 1433647) (lf 1433647)) (node (lf 1495237412451287052) (lf 1103458883646619656) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974947) (lf 6272640665065582018582) (lf 974947) (lf 974947))) (node (node (lf 3288473609) (lf 10470015004) (lf 3288473609) (lf 3288473609)) (node (lf 34638441930791) (lf 1008905281033994292) (lf 34638441930791) (lf 34638441930791)) (node (lf 9003002017000365523092) (lf 1103503964563554326) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040481) (lf 7969822198936891752496) (lf 1040481) (lf 1040481))) (node (node (lf 85232590957989897477251082) (lf 117660629778496) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 1026922978078392378) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224362949183415074970) (lf 1103492972534120516) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3457325)) (node (node (lf 1859747) (lf 9150395794262824747036) (lf 1859747) (lf 1859747)) (node (lf 117111747289221) (lf 9150566957436944203852) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848542276) (lf 7969876220142187741192) (lf 195719848542276) (lf 195719848542276)) (lf 3342687))) (node (node (node (lf 106507) (lf 981886982677020730) (lf 106507) (lf 106507)) (node (lf 12819226795) (lf 8265123224305089069100) (lf 12819226795) (lf 12819226795)) (node (lf 1695947) (lf 1130514566271811592) (lf 1695947) (lf 1695947)) (node (lf 2056419) (lf 7969876227838769135638) (lf 2056419) (lf 2056419))) (node (node (lf 10403094675) (lf 1032232) (lf 10403094675) (lf 10403094675)) (node (lf 105015642742935) (lf 8043645207327418089526) (lf 105015642742935) (lf 105015642742935)) (node (lf 135804653068439) (lf 1130504672680280102) (lf 135804653068439) (lf 135804653068439)) (node (lf 3260681) (lf 909828285167910968) (lf 3260681) (lf 3260681))) (node (node (lf 156132597514260) (lf 136352864600136) (lf 156132597514260) (lf 156132597514260)) (node (lf 105015911309471) (lf 9150539929242110165056) (lf 105015911309471) (lf 105015911309471)) (node (lf 69825498701911) (lf 1130525566756962392) (lf 69825498701911) (lf 69825498701911)) (lf 3359035)) (node (node (lf 125356406489220) (lf 9150503880653881835548) (lf 125356406489220) (lf 125356406489220)) (node (lf 126457663258818) (lf 963886876946251860) (lf 126457663258818) (lf 126457663258818)) (node (lf 1892519) (lf 7231790286609372577804) (lf 1892519) (lf 1892519)) (lf 3260783)))) (node (node (node (node (lf 548883) (lf 3359103) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 864791188308672552) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 1026938371241181270) (lf 1663051) (lf 1663051)) (node (lf 1630363545429098570) (lf 7231952416195958210572) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 6346382602072256233604) (lf 1117009263874179083) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12953460881) (lf 8412580087702768582708) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 1130525561656688652) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 6789194543922755797030) (lf 7986798647) (lf 7986798647))) (node (node (lf 117110136283269) (lf 102266795671606) (lf 117110136283269) (lf 117110136283269)) (node (lf 66524816023593) (lf 981884782781349942) (lf 66524816023593) (lf 66524816023593)) (node (lf 136904298930391) (lf 1130534359763107882) (lf 136904298930391) (lf 136904298930391)) (lf 3162391)) (node (node (lf 1302683) (lf 123159664394326) (lf 1302683) (lf 1302683)) (node (lf 14161584323) (lf 7822338331533634011208) (lf 14161584323) (lf 14161584323)) (node (lf 1004422578034032798) (lf 7231871349203642138632) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342667))) (node (node (node (lf 1409359877) (lf 15435874315) (lf 1409359877) (lf 1409359877)) (node (lf 8633913990596238000266) (lf 954875276826345512) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 129207314768067) (lf 1026943868799320160) (lf 129207314768067) (lf 129207314768067)) (node (lf 13503516619794991923246) (lf 7969822183543728963604) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695889) (lf 100066027552796) (lf 1695889) (lf 1695889)) (node (lf 1482805) (lf 8486457135990288580660) (lf 1482805) (lf 1482805)) (node (lf 119311307530437) (lf 1130494776001740822) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056427) (lf 882796791798988838) (lf 2056427) (lf 2056427))) (node (node (lf 118209782210711) (lf 116560715481146) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414164371814563866) (lf 9150485882748046737466) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 1103500668310323256) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3211559)) (node (node (lf 15101075601) (lf 128658162139236) (lf 15101075601) (lf 15101075601)) (node (lf 97926681115943860034904068) (lf 8634085142770878251080) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789635) (lf 7010591485112017682440) (lf 15369789635) (lf 15369789635)) (lf 3490135))) (node (node (node (lf 188423) (lf 119856096297000) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 9150395803058917769260) (lf 7449485359) (lf 7449485359)) (node (lf 120960038027460) (lf 1103464381204840456) (lf 120960038027460) (lf 120960038027460)) (node (lf 811059) (lf 8781397859094644441110) (lf 811059) (lf 811059))) (node (node (lf 1187981) (lf 12482723880) (lf 1187981) (lf 1187981)) (node (lf 93696104730989123407855654) (lf 9150639001836842729524) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12618104422856315822162) (lf 1130496975293464602) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 794689) (lf 882802289357127728) (lf 794689) (lf 794689))) (node (node (lf 102814874558611) (lf 126456722931776) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576148527) (lf 7896107289032050409536) (lf 34638576148527) (lf 34638576148527)) (node (lf 14832853197) (lf 1103512763743715396) (lf 14832853197) (lf 14832853197)) (lf 3211569)) (node (node (lf 12013887651) (lf 7896026204447548293148) (lf 12013887651) (lf 12013887651)) (node (lf 7822338331541218279556) (lf 1008918475173527628) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369789637) (lf 7969903241739952013320) (lf 15369789637) (lf 15369789637)) (lf 3424613))) (node (node (node (lf 1155211) (lf 102263910547514) (lf 1155211) (lf 1155211)) (node (lf 16040583343) (lf 1053936879261270060) (lf 16040583343) (lf 16040583343)) (node (lf 1958095) (lf 1130522262853320712) (lf 1958095) (lf 1958095)) (node (lf 1859763) (lf 6272640667264605274138) (lf 1859763) (lf 1859763))) (node (node (lf 12013723795) (lf 126455380754476) (lf 12013723795) (lf 12013723795)) (node (lf 7010591510958326464662) (lf 9150449851752004452406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348821) (lf 1130514568285077542) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195149) (lf 999900278654894136) (lf 3195149) (lf 3195149))) (node (node (lf 10537361549) (lf 119860458373196) (lf 10537361549) (lf 10537361549)) (node (lf 864796144299262110) (lf 9150548936441364922432) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 69825364451359) (lf 6272523563778688778248) (lf 69825364451359) (lf 69825364451359)) (lf 3522875)) (node (node (lf 88858040197222780681601030) (lf 981870489130188828) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1646665) (lf 9150593983432754987092) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 8191020978444014092300) (lf 16577847527) (lf 16577847527)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 1138728) (lf 1204357) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 864793387331960872) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979607107) (lf 1117010363788755030) (lf 58829979607107) (lf 58829979607107)) (node (lf 131407411962059) (lf 7453340366678639755276) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7527046286980775231620) (lf 1053965467436007520) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959857203) (lf 7527172400960118521908) (lf 3959857203) (lf 3959857203)) (node (lf 14698569923) (lf 1103473178103300116) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 8781442903887011250214) (lf 16712130743) (lf 16712130743))) (node (node (lf 954862087049461892) (lf 116560447045686) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 136901614297269) (lf 9150611981338590085174) (lf 136901614297269) (lf 136901614297269)) (node (lf 136903762026697) (lf 1130514568956166192) (lf 136903762026697) (lf 136903762026697)) (lf 3293463)) (node (node (lf 10671579287) (lf 14362329174) (lf 10671579287) (lf 10671579287)) (node (lf 1859779) (lf 8265096218100487585864) (lf 1859779) (lf 1859779)) (node (lf 6510338129) (lf 8781397851398063046664) (lf 6510338129) (lf 6510338129)) (lf 3211601))) (node (node (node (lf 4630683653) (lf 1032203) (lf 4630683653) (lf 4630683653)) (node (lf 164929965760554) (lf 112158642372648) (lf 164929965760554) (lf 164929965760554)) (node (lf 8634058123378647646346) (lf 1053965466563592288) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16040943823) (lf 7969876226739257507860) (lf 16040943823) (lf 16040943823))) (node (node (lf 1433759) (lf 112160655638556) (lf 1433759) (lf 1433759)) (node (lf 1387139475112869908) (lf 8265105214304626065460) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 117112149942421) (lf 1103483073842315286) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 6789194546121779052586) (lf 2007261) (lf 2007261))) (node (node (lf 117659959279767) (lf 125356808634426) (lf 117659959279767) (lf 117659959279767)) (node (lf 105015911211163) (lf 918836587021303866) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733439179) (lf 1130534360702631992) (lf 121510733439179) (lf 121510733439179)) (lf 3326247)) (node (node (lf 1008911880251736208) (lf 15436071014) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 125907840311491) (lf 1053952272424058952) (lf 125907840311491) (lf 125907840311491)) (node (lf 15504007331) (lf 7969822176946659196936) (lf 15504007331) (lf 15504007331)) (lf 3359067))) (node (node (node (lf 79791760605864921497911300) (lf 1116987273641295883) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243495) (lf 7379535393577343860780) (lf 4228243495) (lf 4228243495)) (node (lf 120960037978252) (lf 1130496974085505032) (lf 120960037978252) (lf 120960037978252)) (node (lf 2056437) (lf 828744800177422358) (lf 2056437) (lf 2056437))) (node (node (lf 1450129) (lf 14227767336) (lf 1450129) (lf 1450129)) (node (lf 105015777091751) (lf 7822257256844736544822) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610110881943) (lf 1130514567479771162) (lf 122610110881943) (lf 122610110881943)) (node (lf 3252619) (lf 7453340390867895566392) (lf 3252619) (lf 3252619))) (node (node (lf 120409073868947) (lf 112163608428616) (lf 120409073868947) (lf 120409073868947)) (node (lf 96114251527134608588390430) (lf 8043699256020504772672) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101304989) (lf 1130522267282505802) (lf 15101304989) (lf 15101304989)) (lf 3391797)) (node (node (lf 15369412771) (lf 819740902544556060) (lf 15369412771) (lf 15369412771)) (node (lf 8412670172896167501956) (lf 9150621000632472748108) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 13208400242012121219110) (lf 8781623031379431981064) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359079))) (node (node (node (lf 1155085) (lf 981890277923356683) (lf 1155085) (lf 1155085)) (node (lf 35737416605737) (lf 7527091336166825705524) (lf 35737416605737) (lf 35737416605737)) (node (lf 53331750363153) (lf 1103463281961631756) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007269) (lf 6494019610548032061466) (lf 2007269) (lf 2007269))) (node (node (lf 7748434236364146507923) (lf 105565196386356) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 8265042165009354391606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769431) (lf 1130525563401519142) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326221) (lf 882809985938522174) (lf 3326221) (lf 3326221))) (node (node (lf 10537312397) (lf 128656551526476) (lf 10537312397) (lf 10537312397)) (node (lf 35738356228145) (lf 981890280339488832) (lf 35738356228145) (lf 35738356228145)) (node (lf 105785658223678075989245982) (lf 630578719991365640) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3350935)) (node (node (lf 127005875298467) (lf 1026906485403975708) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852041) (lf 1026937271729553492) (lf 48933703852041) (lf 48933703852041)) (node (lf 16711999717) (lf 675616915288408076) (lf 16711999717) (lf 16711999717)) (lf 3473779))))) (node (node (node (node (node (lf 155653) (lf 3408249) (lf 155653) (lf 155653)) (node (lf 126456052433063) (lf 981879282806915112) (lf 126456052433063) (lf 126456052433063)) (node (lf 1777865) (lf 1117009264277127252) (lf 1777865) (lf 1777865)) (node (lf 1876169) (lf 747674509326467084) (lf 1876169) (lf 1876169))) (node (node (lf 81000834017446539126980612) (lf 1116998268757737483) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132547092496) (lf 9150404814656219037748) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1728595) (lf 1130500272888872972) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 828746999200677914) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182981059645083369476) (lf 119858847760436) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 66524279136309) (lf 9150539923744552026166) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526963769417) (lf 1103489672254357546) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 972885277557784644) (lf 3293455) (lf 3293455))) (node (node (lf 1302559) (lf 123159530176596) (lf 1302559) (lf 1302559)) (node (lf 12953575601) (lf 9150611986836148224064) (lf 12953575601) (lf 12953575601)) (node (lf 122610245099727) (lf 7231799291609604079624) (lf 122610245099727) (lf 122610245099727)) (lf 3342661))) (node (node (node (lf 1597579) (lf 14228217940) (lf 1597579) (lf 1597579)) (node (lf 129204227498147) (lf 1008911876090232872) (lf 129204227498147) (lf 129204227498147)) (node (lf 113813212455107) (lf 9150612001129799385178) (lf 113813212455107) (lf 113813212455107)) (node (lf 1126030764498763946) (lf 6789149498030877360148) (lf 1126030764498763946) (lf 1126030764498763946))) (node (node (lf 385055) (lf 125352782102539) (lf 385055) (lf 385055)) (node (lf 12148170899) (lf 7896125296833490157620) (lf 12148170899) (lf 12148170899)) (node (lf 48933972369429) (lf 1103489670777962516) (lf 48933972369429) (lf 48933972369429)) (node (lf 2039929) (lf 7969822193439333613606) (lf 2039929) (lf 2039929))) (node (node (lf 47832447049751) (lf 126456051843126) (lf 47832447049751) (lf 47832447049751)) (node (lf 136351858475188) (lf 1116992771602710582) (lf 136351858475188) (lf 136351858475188)) (node (lf 1117012018962530504) (lf 1130534360165761072) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3277083)) (node (node (lf 14966841503) (lf 14630764634) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 8486466154184659615816) (lf 46734412161093) (lf 46734412161093)) (node (lf 123709958095064) (lf 7969759126551875895304) (lf 123709958095064) (lf 123709958095064)) (lf 3391829))) (node (node (node (lf 10000375941) (lf 981870490002604060) (lf 10000375941) (lf 10000375941)) (node (lf 11611234445) (lf 1117012562409111592) (lf 11611234445) (lf 11611234445)) (node (lf 42336231399437) (lf 1053968765098475622) (lf 42336231399437) (lf 42336231399437)) (node (lf 1076488969238724782) (lf 972858889278717972) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140957193) (lf 126454307012636) (lf 1140957193) (lf 1140957193)) (node (lf 12416622741) (lf 9150566944242804670516) (lf 12416622741) (lf 12416622741)) (node (lf 9003002018649834406084) (lf 134700241387542) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69826438225983) (lf 7231952435987167510576) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 50031738740763) (lf 109964048269376) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126002723126591642) (lf 981886981804605498) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029675210) (lf 1130522266477199422) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260715)) (node (node (lf 1368227) (lf 85770363011100) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 954875279644983372) (lf 125908377215173) (lf 125908377215173)) (node (lf 195719848542276) (lf 7969849198544423469064) (lf 195719848542276) (lf 195719848542276)) (lf 3539291))) (node (node (node (lf 13422895236) (lf 837769595577647158) (lf 13422895236) (lf 13422895236)) (node (lf 12819243183) (lf 7822338316140471222316) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 1130507969201946632) (lf 6375989323) (lf 6375989323)) (node (lf 2023651) (lf 8781505945485701529622) (lf 2023651) (lf 2023651))) (node (node (lf 3422773267) (lf 15435874344) (lf 3422773267) (lf 3422773267)) (node (lf 105015642841255) (lf 837769594705231926) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430134423) (lf 1130496976098770982) (lf 14430134423) (lf 14430134423)) (node (lf 3178761) (lf 882806687403638840) (lf 3178761) (lf 3178761))) (node (node (lf 8043618172539877081226) (lf 125357748158536) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691372719) (lf 8265096213702441074752) (lf 106115691372719) (lf 106115691372719)) (node (lf 1826911) (lf 134706147213392) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 98967590551684) (lf 9150449837458353291292) (lf 98967590551684) (lf 98967590551684)) (node (lf 15503909059) (lf 8265105231896812109908) (lf 15503909059) (lf 15503909059)) (node (lf 1958119) (lf 6493920523659648335884) (lf 1958119) (lf 1958119)) (lf 3457387)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 31338833174537) (lf 1116991671687872552) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502109321) (lf 8412724221582542372950) (lf 119310502109321) (lf 119310502109321)) (node (lf 1925227) (lf 765688907835981836) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049477) (lf 1117004865827602443) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766673) (lf 7822284277342989189172) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 1130514566540247052) (lf 14430150867) (lf 14430150867)) (node (lf 8523800663) (lf 6789167522324991524902) (lf 8523800663) (lf 8523800663))) (node (node (lf 99516339626117) (lf 128654940913716) (lf 99516339626117) (lf 99516339626117)) (node (lf 35737953542185) (lf 8265123229802647207990) (lf 35737953542185) (lf 35737953542185)) (node (lf 119311441764553) (lf 138000118448170) (lf 119311441764553) (lf 119311441764553)) (lf 3227925)) (node (node (lf 4228112407) (lf 136353669906516) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 9150639008433912496192) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973726) (lf 7231817306008113594376) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3244363))) (node (node (node (lf 873787397950750852) (lf 15033171979) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 6862972516324592599178) (lf 954873077803057192) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 129206375243971) (lf 1053962168028708954) (lf 129206375243971) (lf 129206375243971)) (node (lf 1957999) (lf 7010591491709087449108) (lf 1957999) (lf 1957999))) (node (node (lf 1187979) (lf 136347898544139) (lf 1187979) (lf 1187979)) (node (lf 12550824099) (lf 918833288486420532) (lf 12550824099) (lf 12550824099)) (node (lf 1531270608053633044) (lf 1103503964429336596) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 16712130745) (lf 7453340380972290916390) (lf 16712130745) (lf 16712130745))) (node (node (lf 10256777044239291965446) (lf 105565599039546) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638576050203) (lf 9150449853951027707962) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1130514569493037112) (lf 52232909840411) (lf 52232909840411)) (lf 3490077)) (node (node (lf 12953297041) (lf 136354475212896) (lf 12953297041) (lf 12953297041)) (node (lf 97926090784102505085681668) (lf 8634058121173113978952) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181492323) (lf 792708306576998408) (lf 7181492323) (lf 7181492323)) (lf 3539285))) (node (node (node (lf 13221666949) (lf 94560953106439) (lf 13221666949) (lf 13221666949)) (node (lf 3288719403) (lf 1117021358502264872) (lf 3288719403) (lf 3288719403)) (node (lf 121509793849541) (lf 1130480481410842632) (lf 121509793849541) (lf 121509793849541)) (node (lf 974931) (lf 6789149499130388987926) (lf 974931) (lf 974931))) (node (node (lf 5435957257) (lf 11543085096) (lf 5435957257) (lf 5435957257)) (node (lf 34638441930775) (lf 9150611980239078457396) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002018649834291348) (lf 1130525562327777302) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1040449) (lf 8781478938181588418608) (lf 1040449) (lf 1040449))) (node (node (lf 85232590957988797898440714) (lf 119859653066816) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 69823350956091) (lf 9150639005135377612858) (lf 69823350956091) (lf 69823350956091)) (node (lf 9224371956382669815962) (lf 1130514570298343492) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3506477)) (node (node (lf 11476983971) (lf 810733703289798684) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 981896877409255500) (lf 125907840311429) (lf 125907840311429)) (node (lf 23891583044) (lf 8191237149027105013768) (lf 23891583044) (lf 23891583044)) (lf 3514795))) (node (node (node (lf 221195) (lf 1053944576715079738) (lf 221195) (lf 221195)) (node (lf 16040452267) (lf 9150593961442522431532) (lf 16040452267) (lf 16040452267)) (node (lf 14966972619) (lf 134699301863432) (lf 14966972619) (lf 14966972619)) (node (lf 2056403) (lf 909809593470238742) (lf 2056403) (lf 2056403))) (node (node (lf 12013707411) (lf 109962706092076) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322663) (lf 8265006136212335362102) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577650839) (lf 1130507971215212582) (lf 16577650839) (lf 16577650839)) (node (lf 3293449) (lf 8191264197013148352568) (lf 3293449) (lf 3293449))) (node (node (lf 1279038238836817932) (lf 13422805064) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 7084410014100092207262) (lf 954868682575216704) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 69825498701855) (lf 1130534362850115672) (lf 69825498701855) (lf 69825498701855)) (lf 3391803)) (node (node (lf 1026919682631024772) (lf 918820094346887196) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 126458200129730) (lf 9150566961834990714964) (lf 126458200129730) (lf 126458200129730)) (node (lf 16040911075) (lf 7453151215494289850380) (lf 16040911075) (lf 16040911075)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3383707) (lf 548899) (lf 548899)) (node (lf 58827831877675) (lf 918834384642424872) (lf 58827831877675) (lf 58827831877675)) (node (lf 50032947060803) (lf 1035945570495938646) (lf 50032947060803) (lf 50032947060803)) (node (lf 1630363545429098538) (lf 7453313345080875483148) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7526974222789667537028) (lf 1053962168901124186) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 864788446912544912) (lf 8633941016587685855284) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698602707) (lf 1130534357749841932) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 7231916401692590342182) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 105565330604086) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11511056563710617616424) (lf 8412724203990356328502) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 136903762043081) (lf 1130507971886301232) (lf 136903762043081) (lf 136903762043081)) (lf 3211543)) (node (node (lf 1302679) (lf 125358687682646) (lf 1302679) (lf 1302679)) (node (lf 15235326147) (lf 8265060189303468556360) (lf 15235326147) (lf 15235326147)) (node (lf 1843297) (lf 7453232278088559411208) (lf 1843297) (lf 1843297)) (lf 3457357))) (node (node (node (lf 4630585349) (lf 15436177510) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 981896874993221672) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043708269824413548682) (lf 9150621011627589025888) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503584176538449985582) (lf 7231979442191768993812) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1302667) (lf 102265050841116) (lf 1302667) (lf 1302667)) (node (lf 31339638579221) (lf 9150539922645040398388) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311307530389) (lf 1130496975025029142) (lf 119311307530389) (lf 119311307530389)) (node (lf 2056411) (lf 7969876236634862157862) (lf 2056411) (lf 2056411))) (node (node (lf 100066162565266) (lf 117660227125306) (lf 100066162565266) (lf 100066162565266)) (node (lf 1414162721943142426) (lf 7822338323837052616762) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12765570287405265141786) (lf 1130522266074546232) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3227943)) (node (node (lf 105563720745104) (lf 136354743648356) (lf 105563720745104) (lf 105563720745104)) (node (lf 112713432342723) (lf 9150593976835685220424) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 7231952413996934955016) (lf 15369789603) (lf 15369789603)) (lf 3227993))) (node (node (node (lf 319495) (lf 126453166161960) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 810742499382820908) (lf 3154468903) (lf 3154468903)) (node (lf 112713499443340) (lf 1130485978969063432) (lf 112713499443340) (lf 112713499443340)) (node (lf 679987) (lf 7453250300183650320406) (lf 679987) (lf 679987))) (node (node (lf 11879456909) (lf 12885426216) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091763) (lf 1053941277307781172) (lf 105015777091763) (lf 105015777091763)) (node (lf 14564384979) (lf 1130500273828397082) (lf 14564384979) (lf 14564384979)) (node (lf 3162371) (lf 7969876242132420296752) (lf 3162371) (lf 3162371))) (node (node (lf 120407060603027) (lf 128655746220096) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216705591) (lf 9150485886046581620800) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832853149) (lf 1130534361507938372) (lf 14832853149) (lf 14832853149)) (lf 3244337)) (node (node (lf 15235113123) (lf 8412535038512355262492) (lf 15235113123) (lf 15235113123)) (node (lf 8412634141899923931268) (lf 8634103159368411021388) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876165) (lf 972852292208951304) (lf 1876165) (lf 1876165)) (lf 3457381))) (node (node (node (lf 1269899) (lf 918839882200645643) (lf 1269899) (lf 1269899)) (node (lf 8781505959783715651750) (lf 1116987274044571692) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040845519) (lf 1103503963624030216) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 6789149501329412243482) (lf 1728691) (lf 1728691))) (node (node (lf 14161207443) (lf 136350985551916) (lf 14161207443) (lf 14161207443)) (node (lf 9076653869361651925158) (lf 864791192469504054) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603593) (lf 134701315129382) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244301) (lf 1071957873766563896) (lf 3244301) (lf 3244301))) (node (node (lf 14832345243) (lf 123158993305676) (lf 14832345243) (lf 14832345243)) (node (lf 864796144030826654) (lf 963875881829974080) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105784551419033653416149022) (lf 6789032397843495747592) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3244351)) (node (node (lf 88859811084653856798556166) (lf 9150593952646429409308) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 1008922873220038740) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 8781316788803793485836) (lf 16040911015) (lf 16040911015)) (lf 3359091)))) (node (node (node (node (lf 1335429) (lf 12080734260) (lf 1335429) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 981886979388424232) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 8412724223781565628506) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407411962027) (lf 855760900383555596) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 253969) (lf 1117015862219309152) (lf 253969) (lf 253969)) (node (lf 3959873587) (lf 7896107282434980642868) (lf 3959873587) (lf 3959873587)) (node (lf 14698569875) (lf 1103475377126588436) (lf 14698569875) (lf 14698569875)) (node (lf 16577781975) (lf 7010591501604692099110) (lf 16577781975) (lf 16577781975))) (node (node (lf 7822230220957683957892) (lf 117659958689846) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 136902151184567) (lf 1026920779055136822) (lf 136902151184567) (lf 136902151184567)) (node (lf 136904298930377) (lf 134701986218032) (lf 136904298930377) (lf 136904298930377)) (lf 3326231)) (node (node (lf 12819095707) (lf 123159932829786) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 9150539933640156676168) (lf 14161633475) (lf 14161633475)) (node (lf 6510288977) (lf 6494019600652427411464) (lf 6510288977) (lf 6510288977)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 1138814) (lf 9463472261) (lf 9463472261)) (node (lf 164929764409356) (lf 1026937269984591912) (lf 164929764409356) (lf 164929764409356)) (node (lf 8634058124478159274122) (lf 1117015861346893920) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943791) (lf 8191237155624174780436) (lf 16040943791) (lf 16040943791))) (node (node (lf 1695903) (lf 116558702215196) (lf 1695903) (lf 1695903)) (node (lf 169328347856916) (lf 963869284760207412) (lf 169328347856916) (lf 169328347856916)) (node (lf 121510599237829) (lf 1103486372377247766) (lf 121510599237829) (lf 121510599237829)) (node (lf 16779215068) (lf 828755795293700138) (lf 16779215068) (lf 16779215068))) (node (node (lf 963870386419851410) (lf 126456320278586) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 102816351084699) (lf 8265096210403906191418) (lf 102816351084699) (lf 102816351084699)) (node (lf 121510733373595) (lf 1130511271360757822) (lf 121510733373595) (lf 121510733373595)) (lf 3408169)) (node (node (lf 123158188507280) (lf 136355146301546) (lf 123158188507280) (lf 123158188507280)) (node (lf 125908377182403) (lf 1117002667207360584) (lf 125908377182403) (lf 125908377182403)) (node (lf 15772442819) (lf 8191183105831576469512) (lf 15772442819) (lf 15772442819)) (lf 3391835))) (node (node (node (lf 9740205152083120300038) (lf 94567329153068) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449468967) (lf 7527109346167288709164) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 1103478674856214536) (lf 1695823) (lf 1695823)) (node (lf 2007267) (lf 7969822184643240591382) (lf 2007267) (lf 2007267))) (node (node (lf 1204243) (lf 14362001448) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 8043618185729653817398) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577667287) (lf 137999044706330) (lf 16577667287) (lf 16577667287)) (node (lf 3260675) (lf 855785089639366712) (lf 3260675) (lf 3260675))) (node (node (lf 6862900449933387776138) (lf 116561655005256) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 96114251522628260181950494) (lf 9150503900445091135552) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832804045) (lf 1130525565817438282) (lf 14832804045) (lf 14832804045)) (lf 3424565)) (node (node (lf 12148121733) (lf 837755301054070812) (lf 12148121733) (lf 12148121733)) (node (lf 14430052547) (lf 1035940072937799756) (lf 14430052547) (lf 14430052547)) (node (lf 1612353544697692198) (lf 5534689831825006821388) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3408231))) (node (node (node (lf 24740152582149) (lf 1008911876090232843) (lf 24740152582149) (lf 24740152582149)) (node (lf 91880723694654925561987088) (lf 7822239241346715402292) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 101553310987325458780586000) (lf 1130484879725854732) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007253) (lf 6789167515727921758234) (lf 2007253) (lf 2007253))) (node (node (lf 1220629) (lf 109963242962996) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 8412616117599299239990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426882121) (lf 1130534359494672422) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 7969876249829001691198) (lf 3162383) (lf 3162383))) (node (node (lf 14832345237) (lf 136353133035596) (lf 14832345237) (lf 14832345237)) (node (lf 4362592305) (lf 8412724209487914467392) (lf 4362592305) (lf 4362592305)) (node (lf 123710025195735) (lf 7969624018563054534664) (lf 123710025195735) (lf 123710025195735)) (lf 3547567)) (node (node (lf 127005875364007) (lf 9150638988642703196188) (lf 127005875364007) (lf 127005875364007)) (node (lf 1477229061658452036) (lf 9150621005030519259220) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 2040039) (lf 6272586616372495335436) (lf 2040039) (lf 2040039)) (lf 3506547))))) (node (node (node (node (node (lf 286725) (lf 3449251) (lf 286725) (lf 286725)) (node (lf 1035927981531652258) (lf 94566456066088) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 14564270217) (lf 8412697199984778100822) (lf 14564270217) (lf 14564270217)) (node (lf 16711983305) (lf 6494019602851450667020) (lf 16711983305) (lf 16711983305))) (node (node (lf 95118293082253) (lf 1116998270033264704) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751783085) (lf 819754096684089396) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 1103483073171226636) (lf 5839167571) (lf 5839167571)) (node (lf 8121147479) (lf 8191183115727181119514) (lf 8121147479) (lf 8121147479))) (node (node (lf 99516339626131) (lf 123157382692916) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558569) (lf 954863185017077814) (lf 35737953558569) (lf 35737953558569)) (node (lf 12691792317210438565960) (lf 1130511270018580522) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326223) (lf 999906875724660804) (lf 3326223) (lf 3326223))) (node (node (lf 2080595991) (lf 125358553464916) (lf 2080595991) (lf 2080595991)) (node (lf 12953526449) (lf 1026926276613275712) (lf 12953526449) (lf 12953526449)) (node (lf 122610245099679) (lf 7969669054559328321544) (lf 122610245099679) (lf 122610245099679)) (lf 3490121))) (node (node (node (lf 1335443) (lf 14362435670) (lf 1335443) (lf 1335443)) (node (lf 129205167038635) (lf 1116998268757737512) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410416455883) (lf 1026940570264436826) (lf 120410416455883) (lf 120410416455883)) (node (lf 1126030764498567338) (lf 7010510426915794632724) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 647199) (lf 1117021358502264843) (lf 647199) (lf 647199)) (node (lf 12550856883) (lf 8043699249423435006004) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 1130514567077117972) (lf 48933972254741) (lf 48933972254741)) (node (lf 8120901689) (lf 8191183122324250886182) (lf 8120901689) (lf 8120901689))) (node (node (lf 10256632915856606773254) (lf 128655075131446) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 7822284280641524072506) (lf 136352328261814) (lf 136352328261814)) (node (lf 1117015867454570696) (lf 1130507972423172152) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3293467)) (node (node (lf 12953313437) (lf 125359358771296) (lf 12953313437) (lf 12953313437)) (node (lf 55530505183301) (lf 9150548940839411433544) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 6789194527430081380360) (lf 1859683) (lf 1859683)) (lf 3424597))) (node (node (node (lf 1155205) (lf 1053928084040663068) (lf 1155205) (lf 1155205)) (node (lf 11879686285) (lf 119855223881768) (lf 11879686285) (lf 11879686285)) (node (lf 44535388872717) (lf 1117019159881777254) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958065) (lf 6125012669280108625942) (lf 1958065) (lf 1958065))) (node (node (lf 3288473613) (lf 128653330300956) (lf 3288473613) (lf 3288473613)) (node (lf 1098979476296319124) (lf 981883683269722164) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834406036) (lf 137998776270870) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 14093884494345342271550) (lf 7453313364872084783152) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 85231410240267290920763402) (lf 112163071557696) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9224227823600260169882) (lf 1008908579568877626) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029675162) (lf 1130525565012131902) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3309867)) (node (node (lf 1400995) (lf 774704906270769180) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 963882478899740748) (lf 117111478853765) (lf 117111478853765)) (node (lf 23891583074) (lf 7453367386077380771848) (lf 23891583074) (lf 23891583074)) (lf 3277151))) (node (node (node (lf 13422952585) (lf 864791188308672523) (lf 13422952585) (lf 13422952585)) (node (lf 16040468655) (lf 9150503889449974857772) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 1103489669972656136) (lf 7449731147) (lf 7449731147)) (node (lf 2023635) (lf 7453367393773962166294) (lf 2023635) (lf 2023635))) (node (node (lf 5570256915) (lf 15704342568) (lf 5570256915) (lf 5570256915)) (node (lf 105015642841239) (lf 7527136373262611120182) (lf 105015642841239) (lf 105015642841239)) (node (lf 16577716439) (lf 1130500274633703462) (lf 16577716439) (lf 16577716439)) (node (lf 3211529) (lf 7969876246530466807864) (lf 3211529) (lf 3211529))) (node (node (lf 1286173) (lf 126457259802696) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 8412670166292385923136) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690034775) (lf 138004682096720) (lf 53332690034775) (lf 53332690034775)) (lf 3178809)) (node (node (lf 125356406571170) (lf 864776898818342940) (lf 125356406571170) (lf 125356406571170)) (node (lf 15503909071) (lf 8486466160781729382484) (lf 15503909071) (lf 15503909071)) (node (lf 16040911015) (lf 6789068428839538032652) (lf 16040911015) (lf 16040911015)) (lf 3506539)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 31339370061833) (lf 98964502642728) (lf 31339370061833) (lf 31339370061833)) (node (lf 13490495625) (lf 9150593984532266614870) (lf 13490495625) (lf 13490495625)) (node (lf 61030076604459) (lf 7231916387398939181068) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112710479093893) (lf 1117004867103031372) (lf 112710479093893) (lf 112710479093893)) (node (lf 12953460909) (lf 8043645206227906461748) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 134699570298892) (lf 14698586323) (lf 14698586323)) (node (lf 8523800631) (lf 7010528451209908797478) (lf 8523800631) (lf 8523800631))) (node (node (lf 117108525670533) (lf 136351522422836) (lf 117108525670533) (lf 117108525670533)) (node (lf 66524816023605) (lf 8634058111277509328950) (lf 66524816023605) (lf 66524816023605)) (node (lf 136903762043093) (lf 1130522265135022122) (lf 136903762043093) (lf 136903762043093)) (lf 3277077)) (node (node (lf 6375596055) (lf 14228111444) (lf 6375596055) (lf 6375596055)) (node (lf 1614019) (lf 1053947874377547840) (lf 1614019) (lf 1614019)) (node (lf 1008928926708908190) (lf 6272640657369000624136) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260747))) (node (node (node (lf 1089541) (lf 15033524320) (lf 1089541) (lf 1089541)) (node (lf 8633859947400709554314) (lf 963880277192015912) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129207314784459) (lf 1117012562812010586) (lf 129207314784459) (lf 129207314784459)) (node (lf 69826438324327) (lf 7231952420594004721684) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1302673) (lf 136348771008632) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 7896161325630509187124) (lf 12550824083) (lf 12550824083)) (node (lf 1531272257522401300) (lf 1130534358286712852) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 16711884985) (lf 7969849215037097885734) (lf 16711884985) (lf 16711884985))) (node (node (lf 84023517546408279781031942) (lf 109963645616186) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629418) (lf 864793391492759610) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275530) (lf 134702523088952) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3522845)) (node (node (lf 15100780689) (lf 15033417824) (lf 15100780689) (lf 15100780689)) (node (lf 97926681079912863791333380) (lf 9150566955237920948296) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 7969786148149640167432) (lf 15504023779) (lf 15504023779)) (lf 3359063))) (node (node (node (lf 1613957) (lf 94567328481320) (lf 1613957) (lf 1613957)) (node (lf 3288719399) (lf 128651317035048) (lf 3288719399) (lf 3288719399)) (node (lf 112713566560397) (lf 1103463281693196296) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 7453232285785140805654) (lf 974899) (lf 974899))) (node (node (lf 5436219409) (lf 12080021544) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 9150620987438333214772) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 1130534358420930582) (lf 1761367) (lf 1761367)) (node (lf 991329) (lf 7969849220534656024624) (lf 991329) (lf 991329))) (node (node (lf 85232590957989897410068490) (lf 123158187999296) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956087) (lf 1053944575842664506) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305051) (lf 134703328395332) (lf 15101305051) (lf 15101305051)) (lf 3522861)) (node (node (lf 12013854883) (lf 7084369465202851627036) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 8634085144969901506636) (lf 125908377182341) (lf 125908377182341)) (node (lf 15369789637) (lf 8781532959386884407304) (lf 15369789637) (lf 15369789637)) (lf 3375461))) (node (node (node (lf 352267) (lf 1116994970222805003) (lf 352267) (lf 352267)) (node (lf 12819226791) (lf 9150611975841031946284) (lf 12819226791) (lf 12819226791)) (node (lf 16040714443) (lf 137997836746760) (lf 16040714443) (lf 16040714443)) (node (lf 2056371) (lf 972859988790345750) (lf 2056371) (lf 2056371))) (node (node (lf 14161191059) (lf 112161729380396) (lf 14161191059) (lf 14161191059)) (node (lf 135802505322647) (lf 8412580088802280210486) (lf 135802505322647) (lf 135802505322647)) (node (lf 9076798002144061571222) (lf 1103489671985922086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326217) (lf 8781560007372927746104) (lf 3326217) (lf 3326217))) (node (node (lf 156132597465100) (lf 116561923440716) (lf 156132597465100) (lf 156132597465100)) (node (lf 864796144299327662) (lf 8043744292016778559552) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 69825364451415) (lf 1130534363252768862) (lf 69825364451415) (lf 69825364451415)) (lf 3440955)) (node (node (lf 125356406571140) (lf 8265096193911231774748) (lf 125356406571140) (lf 125356406571140)) (node (lf 126458200178888) (lf 981901275455766612) (lf 126458200178888) (lf 126458200178888)) (node (lf 131407143526567) (lf 666609716033650700) (lf 131407143526567) (lf 131407143526567)) (lf 3309935)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10469212171) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 1026920777309929512) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 9150639020528540401750) (lf 58829979623499) (lf 58829979623499)) (node (lf 1630361895557480490) (lf 828739302619283468) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046280383705464964) (lf 1117012562409111563) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 9150449850652492824628) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 1103466581033435156) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 7453277330577507614758) (lf 16712130791) (lf 16712130791))) (node (node (lf 954848892909928580) (lf 109963377180726) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11511308769138242404392) (lf 9150593966940080570422) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 123709622493385) (lf 1103489672657010736) (lf 123709622493385) (lf 123709622493385)) (lf 3227927)) (node (node (lf 1564831) (lf 128657222615126) (lf 1564831) (lf 1564831)) (node (lf 1663171) (lf 8633995070778330677320) (lf 1663171) (lf 1663171)) (node (lf 53332690018385) (lf 747672310303211528) (lf 53332690018385) (lf 53332690018385)) (lf 3490125))) (node (node (node (lf 1409392645) (lf 15704612970) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 1026932871938015272) (lf 1417261) (lf 1417261)) (node (lf 8634004080183119200394) (lf 1035951068054077536) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13503584176538181550126) (lf 7453367392674450538516) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 105563585773596) (lf 1433739) (lf 1433739)) (node (lf 169328549208114) (lf 954862085505450036) (lf 169328549208114) (lf 169328549208114)) (node (lf 121510330785989) (lf 1103478675795738646) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056379) (lf 972868784883367974) (lf 2056379) (lf 2056379))) (node (node (lf 117658348609682) (lf 119859250413626) (lf 117658348609682) (lf 117658348609682)) (node (lf 105015911276715) (lf 8486421110491804434490) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610379350219) (lf 1103503966845255736) (lf 122610379350219) (lf 122610379350219)) (lf 3260711)) (node (node (lf 123155906789520) (lf 15301853284) (lf 123155906789520) (lf 123155906789520)) (node (lf 117111478853827) (lf 1008916276150272072) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772475619) (lf 7453313342881852227592) (lf 15772475619) (lf 15772475619)) (lf 3277145))) (node (node (node (lf 9740061023700435124228) (lf 128652189450280) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4228243499) (lf 7379517379178834346028) (lf 4228243499) (lf 4228243499)) (node (lf 120960038027404) (lf 1130488177992351752) (lf 120960038027404) (lf 120960038027404)) (node (lf 1666396739890462770) (lf 7969786155846221561878) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1187977) (lf 13422362664) (lf 1187977) (lf 1187977)) (node (lf 101717107957927) (lf 1116991672091082804) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311441748119) (lf 1130504671874973722) (lf 119311441748119) (lf 119311441748119)) (node (lf 3187075) (lf 972874282441506864) (lf 3187075) (lf 3187075))) (node (node (lf 120409073885339) (lf 136352327729216) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 900825487046672448) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15101305045) (lf 134703731048522) (lf 15101305045) (lf 15101305045)) (lf 3309873)) (node (node (lf 12148121763) (lf 8486322014807327686684) (lf 12148121763) (lf 12148121763)) (node (lf 8412670170696942895236) (lf 9150611993433217990732) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892455) (lf 999873890375827464) (lf 1892455) (lf 1892455)) (lf 3506533))) (node (node (node (lf 1400971) (lf 954868679756480523) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 7084369478396991160372) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 1130525561388253192) (lf 44535523156041) (lf 44535523156041)) (node (lf 9224480056518695862450) (lf 7969741122048971030554) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013756563) (lf 11543756844) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651925142) (lf 7527172402059630149686) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882133) (lf 137999850012710) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260685) (lf 8191327247407931654200) (lf 3260685) (lf 3260685))) (node (node (lf 86322065875085) (lf 125358016593996) (lf 86322065875085) (lf 86322065875085)) (node (lf 860289795624386718) (lf 8634058116775067467840) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 105785658228184424664121374) (lf 7231754255613330292744) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3277119)) (node (node (lf 88859811120685952419553286) (lf 1008892086894460956) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120437257) (lf 8634103163766457532500) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 7231799293808627335180) (lf 16577781927) (lf 16577781927)) (lf 3391859)))) (node (node (node (node (lf 1597573) (lf 12214951990) (lf 1597573) (lf 1597573)) (node (lf 102816082665643) (lf 1053944574500093992) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291179273090748661770) (lf 9150593986731289870426) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407411765419) (lf 7969876222341210996748) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 385041) (lf 123153758814219) (lf 385041) (lf 385041)) (node (lf 12282405043) (lf 9150485879449511854132) (lf 12282405043) (lf 12282405043)) (node (lf 8043744303020015894674) (lf 1103478675661520916) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577781943) (lf 7231952430489609371686) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087519248516) (lf 119858981978166) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 136902151184565) (lf 1035927978309894198) (lf 136902151184565) (lf 136902151184565)) (node (lf 9150593986187843240136) (lf 138000521101360) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3162395)) (node (node (lf 14966579355) (lf 125358956118106) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 954873080621727816) (lf 15235375299) (lf 15235375299)) (node (lf 15101321437) (lf 6789167505832317108232) (lf 15101321437) (lf 15101321437)) (lf 3260753))) (node (node (node (lf 10000343173) (lf 85771235426332) (lf 10000343173) (lf 10000343173)) (node (lf 164929965760524) (lf 116556688949288) (lf 164929965760524) (lf 164929965760524)) (node (lf 1679437) (lf 9150639028225121796196) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 8781532965983954173972) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 119857237147676) (lf 1695919) (lf 1695919)) (node (lf 169328549208084) (lf 8265123228703135580212) (lf 169328549208084) (lf 169328549208084)) (node (lf 121510599237781) (lf 1130507970141470742) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523735135) (lf 7969822195638356869162) (lf 8523735135) (lf 8523735135))) (node (node (lf 1269787) (lf 128655343566906) (lf 1269787) (lf 1269787)) (node (lf 1126004372998078634) (lf 954865384040333370) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245066955) (lf 1130514569895690302) (lf 122610245066955) (lf 122610245066955)) (lf 3162411)) (node (node (lf 123158188490896) (lf 15704506474) (lf 123158188490896) (lf 123158188490896)) (node (lf 117111747322053) (lf 8265096220299510841420) (lf 117111747322053) (lf 117111747322053)) (node (lf 15772442787) (lf 8781478916191355863048) (lf 15772442787) (lf 15772442787)) (lf 3440987))) (node (node (node (lf 9664798852) (lf 1116991671687872523) (lf 9664798852) (lf 9664798852)) (node (lf 7449600047) (lf 837764097147093036) (lf 7449600047) (lf 7449600047)) (node (lf 5436465227) (lf 1130500272620437512) (lf 5436465227) (lf 5436465227)) (node (lf 2007251) (lf 8781478923887937257494) (lf 2007251) (lf 2007251))) (node (node (lf 1543675923) (lf 14630469672) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 8412553067204515938358) (lf 135802505339063) (lf 135802505339063)) (node (lf 14564384919) (lf 1130522264061280282) (lf 14564384919) (lf 14564384919)) (node (lf 3285391) (lf 7969849224932702535736) (lf 3285391) (lf 3285391))) (node (node (lf 8043492070650799079562) (lf 117661166649416) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405495) (lf 918839885556187200) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832803997) (lf 1130534361910591562) (lf 14832803997) (lf 14832803997)) (lf 3473717)) (node (node (lf 15369412781) (lf 8265006121918684200988) (lf 15369412781) (lf 15369412781)) (node (lf 14430101705) (lf 9150639015030982262860) (lf 14430101705) (lf 14430101705)) (node (lf 16040911075) (lf 5682263784414951669772) (lf 16040911075) (lf 16040911075)) (lf 3359083))) (node (node (node (lf 42334217805837) (lf 1026926274868150283) (lf 42334217805837) (lf 42334217805837)) (node (lf 11215841098488869093392) (lf 7896026217641687826484) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12396576851988690042896) (lf 1130494775330652172) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007221) (lf 7010528444612839030810) (lf 2007221) (lf 2007221))) (node (node (lf 46732801187861) (lf 112162266251316) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 900819989488533558) (lf 1515577) (lf 1515577)) (node (lf 53332287332425) (lf 1130500274902138922) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 909831583702794302) (lf 3211535) (lf 3211535))) (node (node (lf 14832345229) (lf 13691240524) (lf 14832345229) (lf 14832345229)) (node (lf 4362543153) (lf 8634085138372831739968) (lf 4362543153) (lf 4362543153)) (node (lf 123710025195727) (lf 6789068426640514777096) (lf 123710025195727) (lf 123710025195727)) (lf 3178821)) (node (node (lf 100067236438178) (lf 1053928083168247836) (lf 100067236438178) (lf 100067236438178)) (node (lf 14564270277) (lf 1035944470984310868) (lf 14564270277) (lf 14564270277)) (node (lf 1892553) (lf 6272640659568023879692) (lf 1892553) (lf 1892553)) (lf 3539315))))) (node (node (node (node (node (lf 548869) (lf 3473785) (lf 548869) (lf 548869)) (node (lf 31339370061863) (lf 864790088797028392) (lf 31339370061863) (lf 31339370061863)) (node (lf 1646729) (lf 9150566962934502342742) (lf 1646729) (lf 1646729)) (node (lf 2040009) (lf 7231889365801174908940) (lf 2040009) (lf 2040009))) (node (node (lf 112710479126669) (lf 105561572507659) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702701) (lf 837768495193604148) (lf 11879702701) (lf 11879702701)) (node (lf 6107603027) (lf 1130507969470382092) (lf 6107603027) (lf 6107603027)) (node (lf 8121147447) (lf 8191327230915257237530) (lf 8121147447) (lf 8121147447))) (node (node (lf 117108525670547) (lf 125356405981236) (lf 117108525670547) (lf 117108525670547)) (node (lf 66524816023607) (lf 9150548930943806783542) (lf 66524816023607) (lf 66524816023607)) (node (lf 12691900407449987481672) (lf 1130514568553513002) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3178773)) (node (node (lf 4228112411) (lf 126458065109076) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272048) (lf 9150620994035402981440) (lf 106115624272048) (lf 106115624272048)) (node (lf 1008928926708973774) (lf 6272586614173472079880) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3162443))) (node (node (node (lf 1597587) (lf 14630469643) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 105561572507688) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206509478091) (lf 9150621008329054142554) (lf 129206509478091) (lf 129206509478091)) (node (lf 1126029114627145898) (lf 6494019607249497178132) (lf 1126029114627145898) (lf 1126029114627145898))) (node (node (lf 647215) (lf 128651317035019) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 8486421107193269551156) (lf 12282388643) (lf 12282388643)) (node (lf 1531272257522516036) (lf 134700107169812) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1693419988264353848) (lf 8781478932684030279718) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 10256777031044682629126) (lf 136351656640566) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 136352328261812) (lf 8043645209526441345082) (lf 136352328261812) (lf 136352328261812)) (node (lf 1117015867454554312) (lf 1103489673193881656) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3375389)) (node (node (lf 15100797085) (lf 126458870415456) (lf 15100797085) (lf 15100797085)) (node (lf 55531042054213) (lf 963880279876485192) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 7231916385199915925512) (lf 6913040483) (lf 6913040483)) (lf 3473749))) (node (node (node (lf 13221601413) (lf 1116978477548142603) (lf 13221601413) (lf 13221601413)) (node (lf 96768634470540) (lf 123153758814248) (lf 96768634470540) (lf 96768634470540)) (node (lf 1495239061920104516) (lf 1117021358905032810) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1949872) (lf 6272586621870053474326) (lf 1949872) (lf 1949872))) (node (node (lf 5435957261) (lf 136349911810076) (lf 5435957261) (lf 5435957261)) (node (lf 1499191) (lf 9150593965840568942644) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 1103500666028621846) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1040505) (lf 828759093828583472) (lf 1040505) (lf 1040505))) (node (node (lf 85232590831888008332066826) (lf 116561118134336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 9150611983537613340730) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029609626) (lf 1130534361105285182) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326251)) (node (node (lf 1466531) (lf 7527082315773431414812) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 8486484170782192386124) (lf 125908377247941) (lf 125908377247941)) (node (lf 195719848542276) (lf 882780299124572168) (lf 195719848542276) (lf 195719848542276)) (lf 3318163))) (node (node (node (lf 109960827576452) (lf 1116992771199516683) (lf 109960827576452) (lf 109960827576452)) (node (lf 11745452199) (lf 8265096202707324796972) (lf 11745452199) (lf 11745452199)) (node (lf 7449862223) (lf 1130511267736879112) (lf 7449862223) (lf 7449862223)) (node (lf 2023603) (lf 882787995705966614) (lf 2023603) (lf 2023603))) (node (node (lf 10134659219) (lf 16643981352) (lf 10134659219) (lf 10134659219)) (node (lf 100617327796375) (lf 7822284278442500816950) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967038103) (lf 1103483074916057126) (lf 14967038103) (lf 14967038103)) (node (lf 3227913) (lf 8191237175415384080440) (lf 3227913) (lf 3227913))) (node (node (lf 15944730714125) (lf 128656283091016) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911309487) (lf 8634031095177303195712) (lf 105015911309487) (lf 105015911309487)) (node (lf 69825498701915) (lf 1103503968992739416) (lf 69825498701915) (lf 69825498701915)) (lf 3277113)) (node (node (lf 125355869618308) (lf 9150485866255372320796) (lf 125355869618308) (lf 125355869618308)) (node (lf 117661570236610) (lf 9150548947436481200212) (lf 117661570236610) (lf 117661570236610)) (node (lf 2023655) (lf 7010429357724455305228) (lf 2023655) (lf 2023655)) (lf 3539307)))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 1333096279248805926) (lf 837769590141796392) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 14564270217) (lf 1008923972731666518) (lf 14564270217) (lf 14564270217)) (node (lf 58830516477995) (lf 792710505600253964) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 112711552966797) (lf 112159515197516) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879686289) (lf 8265006135112823734324) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 137998105182220) (lf 14295916739) (lf 14295916739)) (node (lf 7986798679) (lf 7453250308979743342630) (lf 7986798679) (lf 7986798679))) (node (node (lf 117110136348821) (lf 12080627764) (lf 117110136348821) (lf 117110136348821)) (node (lf 66524279119913) (lf 9150566945342316298294) (lf 66524279119913) (lf 66524279119913)) (node (lf 123709622509769) (lf 1130525563669954602) (lf 123709622509769) (lf 123709622509769)) (lf 3326229)) (node (node (lf 6375858207) (lf 119861129461846) (lf 6375858207) (lf 6375858207)) (node (lf 13624713411) (lf 1116998269160849472) (lf 13624713411) (lf 13624713411)) (node (lf 1008928926440472734) (lf 6789149491433807593480) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3293515))) (node (node (node (lf 872488965) (lf 15301959780) (lf 872488965) (lf 872488965)) (node (lf 8633913991695816810634) (lf 1026930672914726952) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314800843) (lf 9150612004428334268512) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826438324303) (lf 828743700665794580) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433745) (lf 10469310492) (lf 1433745) (lf 1433745)) (node (lf 6863008549520194945170) (lf 8043735278220454035508) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510599237843) (lf 1130488178931875862) (lf 121510599237843) (lf 121510599237843)) (node (lf 1121531563521802424) (lf 8781505954281794551846) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118209782145171) (lf 112162668904506) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814629402) (lf 7896107285733515526202) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224275482) (lf 138001057972280) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162407)) (node (node (lf 15101075613) (lf 126459138850916) (lf 15101075613) (lf 15101075613)) (node (lf 97926681115943859833552900) (lf 981894678385999944) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15772459235) (lf 8781442887394336833544) (lf 15772459235) (lf 15772459235)) (lf 3408215))) (node (node (node (lf 73735) (lf 100064886702120) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 136347898544168) (lf 4228259887) (lf 4228259887)) (node (lf 121509793849485) (lf 1130484879457419272) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 7969741119849947774998) (lf 811091) (lf 811091))) (node (node (lf 9731940489) (lf 12214255656) (lf 9731940489) (lf 9731940489)) (node (lf 34638307581975) (lf 1035926878798266420) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 1130494776270176282) (lf 52232775720983) (lf 52232775720983)) (node (lf 991297) (lf 7453367408067613327408) (lf 991297) (lf 991297))) (node (node (lf 102815008792731) (lf 125357211287616) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956063) (lf 1116994970625966138) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832853205) (lf 1103500669115629636) (lf 14832853205) (lf 14832853205)) (lf 3178801)) (node (node (lf 15235080355) (lf 7379517370382741323804) (lf 15235080355) (lf 15235080355)) (node (lf 8412670172896167502018) (lf 9150593979034708475980) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876195) (lf 909801896888844296) (lf 1876195) (lf 1876195)) (lf 3391845))) (node (node (node (lf 614411) (lf 102263037575179) (lf 614411) (lf 614411)) (node (lf 16040452263) (lf 1035922480751755308) (lf 16040452263) (lf 16040452263)) (node (lf 1827023) (lf 1103500665089097736) (lf 1827023) (lf 1827023)) (node (lf 1859795) (lf 8191327228716233981974) (lf 1859795) (lf 1859795))) (node (node (lf 10403111059) (lf 116559775957036) (lf 10403111059) (lf 10403111059)) (node (lf 135801968320663) (lf 8633941017687197483062) (lf 135801968320663) (lf 135801968320663)) (node (lf 1777753) (lf 1103492970520854566) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 972878680488017976) (lf 3178765) (lf 3178765))) (node (node (lf 10537361557) (lf 117661435084876) (lf 10537361557) (lf 10537361557)) (node (lf 864796144299327646) (lf 8634040102376557953088) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 69825364451407) (lf 5460866824533992112136) (lf 69825364451407) (lf 69825364451407)) (lf 3506491)) (node (node (lf 56628540153895) (lf 9150566931048665137180) (lf 56628540153895) (lf 56628540153895)) (node (lf 126458200178882) (lf 8634085149367948017748) (lf 126458200178882) (lf 126458200178882)) (node (lf 15504007335) (lf 7969660049559096819724) (lf 15504007335) (lf 15504007335)) (lf 3342703)))) (node (node (node (node (lf 1138821) (lf 10470121500) (lf 1138821) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 100064014286888) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979639883) (lf 1053959969005453398) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164155175485482) (lf 8191183108030599725068) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 7527046286980976582794) (lf 119856096591962) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3691421747) (lf 864790092957876276) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 1130488178797658132) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 7969786164642314584102) (lf 16712130775) (lf 16712130775))) (node (node (lf 954862087519248530) (lf 112162400469046) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115288719541) (lf 1008906380545622070) (lf 106115288719541) (lf 106115288719541)) (node (lf 136904298930389) (lf 1103492971191943216) (lf 136904298930389) (lf 136904298930389)) (lf 3277079)) (node (node (lf 1826975) (lf 136353804124246) (lf 1826975) (lf 1826975)) (node (lf 1728707) (lf 9150503904843137646664) (lf 1728707) (lf 1728707)) (node (lf 6510338137) (lf 7969741112153366380552) (lf 6510338137) (lf 6510338137)) (lf 3178833))) (node (node (node (lf 4630618117) (lf 16644137080) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 1117004865827602472) (lf 26941055131661) (lf 26941055131661)) (node (lf 8634058124478226456714) (lf 9150639026026098540640) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16040943847) (lf 882786896194338836) (lf 16040943847) (lf 16040943847))) (node (node (lf 1695883) (lf 109961632350236) (lf 1695883) (lf 1695883)) (node (lf 1387139475112869908) (lf 8043744285419708792884) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 121510330785941) (lf 1130500273559961622) (lf 121510330785941) (lf 121510330785941)) (node (lf 2056413) (lf 8191327237512327004198) (lf 2056413) (lf 2056413))) (node (node (lf 117659959222418) (lf 123157785346106) (lf 117659959222418) (lf 117659959222418)) (node (lf 105015911276699) (lf 9150503897146556252218) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610379350171) (lf 1130525564609478712) (lf 122610379350171) (lf 122610379350171)) (lf 3309863)) (node (node (lf 123158188507292) (lf 136354877866086) (lf 123158188507292) (lf 123158188507292)) (node (lf 117111747289283) (lf 9150611991234194735176) (lf 117111747289283) (lf 117111747289283)) (node (lf 15504007363) (lf 828737103596027912) (lf 15504007363) (lf 15504007363)) (lf 3342681))) (node (node (node (lf 9740205138888510980100) (lf 864785690750451723) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 819749698637578284) (lf 7449468971) (lf 7449468971)) (node (lf 990904631520952460) (lf 1130494775062216712) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023669) (lf 7453313350578433622038) (lf 2023669) (lf 2023669))) (node (node (lf 11879456905) (lf 13690830888) (lf 11879456905) (lf 11879456905)) (node (lf 101717107957911) (lf 7379535399074901999670) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967054551) (lf 1130507970409906202) (lf 14967054551) (lf 14967054551)) (node (lf 3195139) (lf 7231979461982978293816) (lf 3195139) (lf 3195139))) (node (node (lf 120409073901723) (lf 12885934144) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251527134608856825886) (lf 7896125303430559924288) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101305037) (lf 138002265931850) (lf 15101305037) (lf 15101305037)) (lf 3375413)) (node (node (lf 15369347235) (lf 8633895967397272535068) (lf 15369347235) (lf 15369347235)) (node (lf 8412670172895966150788) (lf 1026932873683042380) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1612353545167495266) (lf 8191327221019652587528) (lf 1612353545167495266) (lf 1612353545167495266)) (lf 3539301))) (node (node (node (lf 1663115) (lf 963875879145439243) (lf 1663115) (lf 1663115)) (node (lf 26941189365801) (lf 7379517383576880857140) (lf 26941189365801) (lf 26941189365801)) (node (lf 53331750395977) (lf 1130534357481406472) (lf 53331750395977) (lf 53331750395977)) (node (lf 2040053) (lf 8191102050933888303130) (lf 2040053) (lf 2040053))) (node (node (lf 14161240211) (lf 100067638165556) (lf 14161240211) (lf 14161240211)) (node (lf 9076626847213796245654) (lf 7896107283534492270646) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348809) (lf 1103500667102363686) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293453) (lf 8781623057767711047736) (lf 3293453) (lf 3293453))) (node (node (lf 121506572230805) (lf 126457528238156) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 9150566950839874437184) (lf 1581121) (lf 1581121)) (node (lf 105785658228184424395685918) (lf 7453115184498247565320) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3309887)) (node (node (lf 88859811120685952352403462) (lf 9150611967044938924060) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 9150611997831264501844) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892581) (lf 7453160222693544607756) (lf 1892581) (lf 1892581)) (lf 3424627)))) (node (node (node (node (lf 1204363) (lf 12483387450) (lf 1204363) (lf 1204363)) (node (lf 129204361732267) (lf 102263037575208) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385855918090) (lf 1008926171754922074) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 129207851638955) (lf 8191264172823892541452) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 647185) (lf 123154631475296) (lf 647185) (lf 647185)) (node (lf 12550840499) (lf 900818889976905780) (lf 12550840499) (lf 12550840499)) (node (lf 1744981) (lf 1103483073708097556) (lf 1744981) (lf 1744981)) (node (lf 16577650871) (lf 7453313359374526644262) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 123157516910646) (lf 1237015) (lf 1237015)) (node (lf 105565532897460) (lf 9150639002936354357302) (lf 105565532897460) (lf 105565532897460)) (node (lf 1008925627905638600) (lf 1103500667773452336) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 3195163)) (node (node (lf 12819095703) (lf 128657491050586) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 8265105225299742343240) (lf 1613893) (lf 1613893)) (node (lf 15101321433) (lf 7231889363602151653384) (lf 15101321433) (lf 15101321433)) (lf 3342673))) (node (node (node (lf 1122437) (lf 819740903416971292) (lf 1122437) (lf 1122437)) (node (lf 11879686315) (lf 1008926169741606952) (lf 11879686315) (lf 11879686315)) (node (lf 44535388921925) (lf 1053967665586847844) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 909808493958610964) (lf 16040911023) (lf 16040911023))) (node (node (lf 927837191354318986) (lf 123155772080156) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12416622771) (lf 8412697181293080428596) (lf 12416622771) (lf 12416622771)) (node (lf 119311307415701) (lf 1103489670912180246) (lf 119311307415701) (lf 119311307415701)) (node (lf 8523735103) (lf 7453340383171314171946) (lf 8523735103) (lf 8523735103))) (node (node (lf 50029725442067) (lf 136351925076026) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998078618) (lf 8486484160886587736122) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122610245066907) (lf 138001460625470) (lf 122610245066907) (lf 122610245066907)) (lf 3195179)) (node (node (lf 1335331) (lf 16644030584) (lf 1335331) (lf 1335331)) (node (lf 125907840344261) (lf 8634031101774372962380) (lf 125907840344261) (lf 125907840344261)) (node (lf 8634112179769926238370) (lf 7231979435594699227144) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3473755))) (node (node (node (lf 109960827576452) (lf 98964502642699) (lf 109960827576452) (lf 109960827576452)) (node (lf 11879702699) (lf 9150449846254446313516) (lf 11879702699) (lf 11879702699)) (node (lf 6376005711) (lf 1103483072902791176) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 7453340372176197894166) (lf 2007219) (lf 2007219))) (node (node (lf 1812111379) (lf 15033172008) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 8633913996089433210934) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804250415255) (lf 1130525562596212762) (lf 135804250415255) (lf 135804250415255)) (node (lf 3318163) (lf 8191210153817619808312) (lf 3318163) (lf 3318163))) (node (node (lf 8043618172539944263818) (lf 119860189937736) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691405487) (lf 7896161332227578953792) (lf 106115691405487) (lf 106115691405487)) (node (lf 14832738461) (lf 134704670638160) (lf 14832738461) (lf 14832738461)) (lf 3506485)) (node (node (lf 15369347205) (lf 8412580074508629049372) (lf 15369347205) (lf 15369347205)) (node (lf 15503909065) (lf 1053954471447314508) (lf 15503909065) (lf 15503909065)) (node (lf 1892579) (lf 6124985642184786214924) (lf 1892579) (lf 1892579)) (lf 3391851))) (node (node (node (lf 80999653353768227677749252) (lf 1053947873035026443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 8412535051706494795828) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632502292496) (lf 1103475376589717516) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023543) (lf 7453250302382673575962) (lf 2023543) (lf 2023543))) (node (node (lf 10182836931262867980292) (lf 116560312827956) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737953558581) (lf 9150503894947532996662) (lf 35737953558581) (lf 35737953558581)) (node (lf 66526963769429) (lf 1130504672948715562) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 972881979022901310) (lf 3244303) (lf 3244303))) (node (node (lf 121506572181645) (lf 117661971955796) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 9150593972437638709312) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025162959) (lf 7010429355525432049672) (lf 123710025162959) (lf 123710025162959)) (lf 3195205)) (node (node (lf 126455515504802) (lf 1116978477951549468) (lf 126455515504802) (lf 126455515504802)) (node (lf 1646789) (lf 9150639019429028773972) (lf 1646789) (lf 1646789)) (node (lf 16711999689) (lf 6789149493632830849036) (lf 16711999689) (lf 16711999689)) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p34393 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4076028901ca0633d7466c502f81c24072816c0d51fbd40ae02a8003024940a601e805ca04f01440925025807a017a80ed01d0151408e3ff8714a0431c5480fc7ff0dfd40763808f4b02491d56054870304fe1b7e36f875484f709ec66f818d195d09ee0c281891995002612886b30d6209ec7e4874f0012014436a8cb30e7a3d7410b860d1981406e035806d19a1406606680c918d93f0603881791f811d963b2901790161c42809c0551f8b02a47e286e2a0231fac391500d849a014c35a80a91f921bfc1bb86d906da1ccc16381f0829706540a5500783fa0b1c0924fe39fc61cba7e1cfc31ac93f460c281249a4709b417b414ba0260b1c803814b048a348c8068c770192013c1218d1104963f4435a901106e206cc136817919f632b41048fcd00621cbc36a86e300a94046803901519c2404c163814b048a348c8068c770192013c1218d11049601b40388fd1046a0ddc1b183811a72083480880bf0daa116c3978fc91f9a061467d82e9199940560b88ff2a0230834064804f0dc61d3c13d8377036605e48085013a00e052c1228d23201a31dc064804f0486344412582350d6a0db41ba8377070209b469c8cfb041a070413d874f0ea61b5436c872f0dce07c41668ccd0266039c808ccad201f00c402a500da00e01147e8805ca01709ec7aa81f0a013202c3975007829640167fc9000a007203438f50018d6a1ac41238ff580ea09a44654fd182961ad435880ab015a02bc1b8828b01a2091c465c1c50465052e0f68d1111963fe46918237192603440f68d111ff2348c4658237192601c4022809102e233840b288cb03da34447fc8d23046e324c0388045012205e4656824b00da037c7fa814b199a01440c28fd1024a1c5436c86ff01523ff46ae8fff88ba35920a5c8cb03da34447fc8d23046e324c0388045012202540a58ffd1aba14ac6b684e7032a1ad435985910b0e02f40d783709ffb1acc7fdc6b11eb9052e35986b102963ef23c6c0a90e3e1b7640686fc8297348c11b8c9302f232b406f843d00da1acc3588d6508ba3fec3c686dd0e46052c109899e9ff701b435a86b3083e084c49a4ff59fea3fe60ca86b504c63fde1c183709feb348c0668d649fa306547e88d390d6a0b1c166837504da33ea7eccfd90e053fce35a86b31fe301cc0af4fd19fa23fbe35a819507020dc27f6c0cf00b93f860cd8faa9fa31ad47f08fd09fd7039c0994fe98e2e1fac39a4fe7824a01547f2c7111fc7202c3714fe185b233ec46581ed1a221ad435880af04c6348c11b8c93008a017463b820911a2084c4724faf901a1c22465c6b5032a3f8c4658faf062e3f841ba4faf9f5e0792465cfaf03ca34e44658faf0cda1964162804903ce070c67d8207041631dc7b38d229fc7065435a83711fc3232c057826d04c633ec691820918ee3f7e01f805c9fbb204c3f941ed8d6a1ac403a81ec9e7701dc79d4fdb8e3207047ecc1f11faf1b7c39b47df901e1f7a7eac2db02653f4e39b80a90dbe1c0a7e5c6b50d663f2a0f6c269045d07960f2801b03d93f461c0836c9f9f01cc7e54fcd838207c27e5c0ef02c53f2613d8fc781521d3c7e2c80b0df53f0e35986b1019a09ec3a786d50df602a422e8fbc9f83010c0484fbf8d661ac42318fbd9eba35727ddc6b5015a3ee605783749f6f09b47dac1c303f93ebe3008fae9f6709b47d8c1c303fd3ebe47986c711e93eb600e802903c53eae35a86b31f5301cc0b14fa788de16427d2c66b0cc20fa41f5846f09d90dbe23785a286db0dbc05c836c9f471ad435882710c863e8605d83709f1b19ec1de855b09851da67c687689f3f19ec28686ae9f3b07340e786749f3705040b44f9990061d6640787589f2f19f47cb44d18d1e13427cbc29d05893e5634c867706361aba7c9cf4100553e4602281e69f1f19dc245850d021e13127c6c8130ead1fde3fb86548f731ca43d2c8050f491c9e3dc88130e4d3e2e3e087cb0edd3e263d08f8790261ee27c2c6570d753e0e29786550f7a20143fb47ad90261eb27c0c7290eb720143ad4f7f85220a2405f4f7d891214ba7bdc025004e16fa7bcc26904553dde133822c9eeb156c1e384509ee713cc7b8c485094d3dbe00c802707a13db60e381c506853dae19f834300ea0714134822c9ed3139c27080f89ecf035c02e4f618aaa3d827b2c40f00c53d8e2ab8f61836e06d40ca83869ebf0b0407581129e430e547904f5d80ee11a41ca843a9eb7039c0894f59822600940f44f5784fa3d56397880b0e9d0d0e35a83429ea711bc0d084e70b113d460588f4f817606d27a6c3e90d360f9a02fc0d500bd3d2e3f587169e9311a47a3c3e91e8b177c2f386749e8702dc0154f41838e072433a4f3f8d3611a41f44f3d88d20f9a79dc46b08753ce635685269e6f03540c981b29e6b11cc05f4f338aae1152798c6630cde13b2797c45d08fd3cb606a819303693cae06a805c88170354205805e9e530b0c08e4f2781ce04520dec55708b106de0de80ad036d3c9635886b516993c8e20680609e4301dc23484329e3f31a42958c748b17167435d45878b1602ec2c34f1d892a125c78dc1e103b200aa78cc66b0cba3c5e2af86ba9e2b072c11547cf901e1f3a789c5570d753c4620a85309e1f17cc784481190262042786c0f702b93c2e247849100553c260e5826704093c1e27b847707f5) (ReplayFast.packedGroup 6 0x1ffc3e387330e0607dc05485d508ce3efc1328642a1a7434c67050b3838a42ca26cc1a109b204d2869c32b1a2143360c3806b21991e063ff8780a1a3071412350cf80e21ac435a8241045d43361aa81450eee1f1c3924f999f324212823d0470151432e0228243219307140f150c78dfa02a2862ccfd0656344a85fc075206942ce35886b500ea08fc11850b18092070c0f150a7809e030c03f8057213f41c4379509d81c2049284dc32b042942062b28c309e53098c1b8493d80da08520afc15f109a24f484d909f140601cc33686610d62064480a900505ea0bec81a8247070a09840ff85fb0d8e42020afd09b127a01cc42686590d6619b435886b5213a427c0f18f290322057c0b782c5214a0c64840509f940619b4330802503863f8417d509d80e61acc35a80190322058a845c6cb152542063658b8aa06b1ac435a90a69e531ac466ec6c713791dae407876a992f1fac3a149538bee07a249ec953192e24f462a8c15807a3caa49ed08119a6254c64b884d21161adc32c86b30cc219ac106820919aa333c85882c30092070c16f8cd703d2174c60a8cdd098613b4794819708de40d449e4cdda1164204669820d19aa1ac4356909f137930568408cd32116083466a86b119ba1ab484e8c150d8e305a84eccdd0d661ac44de899f0ada337c0cb859f213933768408cd32116254c64b80490412333c0e1820d19aa0b0c0f485d3109a42c466b86b70cb21ac43358cdd09863ca44c4893d132a06bc27889a8a1033fe485f884d0cda1984358908105ea0c6c8595081a17e43141309080a18b42fc4a98c9701ce1ac441a908101b2064c09a80bf0092070c1f08f42a1031ac44de884d0cda1984179831b210142fe7fc90bea1871e7c3bc86f8a18315b44de50bf99ae24f635886b5127942f63a287c70ded42ee0658cdaa173034c1228292a1630b647fc90b0a14301c406982452099254e85086b1137a1b2c4a946e18dc21e7a85bc34b20c524f64de893d0696254a85ad0451fd9429e0e582670465428642690a706364282859d081137942c6667820919a542be485898901fa2312853c84d01f6429484586b119aa429c18789bb1f2a3d9462a820b041a333c66990ad84c242ae0e190a98bd207fa853c6b11215429632c866d062e0b127e5cfcb188d4276359892588de1632426d00d109a1ac449283531379425e0569028a12709847da500d8d6a1ac449e484d8d62249484b884d0d62254a426d08b0cb21acc33686b52126213466b8d2500e6064484e816301d20b12426c6b51ff206541ba826d201a2134669500d832a3fe432c866d201a3f8480a82c5004a006480081e2a1271ad4852837f21260dd4851c2710c8d424e85290a30336067c0d18cdf21260c8a852d0a32116335c85283851a25429603986b30d621ad413a819102c6057c80a8025003206ac0f1805d048e318c119820904ce33aa851c31d2143426c84fc6b12101427684586b10602242a3ddc80f0f75426e35889bca1331b4461c50938ac61acc33086b10cd626f44cf85670ada26a48498994a12f1ac484ac6cb1379424e28884eca1231c0c054508f99ae280c65e47a3901e1e8a846c299056d422e35888e4a113035c81450878466340281fc0530d621ad47e681f1207e3342842c2990569420e69e84651a8d3fbe03986b10d6a3fba840c6c7137541060cd83749fdf08c4117802501723eaa7e5c6cd18713f060c890149e3f1b3c6234a0383323f2a0bac0730d661ad40178031190e3284074817502c1280614d8353065d27060688fc08e131c2440686e48adf33443068cd880c741ec7f78271210615bc4e08ce90412018c63049c1840e083462b8063807e018a426cccf040e3352425cf1f18a915be0f681950cc219b413886b506ea3fbc84182f71f96406c840837106ee1acc3588a051402280c426884b210a190c05f85d5018206ac0d89041138216342b7814119bd421622d846d08e6050c7e480cd1ac2355c2958cda8287050c2b88cdea10709c435885e508e2190a840c24b049a338a83fc4730b1940f6231906aa01b03a47f040638d62017403180b10bfa190a7eac19f1fa93d5e138824d00a61ac40e0900d08b6190c2ea8f57207941f616181e29fdf41ec1388feea0c70a64831507b84ea191a836c2170dbb02a436e873e8e7b202c39e4f65807e3d9236cc6b30d623d7468346d580a6094405486ff0db21ccc37d86d50e9e41b283cc07504d21ad4358822f046608d40df900ca0db1ad48368fcca0ef1ffc3995075824a32ca839c0c9018a312a838c7ff0dcd41be35986b11eba31a2807c0530412403a836c2c706da0ddc140506b9eba33c2834c46119e9419e02880a9204204b2832c0cd0151418e15a8769065d41861c78458a0bf02ec1ba505d97161b1c5c6505b8d6a19b433081951fde0bdc1ba5059901a1bc282bcfc704f9415626e85a2a0a740e46b050518b8a3f7632a8fdd0f99413e35e8c2aa09b0114048504b901a1cfa80fd01f0e654126029903ca07311bc81c50478df6202c37750458d6e00ec01e81808dc302a43708704a0871bfc0545041833e3f2c35a837106ea0ddc16382810e9e1b5437d872f015207d40a18ccea07f06fc119503d838207ca81dc179036540e63599032a06f00941195035835e1632819c4e70b213f2e0398fca801301b411b80c50011)) (q (ReplayFast.packedGroup 6 0x43a665e8cc11fb6413a382c705015133fe0c88009217e406c0c180bb0172013c35986b1032a065c86a903f2176436405487010e061fac3e387750fda33fc7ae90e306561afc6ad86c306b60b1c10185d50c691afe19586b10d6a1afa873cccb0a563302871cd6d0a563ef286fcccd08ca330286ed0bf21c2437281fd03f04aa095c8708d46a07f42fc68090e1207d437636c84651a2141b681f906ca1b302ec05c86b30d6243847df90e913993ef635986b11f79435635986b11a8a3d742958d3ca1771b642958d0ea10f183469e506d9a02095c6a3506b801242fc0c8906182be15bc670504f8c1a108281fc25521cd40f6838879a8d7f183435f8b4c9fb7095419580110026053420c821a9fa71b2c6154fc38df602a269bc64719ff438c0044af3a1d6093c680400983260022519c6b30d62118c8184a218c8a334a507ca0f04b609746754a0f99f609646a349cd9eba356a432c23504f90d563068b408013002405c80b30d621ad41aa88cb19651dce20184ec8eab3f4c0f943558012065c66590d919620d540c88caf00d6060c05d80b9009e1ac41298755199a190c2ea877303e61cdc3e387030152032c66247738412191465b47558012065c6658191195e1acc3588ffd198214ac397c60d209d0d5605c80b30d621ad40df81c1046632ca004c66d0cc2047c3aa8a3300120d1c16782fb06aa1cbc43289cd0186065c1678259030602e402787731a423244867909d1fb6343a3b9c0e1059e096405d80b90166013c35886b5207a0cac3b981f503e217540df8643046643546888c810d8642840d28af28ee7060c35987370e661f1c3ff87190ee604b41ac85690ada2c9c0d48b0a939b0b3c1aa825903063f9a432c75514660024167811f0cda19841a382fb06aa1cbc12c804f019221944e681971ada01ac12c86b51442343c1958a0e9443060c05d80b901661acc35886b5046608bc014823508763f242328d5a939b013c12c82cf06aa0324432872f00d606440c180b9016640f44e686c308ce43724e6c6b10d6a3f0c8698235045d219605d80b90d62190c2ea8f5503e91cbe12c8191030602e405990df207e1cbc399880b0ffe1d3c3b983590d8633843228cd301920a021aac2cf04b206440c180bb009e082c10489cd21be33546698385216642ec432835519a12736104820b059e065c4e690f31a6e0e1469049cd817240f419590d514420e145938af30282159c4e681a715d528868598cfe80131d5408f81910172065c87b90fb19ae01ac004820b04123494689838520c100260c890fb19ae1d5408f866d0cc20bec05c819721ee28cc87c82cd1a4a00240c88a2119ad41363068d0094431acc3588f5d1a7a14ac51040098322335c0359087030602b405c80b3009e1ac435a81a5070a435c064824d20d6351c2338fc9046a08bc6808009209a321a835c24d017602e435886430baa07cc7aacf55050128ce08f8191017241ac0cb8a3320b6335a519c06b20d60ddc3aa811f017243dc519820920b641860c180ad0172013c8438d13052642cc85c864520c208d46808c871a8e094c061846720d928ce05c811f20d643dc3aa80bb01661adc359866d0cc21ac435a90fb05f643e487f824d04a6435c6808233219e00a4643843b1a7e115469e84410a5628ca87fd08701c201ac0c180bb009e1acc3588d3f0196117c05486fb0dfa1bfc405880d0ffe1b8c36b871f0f121ccc0f985d51eba34f4295814702ca43fc1c4800707d20fc402c50ff815a02cc0278015083600b4017843d0126321a87ec80f0feb1fd432a50f9a10e060c02790fd21f207c287ec0bb017202cc35b86b30d621ad412682531a26340411990cf0052321c21d8d3f08aa34f42208a12a1f7047c05c905aa1f31cdc3e38719213943de82d8d44a0d71d5408f866d0cc20d1c17d906aa1eb0d2c50750f380d609640c180ad0172013c1048d21052642cc85c8645046a343c6488d6d1ac2070419580c308c21b7410a50f18b26120286fc19719bd41ae167903d069624a281ec6b512211d5608f819101721acc33686610d62333c82d819705f633ac67c875520d631f635986b521be0d241a68b428eab065c67c903d0172047c82d8ceb0cda198417d8191199e01ac0c180bb0166013c35986b10d6a31f46718233045e00a411a843b19e214ac593828d19ca03241278754964f1acc35a8ae916f20d4c5934c7d832e33e405c811f20b633ac0c88ccf0d661ac435a832b18fa2c9c835c52b20d531f60c88ccf0172047c82d8ceb065609540cb8cf9207a19b433082fb0d6a069463e8ce5070a33a4165891098fb0644667806b030602b4059804f01921d5411a8237209a31f2877cfc500b5421e05c80b30d621ad40df81c1210d43b68598d10a1d709541258d12a1d302ec05c86b108ca40ac6b6503d8d661ac481e50e784ba3442872cd01059633fa871c0bb01724386358902b8bca190a7f3c04f20561f1c39b81f1001e00147f3502b809e1bac38c902a9f7f119c7df501fa03e07d286fc6b30d6a2c441a58adaa1bb02a41ac870121b71fac3ba5061a166340405d80b901661adc35986b1217219146a3860d1a7a10dc830843aa1b31acc35884631eba330286bcd13059e32da3a2c7c70e89435635886b519fa1dde03a88ca86ab07043bb835506b20cac361864519c11dde35887730eee) (ReplayFast.packedGroup 6 0x442432286b30d6243bc6a18f5d08ba34f2877c6b104e241aa6a1c13f0d660024884859110ca01ac0278ceb1a26082481c84d7197a350c0c283f921dd444687d8646a21f1acc358910d80ee10ea884c46f027d219609f800910ca030406480c3019634747fd832b191e01c423790d51ffa4422885c2cf0c1a2b7a884c3470ac619b433086b10d6a355c8298cc519ea0bec167864515be18346b250d584c202fa7fdcc8f0286342a690c6b108c234847de48658d663fec432500d87ea11ea65bc0770d661ac421d838f086e098405f80d303792196432832b030e04fc0358009009e1acc65b845b0b22133480690391982038409387170fd61d0c86a90fb1aba11846ab50d5998209541a3866d0cc21ad467882fb03820b3c10d8ae31fce18bc1048d5d0c8a3462806c865196e0cac20b900c996f219412a8187027e01ac004804f0d6602a437f87ff0e2a435435f903908de32dc66050d590ca09540358187009e02a437f87ff0e2a04fc00486b308de164426690cf21f632c486a827b2072330287dc6b11a41433e359800908de1644266804f219e435e0708126a1ab1acc09f800908de16342c98591099a219412a806b030e013c05486ff0ffe1c5437e880d0e7e1bec40587970656158c65881c10436105413d8f2f198b414c66250cfa072333213dc18700d609ea7ffc4731ac921967fe8fff10ca11842328d5690cb3ffc12e8187027e01ac004804f0d6602a437f87ff0e2a219485f903908de32dc65948659ffe04fc7fa90cf027e061c12e806b009e02a437f87ff0e2a2194658c009009e1acc81c846f196232de2c880e121f5219603a825d009e02a437f87ff0e2a1bec405874f068e002435986b10d6a435405e8591099a40e465b8209038a21941184cb7809e435c0958cb6a19f01d409f800904be421e237902f81b202fa7fac25d00d6061c00486b319c640e42378ff519653ffe09f8ce51aba3ffc6888075206a33ec1a38a0f030e01ac00486b3207211bc6668ff58b22038416784cd20cd3396358847319ca3486137902a99cb002423981870c8a104c81c835b19c633f46598209143b0b3c7f34413849e0964672435b8d6209ac835427b81c20b3c833413f8d621acc7ae835b027e032c6b0414384be433a09fd08706b635b46ad846500d604f4004804f0d6a04fc6a284131a1e095c306814319f209b41ba82c705d209ec81790e68287421c1ad8d6d0826343c035813d0d621ad47fc8d210412293436a81431439104e35886b51fe904fe843835b1ada04fc85f86bf1a1d04fe843835b1ada11940358187009e097405486fd101a1cfc67c813f1a1e183419581c1043504fe1ad8cf9210e35b4232806b030e013c12e80a9027e3484104825d21fd04fe03a86fd101a1b5c37d880b0dde0d6c035804f0d621ad412f90cf045e08cc6488235037e00bc3ba807f082604fc00a5105a13a3312880cff91a7d436606480cb1a7e3fe468e5055871e034c22c4d478b2606ea695c14b1a8d0d6e35886b31eba0d6a3bac02f01050dee05487030f8e1fb431a435ba10e14ac6ae8fbf031201ac004804f1aae032c1ad824901521c043f5877506f6341c6958d3d04da098c6788d1904121b52695c0af1a5609843234d2b8a5641546ae437b9f7e01ac0c48d570196013c12480a90df6202c3a780b504d240d412f8d3d19e2346410490d886b714ac6ab80cb210e35747df818900d6002402786b506b64354683825701521bfc38087ff0fd61c54399877506f634ac69e8375058e4412695cd5d0d6a0cac3618871017e0364323437b84ae002435a8cf106f634f41ba8371058e34aa1bdc25703121ad419586c310e20d5c05f80d906f6346286ac6b10d6a1dda1adc52b1aae032c8438d5d1f7e06240358009009e1ad405891011a0e095c05486ff0e021ffc3f587150e661dd41ad90d506ea0dc41638d2b220a33c2695c04f1f9a082c1048d2b06fe34621adc52b1aba095c0c4832b0d860d6c1638fb520ab0cac0c482570d860d6c163835706ee14ac35b8cf1059e439c09c90550375440605b9102a10f1acc3588f5d2202356c035804f1ac2032c22e90870492099413782711a4233e46a28209030e43fa7aac2091ea9441e358906a9eab3d547e6510585d2427487351038d62232e35a88ca990703240618c82a203421c13890d5210e09bc13282490a56062403586b30d623d74880435986b202a2880c04f1aae346467880cb08be082487fc0a90df6202c3a790d986f60a02843c6b108e241ae2f186429fb33f640544cff81a202fa1acc6ff20e20162004c19106b2032c66d8009017602e435986b10d6a06540cb8ffd19fe438483590871a8a356c6b6832b06a9421e8358cff1ffa065435986b10d6a43645a08b4321fe1b0c84350ff817202ec0048359019643846b250fb899a049a86cc19506b2032c835832b1a7d41ae0048359019634de85f8d0a99ff0d640658ffd1aae14ac1ac80cb032e35821acc009017602e435986b106b23d74870906a86b334dc0c88009217e406c0c180bb0172013c67f8193032a065c81f90d901521bf4380880d0fd61c7c39f87890eea1f1487086b10d663d741ac90e521d203840a6832b21f3351487bc72f1a79439666690f71a8d0d663598d011966343c68886c30aea1b441ac8b79070a439287bc0e106560532879c00700ad))) (q (q (ReplayFast.packedGroup 6 0x11c41ad8d1921f633f4862841316822d0c2f180a90c1e2cfc37e8689101a175c38f87db029a203c07280e30fe91666035804f01521bfc3ff87330dfa203438f86fb10161d3c371813f19c634041048059000600140a681f106920a020a5c32b1435050e0048143217e09840a5845b0b3243748708fbf196e34ac232862e996f3efc09f80090d661ad469d83548c5f1acc6b08d57196e16322ccc45b08c2117487d8fbc829716640a581872201052e2cc814304c242fc0358009009e1ad43178375058e0ba46b490e1029634346854d6980d6013c6858d431a1b095c05486ff0ffe1c5402791048c5f16640a18261217e04fc035804f1ad2438481f80a90dfe1ffc38a8d3f1a1a342c35986b50c5d35a623784711a16350c69f83551acb1acc35a832b0d862d0a6a1c4711ac918be1958b430d8635922ccc0090d6616643178187030a3fe444bccb1206632f2317cff90b32050c130813f00d6002402786b30d6240fc05486ff0ffe1c5444b90fb1a1a34ac6a28f5d210e18bc69e4d0d84c242fc09f80090d661ad41aa85911a1a34ee1958869210d3436266804f09ce435c65943558d661ac435a8d0f1ada3d7419583551ab5225e0a190bf027e1acc3588645112e34046958f5d21ed225e2cc814304c242fc09f813d00121acc35a80d9017e21a444b86c321a516667fc859908de32c22ccc143217e191409f86b30d6216646808d2b1eba11bc87c4599828642fc322906d00d6013c05487010fd61f1409f86b30d621ad47ed85991a1a0cac5a08b430c5a17a459f4d0d88de343a658c187031235120a1cff902852ebe80f80a88dab094c7e6462f8d661ac403a904d1125050e0a18d3f028604fc00486b30cda198435886d5175e19147ae903905f6437c6b29069059e2c443178b0c975f1acc35886451f7e35b423289cc8dab061c035804f0daa191450780a90dfe1ffc38a8cb10daa050c23780090c8a283c3598591099a158c13d8cc48dab050c09f86b30d6a19146b08d650d862d0c19590b31a15050e5d786d5028601ac004804f0d6611bc2c88645099a283c8894c91901a1e2236ac6d5175f118422e86451f791b560c38143027e01ac004804f0d661ac436a8591099a191450780a90dfa1bfc40687ff0e3e1cfc3c48715219e32c47ae903904f643a47fa80d910cb01d412f80be8e0701dc21b46d588de050e09f806b009e1acc3588575028635140c48f5d1a7a19145078d2b01521bf4406871f0f1234ec6b445758d661ac422f845d1399050e0a1813f00121acc35a8645141e15d467c8cfb0d862d0c44b832b19c6097c81745758d621acc7ae806b030e013c05486fd101a1e2409f86b50aea0fe436a870306562d0c5d7818700d604fc37e880d0e3e0cac0a680db001243946b584dd02691c0e38087eb0f8a1bf44068789030e04fc035870321d91b561f8806b030e013c05486ff0ffe1ccc37e880d0e3e04fc35983890022004c1f4814d0baa07dc1a989a28aeb1ac43598f5d0dfa20343c4871f0df6202c3718187027e01ac02786b510ca15d41958b43029205340b2800300b2082c36a8bafa09e324236ac0091a8634e22bac6b10d663d7438087eb0f8a1bf44068789030e04fc035800921da1b543618575175e165439786d91a1a106c1fe843f1a09350e06c8d428e5f097c397502b809e02a437d880b0dc6016400287548e5f1ac435a8075045e0a3e14780be8af303640da4143827e01ac02786b30d6202dc05e845b0af235140c48f5d08e234f45078d2b01521bec37e880b101a1bbc3c48d69000e050c3978d0082871ac435a8143045e321c11a8441010535a6827841b1a0211040a18c869a771ac43598f5d1a7a04fc03586b7071200441c581471a7605941ff85d3009a428422a83d28af3116c09f806b009e1acc35886b5030e11c450780a90dfa1c0440687eb0f121f147ae902b1fb615e4381832b209e2d0c648c6c31ab51c0e35b86b30daa1b0c2ba847708362f2c36c814308a91b566ad8d0f0836050c2208c908af3013c09f847108b601ac0c38a0f01523f6c00486fd101a1c7c38087eb0f8a420c81583f907e21c0c3e387ed0dfe1ffc39983890022004c0a6832b0af213341f585d503ee0d4c31a4579830e116c05e80b70d621ad413d85791996343c6b4823309ba1b527edc6fd101a1cfc38f818700d63ef48768fdb20f1420e0c3845b19f2166467d502b8d621acc7ae87010fd61f1437e880d0f12061c22d813f10ca41e481585998d8616642ba502b88b602f405b813f00d640aa83cc6fd101a1e2438f818708b602c405b813f00d63ef4876841b065610f421f84410292354c6498165008e024a815d1031ab6413c68745798d8615e2432c6fb10161b8c4324d43870a06ca432c04f21e51b560128134827f219486c86b1221204fc36a911504da40ac32346d59a862194880413f9a8604fc2b191192106445c03580090d661ac467a8d1d198a08247ae81851aae119436a90791a15445e7fc9083a23218ac43286b30d62445c7ae9082a23344244328d2b21de44564328d3f1a8744246a190fb0c8e350c1308ff910ca44246a190fb1a56118481f91149a8721946a18d2b08c2445c7fc8646a22f283c88ac13f0d6600248848591099a2194035804f222740e465e80e1030a41ae0549021024d350e88486b11a8609248354d4390ca) (ReplayFast.packedGroup 6 0x19b4330814905f604943598d011a0e338c6598d11059e119421b846f0b22133413d800918b2035c35b8d0b018e320401d856f1e4611422b7c03b00e2035c85a8092886f1acc68790bb02eb1b0c588414982921914830856f086e05d479b44378cda198421b460fa08a01722ccccfb059234e22b7c0090d661ac435a8c6318d231dc195860d168240e44254437870a0bcc1adc15f026505d68228f2a82bf006479541498c8a052481c8d0e8293341c6888cd11a021acc361852b1345019e0208066828700ec7f64125824a09541298cea824b1ccc68040e38fd61c32004c0e30c8e166400440e39ff2002635986b1086e05240718437211e335c35986b500e600240b180db004a04941ad815f00de05d467590bf1a02050c3068d2b04de183c2b7818d1a8a11cc87d456f809e15bc054460f88b643ea2b7c04f0dfe1ffc38a900682eb01bc071843719ae1acc35a80730012058c0748ca11fe60594092835b02ea344c80786e5101a1bc469f9015190e110404044378d621acc7ae8436887721a46664437886e0494323443788e243ec23886b30012049421b80730d6a058c883826b004e006401285e307d2180c80a824703cd10de20980e300121acc6698cd9199e032410484370b22139c657818b143910de071806f19a60824064804f027e337c51990fe86b7002480a8c82829717940ff4143a1d62bcc67e412581c6057c35986b10c8a049469581430c1a05267ae8d3c828704940a1825f1a01049632280090d6e1acc3588149024a42fc130835b029601dc21b843b20aa4352092c6b30d623d743228a0f0292038c0af8009009e1acc33686610d6a183c0398a031fe6058c1ad82fb02ca009c06d80e904be15bc2c884cd0df604943068cf1198232940e084d7059e00c46ac81290e221c5c40587eb0e0e1cd408081f7094a175436c8d4a824b280c6838cb30316049237dc6b3001216440278ccd195a344467d818b059e00c40e084d7112e35ac388871710161fac3838735020207dc25285d51aa61b661ff83e88adf097c35a8a0301c6057c09f856f024a1b6437d8cf119821b0c1678ae304260a1c52b41258d661ad4039800902c6036c50180e302be013c03784650c1a338c65982cf024a1c5c3f587010152030c80a8c808adf038c09f86b30d6a01cc004816301b6280c0278d111ada225c0368fbf0e2e1fac380856f0151183e004872f029515be06187f48297038c830414981c6057c35986b10ade052485f8d431a161834307414981c615bc407813f017a02dc32280090d661ac435a8a0f19b6280c0b1802501b608cc7ae814b0291203e05e80b701c6057c00486b30d621ad47ff846b19b6355c0b1860d004a08cc685456f817a02dc32280090d661ad4407856f126b058c01290a8901f038c237813f0c8a283c06580bd016e002435986b10d6a15bc5018163004a036c1198f5d0293116c071815f009e052403680a90dfe1ffc38a88970c1a33c44078cc0912f013c666880f19f5052622d80bd016e013c0a48ce3196601bc16780a9204241d22b7c0e302be1acc3588ce11eba42cc2b748698c1a32ca407c2cf02491fd680a8c928e670964671435b80e640ba0a5c0e30012030c0658c8f202a336a0a1c0e300121acc35886b519ae340403981428293038c00486b30d621ad466c8d07028740dc0b1413f8316063c6658a0319bd038e07180c9019634747fc80e30196030c0648d1d1a7e3fec195813f0d661ad449a40e38e66050c071814906b6052c358845b014a04fc03586b30d6a347487d8cf504123d5c50d82131481052e0a58d1c86b71ccc1ad814908b6038c09f80090d6619b433086b10d6a34fc87d832b19ea3d746ab8463198a414c16782fb15b51e2663e8b2686b70d6c39946fb8d661ac44e6460f9eba355a1adc14906b6340436c846319ca343a1adc45b06b505260a181490c8d052e685826902950526071814901ca33d20a4c6fb0c1e092c00481490d6a09c41ba82c706e20ddc0278f548c1f052413886fb01c6052e00486b506ea0b1c1b88377009e1ac46858075206a07b41198cf5046a06fc104824d2015052639980e30c1e01ac02786fb0286052c85f8af301521bf4406873f0e3e34dc69f80e3027e01ac35986b5065621a40a68149001e037c0b28215046a08dc6548c8f21f6012405880908297052c399c1430c8d183e0c38d3e8297183c37d80e3027e1acc35a8cf5029634fa307c6fb01c61ac435a8cf51a1634fc12c807504d608cc1178187037e08d430746fb81c6050c68e40e3827e0024359866d0cc21ac435a80e308b6118422e85751f7a34848778f5d207234f46788ce505f6330419582cf15b5052e104814a81c7050c07186468c1f01ac02780a90dfe1ffc399813f04123f240f882c718f9038e071859988e243ba071c0e301cb11c487d40e380121acc23880e3030e061444b40e38c1e11c409f806b009e1acc35880e319d63d741ad8209049a34f468080a90dfa178c40686430e3e1e2405a80af20ae08d411b8c87008a0254048843d02ca107c109814881c7183c315813f00d6013c35986b10d6a093c05486fd101a1c7c2cc832b16822d0c0a680e501c6178c59f85ab0d12175c317d0fd0fb51666307824f08e20d6c2cc85e307e20fd41f4838d1a09183e3158143027e01ac02786b30d621ad468981871eba)) (q (ReplayFast.packedGroup 6 0x1fee2af8f628fef15747b047f180923d623f7c6b51ed51dd603487748fdb002442547eb809241f202cc04f00b10156027805480af013c02b405b809e016a0a2c06b028907c602981f0810701a4041421780da085a0a3c06b028d0536035814c80ff01a403f441d80de10720fbc05303ed07ce02981f283eb014c0fa412d80a204b2093c051024d04a6028812882570144095441b80de106a20fc06f083d02060348080843701b410d442180de108210cc06d04311f4640287f68f9720143e847b38ffe1eca385c7ff0e151e1e4058fc28da7202c369477b90161e1a3b8c77b0ee11d863bd87608e9b1dec3a6472d8ef61cb23e0c7cb0f811ec63e587b08f531f2c3d447958f961e523c2c7cb0f091cae3e5872a8fc71fc43f147938fe21e4a3e9c7f10fa51b5e40986d68fbb204c3ee47d990261f623bcc7790fdd1f263bc87c88f6f1de43db479f8ef21e7a3c1c7790f051f1e3e387ec8f8b1fac3e247b58fd61ed23b3c7eb0ecd005640680148eff20343bf46558ffa19523fcc7fb0ca91fce3fc86548daf1fcc32a40158dae0052369c6d300291b5602986d495bf03840288fd095b715747c74a5b8d2e3e7a52cc0751eed295e03a8f78946701247af443380ee10ca04cc071013102560388094886b01dc21a443980ee10e2311c6b10c4508ce03a8232845701d4115422d80ea08b2117c075045d288603a8f14846301d4118433f8d6a0cfa262c67b0989151635985448c4f1ac431345478d66151a2a4c6b30a91150e3598542812701c4049409180e2024204bc071012d132e33d84ca898f19ec26344c38cf6130a264c67b0991189635886248c531ac431446218d621882162c67d05891abe33b86ae868b1ad41a243418d6a0d0219ec6b50679286e0398f0c82bb01cc0ae415b80e6056a0b0c07302c1152e359854a941f104420b413f830e04fa501c00920dd275e1ca8f3c8817010420549cd801231da49ac00918e9232e0048c70912f00246364869801231a2431c00918cd21860048c60901f002462e47f5801231623c8c00918ad1e260048c528e93002462747418012312a39fc00918a91cde0048c628e3b05e438e473383263faa397c5bb00551b9e37387ff0ea60a02391c75d0fe21d2238fc0c9201d1c76068807101263c4c0da4717832604ca1adc19306b51c563a087ff0e2a1c460c38053059e4272386c79708fd1bf603586fc8e03065c2cf81b48dff093c13f46fd829a086c64b87228de3081c37846fb859a3f9a378c20b1b511b7636e8e4d05963a7a36ec2cf0592395a21bc7790f21105e7fc807a82c7202c38e40e59fa62dd203dc0e500f601cc00486b30d6a06440b180191e5631a4631806f03223fcc0b78165202a280c0048c5d18a641cc6258c4f049e01440c58035086e01fc378880d0dfa105c6364437801208d411b8fef18b10396072826100f601cc35986b5032224d210ac02707ad039635986b500f601cc0c8816300320364501866d0cc20bec00480e500ba318a072c6b30d6a01cc0c881630032036480a813d109a280c02e80090d6e1acc62b8c6918a60b3c48e841508aa245a03dc07b217e08540729060842b085421b46db832e168a10ac21500f61afe323860f83861666137814a842b01ec32282150b3203641308f67003607fc2fe80648b33002463486bf18ed085603d8009217e08522b7c193017d11d60e181e688771b7410d407b80f600248168c5480f701ec21bc009205a318a054c26b0c8501ee03d86470d6202a403a826b1195104e23880be842b40b462c41758bfa0182054c07b0826061c035800902ea31a46788d0700a6070419581431a0e34640048c690d6e1ad41238c8b046e031410a873f101a1bf40548d5708aa296c23a844514b210046a544198e0202a20bac07b205a05d220bc45d20c905d6209818700d6002462b8c6d18b2317402980cd08ba0cac0e080a90dfa203438f873f042a08d411b8c4b00e201144e080d1189e024406f8165028901ee03d8175216641820bac275144101ee03d81750012318c0568fde86ab00fc7b3417580f602e405980090cda198435886b50c8a05d46348cf108760bec66082cf06aa106468343559aba1ad41958ae30d86065c6ad417580f6065c336866108760bec322807b017202cc35886b506aa08cc20b80090d66315c6298c77109631d4167817486ab10dc19583550add10de6888ce319660b3c21b456f8d661ac435a8adf15b61834871443b832601ee859807a883308cc20bc0d7003601720a4d047010501ee03d864520c2061c0c28cb1207232f203dd01b001219b4330814905f61914830856f00f6318c69e8ceb1a5632f406b860d082e0b3469280d7070a183c0d944178012318c35986b10d6a2b7c58681410c1e275a092c40700c101ee336866105f6049435986b10d6a0cac03d8cf11982357402981c101c20b3c5718adf0d8618b46ad81f708de164439b84cd0f8e1c64096407b8cda198417d812506561bec06b807b0dfe0b3c35f8ccc86ab105c1aa87891aca0e142cc44178a56439c1678cf880f70cac35986b10d6a21844318adb15be105c295843b0c1a10640708cfb1ada11bc0e08591099a09ec09687170e2a1fac3ff86db0e861c8400a8215028a00b403d823502ca024464946ff8d7e33ea37dc0090d621ad462b8c53221631da2b7c64520c2) (q (ReplayFast.packedGroup 6 0x39140f788330bf207a2714c2fd016e02cc0398e291cea133c2c88e769c530b3c8314c4b8a1a19dc2458f9f1f7a1adc6254e2580ee01cc2a791149aff0c744118d7f1039208e40b881b01fa208a6bfc81f003e005c18e8113016a00840fe80ab00ba02cc1ba881910760d4c7128d7f04120e147144e8f803e005c08a4e538426105475f8e53059e3a3a88ec5a90426105430a511b8952446615b91178ec21eaa88ac48d0a9134060598d009137226c36488aca2271f4c2e1510b8b521712449c1411125442636688988ed71dac3b151078cfa1aea369c1c10da5427e0178057213e1dd2882c6970d5d440e13381cb03fd28ee51881c30bee079a518c2611f6128ae51d8a31074a28aa880c1d103a619d287fc06d0496424287dc59f0b1d1b661c686d8a1f310d48868551201d43de03784630f0d43ce12c818f208543be2ca85769c3310fc2228e18a1db066c19c815aa1d70364874c195017d439e06c90e5832e02fa871cee507ea3bba870ce2f07ea38b286fc47107d9437612f86210459436612f823f21af0714115507d832a41f286ac02720c23c2c08a50d38d8e1b3c5c450cf98061b2c5b450c5892a13941cc86749ecf124c7b350bf8b521722662c04d198942f683980bf00e60d0a85dc441087e37a2859d0b3064942d63658912a1670db435a8195037606cc853c55918e91c2606e80ff0e12015a84ec0d11bd9426e0178441010124f611b893c9cd30fe41fa8e68a11f012408c493d80fe42f449e50878be60812841c18501c2051283ec26306d541e6065845d20c931b601c8c6ca0eb1834319507380ea09a405f506f8c463d72834c3f7094a41a402b506b81ba03846ee50698e120402832c05120d541862db90558d3a19d2829c28b20a30224123413b89ba0664077813aa09f135c826c46f07d93fee2348ffaa08f066c19c826906d5410619c8a56a07f1a6418c86aea077142428783d0a073034c04a503786ba0a9419e4e4f9d460b2c72750358b4e1712819c7d90f9940863e785c4a03f169c828501b8aaa1aea80ac5550985403e2498544823b03a40ad4117823a006408b500d891a3e32805c26906e5401e24684c29fff145c7ed4ffb872a0fa27fac7cb0fc13fce35986ba87b33f6415d43cf879e00741ec4fed8ec20ad27f1c7bf0f2611227edc54f091a13127ecc6510b853f4e14f83429fa31e8c3e785c30c9e129a7e6c3a9089114ce2b685329f9312342644fc382aa06027dfc69f05e93ef624584c69f3f122c2624f8f844a0d0a7bcc4ef0b453dde2d786209ed7154c7b3c1550a893d8e035806f0a62121c3de87a509513d8613483709ebf04342644f598b6616c40154f57891a150a147c287051d3d560d681a7017d3d26395816b81fa05aa79fc2250c453cf6112833c9e6f0a343234eab85320cca6b4c1c504593596037806d1e691b766b486dd1aca3aaa79ac5a90c293c5635886ba8a63121c2984f0d84d20ce48204cff80e233fa776c01903c53b662a885489cbf0e341fe83e68c5f18bc2ec4e57808e024a6aec703221a0e3c0de4589858601240f4453f88de06442708d5d0a7e06b42c44e4da02e1bba6d4c67d0cf207a26b6c5b50c4135ae01d80929ad31b7472f4d65859e0b3476c4d61833203bc0ad4d5d8a7e286a6adc0f5053e056a6acc0411e45355e0c582cf204d354e249854d0af6150a6a5c0e9032205bc0ad4d4583ca079c15082c499630e342738cb09a87031c01b8445010534fe035805304b2061c7ec472f8b7a1cba2f8c02701d603b41f785eb8bd617c433a4d3d8b7e19d269dc55b1a7319ec35d4d3780e20602695c55d0d750b8616b82e11a4b0e641cb8674887701b412a832b087534862ab84509a3b3f8c0f94d19832a40ea689c2630525341613180d91a09344620280608e471c8c11c4d0f88de0fba686c32906e9342e2308eed0bc61b62683c2351a0b0e0c1494d01803e04ca67ec19f017d33ee01783f5088a015c67cd09f010133d61fc805719e31bb43cf848099d705ec35d41a1834204ca672c0171e55338e0cf826306fe0b6c1b54c6784a6070403680532086424483b874518cd338605c81b299bf095c8214cdb8656061c0a24cd986e6335e152834299a70d8405f4cbd834632f2668c50b09163e32667c639017d3336073813a99971de43184cc587220f52660c2ed05ca19d265ec2711e6932de2d78626996701fc07f870b0de532c623783e698af315c36a4c7198e203fa657c02f00a932b614c832c995311140404ca58ab61312650c6ad0649325e2f183ee992702bc0568370991f0e341e84c8780520f4a641c5cf03cd31f61fc805a98ef3d040f34c758cee1aea638d0170e0d31b6252810098d30e341f74c6783e2086c163832906d5318e26685d507dd3186194814498bb41c402c4c5988e20e341f44b2781920fe4593470d8f0e1c3262bc7350ece0c4a62ac1e30392189a629c38d07fe0f52627c27106e51ec63d887f898970ffc7a34baf871a0f4a5bac38d07a909f613e86ea96870b1c1b9439187260e4433a4b4183121e1a593c46108f92bce5798134961b1b9c02a427d8dbe09f238ec0430e392bce34f82f285f3009c09a42f185e2199c17c414980d205223aac0530ea9212e0298bae90273cfc276480d872a3d22405c06d21352016065900c8fff01bc827427b84b209ea3fec069214d) (ReplayFast.packedGroup 6 0x2a5a906c1cb04ce08ca905c0af015a08cc012815aa41313f427f84f11749481e27e84f112b94816323826b0bee190a8f9c42523e5480e27c897ea3e701dc8f8825f23e547f68fe8551085201dc0ac8221240300ac8ffc04d08b147f604491e0a3f72fc43638bf2a3f31b1c4fa51f78d8e2b228fac21d02ae02fa8f9c0770c8e09ac8f8c191017d47be48691ed8d8e243a8f5c26b0c8d47a60c8815aa3cf1a043438a84a3cb2a548f1c6c7152d47860c881b48e4b11943924145849e051221dc1870875477e06a80648df7082c37d478b87161e2a8eec0cd050143ce02990f2a1df117c87745f188e217c200ac0530029446e0c4911a9ca719ec7294ca9818e32a2875c26321d543ee0cb90fa8a6712242994d1981a2346267dc0c719f5202e12a880a8fff11943ff47fd805e1ff2420c55510810b560e682d4a33701348cd441b88ba106a8bbc19d22ed45362af914ca3b7064c09a508784de421a627c1a3189d3d9e2a98f668eeb030c3ba503180d61ac4359806f2061476635986b502c2009c3588ff1017644340cd807aa3af0a7c19e51838bc2460a510c267144120b635a882ca3ab006c00e822d017a10d28e9c469086947460aa91cf8a8a19cc1a151cd80d601b475551cb88e6472613580bea38f034404a51c588de135c72f51c38a2a168a8e0c2a505e546fe28b86aea37b1f2c2e251bb8a16130a8dcc261040546de012801903d10b5616a8200a36b070c10051b38ce60bda859c381216546c614f833ea35f11cc8d6c1a30b193afe0e08ebea357012408d51a9875242fa8d3c0fd0752328a8d2c5550989311634786850d1631128d1c69f0d3a0faa8d0c943061a23ea514c3a9074e28a25eccbfb07522f628cfc4e11f4d35ae0678d6aa33b00f4793519b847e46662e99197838a079a8cac48d0a89464e0ce811ca32319d41c8918f8b7200aa8c6c929121e0c0c4df441b871610fc20d518b86860dd28c4c5e3224529660e58a58a30f03640d981bb230b156435d51838cc6196c334866f1f3a09840ff5181808e02428bfc0d7225945f62ad84c8a2f705c40495179890e129a8bbc54102b945d61639046a2e7199433982faa2e3218435d516f9fb60f4200ac06d038200528b6c24d04a6366a8b5c5730f921c6a8b4c5d303cd459e0648209049a1e1c83286e3000601528b2c1c10ea9458e15e9161907a172a824c2532091457e83b81f2a2bb283c4344dcf9b9e110c6bc48018d4e1b5c400515b8cfa3c5a8acc2591439455e3ac82bca2ab156c7cf51539d3a082476151518cf21aea8a7c42d0c4145360478458a297153c35d47af8f9e1eba8a4c5a70f61451e21e83d6a28b00cc02b83ad0efe1b928a1c5a70b8545062a89106a27f1e7c23e513d9b0e40d289dc2970b4e40d43488fdca2731dfc1d54fe983ee3fa40965137847e0a4a89ac5530d7544ce88b908c8f631a3c3d884d0a26318040f4512f8a7610ca896c40f00c944ae11982a5067d317662e879a999700ec6655129803a008c01491279e16131a3c5c45d087e106c1d587810f1544967a183e8a24711c41f45121817602c40dd511f816202bc321493d889a1e3e1c784328e4b107431887c70f1d051619582370e4a0514001800f12791c9639290110e8a1bd4405800500fd446e295814c927b092c49e5115830a0384096510980a20634848506387020cf27f6c495073a19d27c1c5411e413afe12981f69d33062c0964ccb819e01823a3c21719961d1a40fc81f0c6139f628785a29cf31f8c3df4e778fba1d5a73ac76110121a9a460c907118203f44c24e7183fe008405f4e63853605047c147b980fa1ee272ec6b50d75394e2458e518d3e19d215cc3a7095a1e9c3d587d30ec2172432882b89c8b0e9c85f464b8c96193488d4e29874a170a713c19520e538163ca87d4843f16bc10f86229bfb023c12347b982da1ee42554215803208526fcce8b1d3e18347534df58b5217146c3cfed0fad35fe41a883a9a3b347402c4d718c1a3a62680ce631cba0b24728483b907620dc00b80210c02079a317c1ef0c5d312e2899104911322246fc843f1be9222622084431ccd21c6303851e90a31444882483b8d8e20ea427c3a90ff31fe4422c7a9094d210e2af8454902f155c41947eb902e20dc3f588350d8e216a420c515098520fe2e2883d8fa61d7241ac07100ea0a341234829852e0ada3f5c817106e1fac3638870904b15542848f9e903f1f1c84847eb902e20dc68088251112207c62587eb107a005c1c283811e56213c0a0883510a11fae03b8075196e02d401081fd046a02cc05580710fd633941c28381036a213c2a685571052210441f807d108a35c41048dfc907f01dc03a883f1ca6210a625c021046a224e00b81e6906b02cc0558834905320a42a69108903f084c40f48358a9a06d240fc235103e20d2444c817105a2222427c0b5004207f403a80731c8e39c473c8e7d1b0e0b3c4274889a20e0c8a427c209109d211603880751c0a059c713484190820504444483380ee01c422a482d816a02cc03b837500f520a64498844904b06bc40e481f80ee005c03a8021196e079a40ec6cd1059205e40b81af105a1b2441d4817816a00840fe801f063a0abc68080b70046005c0898d7f102e312c40e8e25063a02ac059881b103e20a40a08825106638a428b81b49067206400b802100e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1cac5bc43458b5210948de82a50b5201dc20887290fc23cd430882110c56191c8758169027a0d128fecb8523a630c28fcc16d073e01e422c51f78aa2109403b91f70aa21ad463a890ca3ef1a8c36386cd152a2b248e9ce5d0362197c0d480bf1efe0d7c323826b0679055e0d8815710ca47ac05f4e05852e0bfc15a4449889238142e451a784ea44c631586469fe7011404c4d878606361c8d44a6b94e61b245354fed852e20fc15d4f798cee39727a4c13d1e921d7a3e8c0bd01621f4271ec5ab0c5a184271dc6cd23ed38ce36691f898831d8415d4c3f979e1b245f04c2f98821b246174bd78d922f5a5bec2a506ba0cfa5bcc13d02d127fe08c818093eb153463a47d1852647ca3cac0450125088635a8b791fe608844fa8c750a760d041a182ab054a27fc3e8879506e527fe05d8435003a44c24facb791fe608844fa879520b927d65bc8ff3044227d43ca8f1e93eb3fcc3ca8b7f152a474c33c89f501fa27fc547c6cf244127d654789f316fa1b2c4fa8b8296fb27d46204a8f8d9e1b1c5ae8b8513eb0ea48d489dd8faa1f5c3b087a90eb60aea4a9c30d24291f4605780bd050e10d4123801d01251e5614691f3048e10d40228029012602bc79b89530c851d6e32984aa888f1ea4256422196f208843ad867723a6111c5b1475b843a417414691f3086a0e6c2cb854d0a8a055c3e84597a3f614e636486cd180508865bc8ff30d6a165c33b8c7523a614e429d8601088e08845be4447851a47cc2fd80a91e6d08861088411151e2dec79a87e10fca1e943ca8447044227d436589dc844317ec07e841104222dec79a87e10eb6088461f8e331c762bac4148301144538ee3659201162d38ce110821d054a44ac1b4922a987f0e742df44478da21b244f28b5d01fa0ea422346158d9230da2cbc5970cf2474c5bf828d23e648122cdc3011449111e256859b088d165e5bc8ff30b2e3c7c14691f3086a009c00e838f0236185461e8c4715a22f744fd83a90d9203f465191d3186d185636686c7187230fc5698bdf13fa469c8e94597843a08445bc8ff30822165c2a691d30cba151409e81570fa22a5430a89f31c6627fe4ff86cb13c538ce07e8e3317063cd41d487e10f4a3de42564e3381fa1b2c6208f350fce1cb40b449f396b61b2c5f047d180ee0a348f986c1836202fa30ac6c70d9e2d7430a8b848b2f088410e8b791fe62dfc14691f3086a009c00e838f023647f4563859701fa1af64ff86c913e5165e21a838f16fe08442088597185e2f3c61d85a91e6a0ea43f08e3b0d821af47198e3d066a02a419c839b0d6a151491686b9162a0a5c34687d1090a303434d8fec8b2f1b246208be11e6a0ea43f08e3b0f4a165c2564ac795aa1b2456351fd8442087410884110d9a1b1c5648bd113ea30c41d480fd1e6a328c3f08e5d0eb614ec8fa922d162d474e2a68e5ca3a311dc2234f7187523dc230ac3a90c29473e35a82a520c141461ca91d29fe7154c66cc1551fe52de62a88b7923a22de4828924919b219e472e85571ebf18045bf4cd996f241449248f5f239e113c1238287236e33628e7cb7920a2492472e865f0686492c8fe81b29ebf492419e865f1cba155c5bf86011ebd41465bc8077084a15448e7815720a1336666c80bb033644347b6923e99b3057466c4f5f867a0d041558f5f03d1492e0c881950681492635a828d048e47cc22786bb221a197c0138343067a066c0ae50519cba197c19e828f21460a3c82880bea48f1b4436488868e4f1c9c2984f6381fa3d8a8fec0ad23f9452614c84892291491605d8372a3fb05740588027221930162b48c049ebf006400e815d017644325c6c55b07923d7a5bccb8d1eb92dde5bc86cb0d8e2dda5bccb790d9e30b282ed05d0d9647f282ecb6b0d9e300a78fd05d0d963c7a5bfcb7f17031b3436786c717012dfe5bf86cb0da230ea5bfcb8f0d922dfa8f1c6c912ad2a5654a86cf23c52a5656a86cb1529490e0128027046602f48865235817202ec91a5241804e007408c523f803a07a291ec495005548ee35a9150995b155c63a47698ed232b291cc7a90fa948de236826b246b08cc014910ca4670bd4918c19901de0572917c8030eb21e8c15b8653095148b61ae912aa45719dc35a8675067e1a641b950e1a1c235f2914c75b0579489e07e88c8a2af455c401522580560ab4911c4970ce93e2624385311f12129a30ac5a90c2a170a910c6c713c922d607e88b4a43f0c2c1868a4aa43b438c6dc47278e4e05aa905c19102b947ce2368646971b2e34905855123e5483e05c81baa41701dc2148153038a00ac026914c96f72dec36586d118612dee5c286c916f547968f2920f0d962b22755ceab0ed2421230acff50c2947ce78c854496c72d8c36586d117e52d8e5b186c916d52d9e60086cb16cd2a2e55a86cb1515185e2d5862d0c2d2a3e9078ac90d962a3a84cc3a71ee52e368f9920a96fb2df4365909896fb2e345be521b8a36168a3b6c76d05361f42905c5511fe7151432e8ff2a4030bfc4144b8d8d922e328fac303105147ce8f98425241647d42a881570442056421480770366022490051f5884a01dc0d891f4a4331f443f0520ba41606440ad8025046621948f548bf81fa22fa90bcff50b8948561818aeea4270c0c18788cea3fb1b1c5b451f3a3fa482c8f952118d8e2e12907c6d10d92) (ReplayFast.packedGroup 6 0x940a852af80ee02fa956c3a70ff14aae2ae92a98916143493184c5254f012c5d752a58f0a1f52951c50d1f3d4a3e14f831d251e05bc16252a18abe31d294fc3a717854a7608782c4a5371a2c3468a7ca533159c2b4898ea4e749cc17f830b119d4a5e2d48612a52b08ec88592938e9a1f5a2ecc1ef0bb139e673c8610a51712ac54cd239217d27fe1d38a988fc710541d491791f121e9c09e87e313fe0d0a92fc39107a5425669283ee97a30ea45e7d179176748e42e54539a3a2497c5e886010a72165c30a829f25161fbc09e8603252226b43638bcf1766482484a5291983e1b1c92b4925924a13b2947c29f0fdd3c0619282c49c3b0e8c7818f0108823872946c04302312f465e886010a712f468e88bd10c02165a5e8d28b0d9a497c3008c3f24ae180c5e851c7a38e256a90cd21912c14a2e14f928982aa1fba938c4951e3549a62358702a493125433a523b88220e7c228521989e626428e3c4f712fd402e21a801d02322fc2775c047030138f60ca8c378686402c19f45398a72154c91d4c3388d610d229cc6030a712ea60e292688a732b1c92f928d0a721b3492b8ba917a3121c36486cd0c2a2eec27e83a31dd62f442534ba98d9a30fa29cd28d24be14e48e88ba9162a49c460e8c37052e2f3c20a8c3b0d1a17dc61992191c792ea68e38ba91616140414b8687060649228e3c4870d8e185458b8bb525160a5c343850122f21e8436b85ab0bee30d25e8c7930f4d14e692f8bd123a214e45bf861524ae30fc5be8415027a48247c483a312d12fc68e381808a7314e45f84bd1a4be2dfc5be813d251a1b1c30a86cd183e4a2c5e89289082a3e22946d1d10b2d425620a9094a0ab19e42d69054a5172f441d18bb4a51314044b0528797e6140c5ce5271983a121c5f851a1a34225a2904c9ab12d213f44c54c0d8616239a2cdc59b11ee23e4183890c97c711ac2c74b9fa4ea0cf25cccb99241249ec4c54b9997322e7c6064b9997c62fc427d8b98973f13d42808b9ea4d725ac36389688b3749ac938859a981b2ecc2798c0ca50b14942615283a5062b142b28abaa50715a42b38ab6a5032a5c1888a0ca4ff0cfc1a0807524e949f60398075068149ee27c850312b949e605580b3037505460a8924ca4ef258427d8990a4eb0aac156802a9a6f01cc69b507980de41e2939c9130602234a938c30d05fe249a2cdc59b15e149be4ca841512dd49b60c080d1037549ae181830d122549a612f822ca43316ac90c52678606247a2d9c6790d6a0aac2d98674a3a3157491d4eeb97c22eec20a91d09c2f3bac77384431c2d49962d985ad2249498e245850d0985498623883e6a4bf19e47a451918d6a00ac1559190857340dc1ae82b8a4bb0e3c21c525b8086024292cc6a30c29487e90f8b8aa42f485c7ae4c058ace301292bcc1d0d9230b292ac027003a044a929c69d0b7219d2928c04301a60242927c56d0ace3032926c343067e09a4116524b8d0e492673a82b4942b0c0c1878a14a45b08246db521b8176486a915c67b0ab63972605c56d181548a602583d2a4431a6c33a521b816206ca90bc1570a9e19ec72e4e3d987638f461952158d3a4642900c54f091a47e60268049099147de33b86b5054a1a6433a51d38e0610e42368f371f5946f61d38e45108b21143ea5119890a301a84ac3a31f11055e0ab8f5c9fdb1b1c4864fd18d9a30c25cac3a9074e2e527e5c487090a263a7a4c6b51e2d3cd65dd86c917652b1e71d8ac699b301341ea4b8387523f4230acfcb0d8e18525b4c0b1017a0a4a5b2c0d101212a3e2ab85a293ff084479a49e5a23212b24f1c0fd13ba42fa223c4470fa9278634c831b05e5277e1d485c2884b1d743e9903484430a5c34886d682af41442a8923b02ae41442a884251ef2278c03b905d06ee277c4f086c704422ffa4f1c6b518ea165a110c077082216a488587cd0fba184431586470d8e08845b449e1a3a62d924efc077082230045fc8b6b044216a48de86468fc30a5c15a4729854a0d1634e82f682af41442a8923b20a2154421286b500ee055c66c87e113be0d1439487e123a62a3a4efd0510aa2055c66c86cb11911f867bc86bd9c661af2394c72918ea27ea394c077082216a488587cd0fba184431586470442278c4f285fb1c7a2782329c0d919c20a4a1a2d1d313bd08860d48f7e810f021c4ff4157a0a21544212807723ee03f41108cdd02ae3de42a88b1f1cba0a5c32e87290575055e2a890951ef2311c5c586c9206e2df40ab8c36857329648e04221844241448fb80fd0aa20d145c182b90fc2168c27791f9095a12a41cf84830ca611642a282bb00f23d223f0c5511ef216a407e87e10d923fb458a47e18b523fb459142b98b5203f420882b90fc2480434c883f057a0aec17e86530d5e13bc25492390b8948162d4883ea4032dfc2d184ef23f212b425483a7090a2d4c2878b70a3f31e9c3d587d30e5a47e485f47e19cba40dc1ae86570422296479a91c10fc20bf491442b98d961b448fe92012436168c27782b9061623a215cc2b912d54806523830b057a1d743e990bf206a0e9c61a85fd176947f636589bea3eb0c2c5274b838aa2109403b8b791ef230bc8e98b8296f31b2c4da434581fa154421280770d9e1b1c36691fd068a2de28dec62b242e18425bcc5a901fa20fc8fa82bd061e285a394c75f0a8a)) (q (ReplayFast.packedGroup 6 0x4a6e887807aa5330e6c219528985ee0bcc0cf8134a4e319e4601867923ea49c2764cdb91d92082475148698ba6332c33c886916fe4a248c281e10ab206b404a8451252b10445015289979e2dfc6658679230a0c9c430528784da07fa5f1cbe30a91433619590cca50309c4321511988de0fa2623cc4714e53bde5a7834916453bd614e8af298070a747284be788623dda5b3c31111d12bce57982f082a7154c0a94ad19dba3bd43618ef682a7126c0a98ad116b330cc2a44ad18aa62d9c2a2843502a63d0a4e6cbe722322faa434c08f0bee332c33c81dd048609145ac8b7f0ab2461435987f5064e21846018f1b1ed621a44e6860d0d8e2b4278dd1f30e052cb678d91671659301e34e8f870ce92b865708c06965b04141624a97952e421459647258c1a1c9293dc38d224949de1c69166a1eb285c50f8349144d286650c90f51421487e93d927695a3487c568524b85ee481e0798674988f311c1098b4ea3eb1a7c91151c78c4e18ec11551a9820a00aa8b3c2a1054600aa7c3c2a71f0d433e88f8646a18302ec1f444df89be422e26a86749ed73dac35d500b89262d9a5e7cc030d8e2f3a52fc6cb14bd3e1e154802a94330d341a98a189ef309bc0ff4f6b9f4601ea7b3c05322cd301e595835315e115a62b48c069ebf067c1b844d1891215b42684cd38aba3c2c0158107098913f627e8cd3250d3c462ac8b7e9c0b2cf48428ab49b0f023c4214d5d8ce60bca601c957180647d456a4c03861a4a0227ecbbb180613f461d4cd38a0213fc5da4c1786922502606d299133615b44c84c09a40e471a5f6c9a30aca26625e7c90d181a25525e2c955124e0c144734b25860e0c444674ae7964a0d4c5734ae1869a0d2c5704b95a4e623325bbc69916ed2e2e07580ed0ce92c1e3408b0696ef0aa41794b73832a0dc25b6c30b12ad2d9e2a985428ed342141a5876896b32bbc7af4b578d5a3b8a21dc1c108752c7e3418c1295df19e4574435f86be334a574c6b123092b4e4a3894309e62522545ca8b131523be4778f3295331154477cd5d08463cea475c8ef0a0223aa549c9890a02259a546c50112fd2a2e4b484f3132d29d66b491d693ff458415a49538d8e24a2427c9270602239a422c02907d5200605780ad06e51fe61c683ea8c2316a430847e38d8e1f2e3678956810f021c3d2c67b0a72055635a9184810f14e40d780870fc60a7c15287cb0fc60a9414f865f052a021c2d487f90d9e3d240aa8801108a121c3d291a915c921165748d8716b120065468a751512121c343884e82ab197c7a481548fc7021c3518f1f010e1b3c04387f910024a2429c8b570fc52006367867d1e9220043f1c6a30d8e2ddc3f18b5c900314e45e286c716e621145ae47f9810e1a8c82e47cb8d9e2a4c5778953052e492a3d2c5a91001039640186a6810f021c0728b6d0f491ef61d492d08f4b197c7a482a5053e05548678a950f4a2ddc54c83a913e51e965ee8c29163e2e2c1d487a481cb0a9414f853901ca21440d7831e81cb14e40d787bd0f96181c0aa89ff0ff203945ca8bce8ff31fe43de49ff96ce1fe6152829524e637d23dec539035e0a7c3de908b15a51ef63e5860702aa0a7c15282950b522a2c3de848717da4a6c3fc83a913fd2fb65558abb150a0ea495c4155853e0ab433985390ab205547b585490afa402a545c29f15151f2e32f8f488f4b381488b9178810f3de44dd85390f4a021c7bc8bed035e14e45e287cb16ee1f8c3658b5a97db3de44c54bc58af63d9a5b7c01d07d1021e3d2808716db06bc29c4087810e14e435a915b16af2d5c9694b6197762d7e3658b5295332a648bc4b5782e21fba3e5cc2d0fc62f823d2c5390f961e940d7905d25122ddc78f87e313e51e9629c81af0f4a1fbc0aa813d0c0e03944c48b9522f21e847c38b57182e1b2c5b74b578912430429747bd8f7a2db460447bd96c22fb45e547a58fde055409e87bd16c2181c3d28b5f0fc61b2c5ab4b5f8d962d7a3d2c56d09122f143f187a4978b1b2c4a34b6d8d962db25b0cb610d964ac25b0c6cb16c11ef63f78155252a1ef45f487e317891ef63f7813d09121ef43f1897c8f7b2f0c3de8f10a52b2f2c6048bed908a2fb23e5c5391ef206bc78f85390d6a26fc8ad928925a601e45bb8be70d96297c5b8856d252a04f429787bd8f7a1f2c88552958686084494a4b078d161a3458352d39e66485c2358d5ca5a30e9c5cb47a58a5e1ef43d29179074e2562967c3a50b953de629c85591ef12f9e243848917cd3e462ae84c4942b28544834c37838a3e42043c6b502aa124c61b8087249a0d0c34f867d2201433606f90cca59b0c8c1c352cb8d3619d48c7c5b7231d4b261de8450a58f1b1c4d648018d0e2002960c4f5181d14e629c86c725814b16929802a810f021c61b52c1a58226b2961c48b1f3e132428590bd809a0f4c0a8c02903cd021e0a8815509263d9c2a9833f249a15242c2858306ce006c0148435010e42f261bc155186e3d9a8fad1f5171d30de2c28c36a5831b3429cc539135614e495fc6c9137d4af624a9060a577430c23d51a9875246a491c917890030a5c1818800a5731a4c3fc52b589ea2642947c9a50d9226d229cc539256a4a3c0f252b78aa631d295ad2b50d964acc4d652b5929a4ace36486d112ad4ac65ac8b6d108b0ea4242884523514a7618c929c82a3) (q (ReplayFast.packedGroup 6 0x4df635d8c750cfa0c9a9bdc1c30b11452e33d86b322954de62a6855902b94dde2ae931aa6eb4a6c1c7807a9eb7122c7cf84c300963d6a9b9c8250aaa14249b8c04b09850cb61a9829b06594bce2da92f2a3bb001c06580590dda1e7c37586df08c247743688480a6df076c793536d8aba13228ddc48b23754dae31b8d6c9abb19946ae5369818601629b3c26b04654bf634881ef25f94d962ad84caa6c70074030536185861fc269cc5551a714d7e017807ea6bb1b1c4da535b81c2049a9accf410b114d5e0708146a6ab4404115535388d61e3a9a8c6c711914d3e294815c87270e4c1e9534da202295a9a5c3d3004e044a9a4d1d90e7d4d1e0178056a68b1d2435d534380fa23ca757c0191d5d0cbe14d832ea68306740ad4fc784a23f1c8ee4eaf804e0f4a746ce8d0c1a3aba99fc7830df14cf60e5826703f9425e073909702654b8607792e0a67700f408c533988d20e541f7533783ca11d499ac29d062e01241625333871e30ca998c0e7026d4cbe137820295cb067c09c4a898afa168a183c30715ca0c3453c4307860e0c0c544482981fa20a2996c0c904fa0162995c45d08f907ae02681eaa38715548e15329821e3e5a1cec66f0a8a15241ce8c32a56f1acc95b532788d610ca992c6730cce13b2991c10f1fb5184e33e8612a6431ac463a529d853a4a7298fc363070d4c762ad8458a6373c2c2615319a3e618e43105317862e3e5a98ac5a90fa617121e0c28f1bfa45341e081c50055450635991409f17013496d452f9f1614ba93fd27f01de00aa989c227043a14e2988c0cd08f93fde0ca8ff686b3013c1ac530f8bd21b62117c18d099e21a2081c7131f5e040a0e9c22f0456074c310530d81de45da834c03120d146562a79194a6170b3c76e530981920162983c6e900ad4c162da8f3ea607187421a53018ce2198c17b52ffa066176a97ec29b06920b4297dc7cf20694be611291d6a3bb09448ee52c98ab64b2291bc61d246d34661c08d188e47153439150078a9e401a978c0e723b53f8635a8fe0a5df3d7403d50d580524352685c45d1a151cd61fa803300ad0a2e39a86e900aa00140f9428585160a1405f52b18d0a1a9a7b7c04b1ede0452927c03d00c149263e785caa41f12240a0852ea2e3012c1e8508d85460b127c0cf9b1f024232887c26321453c4613290e69def01c403b84569cef04bc73ad11909d938f609782f6988f3e1c8fa4145818a0512442c6cb11093116338866305e9307624384aa971f0d2c4884b4f83460dc2031c06303ba2d3a5c4c05f10c12d3e9588bcf169d2e1e802807a969f4ac419380630cf23c440ef805f22e12cb6057920e965706447d44b1f809604622b4d24f0ad23072577cef7171d2b56381807a95331a7c9244a97988a2c7a52fc8e904f31b2446f417f83c22cb2031c17f256209e417e8a5f25de19e40aa91850d6219b435981e1058a017c08281d90e82018c03d8e7525b606f254ac8d30612244a539ce3d2361297e9588bcf04f317dc13c4613853a418213cc61309de3c44958817f0cf209e45bf91850d621acc54c85a284f309e4958817f0cf22dfc0aa91850d621acc0f08e7500be01ec3a080639a26018c40742798fa219e497781551e224ac452f92e704f11f4695887e28473084c11c47238af6403a309c5f70cf24bbc0aa92b102fe2bbc53981bd1e660ee43e8910f22b6184c3914a7395de19e49778f11256246143598e7517111c8e54b8279971e29cc5278ad5169e311c13c87232109297e95892ef15de19e40aa86138d8e297c78f8a950d962e1c59585ab0c5a084c8428e770c253dae40780630e8139d63818b691e352e2633c81551ed64bc43234a978d9e2e2454b86831ce92bbe57792eea5ef0eec97ac48f09914bce31b8622a5e3344c03d86baa5df4ac45bf52238d36488a976c07300ea0d0a96dc07725b54bae3598f871ca14ba612f822e9ca3124c72852e78d624542972c25f04554b8e020805ea5c3066409a4d139926344a788cf11256306bc958406383da018c11b87f4995300dc6544231838a08c2852c6c721494b7e14f82c4a5634ac44d686cd137d4b7632286229ddb009477652db871e00aa958c6c724cf1b244d550a5a562243a78cd267120921a606e812682ff21a40bf90a5035e3c6296cc27106e9429633c855d021e1aec33592d89e3305fc4348ccb0cf201140ee81ab034a05e40be8527012a1aec4658f190d62198433686b3214a2e64162892507020e1438b807b004e47cc886417f8cf205fc0be8e5c82ff19e40bf855d0d7619ac0bc92d98ba6132296bc6c725ab1b344d652b1861e23a20bfc17d10d206bc43486790d761acc358804502fe332c96a91d300f6034404a828d2562203c0bc85f70ba6149c3a48fb110c6232c3c884a5040e236296ac8690cf21aec022817f05fa332c04781e3004a00a40e1852711962e6496a83830bee4ae296ac6b30cda1984358866b05e601ec0d281331e76204a969c0d3219d4b461348232a573448c32350cd89fa1b1c904417f90d206bc0bf42178c1a085a0bfc6790bee43340bf86bb0a4e423c01380e71f4943364348ccb02fa4332958c2711e6d433686580450cf21aec35886b310c21fd486681e3011e474c1c0807aa19b1d241bb816503861e441298fe10e7e0e041918737058e43327f0c029004a1acc7d48fe10176) (ReplayFast.packedGroup 6 0x117c6f653e5817242aa9f1c1971be14f862aa84c8a7bf01ac80e53dd88e20fba9edc0d91bc54f663cf871aa7af03642b753d188ba0e2c20e47e984e246242388023017d18d66f98461019a175412480bd099a0f7c3f48ddb00a2062c9eb8ddf04ce17bc6f090ff0f8e18c431a860d0d8637ac6f8906f09ae4f429ebc18b00a20b3c7f4904320ce41dc00781f69fd3002c0068fe88fd30f8c3f453d18af63f6c6f785fb21994f366ed81851bba1a6c05e80b518f631e41f18f41005603d47a3520780c235ba878c0f1240d3f967f2812a8b1f1e7c878858ea79704cc6ed45ed84da31ec63c802501ea17b433a91f50d3608122f6c02504da17b40ff53c7a02e3c3c16382e90256376a9d8c4e71be14cee2308deca65f068c30e932ba762164296ec06d04aa410a8b2cc7b18f2015401681c3006600ac1c88de8a28f06548c34059819601623a3c2570e8d42ce1c58d591bd1427e03691649c7f411c6ee4d638a823d723aac24d00a61d548489057037e07043e382351bc218c48208a570c160cd49264d1d8002003468e4a1d943a376a6a8c71701de37740c38de70702200485947e984ba11841f383e9099a139c26e85d51be237bc361818f0c6a43bc3e287e89a530ffc8c44b859f2e2d260248114965317cc9974aed96362e141a48b4895bb2b74576835316512b761a6834b15b9349e26d84d30ce9305e27084e51f392e3e5778c1712ad2bbe5c7892895c32b845774d09a78e2632644c4eb0ce932167c38fbe98bb04c42cdc69f09d914b6244852c861b25ec47e830d12890d6e85d8e3686430c8471f84431bd90c86222843f1bd50a3e0658c5d1aa9055e1468157279e0a34642828f1eca4f5a147c28d0cfa19dc642859b06420d6c65c8c89193e0f042678d35032e0a3a642c6770cfa0a341938c851a123d946984d099912321464f93d9078213348ed86570cbe32e417a84cf032a34d4147c46f051d32269ec867b0cfa4cea642c6770cfa0a345e74c338752121494541578cf219dc122815718660fc41fa864519121822619c245051a32146194c8d809a0f5a642c157279a0a3411a8c85191a111433b867d1a4d3236065909e990b032c33c867b009a451a0abc245279a19e433d823502ae4f4402683f107ae10f464687258186427a0abc157047e091435c86790cee0fc430486450baa4bcc6448c8d1a1211646b182570e49055e1228c8d046a030c84f8245051a055c619c6770cfa0c9c5e78c8482af10f49e693d90cee19f414682351866055c69484431a4f0c9c5e78d269a5319dc33e8327179e34a20abc6b90cf619f432e815702ca1ff2619c23f0cb64b720abc435186610e405d815702b615126a6c38b1a91046e021811a9a9310fc6aa860d1a071e64648841c99130fc435c865b046a08fc9e586231a9a11646818d5104ae32242f490510dde33b46a4873d0382085a8a3d147213d355621f932a8e4b41446aa838b08861c92147c6790cfa4ed414753d98cfa19e48db53d78cee19f4190859b1a614f5646688d901fa22ba67ac0cb19e94f4e33b867d0642166c62f50c3a18611f29e8c6790cf64f3466c53cf8cee19f41938bcf18bd4f36014801d1b514f2e35c86790cf60f3c0268455071e0f52644c459191241443ba84411a9141d612b9074a7930d0c0cd833c971f2e3c48953c7a44e243a9e2c6710c36462a9e1c6c911d14f0607a815aa77f1b2c5234b6b960a2cf41a48b6aa77b1b2c4a1453586022352225c44b0a6a4d4a9ddc8d30d9623a29dcc48b244134de087855d1a6d382624284f5095121ae109807700e201d4039807d1c1237ec20a814110d53bde2ad83c71ded4ede1e191baa76b005c01081e89cf314548d2452d882a39e429653b380e201d41234cd780ea01cc66b53b18b1e15342a44d9980ee01d43134d8d9b1a18346cc4fd380ea01cc7e953af8926152a9d6cffb08a90abe0148027055d4d0601384991db24d042a142ad8b5e009c11282ad1e7e32dc1a1846d02b210ca9d5c07500ee32da9d4d2df00924e3a9cfc1af273747f44aa53958a1e15ec2d1537d91ee246407e88b0a6270c3c47052098d9a237a831c0dd031a049a627c381189d208e06580c91a351f2e32882b4878319dc33d867d0f96262c486899701fa231c1e08bcf104606bc4d548238cee4afa1e0c67709de208c33d898b094a19f448680fd118e0f049048679136617f44db85a70b8e1f5c3b09085127e4e5432f86770cfa0f749cf832720c606ac32cd313017d0f060d386b90cb24e6c1e081af26f90f0633c867b0cfa349c0f291b7009a07a401483d707820f523e5c67d23da1f2c33d86c713194d46363896a8f9713fc96380fd26a21b1c0d787caa74f1ae42d153a58d9625527eec225206d170e7ee85c2a7470fdc1fc8d4ca743062c434539f87fe349a9cec0cb0e694e6e35c857f0b454e6633c867b16e94e5e95f89aaa72b195c32e8197032613b273ec57f1cf9208e07d86b90cf619f441153938d963062606c3cf18c9208e69b882297db30345f689ac9f8f03347e353918d3a0bea9c7c2250452079a2ecc6910bb134ae33d8d2aa71b0c049c5c2971be94e2626b89d6a70f19ec17982f7033e492c7298134990f006c6435385808602629c1c0d503693b4e1fa8ed2a703156c1e384c2988f311c0154f1188e63c429bfc49325310b460f7829b05a1)))) (q (q (ReplayFast.packedGroup 6 0x13a60578fde886f0bb40778ddd00d602740e680bd01e603c40138c7b18f210dc21dc3f11e8d10de81583590baa00cc9ef4421a6764fac9f482ed01de3774035809d039a02f401384e707de0f9c2ea83f120550bb60e680bd01de377407980f1004e06246f88c7b18f20bb20e6c0ef1bba03cc078802718f631e421081cd031237c4176c4e71e8a0fba0e6c01f20d6108405f909d05da37cc9eb8de308c2186c060843b1bce17b46ef80ef1bba01ac3aa84371bd610840778ddd00d603c404e80270baa4ce41f48f690db2101c6f88de91bda07346b7443785da37cc232801f20d6108405f80c10876379c2f68ddf00a603bc6ee806b01e2027406d8437025e3da41ba8df1065206243c6911a886f0bb46f984650822186c00f906b084202fc060843b1bce17b46ef80ef1bba03cc04e80db004e0fbc2ea86fd265637c2176d06b0876379c07780f301e2009c63d8c790e860bb433a93c5025e187a176c42118f231ec83580ef01e203cc21d8de70e8618646f5861b003e02fc0608ddd013a036c176843706ea0dcc19483771efe378c14087512006446c6f884e90b211ffe63c8c7b01e203cc2f546198c32187421b86748e87108421d8de701e603c463d8c790bd64a0237ec05300d606244258419058e4044686461f8b6a4f7230dc01f20d6108405f843b1bce17b46ef80f301e2009c63d8c791e8e101c6b7820b041237946f182db06fe200221bc2ed2315108621085ed1bbe17d430d8de10382116c058843b1bce014c0778ddd00d6027406d846f08d211c46f88deb1be60624295860d0e0a1bf421b83290ffe42cc6b7820b041237946718de2884317b46ef85f50c3637840778ddd01e611bc23484711be2152c6f58df3031214ac30684211481186e0778ddd0c3e062430d461f88d203bc6ee806b013a116c2f68ddf00a61064808847101b600946f5842104660ca488d861a884337ac22d806b013a014c38284370c163ddc210852b0c3711bc6f8442188b6009c00c8421083e0e2c21e8de907fe0f4a21dc74308e21d0c07980f118f631e42f580270e86421c3a185f501de37742f68ddf004e03c40798d031f8a40441a380db004a31ec63c8df1087637ac88d832b1bc2187c30d867509d64f7221dcddd0876443421a85510a8910ee029860b0c3a10ec6f04d0398f631e48438df108c637ac644d3dd1a063222843c4e727b93f163a185f501de37740c385ed1bbe014c03580f301e2027463d8c7908324f9c6f88ded08ba37ac27385eb26711d0e2fa8df301de37740c385ed1bbe014c035809d0e86354420c87c51f8a13340778ddd030e139c26e8df11bde1b0c8778dec9f8b03bc6ee806b013a061c2f68ddf00a635443828437004e3f146f8933907d637ac1ff8ded0a56106c6f44fc5804e343a6a8c0f101de119c2328df11bd63da499c4743a0d61d0c34d869d02711d0e6f980ef1bba061c1a385ed1bbe014c07980f10032009463d8c790cea16d42d6861f1bc207041958743101608d40f3474380d6027406d874320964044863814d08ca14a47ae8dea8c3f0cfc11945f5a7da37b22f6d0bb01e203cc63d8c7905de19d401285ef03fd029e2f785f50ce902767e28d5118f631e42f68deb014e37cc12e809d1bcd029e0138025210e17cc30c82a9240d02761248d51004a07f46f685ed1bd611a47e282571bc2187c6a880a70146027406d802718f631e416382a905d20bac8fa86751bb60f9c24d902707e23c8438d843d227d17b67e28d5104920094208919f055248346f382e90bda35b40ff45ed804e17cc9ee84970bda03e2906c2a91f8a35440138c7b18f2097412a8df31bc217cc30d9207a3ea4f728cfcd51049242ee01281fc9f8b3544124802503fa35447e28df304ae3784906825d1bce0ce46ee8027003e006493a832901b641ac16382e91bb603e424d919f1eba37c46f5911b0e42408c56f4fc59aa20924012814a8b234cbc24d85909aa3377c12c8de7049a378c00f90eb1bbe096c2388df29a1b343488d4d0388da186487c4bb9831e354416d8de697630ffc6f48bab80660f762ca845f19e9073e8358134839b013c22f93ed1755072e85d8c7b18f2305c6f881cd039e349c6f785951be6072c6f0825700da11849f6802900360f741f4930f07e2101c6f48d6f009e1b8483784931f3a13ac6ed818d17573f1439a46e188c237ac19093f50c1a0e2c68143dd9be6378412b806d27da02c423483dd1bd618a430692070ae31654230804f07f22ec46a98bb9175612042b886e0a17700a41f7933927ba0fac6f58df308de37c422d8403080e0ffc6f78d6f1bd242ec2ca838b100a1e64648841d038a18346f050f388c209748214d3f9bce063c6f880d927f1136602981c100da4fb410582c91a7e1b546ee907721e64b746f8818b1bb603bc26c8c7d98fa37ba9fdc0531bc201b46f386e320e240243c390f31be24fe46f2820b05921b529fccde70316376c0c38ddd01de41ac6a8838505ae04d40dd833d0af63ea2984c20926114fde1c28de4a7eb4fb46f5832108ba11ea9f9c37f06e5085e12b8216a7e334a49f1c7351bd141ae6f6906b08be4f8a9f2c4dd1bb541ae6f693ed27ca377c0c18193032206548358ddaa7df19146f953ed81964fa29efc6d91bd141ae6f38ddd20d6096416793dea203440411953eb81924fa68168d6ea7cf) (ReplayFast.packedGroup 6 0x37cc6f38d3f21e5085e6f68de3040240b46b7906b051e378482487312012412c3718217082237ac03b80bf04ca098c6f98de708c21362208c28f1bc2378c10090490e62412c80486e3042e37b48168d6f20d6104422e84d91bce098c05f885309d3177c2f186291be6183442a4217838237b46f1902d1ade02f422d846908e213646f58df31bce341c10b428f9bda378c8168d6f20d621948cd84691bd237ac01983f5051d10ee518909306af17dc99b425f8bee28c2100cded06ae080412dc25f226d08069f683570c8a37cc1008ddf0baa10ec7fd8deb08ca01bc12d902d1ade37840e0860d08fa37a41c686d907d644645b48df1046a189410b85710e8a37bc88493e488fb11941fa8d4c88770fc41008ddf06ae19146f9825b07fe37b46f4847d20d621946f0902d1ade00cc6f693ed0402377c230843b00ee02fc13193fb00ad10ee6f6906b1a8e1b821abc2011bbe1754835864505120a346f98ded04b60d5c23e8865070610ea23ec46f084237c21abd3ed20d64cec1bb902d1ade013c1458ffb08de37ac6f8806f0706379c361818f08321c1486d877906ae18cc83a83290c164ba46f0443b9bc2379c8168d6f1bda4fb423093fb09b24fda210c3ff1bd2100c6f7902d175635ba145c0bf00460fa2100c5d504c2052c6f641cf9f3a07fa0e6d3b11bb5072e04d81ce8297052c238815f839642a20a5c0d920d639c2095d06b08de04ac13080d91ce104ae2378c7b18f2378c0af83ef099a139c60b8ddb02961b8c80b820103fe0b1c136812b0316379a0afc15f1bde0fe49f6802907120e341ca8de91bd611748818f791bc235246f9415f8806413a096c20927d641c402d4121a7d6120200acde900660fe4104828f1bd61bb43cf86eb0dbe1b8c80b83f9041209349f5906b08d23fec99c86d9099a37a45d88df109ce376c07b8de705020ddc00a8121168604aa090c0a5030a10dc6ee401580661b8c80486e507f2082412693eb009e09a41388de11be601b436a84610f0e4774090801481ef376c0c58a1c81e70e34694409f84c242a204ec61d26cd026e0af8d6f025a175404f82c701e6376c04e8027003e31ec63c84211bbe0b3c1668de71bca073404d818d030a37c46ee846f070203d407b904721d637846f181c1041207cc80486e30876016a0e6c0f31bb6027c2108ddf059a37941678de702be35bc0e6812d0baa0b1c04e906b08fa0a2c9f98de2851703cc6ed815f1ade073409685d5013a036c01393eb041213a4238828b1e96049c26683e707e2347481544e9813a4fac0e6812d0baa057c6b78209213e37840798ddb013e0b3c6f382c71be61d54274806b06ee38fa274d3eb0eaa0a04006915f0ea511f613182691bc637849f58209213d10862f4812c85db37b422f8df0839b04b46f684610bc637ca096cded004e04b41f483f101e6376c9f682ed1be210846b781cd014a06146ee83ff1bd21cd4376879f08fa10f47c18320886f00cc9f6828f08fa37ac21e8f82839b009c09683ef01e610846b793ed099a376c06d8127039a3d2c23086e927e237ca210c027025a1642176d3ed004e04b41f480f31bb6063422f81cd080e35ba0e6c027025a0fa41f883ef099a03cc6ed809d01b6049c8328f4b00024c1a096c0f31bb6027406d845b08de11a46f88deb1bda063403793ed20ca37b49f680f31bb6014422d846f1be2063404e84691bd601bc3c386e3004e133426783eb1bde0ff42028de90e6a35ba04fc09f08de37c40798ddb08b606346f693ed01b602742348deb00de407204fcded004e027c1f485d507ce02749f681cd1be2135c6f7902d1ade0bb421b83f91bc61c647a5812d1fae1ba46ef8057000a07da176c027013e0f9c0e68df109ae37bc04e84370e323d2c7eb83f90dd2052c0fa8dde839b4fb4013809f07d217541f38497099a03cc6ed809d01b631ec63c818d08be419c0358fe91bba377c07a80a6813f07347a586e9205a35bc04f8ddf025a378c6f6814ba7d61cd49878de8825b009409682610295027e8168d6f039a3d2c37487191fae0fc404e81f505da378c04f812c85db0ffc9f18dec83eb0824984800503e107361f880f31bb60bb46f38421013602940c6812d1be2378c8168d6f039a377c104843703ea37b221bc0f31bb6036c266812883eb0274013906b07de17540fa858f0e71073613681cc884303cc6ed80db204d0bb60798ddb01b6062c813412d81e6376c028809d01b6009c176826104c6097c6ef8de71bc2062c036812d0bea410a176c01f20d640ba0e6c01f20d602fc0798ddb004a31ec63c818d030a37c46ee853f01ea029c0ff414ba676052c6f9412da04641dc0968c631d7d049623784691be214ac6f540f3813a036c0138c7b18f203bc07880f31bba01ac0e682ed024a37cc132827104d609bc6f18de71bc2377c9f5832b00a610848438df1191237ac88d84630f19108609287ff1be5049607980f118f631e47a281cd024a378c1308ddf00a60bb40778ddd00d602742108d510bea431a210c0ef1bba07340928de304c6379c12f8de1065609846ef81c105da02f404e80db004e412c801821b029a182c3068529221a37aa092c1cd017a03cc0788027004a31ec63c81251bbe029c1f7812f040104960e680af0032108410481251add10869f581cd084237c4233843709d235ba2c8c40707d1)) (q (ReplayFast.packedGroup 6 0x377c37d80f71bca313c6f3400f802a378c8168d6f0412003a00ac00126764fba005c001014a01646ed800d018202c48168d6f058e37b4230845d1be637ac1ca85e31a520fbc6f484cd1fca1cd2002d02d1ade117c2308df11be617cc0954003838640b46b782d91bca083404f8de2800340b46b7800b0002377c0018fb705b2379410690ad1bc5000e001800b0002377c00282e3001a427402c8ddb031a37c40c28ddd205a35bc63d8c79025614fc0534005801600047db8dde8007002c0008ddf000a01646ed800d018240b46b7804f2026000c80e82c70245001604d906b18f631e4036806f00d637846f58ddd06723ea429d86ba8003005400680c10242378c05083770dce005400680c1205a35bc02a812d00020012050c01500160284002812d0dc61bb4804879f001a01646ed909d031a37c40c28ddd002a02c4055902d1ade026c63d8c790a7e04940a584371bd1052e026838d005606fc7a081f309ca17546344125801a01646ed909d031a37c48168d6f07ea0492096c00d00b2376c84e818d1be203048168d6f0e6a016c092cde907f247146f740058242378c00a80591bb6003406080b1205a35bc02787872086404c7b386e320ee0014266805b03e60fc42ea83ec814301646ed800d018240b46b7806d00d602846f08ddd22ea3f9a00ac00d205a35bc10493da8017002c0908de28017002c8168d6f024a082400a81c31bbd049600680c1205a35bc02c8ddb1bce062c09291591bbd049600581238386003405781fc802b0034057902d1ade08240fe8dde8017002c007c0151bbd002e16380591bb6379c0c5800d018202c48168d6f009e45641048de31bda002c3c39043203a1b8c83b800f0e6a07dc6f485d50db1002e0068ded00b2376c060902d1ade01b40058de1204e466c7a58de90dd21cd2090c0d90019016600680d9039613746f7902d1ade01641fc8dec80b3072c2738df109ba37bc8168d6f1bc600546ef800d018204b43cd8ded08be16542404015801a02bc855400d813641ac006801508de37c40c68ddb026a003400a846f1be206340908dda802b40b46b7814b02be377c104800d024a376c0c58de720d641cc6f0801500b21b8c80486d50246236a092c0150395016600a8ded205a35bc0a5815f1bbe08249f5805900b637a41f8838d07cd00566f6902d1ade052c0af8ddf04124fac83581251bce41cc6f080150baa412480486e3039a137463e41cda05a35bc0a5815f1bbe08246f6906b024a379c8398de1002a175482490090dc601646f483df001a376c0c2818d1bba37c403984e1017e01349e64015801a37b48168d6f0296057c6ef820927d604846ed818d1be2135c6f783f900b61b6400a41219bda085c0af8ddf029640b46b784dd09ce37bc6f883f90b2a04b43cd8120824b00340c5818f039900366f682170296057c6ef824d205a35bc10493eb013641ac1478de1024a37a401983f500b20d64371806f001a40246f581f108d20b1c83984e8824b0a3c6f080751bda085c0a5815f1bbe09348168d6f04124fac027906b071a0494821806f1bd611a483980bf1bce09ac13285d50c6a34741f889d684cb01bc6f584690db104961478de100ea37b40a5906b04ce04941f49073017e0f9c6f3826b0c6904961339077042e40b46b7814b02be377c10493eb08e211a46f98deb00de04941f585d504ca1d546f34125a05a35bc027814b27d6085c0af8ddf049a11a46f5806f218e400c104846f1be243dc3a7828106ee02f41478de120d613341768de706e63d841638329067207c46ee800f024a0532176c14b02be377c12693eb205a35bc027821708d237ac03787050f9208242378df121ee1d3c2388df305020ddc36185770b264482147cded042e052c0af8ddf049a40b46b7820927d6013c835806d0382427c87f90430baa1d143e3907100b237a41c682671ff6448c1f48deb1be602f43068fc7043618cc1bb834b18ce379a133d02d1ade052c0af8ddf07e204b202cc03307ea0162132c2170296057c6ef824d205a35bc10493eb013641ac42582c70821085e6f693e71be2052c0af8ddf049a4fac8168d6f0412085c07b8de708c211746f98deb00ee32f2129c5e321bd085e04d906b026a139c176415f842e37b40af82671bc209bc6f980bd02964fac8168d6f261e17a46f48ffb08fa37aa10bcded205a35bc2f48421025637c2100c29d06320b120afcded0bd2057c2f4906b08e239c20a5cde31bda08046ef82610bd2052a100cded1bc641ac26c820108c211746f98deb04ca4aba100cde327de378c100828f1bc2094c6f693ed205a35bc027821700da410c83b8ebf058e136404d906b06fe37ac03b80bf04c613a66f38411859e4f2a1bfcde304020a3c6f082531bda4fb48168d6f009e104410bc4d9051e37840e0902d1ade085c1058de51bc6080483580a51a7e098c1bf80bf0c8a0a4c03b8df3046a37ac306874689b30a3c6f08253205a35bc10b820b1bca37b49f68de30402013c22d846f08d211c46f88deb1be610445dc818d1bb51046306806d103d0a3e8168d6f042e082c6f28de3070a096a10bc28f042e37946f693ed1bc608048168d6f009e41ac6f0806d04a6412483b8fd70822136405f845b08de42446f88bb92212376a26ccde100ee214c2748dea8823378403693ed205a35bc027826504c6) (q (ReplayFast.packedGroup 6 0x38c374870b0de61c1c02782c50cce19cc7cb92df02e2385403480c31a1601fc04082351a5a3d6c7638ee321b2424c1d08ebb0da63a82384c2c5054619cc7cb81651c5e0ac40d781a50266396406e8f691d0601cc0b88e15006a03fc383870b01c6405c37986e9205a36dc38480c31ece342c03f8edb1e1e08d49d08eef1eb613349b6851e9ed33da48168db69ed338bc06e8f9702ca0ac401880ff0e0e038c80b81630dd23d9c76d871119b63a8499e8eba9ecf0e0c763871f1f6e3a827adc1c7009a45a2787c3f71e1e013477147099c2a36dc0618e2f006a05941f887171b6e38bc3848e589a5b037406280351a5a34bc07f87070e16405c379807f046e3aec510934d1d42355c76d4f57858a3e5c15187169e7713748ed4f0f87ee49dc7714f07a43e25a24efc3a9088e277a69fc45523021142212c4251a7d39d62d786089c53169c71447b189ee12242b287b09a7f0c2c842476b8c0e180473a434986921dac69f4f0382c23fc401390c09ceb1a5c245850d24c63d6c39a83b71ce9048628681209dfb06747f84ebf863e296a732c38d2231379e0638de69ca311b42194e3f8b02317213dc45d04f537ce88783709be30934066939d04fb082413e452f825e03e2197c52f065d0a1e14386469bdf052c13686c29a4702d47c38d229bdb2a1c4ed80fd1679314e02685d318a5348e34f8d23190932be0618cae9bd7260407e89029bcf11046f34de9891640526f3c45d029137962ef86d89bc7262c46380fd12190d261a4832e9bc319c439d4ddf8d92253257fc6cb13590c1e249830695db0a646fa40f7874e03da409caed129d0c1e409854285ff0bf4882830715522d6c17f8afe84ab096412a8e8a9027124c8078d611025377625691170e85376e88b82ba9adf47a43914aed91c20c2c4834add95ba2bb26a8c6670cbe19b433991008c6718cc2a44d4da6d64f743104d4981ea0582340c6870d022c22616c5691859351e33d93b8885310a49a04d3f860a4bf2544c54d151134a6230931082a700940a94145830e051268ec43f27a128ae2aa8a2a971f196c5c74c37848630da688d0011ed5343635890a69a17030c9a34d07805e4da2681c2631fed2a2e3518a8a99c7153c7ab441182f21042210c16f084133862459372999f06647e74c898046435263ec2a9249531ee22d8d0a82a700640a94c038cfa300a54bc6b31ca12a2e3408a968fff1ffc5454c798b624992634c2a724a5319e1c692f498c745ac4344c4f93ae115261dc6210c4e11c48e44c1781a245ea604c0491f250b9e0c2935a840b009c01482e7026604dc05c83e304090b9e17382ef1a492ee611b935e9763150479d4bab84d618746b446c38cca46ca1bdc18f0d860dea5c7c6630ce219a41bf4b57821a041c8c7420384da080a5a1d2a51e0d13c6278923913bd2bbe34985a7151b07bc2ed42d18d220b42520c403231128ee0e29366946b0a343734a2f8aba46ea515c517098928a64eb8450943b15b449a49ff8b4e17624f0c601079d25761d48f7110ab444c3d348538d6612349008c768b1307242e78588909703f4256483d95e604ca40fd37f0ce9202e30180628fff1ffc27d8a8c8fff256c27a895c8f97302490c89828f1b156c2614779897e186a3aac48d1c4a1acc33d88250a1215ec3918d5326e603a41c788130e66358415292151ff51d3e2d692208e8f0abc6924745840609b419e474385320aea39dc2f505ee09b40e747398b4e277a39ac48b1f3e4a9c2614731853a49c238cc20d1b291c5614d90fc8dfb00dc1d5933f01011bee3e787590dd71f2c2e244f189e23dc2373c1e521a207a2370c72f0c4d1b5618288f88d1f11cc78a92808cab169c34786548c6b0a644ff463382b605840ce85428c3f371c2208dc48b8f2224732458f8b1e171c51a461b809649041ea4619922a0c144a145f59a4a0f9a2f9c01b004a04522f6c0af19c1171e515858f074628ba2c8c2c3211d163e5148a2a8aef11142218efc8ae3230c4c380fd121114fe06a8e2689d3037c83444e5809201140c041c183821c5440544d987524a2a076c0ed247911f60549281067910de14e86132589109e074815c884303a4905441181a20e4e021809286ff34941f543578bf61492176c569187507360e682bc85d7369476383f51d850a3e012801903cd0a062ad8c748397072c3534267a34e083a132cb571e05098631b9304842f18ec66741f7a0421cea0f9c3c922f907c614e8fbf03b604bc01541cd907a171a0e5c681134506fe14e8317262e0e1c17980491475062e03b846b21c9057e0af89ab131613c44cb415f82be4ad44c1415f89fe480a0a5c6650ce60bd2096c0b903fd04ae1468386824b19dc34c8f9513c20bd41c3918321164b82091cf7707261882090c48b270103de07e9133095902961de936481431c2c080409f8aba4a1204dc39f0b950166112862680ab1ad4695401588be063c3c3400f84e243a2006caef171e0d341a9892a801700f4688400584c2424c51883570525000e2138d6c8003000400680d91bc609341278ddf1bce00140018fb6800b003406c8de30002093c6f3824b1bc209446f9824d1bbe028c00680c1016202ac8168d6f013631ec63c85f31e1e0b8c1759095099a45949e386e2800301646ed800d018240b46b78001014a002c007909d08be11840028df11be6) (ReplayFast.packedGroup 6 0x130c265848f216540e6087936d03c2481a780c515035e3c02122c245207130162858fbc8cb3093499644ff878a012426541c1980a07020a7d1b123ae053c32c44f989f213fc96052418cd61aea91ec3fd09d948ce1c381a51efd48965fe84ff1869410e14f9042a427484c4665221962e13fc58252199eb6459c1624467861224a21bdc46706f54856162828f1691484600e8090a41b477c430520b81a2091a903c1d91e15480e88d8fdaa3eb05047554de981f605b22d9c5ad0d36122c2848ce11bd20eec2d951f18b0241f2813c67b204d47a60258114a3bb1b2c5d34a7581720d8453a51cb8d8e1b3458b51c98d922be28d9c4c70e22155429251a9971604528d3c08908a9467e24b8e76a33741446a9518b8d8e23a28c0c6a3179d45f624585091c7d2fce87e807a97d346ec285854f09da068c49244f997e613e45f44e778d3e39da8bdc795048d45d62d880c4a2d73fec22941b9816202ec0dc5169826a0bd28b2c6cf2421457e35a8eea99a70ed466951598a9a1aea8a3c029003a079a89fc6c70d9a30d20e7c14b039d07060e08c1aa26f4654235911aa2674bc417841d383a61892890c29d062e4cdc179511b891a153c31980e90a91445e87882f6a017402c6b093aea2274c4c483510f8cf619d435b84c4a1ff19ec359848d0ce943f68ae8d10893b00f42644369851e12721b3c36706d202fa67ec2f305ee0d9c67e4c89803a322287bc2c521522e12878c29d05b604d407382c4a16704448594fc9854a3f2419f5073a0e6091a877d02510c1436e67090daa1d34dc426250e599c2142486dc3d31bd1435e4cc84f5131943564cc84f91359434607481609d7b084c75e50c7854a0d749198b7ca1770c5c99450b3821200aa856d2e105f542a607382f6a13f31f49444ddb86ca02fa254c48501fa376c254509d892a4b2a84ac0e9022942461af8b9e9f7306547dc81b4a0fb155483e508b8a1237a283ec5090b453c060878f012349384e3638b558d9e2d52696cd2d011e384a83ac9d71ad941ce02281e8a0d748c417d4f479a4a3d1a834c30b11f5412e3668960a093155433d8f14a08f0a5c89e50439fca1fba817c91506122352815c7cd0fba4a5a813c48b2595408607c81f3005512462648491091e076c0ea802a8273064c09c4e138aba3f6c26284911655110e2218e13088210fc7084e139dc211147094dcf9e8207a230fc61f1b9e10fc2228d768887385477484431dc52cae59581809a5b15747ed84c5099612442478b2b1a59404e2648c0b09161492807c10f25bd34b669683d2a01306549364ff7857e31c2780c10f1e010abe15785f49fd33cfc17d4f018ce63c027e8cfd1116d3f96147815c9fbf034c04b45d98c5617627ebc7db0bb13f4607e88fa9f9f0ea44ac4fc9a5c20bd27e3c67d1e292e0e16d8ae481cb2e0c0724fc5860624527ced36b0c1108e688582390fad2ede07e91ab00011ef65cd87bd176d3e4e39786749ee3154435d4f6b876e1e3219cc3391fe13da6275869d07dd3d9e1c191469eb7042c8d44f5781ce04d279fd0f10269187e30f8d749e1f15542914eeb8aae441a763c29922793b166c282cf1b8539ae28d8f94847b01f411e4e598a9a3c523adc54f1f910ade3ad82b69bef043c9b68d5b8ce60b126abc6950d5d35262aa85a29a5b012c7754cdb891a286a659c67506764d52638c04d1a89311e310862704d64d52620c2691aa130c62d391129817157426545b38cf21ad42d9922496cb18f49ba477588821dd25a0c6c71fa12af63068ec4957301cc8f841fda50607f455e42398e9a08e254cc07d0001212e42580fd1bb514f629e846b2531295e0598fd306e11a06342868094431454444c55509951c4678584c88e172a6462346138a96158224dc6b30cea126624d849900550e6e1cd86128b8f22242e38df7088a39aa384c4610901195662086548da701642368f3e87430894123433788da4c0a195c075239509f60358b4084df133c173421983360cdc9e041fd959215b455c41c1981630c207fc5670aca2e9a071cf990d4d031688c8f30800b0b141518f970e2e038c96f8e2f1cb2014406e800500e203440628ec71f2e0b1402286d30f2a19c40e3823504860e8475d8e8300da092c0c281431b6e00c406480ff03820cac75081fd04de3bcc31182190dca1c4c8638057024e11941f884cd13ae3ba210cd04b200608640a6860d0a523d7477440ff8192092c76d8fb71d4209f438f40c5800a038c85040059c5e385401a8e5901ba038c96f82b1000a08d416282a323d23a0c0b380ff1d8e031465940ff81c64b7c00282c5054647a47418f97046a396411f90931d763a8468181c11db500167178e15006a396406e80e325be0ac43848ec701b200147508d031db6355c3898faf01fe059c74181910e151c267178e15006a396496f82b10e12071451090d714ae3a8405c8edb059e1c44741816701ba31c456f471181c61c2e6ad82c48e13385471780e325be0ac475d870902ce3a0c8f480f505891c2611b80c51c5e00d472c80dd19651b4e071804516c910a696f8f9706d9038e81680e2874335242a8842922cd038e7ab8e2f1b6e00c47cb816525be0ac472c80dd07421c2407f8e830e0e038c80b81630dd21b4c75087110e3e3b6c83e8ec68da73edc99e8edb19b63aea1d0ce2f056200c40b280dd01fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x336c4d9904b137626fc493893f1342231c2d48b071cc5336e34086a710061f3c36389b5259e25f253ac7ef14ea336a507c2a1058610ec18e85550a4a44a474647f78bd63cda350cf0b23650a868ef82a08977013403b838f1d710dbe97082f0854718dc83a42a186de10ec33e8f150d42013426084bb058a35fc33382a30542459c3578f8b07763e72350c43b06de1ac469c867d1e2a283c2928dc90222042416084b70fee356c41d8c571b3617dc3504d9b8c12465c9794d5b8d6234e42928dc90222356c2fb89d721be3dda6adc4751b351fde33e86b11a723c540ee88350fee10dc3044a0f8cfa10ec1b786b11a723c542fd8601141e3b4c3fbc28d02563a243fb819501a229961d08374941f4c5c7ca84bd264116de22985b7124e1b7416682ca8b6f171c4f48b3714ca2f2410981411c8d0dbe2db883b08763c1c2aa836f009a283c764804d217a35144e0921e941f12fc75d82c50cda45421b7cf07087615545079015091e0dba507cf070b6e10ec2aa8d5b0582042441d867d141d40be8178968941f12cc28b89c10aaa283c1c38d1122a2315c2f38608941f1554984914722a2283c5015309837a4c248a58438a613457469c521fa29623ba6cdcd9b0c1146fe7d98a31070d412e4cb89a10ada26fa79ac4c1220d3c1e78385f71ea20fb2783c43b1e0e14946e988cb1a7616dc8a38f35009a0f4a79acf070c1216dc21d85251ba6232c6e4811103ce19f488384b70bce3d02783c5fb0b6e1804769d14707d523b647689789d971b244b54dd39ba63c1a764c1d907763ae275dc04d097e35122dbc43b03ba16dc75d8d390cc246fc3044ebb8b6e3ad6146812b032a433c0da45b79d6a01dc2db828d025647cc0d8878d801e191a2dbceb5051a10ec0ea81db00ee3ae41c78f0b0b6e401c3c68f510e053ae68b393089d6b076c0ea843b0cfa0a3441a812b1e163ae42aa8d391cba06c433692d122f60b1475a8d209d7306547448f5119fe091c8028647188217aa75ac3b72165356e6ad84c88b6f10ec2928695070e3a247a8819519fe091c80285b725a1374e90f8eba9b93356c2634d7b9b9235ec2228dd29b2b3ad46ca83f71d613ad61fc83f31b213ace31b8646946f465c75947df8fbe28da759c6230c4a01dc3974e8d9ea20f9a730d18b11cd392602583d486df0f9c1b78f50887710ec72490df0c8d392621d85e30c8d385696f83749b5f18242f18f3688770a341c28383087636bc1788e151c921ffc56b8e5b92a6249a724c6010d5e199c90a4e158a46147c30085a1242a382e3368c749c0f368c6808d9d849a0322680ced31da932be8258f3486270c4c1668e691cd92af655e8d9698af01247a08675181216c40f34abd9d660fd475a476787ea3a82378c3f51c290c4e1058c5706261d9c3748caf1c0e0fd470541518ba60542306c60d040e08246ce460d8c1a3ae455e8eca8c1b082c37842cb9d1a0b2c680860d1c91393e7648b0d961a081c1058dac961b365c1068e9695af2b5c57d930b1cb52bee16682c91cc12b5e7278eac819303241048b0c94ab295457d823915ad26c64c489b1133e2f444bc415182a20f5288bd0931f6e0e1a74ac027003a04522fac5e70be93a2605780b9036936be09b829d260d2ea611f8ba89b370a7434e82f306ca0a7434e9116925f2e2c5c248ed925e25d411c88ec8de31bc46d7860d1b35376668886ba9ba3380c1fa8e009b4700c401780009ae33a246b88e949b27368c6ec860d1ba136366c68d929b9b367c6e6860d1b8948ee68883869de73ee41c347eb862e3f4c3f54ebb935613dc4cb45b99de63ba43068eba8b6f19f47e9829f25be48ec33885b70b724c2685982c4888f0e9c2238e44a55b16a4956505f817a417a983c2c500923c9a2f7c5ef05ed4bde1d38bb3213148ee2598674a26b17849434f758d6644d27accf591f0e394a3efc6c71471116677b83c70ab64bdc22c80450e22075c04880b1221a3dd23aad19b201a2094845872302de1d52308c7cf0fbe42fc91d861091df23bc5474549891a2d641c78548a31f41848c78c068a3b147475153058c9e12aa89ac67922694c0e359913489eb2fe427a8c109b7b090c2294d9d9b6a36f43068d9ca423484422952fd878e1d6a97ac3432792109a5acc48d16b2465259dc5391675128625090bea5d31a8c78f464d856a193435352c58b5a351a960c1d9053e4b7c92681e1212922d645a89468cb3082432c52b58d66153488352af84123b02953d14d25b6361a638c10f18e237da687d08b0bfa343a94bc2130c5a4a5a38ac4870e292d763638b5ca54b0f6c8b352998cfa4612687c841091e343c8e1528b872e130a8bac5ad22e94a163598f708e1303343844bb981862ee221dc28d087530be5a08c2ea07334dc81c52838d623baa19cc19b06713f0e2a98fc282a7009c0a94c41866a3102822d0450032476435b86b50d6600ec01e8b2a824b0c6c09244378cfa10da93fc2712789214e33d885283eb09340fa41ed83da4d3293ed27d24fd2e7e93e8b9e826f4cc48468136a26f251c2808942a2370e945df411da23610d405d811d226d49c61d383a512d9497e33e81db24bd49b61e28840a4cb14044c652538d8e435a599c3a7074a2cca925c67d0916209467081092595409e7e9829f25be04248134a57816a295a1e2c3c5076a42cc7858e78a40f) (ReplayFast.packedGroup 6 0x53c1468f51228e0fa20a7c099070e3a240ca8e150132040c2fd81370d2e3a241c381951ea233fc3008a5b029e0e1c33e921500923ad479b824723523c3493f414f81320e1c0ca829f06e9040e04c81370cfa053c1468103262e4cd414e869f0336149c983921522ea46a20cdc69f053a19f42458e531e82320a081c14f05223d3c08140c9853e485406492c08207040c0a7828d10760a441448099026e02fc0c9819b058a149c87393248337053c04c828d05120a4441d80bf0326040c09b819b0a4e17cc0c890e7264a46c490a92e51e3a454440f86128337053c1448291051a20ec05f8103026e19f41af81a3033607b49d78561220d07b69bf8395103e3d340f641039ea2053c04c9093026e127c148828d10763f7c14484cd017e060c0c987df25be0b1486c8671103e189c5b283830d4217dc32283130562396c36e861502062034165c2cb1bf1040e1ad85c70c3e368c08146a1851a0264162867125be436431382b1026e133424f8fdf04ea351401686a102060d6c4764b65809a49da40fd05125e63fea3efc14f051a0a24148883b017e064c84981370222042487387df091619f499284ed25963d341c6926b0bba207c1894abd8bba187c406c91703de25da2eecd951579053e0a785270bba4c5c3efc4bd220d177604c83870bba3ee2350c5c70d4225ca2eec099026e053c29392df009212f481391510c11053e04c8387032a06d40558e89026e19f40a79317266a0a7434f85dd1e4e04bc174848b270e0e6460445dd8d3e42ac17b414f81320e1c0ca8e89029e0dd2150c733211a04ca0a7c099070e06540da80ab1ea23a2467f81370cfa0a7c96f8feb029e3c748a88fb70ba620343ef90cd0a9e16341508b0712b240bc2ee8e16960f09cc6ca8207041236dc1f98db285430a8446a47df9c9e1f7c46a88cf0b8e2af4166921c829f02640a745dd92be25ac2b3896084e709cc2ee83f707f23b422eecdab07e6369a139cd011b59053e96f8049026e19f432386090bba1a6c81391a881330e1404c814f063a018a0a7c13701320c740d787eb0c123acc1c081ab034a17a41f285e3017e053c79b823104e502661c2809891d712fc7b745818b0215fc7bf42cf859e472c49347119dfe0fd477d44cb8bbe349a24dc6cd11cd026604c81458d621acc0a24099826e1fac15f84cb0132174c0ee81d903c219f424d85eb012245aa2f5c0d122d50a2e31688e8828b0e0497740c98b5e30ea04cc09903621e541c082c30996077406486b50d62476439f880f0e921cdc3a0823102ce05143fa40c98996174c0ee81d903c202640d88795026e0e040d482c3104a0afc3f5831d062e0ddc33e849b220e46d42d08647042e4624238828b1a4a02a4124926b1afe365447585eb07f20fdc6d180c91da117ae5b283f31b3e369c11b8d74893716b466d409981320afc3f5831d026e19f47448f510936149c86688cb0e2207840ec85cf19b617aa388c8cb09360b0c15f87eb063a0c5c09b867d0c121c440ea81db1e6e177466d4711879e3ed41c08377051e3fcc38b8d7b24d62af46ad82091a01126e16182bf0fd604dc24d81e103b2173c2e987110d6e351c2f5c6430c8d126e09b848b05860afc18e83170cfa182434d849b258613242f5925e903f396c0f789b90d8e26dc0f78e5a8bd7452c53a449b8d6e17ac3234099862e3a247da8381160e0c7486685270d620b0c15f87eb026e0ddc33e881f03c207640ee85af0ba6026435d8561093635fc6574d7b9af6365a6bfcabd09d6381c6bdcd7b1d8a245a6adcabd1c0e35ec7628a1299b7488c84e802a903f1ac4304869b26d616d498c881e98173fec8918f76960f19f43588137057e2c1c2d782c30ba6349c7de4b659b5635e411b8da082070374081886886b70c841ad8e34960f04dc15f8a0f063a1822507c6b10b6a351a4d8c50111b123ae47588f28fef03cc32343d5804e0f52265c31d09951a86366897a8997191c25ac5e30c1110ee0cb907e8543239c28188de826f04dc15081ab00c90da67368e691b090c4e90488e6826f0da41898601026e0a841b483130876132c18e810f1c160b121b4c137054212d41b444cb8aba157c1e744b5863a1abc30086610cce4a84162810f079d0da609b82a1096a018c1b4810f0fee131225ac137054215742af8063079d04de09b82a106260c746fb843b835e147a189c2a1035e149209bc137054210ec6fb81af0f960c4a21dc13705420c741618c0b06d31ffc189c8cb220d04de150855d0ab2147c09b82a105471804031413786d20a842ae85590f96157c2a98377056210ec7cb92df058a445c09b86670d5e182493582a31362487455e89d70bc63cdc6a28231008a0c4c6c9443b82f60a821b4c2a10aa6157435b867d063a0afc30485df0bce178c33a8d251e6e0da2150d1df05421fac18e843b05861a8425a84ef1ba615548d284cb0fef19ac247804d1a760f4a350c1d90ba6078435044b585420afc16187eb063a0c5c21d867d0c12283c02684b51e2a1fdc0ea914b051a441c78591d914ea0edc810864717062d9253ad25d00f640047dd87948fef19f421d82a1063a0afc50784b5217a34ec46589d71cbe02c469f44b58c121adc2ad84b50fee42f2507c2a1063a49ac21d82a105861d6c18e82bf0fd60c5c17e867d141e3c5426484910cd634ec53a8f150906)) (q (ReplayFast.packedGroup 6 0x1f8a612d06b067d30665b4864697eb49944b54b6796ce255a348c5a70d212fc6363846788ce23a25f7c7bd0fc52f8e0c68c6297af1b2c52744b79e2a12dc5e9c6b11f252f0e7908d4c8d8b18b43624bbf91c20c444a7409594da2cac0228094977b0e445494437893210da2f0c5e123512dae2f08e5296cb0a7472985bd21652d7e2e78e5296ab19f463b4b3b99fe3cca592c14306aa091a57dc9a1082a25ea54acb2515292bae5ea8c23082a30f2312d3390c492b9e815910a8c4b4f743124ad9853e0d0c9e48fe4957b07bc48f4a939e8234f2536c4e517e129a68a38c8c848b01141224a679e020262532d03514c740cc4ff46918d2207bc97f90348c5f0a6c31747638ec61f3c8a14a55857e393a51bc5fd013126c62d492fb1fad26960ed81d51d71257e3678aea88b34bf422c4925851e28da476c0bb02b51ef6301809887f70fec3de45b78b6e30f22dfcc87072216fa40fc02b01da039c276480d877642ca021c04302291fee969809086df0dbc19f47f7842e188a206c40d09851f7e99c84508f1b11cc2d1478589163dac85991548e231b3c89b45eb8a2a15542f546dd9ff6338c88c90c52099109e926822d084d1a861de931c845b02e411693c886e70cf49e483728d3712fc2f742cd8ab63c52132cffb059a00a4132461399c62fb22f9c95b1f9e258a2f7ce951c9117ae36d81b28b73044498d45b7968e084c5364095965602540568fa88b1f02f4922457b8b4e175c81985c484cb16ec13244778d8e2d7a1fdc3fb08ee2fda183c57b060d15a65b58ae706960d3456c447787460e9c5ea43fb874a0e9c5e043e19e1649b21b0c6b322b10bb63888dc2859b0fa48918ffb017a074a165c6b11a750a8e5aa8bba84cb471c310425fa102309211cc42b0c4d07b65f1854483371b244dc413786c246c2081c56905da30b42b28c1881931b1c86a4099a3be040c0648099262e04dc0cd828d04bd04de0648103026e4c5a081c0c9035e040a0cdc1792475040e06481030cda026416286b30d6205e40cd4103819202640819107051a04ac0bd817d048e06941348e14837f07540ed921882070324151810301320e1c41d80c9035606fc82f878c837f4b7c29c817b1f8d040e064809902060b1409bc67d19d5040e1478099019220ec16085b9017604cc09b829f20be3fdc339867d0512199c9aa867107c2424c13a864522b6441c31185531eba249427785270bf6040c4b3895914aa1b7420a895e8207040c0f689af04722f5c23b81bf124108e62c7892104ca1b740f782ca83db07b42e587d50f0a1ea41fd847712e245e43648bc283db07b41664103934a16dc49b81030b961f543d489a922f208e453445b99efe065491945b79676299c11c8bee87c3032404c8c70859b0e941d38a6284cb2fd41d18bd283db2ccc1d283a704722efa0dfceb11cce0b341324103874a0e9c5de40c9813204dc0818851019207746d740c98132032433682c50d661ac44e0819a8193040c04c813701924c5c99a81ed037d0a86284908b0722436a0f6c69f053a19f477581dd03da2e149838497029e1cea0f6d25f211506fe0818099037e0e1c09b80c90d3e0a7499a93170cfa07b417b81c305424a1c2d68d4723510a8606481370d3e026414e810303da4cdc17b41ed826e1a7c14e93350cfa4c1c245908b1ca63d042e881e6837f04dc064869f053a040c04c838303da06fc8458eeb03ba497a0f6c69f053a4cd498b867d23524c1c8c182f68193040c04c80c9070e06c40d48612819319f40818f13013204dc428828d05223f7c41d83830352424c7bf82a10afe41f42f5915103b215342d0917507ca4c941628f2107c211c46058f6f08424374064926b0b6e48740f685b907f20fcc6e645b78bba16dc1058abc8b6f177447288cf0b6e26c457d45eb90a20f9430441ed952626ea081c1ed0132040c2f5828d025640040688365036917ae33682c5138248ec12fcff90cda1984179825f224107b604c81030d6a3bcc85086b30d62066e7ae8bf28207026409b867d03361a5c52d8103262e4cd414e85f323524c1c622913505ed040e0cd81030132441c2fd81ed051a04ac3fd8e8901a206545328eb483db04dc8838a5b0bde07b42fd869b0bd61fea34dc5fb22820a447a883e91eba48422f7c1370d2e180452d9215053e19c433985fb0cfa3fec62341ed809a05420cdc103013204dc0cd9317266a07b40ee8d3b0c121a7c0a741ed826e066c99a93170206026434f829d0cfa1a6c2f7930703da46a234dc67d091604247a08c571dee079a2f7c29d2429066e08185ef0fee02640cd8ffb0c1a0e1c0ca86138fd2191a306c0d108a5066e08180990bde0e1c8a081951f6e066c96f82c506ea19c431f82691d6641bc189820d0c29066e09b8099020617bc0cd85270e6601248a083870d3619f43098f31235108363068d711bf208346c645ef82060264146883b0bde3fec35082c521422d9422946a18bde0a34081819b24a201247fd815108a517be146883b0512066c04c81370d360f947bf81930bde0b14339852721ce13b22f7c099051a20ec09b869b03360b042f792148c2746bc32345ef858219f478e8c570cea039c0f6c52722e9066e081855b220d053e14e867d23524c1c2f74103813204dc33e81030d2e296c2fd814f053a2e1498384970e75053e08186010bf6) (q (ReplayFast.packedGroup 6 0x7547cb8e95260e07c43fdcfb305ed1ec608292a68eaf0d747e44715a23e023c0da46db817202ec32144578ab608e41db842b0486115a36bc37102951a1e1ae91c08b2f334c9bb454385961f8a250c2cb170102362af808d23fd119e2fe809e885b0b34604435f8cc23e12166c029247d0b2e96b81af01cb1b1c23380e4851308941b9420f902e10b20fbc5a70f6103963f186c701ca1a1c49440e581ca07dc14480990d461b1c10786cd239645045238c1f1e6e18ac2fe8c350b4e26c44ff86150fb60b2c16685970e2a2d12166cf370c7220d4112835f25f1083e07281f7051219f4363855725063bac107867d25060d8404c8eeb105a155c98a8f37100e17f488f86a709de2a3c3c68f5d197a4dd4690420f93fa150c79241f7859a0a2404c86c70d9a472c2fe8a47186a169c81a81ef03ee1f3410787d904ea44c44ff42cd85120394941809922820b340de840911dd0b362fe80450ff50a263638289059a128436691cb271a291a250c6c7162e0b3607282cd0ab619ec14486c70d46406c72e83610dae4e2c33d901b23b20d842ad8e5d15c627642508b108daf476435189cb150e2b14250c14106463352166c2cd23da0a243638b05271a28f2166d1ed05121b1c25082cd13b112863638929052e1a1c2d488290c961d743ab87d309421b5a166d38d13850a2636380e50512156c16689fd245619ec3518b4d0c2a150e35d8361109a050461542cd859a0a2614486db0a86337241dc6b10aae205c35d865f0cb623d22a1c6c701ca1a0441a842d0a861a8c3668597130a4a4427e84870bfa44ec912454393b248843258b04885b154421692850cba196c2a18ed9229e06748d382168db70a2448586a3158e1a0641a82671e6d0a2614488b10d024964072922b0d8e03946c986cd0b6a18dc9798b45229e08446d3468185120394458883b0ab61b1c3408a8f0db606c469f846b03163dfc6318647164218fc14b913d18851a0627785090d021a9c37d880291630a2448582cd8cf60b340724289851222c436391cb0d0e1bec40186a70d46364c2fe84fc916338ec144c2890d8e243c4c68dab26a217f44dc904712510a2646280e50aae20ec36389cb0df6200c45886870d4e13bc2d18c6305120a440c58d3e91eb089479e86d306bf414c1af40e58b8203922bec5fd1d69039696b80e50d8e25f2133c1a918ad03963f186c708ce039404c82670aaa145427f857d03aa20d41f0457d84ce0394363883b0aaa026428a84ff232e451c33e91c31e2a06c4687839f0b961f343eb87dd0e9a15f456c89c511ea01f411d89bd042625024e2c9fd13e2271488e89da92a728145228a4d223a287a2becd450afa4242133c6c712a6039413380991e6e17f43158a13147a29945fe4a138752172c4dc8a6311d1099e0728099228e323436389530bfa26e42d3903503ee1f343ec8a13147a07bc13389fe94270ea48da8ff311ea23a44dc88c900fa07bc70045eb853e08947c78d9f27921766013815c86074b7c9d4829f25e9098641a8f37025618e40d8800e81cb039450980e5060617ac13080e50bb20a5c3638df517bd17ae2f58637141b3cdc0f245eb81ca0c0c13080e50bb20a5c89e86c717b517663638b0084c303943638aaa81cb1f8c3638c470d8e039413086cd23960a5c3f0913d0eba30d43e985fd0b960e945da426184c20794824828d229634e43358a750fe24f820f5cc8703d509860f28d97160a28f414b938d227a30045fe82611b41039636386cd159217640f280e52092242c88587d3100e412414691e722961a9c69c84ef0cd629d480a40e5a3ce2ad456780e50bfa17aa2ecc5a7206a1f343ec81e5051a191c54285d9141917ae54f850115690a86358848b180616ec14e869f0cfa0a845b280ab0bd514b62b6852c96cf1b1c5b34df7875212aa5b2c6b116ca2092509c6cf16b928262da8c068b870a5c2e1430394120c3c1818a129bdb38ec18792089bd70e9431a4b178d9a2b224c2c6a30d9a1af42cb8b170c9525d64ba89850746258a2f9d2710be529e628a85550d3e422c8f88ce11f3e0ed40898025003e039c40f8d230afe1b02504ca791411131626290e92696130a3b5c5fb0ed51d5628487548a93153c2a44b598a9e2d626f0c3010fc1374e013919e95cb067c5724dcd9ff23d9a11cc5bb047132ce2478f6a97d3122c5f4437b9fde32ca12ec25d06f53726146917a95cb43c45724daf8d8e34226d5c5010c95365e15883a90b961f5c3b08d969b4f1a8c75586cd1c6605049484da19b420a6431a913d173a0ea42fe8bfc9b430ac46f68b3d0752458a6cfc0590da610ca5e6c6cd1799366e358901a9b2f342415e4b9d87520e945ce4d958752172a6c9c6a30d9a472c5639047186910be21792169b1b3dfc1af83869b0b15349ca4d7f825e1cea19fc2a5215a0cfa6bdc6b51a7135c636384fb933213ec4b54d5b895a45e46f588bc9a9b02f47d04d478cde19a46f04d27a06e2df48818d26879b0f341dd8f589a8b480c7ed9007071e047269ed1d3082d0dbe152835d206e29641b74d27a4620bc2680c3e3005533ae4128ce10916142492a8e770225336e1ae92d0990705044e1464b81fa192c91786a694f30c2453c4c71a4260c2418788f698c7191c36d8c578362085a58bcac906062c5a623c6a3231931163588f12987b19e472c4c2d8132) (ReplayFast.packedGroup 6 0x8344fd8b4b1f3630a2268ca4f14921b14525411d813a04745bf43158d3a26c208ec30b0b820bf404c81ed02f604720f6c5fd237d05ee34f9317053a19f417981ed062a05e40bd90050d750c5651c829d0d3e0bcc17b8687205a4c5c99a867d03ce465c8a381c925d60c5426884390aa605e487e455389c6300a268c1ab096f0a443fb43158cfa157c78a81791eba210a0f6c29d0d3e0bdc09782f30d0e40b498b8099266a19f498384b70a16122c668857d1a8a2d549c2878c823b0c2c04c85fd05fa0c2c816931706ee027431485c1058e46fc08e9329020a069477a852102be17fc09a835d0cca0c542a98d4b03d90c562c381031f52375c75b8e6f1d0e082c18a411da62e0a7408e81d5025a3cdc315867f0af626da08ed31701324cd414e85c103ce465c8a392151382072481b86a10d7a29ac61f807d09a2185408e92570b0e040c21c84151c3d1346313914b1e410c2e04e8629106e0c2a253c9dd0b951226693869d218d0c2e1858629013a2432223c579070d0c2e185809d179e18a42e082fd147a04ac0d781a903620d741b180bf1e6e098431e84730c12470c6f1893f137648143a1430b813a18a49cb409d813a02d4059801f00421a6417e830b053a3f4c1b2844710a204d41b882f4888f008493c836586ca4c5a185c09d0b824ed20fec5fb07d107de36588f8813b02740fb867706c107de17e8699013a1abc28b851b10a219dc2e085fb0bfe111c0fe81f7061641a44a1430b835e3d942d086bb022e3f443a441f79f9613bc1d391bd094e1e9c3d087d30f5a12240fb8a7906162404268890886170c2c8a18950891306bc7b285a10d763c5408b90af0e9107f617e85c10d32027442886af0a2e17ec2ff844709de07f44c081250d161834244897e8d172ab45588ab5206a1ebc268460d930e24c44c682990d16407a2ffc29d14ca3e5c0ea812c888f0bf404e86990bf6111c357851b09de17fc0fb88d511c60e9c2d388548bff1a6435785170a3613bc46a81af074e2ecc6ad444785fa1a64357851711b107f647f830b128d07de46e89030616252a04ec2fd03ee027452286991f2e075414e81fc83ef17ec0fb82fd013a29147cb81d50bfe260c0ed80fb053a1a6433b812d01da07c408286af17a613bc4b08447135117fe17e8a4503ee02747cb81d506ca076c14e86990cee17fc07685fb0d5e07c4277810517a62d8c07d86c912d6111c4de45ff85fa1a6428f86ae86cb0a7434c809903fb312c2ff812c813b181c5238a4503ee0bf434c86af0bf613bc2e0812b024a02740fe89050b82260c49b85f312e637745e888bf256e266a0fec1fd0eae23ea04ec36506c60a3479b809d0e2a281204ecf370c72085c67f9053146a088c04e804d0c191d5e3648ab5159e0e9c8a187d50f5212b48bc8d09256e2b120fececb0d9226e44a0898d206a0a641d3884b0faa23243d492b722f2268a092c6b5024907de52282fd03ee3e5c4d28029053a1a6452d85fb025907de34c82fd149a291c17e86990bf61abc2778a5b22961d5c7b28a8703ee264456441f78b0e07dc54f8acf157607f44a989351a762aaa0fbc96b137226644a081f713452a1e17e8a5b22961b244828991934e24dc4c88bed2292266a53ccb6d121d29d684c8c310f4d299614e828f01734a247d98fb105ea02e409a4a63853a3e5c085810508ea4a22526c5190d5d29165228a4d15fe2532526c6d1148a478a523d2b311be25341858904825b04b494390a9251104b617a82f3025a3d5a345c6890d162f92522c6990b820bf451e829d01320a3c99b8c4b251128f62e081e483a7237c46d88e311aa254c46b41cf8d3219dc0e782f0835706941c381ab06c6074a51cc36502620bc250fc8d7075223621b7c4d519810ae615c869f06dd284e1548e3c8ecb1b246844315862a1d9456f4125854a0d740928b7c9413066c4d34a05848e071466d41d3817e085c8f981d293fb145c7ca49f182261d6a4edc1af14f233aa4e5c66f0ce6427a4e2c3a71541215642a917892a70e945a18e28918b4e4c5b840c58b760312449cb9d253d07de14c81f68d4b279c5d68141166118a62e088c50c52008444946298d4a18a23c6cf5d21f918a65b388c50b82429414e92d705fa27142e088c516ce4b5c85289cb266a079c0e49197206e4cdc17e902d01324c5c14e85550a2a232c729938725e2199417890151f1a0d8c1b2839f0d82172c8e183830f1a1f342358b0d0fba1b1c31489531471272e99a81e703924cdc17e8099262e0a7433e8a97138614544e2c1af2429270e9788a8905e20d8c1b286c08adb15b490749b1868a039c9444985854a463a4bec6b11411115e0ea84571d7110de35984368a5f125c29748ef9a4643041b848c585fa4b5c8528b67013223142fe8099035e07540ed883507c207c2462d0a505fa4b5c5b380990bfa1c72416c69d05fa0a7433e9307068a0bd42f287859b9a191a38ec09903aa076c7cb867d237e0a3441a812b105a191c1f081a926de0d741b1826126ce416c38e8246897707547cb867d22fa142484585551a721e1420884bb1cba01ec794900091631a7c0ea81db053a19f4304882905ee0bcc097813114ae37cc1f081551709213614e801f0166295c8b4439b8d620e6c6b6482d853a1564082835f86be4a22414cf791462191a142c0bf050a4c7a0f8c69f053a)))) (q (q (ReplayFast.packedGroup 6 0x2e604b801f05fa02e408e81af050a2e1208ec0b9012e0bf40108365103a226a05cc0970172206441b830f103502e6300809d812e02744174097817217dc05c809d025a02e451b809681730474301811d05fa025c05c8f9707361ad43de860103b21adc0a78063170a20342dc8509036d0e6e04b82fd023a02e47cb804903b20e6c398411d8172025c04e82fd023a108c4288b7a862b3d847948246823b02640f684d102f502e605c85f7013a047405c812d8bf6108a08ec097262e026405c829d05fa07b418a40b9812e0a7417e811d1f2e041405c8699025a202c21b412d85fa025c08e829d1f2e041405c8699013a026430181af185d04760968603023904b622c812d1d2a0faa096c097023a116422b82fd03b20a7409686611a7211d604c8b7e88af047404b82fd08ad1166306809688af1a6414e8f9703b204b208ec097023a10de04e82fd07c2108e5df89b287c31a642ff430393ee2d1c6118aeb0b6e050473f411d812e0a7417e811d0aa60bf404b811d237e0a7498b913315ca0bdc33082858aaa441a08ec2fd012e04740ea809d06ca30ba08ec099053a027417e921507c230ba04bc097023a02744098605179d047608e80971cd602743018302812f025c211811d05fa10dc5e7806302560a340d881a9050a47cc1308a050ba634843ca44378c02108e08e809d05fa204c1818f950cee21444da899306c216842cf8f650d7628744ce413182622f3a1f0c5191f290f2e88181ff146202bc8bd433da2064a1c19e42a19f0e00ac38591d905410e6e33c866f0cd216c41cd43b99b5e378a1dbc38306150e6e34f8f871afe00aa1afd25522510c2e905917a8607444c4d941fb8d66154463a41f19bde1b5a0a5c69f1425025e852809703e218045e74097812e07ec40581f0812f025c2fb81f0812f052c17e811d13b6045c0fd8de303e206c404b81b10cf2155c301806526890a86154852e829707c40fd811d029606c404b85570c06275c69f414b823a15540f886790362180c03282a11fe60c0c6ec814a860719e435d86b10d6634f20a5c11d03520bf40a58f5721620bc20a5c11d03e20bf477685d323b6052c9f042a1836219e41e381bd188a496c22c41fb8c0207c60f8809d102507c604e89b3023a06bc08e89fd013a230408b8f950cee3d942d09344812f23cc4bd81171bc6025c54c88c6823b37b40f8811d135507c608e92be829f0064013812f11de3212098c09d0c02204a08ec09d0c024a3a085c3b907963e1a04ec5c10216008400b8629013a079c45688351109042e08e830b0b820bf40f881fb029e042c1f181be82173e5c08581050d3a0a7433e914708ea0d141798131035e0a8435a83711a26428a150c69d09c630220a7c1fb03e20474185829d05fa0a847cb81db06064c1c74a8fbf1a460f7c04c814f0d6a2dca0a7c1db1f2e1a740a7430383aa076c1f0809909750a860fd81f1023a0c2c14e85c105fa485434e829d104a492c6708a0f0eaa305423a8f5d05e6270487e41fb83e21a74185809d0c52170417e82a103f64ca47cb81050216298c0ea80fb086e27344dd87b108ae262a0fdc1f10d3a0c2c14e809d0c520bf4181835f1f2e0c540fd902d076e4c1c17a839b0d6a1acc5a7904b12690e6e17e830b053a1a747cb81db07360c521dbc30b06be0bf40ed829d03e23e5c18a902d03f207ec181809d0c52047433e89a502120f847858c89239e10dc9a483b712f60e3443183a50d490ede1db8d21037a108c85c911086bf0c2c14e85c105fa0d7c90a439b8cfa17821afc1f106160a742e082fd1f2e0c540888474860707c408e830b053a0bf499a8099262e0c540fc83e110590a860f8869d023a0c2c14e867d05fa1ac42da909f03f607e41508f971eb60e6c3208f54854307c435882fd061619f414e869d0b6a427c0fc81fb0b820a844978f96854319f435885b50cea0bf478590ff03b60c0c11592f283e30474185809d0b820bf41af84d103e24ca47cb810b01f60a84458869f06160a7404e867d0c52170417e847505e626ec4c584830d6a3e8c68986468907170463b8f130906115e26c897a85430c2c34381f185fa0c2c1af829d0b820a840f8921485430bf4185811d06be134425d811d05420d7c3aa917d19c2122c41282fd0616134434f829d0b82410c5aa84751eba0bcc60a8c9324b643f2150c35f0d3e0474185829d0b820bf415092150cfa2094084848b19c22f4a150c4d103e2076c22b82a089a31a7c14e8099237e28e417b82f3035e4c1c1b185551cfa1b021afc11d013a0c2c33e86290b820bf4268835f26523e5c2ff80fb0cc21a2c78989bb12f6417461988c48d170c2c1af8687823a15647e3435f89a20474343868b013a18a418580fb053a19f417e835f03aa04b433092b51e2634e44e689bb12f6136482e435f86160a742e082fd242a0124147855508ea0d7a345c6b10d0e0474185829d0cfa0bf434581d5025a198c7898d39256a3a545e1468b823a0c2c14e867d0b820bf46cd92148d0f0c2c306c29d05fa0b122bec1c3105115e65eb8a2489a30474185809d0c520bf426881af05fa0c2c14e85c10aa71c7490a44d1853a46fc98b913315ca0bdc33f93010d8602641ae834701f6305499a867d2652155428a83e1238621044e18f8d038a158c347839f26a6340c2e586270f9a1f54408872b09a2) (ReplayFast.packedGroup 6 0xe8e1908d49151e0e840b685c107f6168c2ac8de307460f2c6fb864f13ba17221e5cb9b07961f5c3b082bd0576025c14b8b02879742fc7148bff0c6e2fea1d1c7a70f561f4c3b083d8864305b41d085a30a9a35245478ac315522acc54e8321090e37dc26c87a712161f4c31b8e29159905b61d085a30a9a15646a48a8f02da2b2c4e48ac315522acc54e848707460c843dc8a5103ae477c50586450ba617dc1e582730616177410490cb1e42187a190cd490b4615646f1416d9a920e842d1854d0ab22a3c3148de31a92262c5478d490b460e8431f85590c822e5c4f381170b620af43af872b02da01e424e83208c870e041934641951e18fc1d1897a8c7f168c2a689a11a92168c2ac8de30c7e1eac60e898a8c7f1d8431ec2bd0576025c14b89268c530fec4fb8c2317ee121c07e84ab0f561d8415e82bb012e0a5c58c44a78d6e4e9c170449581fa129a170c2532312441434b8027092a13b40c982e102650e8632285a30a9a15646a48a8f0c064ed416681e50c0e17f4646830b066e30dc23882110152099c1d08bcf064e110c31486c71a122ce455589eb1f022f2a314cbe1166e2aa43b48b5a8c1b150499345e180da337a2dcc5290b0d14e614885388b6f149c8668e308913045c5688d091c6110be0d7939685233f742db81e5045316dc7ee85af04524dac31086031f5a448a114d0370c3a08a41c2864684531ac48a885af0b6e40dc1138229054a4bb47ee8b7d06ba0e1c148819102e6085c6c690dd031610bc24445b7a06e026418b8603275116c604b8fc512d114d629a80971229167e56d929d029e403a23bc0fd240a0aea151c0990546026423b45778aee2a6c04c91dd16a115fe12f812a8aef2e9c2bb857f0c022e822bfc57f0b3e2cbc2d88ec71745167e2bf8ba70b3e2e9c2bb85b1174640d43eb87610fc2049457b42ab844a0a341d09073236e0b3402281c905563db437086d311ea44ba2bfc57f145916c65d386c70bf62e922cfc6cb16a115fe04b830115ed15de3638ba48aa723dc36a88cc8a5f4d4c2d144e589f6422c5fa44d196a62eb45dd8a9d13ce2cc425dc141216d127630185f71ff512460ef81d70055120e04b927288cf24a422ac6c9123d0d4e4df8353127d097e1928099064508b633a8f4101ea3e2a0fccdb11dae3b6c7608df11d3504360688794813f025c54a8bc4812b150c34e809f08aa097c2ae85c1021a0a3c42987a50129043604f810d1a6e11542e0822d03b615742fe8c6707a5043622a85c1021a013416685fd07a5043604f855d0cf64904264409f813e170422a810d0bfa2eba04fc55d013e130c3358d2a813f043c22a85430b821a8c2338483064e07e42fe809e83f319ec08681070966124401180b5016e07e204fc10d0a86025c233810f0d4617042598483064e1274083867b18d200ac33d810f0d460c9c24e83e3230a027a24ec5fd21dd120e0878a0c88cf19ec2a1810d020e12cc248810f08aa1704351863f0c7a120c23344918d6a335c4c24467821e0c9c31e863f096617040fc80230c7a18fc7aa83e308cd07e625981f924f2145487283e683f3041c086867b16ae3e1c0158c0703f24a6c7af834489074ed40f2842d059a28d494d80851bb511568a58483171a097c2e0854308aa3d746c381e688ab19ec6348f5d1fc2025c2ae883300f6361c22a92c91996457443081e50c8e0b0c18b863f0c7a3d54804448384be17047ae866b1b0e456c0f2425f8d6234aa0fec5771c32386a046cdb51b7614ac6c44087838a021c11590d923d5021e0fe8491011a021c0f286072752097c8d8838116fd097e046817304bd10de81a8bd90b9510ce6138b0f03de290a12fc1e5046319f472e41c184be070460841fd811a079433e85591e2a08c433e8154811b180c043c087092207f4046863700c61822046c1fd00c602348cb8049008a3f0c86c8646867f3b5c754820b1b7d06b61768a5506e502360fe8087092202340318609228e07942da936b013210cc5b49318811b021c248855f090607f4031408783fa021c0468063232d021e0fe80630ab2465c024833f00ea06b40d3808704d6085c6b4433f838a41045364087a32e00fc043859f067e232c24e433fa32e013402480870b3e22240d381ad03fa1ffc2bf88650c8d021e2ac8483232e011402481af009a15640fe8a59046247547e184e5027a10dc277808709a24f846708665067e1f8c5e284ba89a313bc8b283fb15d6308c7c48bf689771f8c650844317a9127694c81e4892314e411844839f8e07920fec60103ca465c00e8483016207f2241c099003a096c2fd92b888b33e3c3388058877f0efc03144578cbe0d0a21bc5590b45108e1e19038881b0db403d42af855e0f9a109c8f3042624fa1eac45d087e20121cdd2df1eda07a212fc1c104bd0dce50c90f486cb1b44513414f81320c942fd814e84db4cf41b9826d23ad053e04c814f23be1ad41b6929500f5053e15f8099064a19f40a7428586e6098c8eb422d8aba12420f8c01907a90766116815d2499053e355837e82630fb41f580b126c504b6207840c823b19944e540b98c3a190a04ec0611ab2127204bc097013a01dc03d80ab00e2005c02e90fc813b025c08e80b3013a02e4096829d05fa1a7442690551fa6138c0f8412d853a025c05b80b5016602ac00f82fd1ce2295c579411d8262)) (q (ReplayFast.packedGroup 6 0x33c1e580c101a237fc06a80d91b1e3a4402885951d46028c0788e4b00fe4d5c09d8e7280ff00bc02780690e42404483886f50832341c13b807e8277036474880d51b1e0f2c12587fc81e303c479d40a382da3a9475085951d46033c0c4818d031e39cc7258e9b05ca04ea028c0d11bfe05b41eb80a300a10f5e0608ea1079605b4752845f01a237fc253837b1d3a033c2b984cd07ae392c07891da894f1f143ce848087af05b475280b109b10dee22292bb195105b61bd8e9d015602c405790e71d2202b467f8dff01aa363c06786670ce60f2c7508ce719d205b421e84411d3e0e3c3068e7307ae1ff40b38e2301d630221ebc0cf015e02ac11a82371d16071c026927504550dee05580b1015e02b467f8dff01aa363c06786670ce60f2c75080c119ce33a4222837b1ce633ec3928167046a388c0758049181231dc1c485c122890dee05680af016233fc6ff8ea1088a02ac8738e9101aa363c1e587250497033c33886670ce602bc6738235046e0dec74540cf8af2129c74e83d7015602c406780af21ce3a4406a8d8f04963a8c1e58ea11a161c9437186ed046a08dc3bd879f1d162c9c6b48ea70c16187468e8e9e894f0f5c05580b1019e02bc8738e9101aa363c0b6c3cb02da1c921ecc45d1d3d0f5e0678ea108823a7c2228e9d08960cde6738ce90d75092e06780b119ce33a426b84030bea4132067cea10162339c6748ea5019e16547518403049617d41f6424b8806136c2698f4682db08d411b8e8b009a4662069c3cb02d9033e75283d7019e3a7c1ca83d91bfe034c748825104963a9c745833701122eaa1eccea509563a8422f83cb018233c41e58d0a819f3a8422f83cb09961e6c3cc90710f02324482c80cf1d22034c06b83d91bfd033e750824f04a2092c74d8ea71d16033c6ff84a7083632a4294852b02ca0ce473940cf819e363c75383cb1d4203cc74e8033087e0e2c68e8ae70759132e1e58ea1018211ec220843f1bfe3a740698e9104a2132a1ebc57900a33a84752845f07960304058806907ae392c028818d0f0e1c143cb87c908f610f422284411d3a3a7c79085290ae6136626684cf1cbe3a8a1ebc0691d423a9422f80c1016202bc05580d527ae363c748804f09b209f400a8e7307ae3a6a265c0f31d4d0f5e0778d8f005e3a441e58ea10182342c37286ed20b21e7c26583d689b30f2c75080c10f2e11ec265c709088a3a9c253c0f31d390f2e75083cb1d460fe425543cb8162129c2f180d50795129e0588ce719d2129c26c8e9d0db20e3472f8de50baa132c2f384dd09a6392c28080d91d211406280857981a237fa280cea11d4e0944752805108c203040588ce719d201a4884825d0f8e3a6c318860b188237e411690f889b33a841fa84ab81aa363a253cea107e202c48e284d71d3a0f9c1fa801d00be363a21bc725046a08dc5d58e8a8853135c12943d99a16363a1ebc083010208dc0b290ed1d150f2e6c78ea107ea1b6474e43a1812e0b2c50a4343940a0e1a192ca3b1bf90c36795886081f3486c2f68ab90ade03e2181d2751aa10bfe35b85d31ffa1142170c6b5246a3eaa15fcf1515aa1aea10ac7a9260905ce0b98e5c83fb4c5c18b9103226507e604b8926835b026418e8c4a822b4e9c2d186b7022a0b84186811502a2005c04c8b60822b191408a8607061a4e6a08ac017022a0afc2d1854d151e06a400b81150fd606c410b8f1b0c060c3430383170bfa15646a4862b08e211f40548ff106160c0c21b87cd11ce1f644db857b13fe1a245914115a05a0c3400b85a30a9a15646a48a8f0c8a06b4162811503620e1c7478471001d045616284210bfa180c08a83432752486c23e4115858a0124793860f022a0bc41388b72822b0b14024860f0c0e180c570836d03fa08d45e28115042a07e20fec36d15c20b14024810d228e0f5c79081fc835b168c322902d061a005c2a68559151e0a7c14e860716520bfc1b68ae1035a0134790810d03fb27cc2bc81fd067d0bfe0d492d9070d06b600b85a30c8a199c3398603061a153435b93a718ee0a74303829f15c20db49d98bc5254a412c76f41518b461adc9d3815107e20b8417f4151802e0fc404c830d0b461adc6a493a723be07740f082e107b20544322860f0b9e094c3988325057e0b0414f8429035a2c1c2bc432587e246240138099064a156408a82c4861b2a3c2d18559021a005c6a486450fc60264301830d01ca4d72186c0990c060c5c14e8387242a098450241b38db6433c0d94285853e0a1217fc3f1096905b68388d0a802f19140b682ff002e099c3f1401780ea005c03b93b318a90bfe2538645061a0bfc1e58a8f0b46156408683a10a9a3c6c1ad8958894f168c2ac8d49022d0fee1938e30861b2a3c1d08d4906410bfe1d08a8f1a920c846a483a102da477c35182ff03622f3c38883fa85ff2a3c2d1855902da0e848ef8d4907b2094c2a68f21231200a400e82ff0bc611c432286a3001e129c1c3905c85ff178c2388645021a1a8c2808e1d061a003c253921d070e025c17f44a78c8a078c18580a904ce0c9a186c1b1061a0fee193921c87b3008c8c443cb9a92168c2ac83a107473f444ad416d8b460e84253816c8643174c1e7416d8742168c2a685591a922a3c0b685c107f60c841d1888d13d22f245e0848701fa12ac4f187ab17ba1d84133830d0579) (q (ReplayFast.packedGroup 6 0x1c6c7a587b70dd2141424f81d1005e002c0288ce91a1637fc025839281c3001c075802f0842401c5a440d1a1164bc2025ceeb0235001e00580070aae13041c683ff22e1001e025805102923a840038dff024e0e3402580eb005e002c02d843d08823a7c03b846925b63c841ff86d923d2321c1f385b3060d016e0758ea307f2342c376879f0186002c2c9847b08c211747538e9f00ee10dc0688e90800f03ac751802f00a2496c1c9844d087a3a8474f845d02fe363c06583f901c21e6c3cc90711922015c02d80072142090c20e80f3041905fe2009024824f0e340758ea300a2036c07380e91c9639cc0c2817f1bfe0ffc12a81270e361e7c070818380ce363a070c02f1d4201441c980eb1d46002c2c980cb07f203820bfc38d07fe039c72580e91ce6061406d80eb1d4609540938f4b0dd240946c78d0b02f30fe475040eb805e002c6738ce902f2100c0bf8e9d009612fc1c691e916ea45c40758557189e4eb42d6922282ff3a8420180512052363c0b7845f08ba3a949c48e9e82f3002c028802f0726155c0bc85150a1212fc51441798016014401783930aae33a4883811682df00bc0058593026e4e7481e8804805f00bc0bc8dfe81c310f422683d908f5033e7458bb91d2100be60a8d8f005e033c74e804b02ca002c0b781a7035e39cc0708e4b25e21c8c750811900c210f42208f211d3d04667508d8f07f2137475140e181c206146c780c3009e01a4750817f202e0464093845d099a3a7c1ff89d682ff3a846c7802f01861bbc371909b0102342c74f843d07e20fe41c78ea32076275a08cc185202e058c3c38adf210609241a882c706520dac74d40cf82ca01440e88cfb1d41018668580c319f1002e0058e9d07fe0182005c05104660464752800b1d463a840678e4b00c209bc7a586e9273a101c6c740cf80a2064c81480ce8233305408c414d9c9a0b9a08cc051032e3a84067cd8f023206d201ec03d019d04de028843d088a0e4c6ff400b9d42018400584091d39002e0058c151b1d002e0058051009e032c9ce86e3202e058c08c8701022e06dc0da8ea50306064c0c8819508be392c73981371d360b9c0708adf04fa0d4449b8565029904660b2817902fd0186005805100c23a7408c924f1b1e147c2668ea1273a1b8c80b84dd1c960b9c119ce7302de47820bfccfb1bfd0466751800b219a4414751800b0f950186025800b19ce33a45ba838d07a210f408c8e7300c247a401280db01d6039c725817f0b5a488c5c58695173214720bfc185071a3fec1f583e9223231646058e9f099a02f422d8ea505ce14ac38990031922053420f8329046637e2030c00b00960e345ba80610042007c2fb912480c305fc03041c79bf2259a0bfc00b00962dd42e6804b16ea0e341e88ce719d22e2c2f383eb0d2e0efa030c00b00962dd41c680608233002c0258b7500e603a41c691e900c305fc08c400b9d42002c75181c700c2092c4b04255899a133c1f3846f1d49092e125838d09723a8419d8d8f00163a8c0e382551c9601840288ce70b2a3a94237819722320f9c7a684cd071639cc1738f4b0dd2342c6ff817903690e2e025807302de03a48c8919284970cec6c78ea100163a8c0e382551c96018424f8e9d200e4e743719017045a08dc266824a845b4e74376879f0dd21ed428283d5099a08b219dc1c700a2493a030c05107e60fe474e8d8f0096018212ac1c700163a8c750805104aa0fcc1fc8e9d1b1e12e4260809c84ab002c7518ea1038e095413bcea50b2a258212accb1200e3d4a125c2e7084239ca0e3c00b1d463a840e383ff1d3a401c2038d8f273a1bb43cf823707aa3a7c99c8f210bc610f47538461100908de2ca85871d49071e0058cd107e23a8424f8051080e0ffc6c78e9d200e28bc019939d1e420e4c3728e9f08861dfc0e3400b8806002a0e8d0291b1d002e750800b087a0742116c9d71d3d002e75084bf1d3a002c24f805112c2493c6c78033273a1b8c37290170efe0eac008838b1d3e275c9c4896b099a1374752856b024e392a005c05107ea002c6c741d1897e3a7422281d084574e7421f838b22721b9210cd26f131d078e2c38bed1d4907462088dfe838f0e2c1d5416d8a4e157480941499e46363a09dd3b50859036608e8f4481af031c861808081a7476c72540d188c2117c7538f111d49033e028805c8147111437e407f881e0194028c16d1d4a033c05880ad015e33fc06c8dff1d2201fc71180a30e42014411a823704963a2c739818903a208ac0b380df18c1014605186f3015a02bc0588cff1bfe03546c7802f00a23a840608d430eea020c74e8e9f087a1e3a051c0ad015e02c467f8dff01aa034c6c7407f815a02bc0588cff1bfe03546c7802f019e199c33983cb1d4202ac6738ce901d601240e382c118120e240f481e30b82174c11a8e9d088a350c99f83ac80a314a4028807f1ce603446ff81671c460124067852900a201fc73980d11bfe059c711816d232a0594338866719ce33a48d4407f8af2033c028816504323a6c07a80ad02b60cec745816d1d4a063c750845f018201fc74880d71b1e013c06992dc80ff033c028816501ea02b40ad833b1d16086474d825502da3a940c7823709563a840b68ea508be033c33886670ce603046738ce9009e00bc6f381491d3e11141168e9c80a33a840b68ea508be) (ReplayFast.packedGroup 6 0x1654752819708de44644328d6d038d011e0338d8f1d42032c0088e9f08ca001c711804f00de01448e284dd1d4a392c06880dd031a408c83c90f30bc209241288e9b1d163a441c18e270526361c0dc402f80063a841c680671b1e0f9c2bb846f07f23a8c28f801119c6078a001c0f3071a019c0088ce719d201e402387f9005e0f9c00580030bce177c1e484b1016e02f433a8995060637e2023c07900223ccc003882500f2155c0238b7519d2454203cc59300ce363c75080cb00223a7c0798ea708ca001c711803100f211bc7528cf51d4601fc4b78f2f27b2034203fc0671b1e3a840088e9f01e63a9c23280071c4600c42c98cf51d4601e4237838d0882012c6ff850919c6011c091821880f30e3400383e7024e1b62033c0a3080e001c7118e9d00223a7c750843f00fe3a8c25283f300ce2e44665845280cf3a740088e9f1d4201fc75183f3000e388c01c84a50f1614a421f8fbd26ca222411b8b92808711cc9404013992216e420d401180223a84009804280b7001c71180db01ba034a009c0131d3a019c371939d00b6363a033c011202e135c0688ea480b7014489680108027004400980cf1bfd004e0088409008e01442268093071e33a469583d0802300446ff8143002602047524013802600446ff844f066d004e0088dff008a004a01dd39d1d41004e01d8e9d0a7a11ac0038e23002639cc06f80111bfe3a8c0288ce719d2024c0b28c6d0e0e058c0be805b0e06054c1ce8529028e06140c38e4b1d36330438b405b99ce3c5201dcce708963c549994013802237fc03b800700a200ec752846b0a82067405f801302ca45dc7f880250032009c07a92df01222ec479e821d197a098c10f907280273a8475180111bfe00ec752846b0a8224f474e83f3000e388c2528039033a014403b80bf00b6392c06e8c6d0e0e1c3c39e87831e42358c21e83ab0026019c0b88efc80cf182c1248329044e086c745405b80763a940ce854108d601dc02880ef199e0684152836715e500ee0088dff02e200ec0088dff1d42020475185950ac6001c7118d6b089a113c74e9365094a168c4f6403b802237fc750808100763a8c2ca845f00ee001c711805102ca35ac21e844d1d3a00e425283f300b611ec3cd90230f021ecc11783ab0762141c725838901ca11a46b08f691f0e33f202dcea1002237fc0b280cd21423a42008c07901023a940cb8051031611ac6c78ea300ee001c1ca805b1ce615046b1801102ca286c0ae8ff1003203d4113909101f1016e1ca80c3000e388c0b384e900b6019c74e4079814611a403c8ea3000e388c750801102ca059c73981910142392c06b8ea51f0615040de858c81af031c22f84cf01c1028e0288d58814306449868f2d01de4de42d140819d46001c7118d8f00620f74750406187ee0106252895a80233a8406380071c4600d40758ea300823a741f984a51952028c3798011014101060758ea31d42031c0038e23006a01441c680611d3e110422e808101ae1be41f883f90f3e363c23f804102ea165488c8ea480c30e340758ea31d42001c711803500ce0184752859508be035c67a843d1b1e3c84020840122dd0186033838d00a2016c6ac8d8e80b701dc0038e23006a342c030843d1e42183402d40eb9d4203ac08c80c7000e388c01a840509ae13747528e4b01a2037438990591f5e32a404081011d3a10f424f8041191d04660758ea1018e001c711803500f210144eb8e9f0882117404086ef0df21dec3cf847f0816164c20289d71d3e3a8474e8453083614a42c38ea50aca25ba075cea1000e388c01a8d8f19f63a74075806108823a7c067c0cf0231016e739852900b504661fe89d681d73a846c78cfb1d3a031c1f88067071a471474f8c7b1d4a426c22086f30df2408c3cf847f0b2603441ab87f881a3001c71184cd09ba418c72540cf881213340038e2300ce4e2426e8ea51c9606344348f4b0dd2342c2058d8e80cf0fc40288067019e060a033c3f100a23a94075806701a103ae1f8838f08d2275c0758f210a5214ec08c8ea0824f17dc41283ce823313340038e2300a2117c08c8e4b17c611e40708dff02e2395a08cc3f1000e137408c8f9f00820f42075c3f113ae13342348051089a3a846ff80c708be038472580670231038603480071c46014406e818d20ca092455c40d19b1e033c1f889d7099a001c71180311ce6034421e844d1d4204646ff80c71c96059c0a6808081a33fec79091950bee0f3a067c3f1271205e4751405b800e388c0b380df0dc61b940b19059028e001c711816700a206240c38ea51d3611ac71390eb019d00be629802e809710f422083d1008e37fa005c38d07fe0f9c2378ea501761fe47508d8f19ce33a475183f90aee133c0058e4a805f00bc74e85931d4201fc6c7803d1d3e010e20189d6807b4e7481e83d4805f001c7118e9d1d423a8c1f984a50b2600bc6c7939d045a1bb43cf83d51d3e17f499c402f9d3a3a8475183f3000e388c252840712b5002e2f385df1e7d001e005802f000e3a7401e8e4b01ce3a8409b80d1233a363c02d80431bfd00f6750803d1b1e012c0748e73000e3a746738ce902de4e7423086e31d4e405c2f884cd05cd012e0038e9d01d63a8c028804b07e20fdc9278d8e8097002c6738ce90096162c752404b81c239cc0758ea30016164c02884cf04de))))) (q (q (q (ReplayFast.packedGroup 6 0x19ec07f4035812e1862018c031006904de1d09180824f09c41434123a1162fa208cc65b1a8d03fe35986dc81b30a7417982f50386036493e40f995fa258c02991c881eb0a7c144863b050d03c6254857681d70c6c52d40e38c02038c4d540e99b56260a071cf190d460c8c2fb80e3134e2af446f40e38256080c00140e185220d7409582b881bf0c5c7cb9335010e06940d581050e5e12da02cc35d00b1036e0b681b681b30a7c35a867d067a0ba417792bd1f91035e71786ad1c85034e1d291611bc100e63568860806b00d401c8d74813f17f44db403d8a3200f428a93968097025c165809e808f42ec165403d8d9a1454963402f921e00bc01e8047120d00f68f6890d0c0e23ec02091ed121a19dc2e08557009500be01788ff121e23f48f78047120e035c48480d3120200f4068d099247238a2023c053008100be487804711fa03640174047921e3fb430388fb008e156c33d805323da2434025c5fb00962422017c8fb121e00bc4828053120e035c8f68909121a1a242d38e290f9a03443ec89fd0bb623dc0f788cc80973c5402540d98c0e3fb206bd1ed0bf62432069c041120e47b4486860711f638a43e687d90d12169c28888cd0d9623e47ca8a8d11ed03460fb890e819f0a4416540cb93fe40cc8a140c78c02202a061c099273502de4a386cb1319028e47488d711ba14b4472407f95f626ea02cc2a51849014e33c80530aae0bfc35d405380fe014c2d0859d022a191c2ac860100b2028c193405980fe014c2d0859d022a191c2ac805901470774329405980fe174c02980590ab204342a68601179e486c38184430fc625ea03fc0530b42167408a86470ab204342aa860323be174c30080991e6e0e0c1c2811700b61224051807f1bc64382051c6c709c9014e30191df00b2014c0d781b101321e548a886b323a62fca048c68501c5014e02986470bee180404840538b2601642e9860323be2ea432285f7146209148a886b3082e3fe48368863112e1cdc3fa87410f2249a42228575027e01b406380530e190246301805900c606ca02cc679188a016203fcb9714c2279c03e8b9b1dda2edc54e405980b2180430180a30545016602c86010122202c32380a30b5e4c64301807f2756412477691ab016e148c08a40b7a1f6099c1d191a10ffe0fea02cc0a301224eac3238267187a077433c86b1230a180c30085af234202dc24e8058816f384c26840a38c02180c03f80a31e1e4b9a051c09125ce02862ce81510c8d024e4bd9343118d024624e86451eed01fe2fb86031ff619e47bb807f1e2a005e2d0859d002d01fe301807f03ba17dc1324081a55e36c203fc7bd053e1ac49d585af0e6229cc04086b10b5e4eac39881e1220e15542a6929900fe3c8408a8f7681031ac42ce910680ff425465092de80f319e43a740678d9224a2030d2df0fde03a45a4405d812e2fc202dc09718e2213c48640518b5e01640eb81df055a10c4015404b9216241c2d5890f0c5a1a2402587db0bad012e3e786111c8a156c47f4047805e2412020c6c9120900f630388fa805f1b24487401385fa00f4009802f0e662b5c50886cb142d00f601782fd0082422401e8013005e0034756820b1b8500f600982fd23ae4b7c8d88fd3038a0124074802b007a096c5d4823f015a4e3c043815d0c8a2f9a01ec2fd25be004c017803d1d9a3a5c1648259008e284450b834f182a1ccc6d68e551fce032c76a4047805e0bf496f8041982a393a01ec2fd002600bc01e804700820354727404785fa4b7c1bc8ead0e66081c56b88ce807b00f4103837d00830bf496f8013236200bc5138a1115ae066466686c7220a289201ec2fd25be012400991b1005e3ab41bc803d0082004c01782fd15ae284402e8e4e80830bf40cc9105199900f654a8a2515e2393c84b8ad680270bf4400836d002600ec96f8049005e017458693ba8077096c142402f813e0bf46ab91b4802749cc2a94011832a4e0a005c6070131001e1ff87f88007000c00383ff1d39001e0058ea300060fc40038e2300ce363c01880111d3e12941158ea08017100c001c0671b1e000c74e876700263a9400580031d3a019c6c7802f01a23d2c374803a805f002c0018e9d000e388c7518fbd0081004e00580031d3a019c6c780071c46135c2708ea3098e0182005cea100223a7c0018e9d00ce363c1fa939d007a1b8c37285930ef6004c20d80ff1d49000e0338003099a002c1c68003099a0f9c93087f919ce33a402d802f01e2036409c402f88de3a940338d8f1d42032c753845b0baa001c02780111d3e01bc725818d008e00bc748825104ba407474d82c720be3c342e9804d0735011e0338d8f01963a9c0088e9f00de3a2c6fc825722121f1c318402f9d4e11bc75280671b1e032c2ea804f00223a7c037802f04ba3a6a017c0bb0706341412083150e52163a001c0071c46019c6c7804f00223a7c037805101e63a9c2328ea1019600bc00191c509ba3a9472580d101ba0634389902320f243cc2f090590492094474d8e8b1d220e0c149823504821dd46ff400380063a840338d8f1d460fe413b8ea100ce363c75183f9008e00bc001838d00223a7c0038051032e13844ac81b51f22012a023c02f0006019c6c78ea10196004474f80f31d4e11941c680071c4600c4028843d008e3a8c1fc80570dda1e7c694847b1d22) (ReplayFast.packedGroup 6 0x3ec1628d570ae206bc50440d182d20344357866701f60b143328d57194a181c300802f12ee238c4b280d3135d05a6357866701f60b1401780d11aae3e5405181ef0602000c10191b9070d04f60f7830101f346d400140d181a21abc33380fb058a355c8828f950c0e180407c8a7d150229dc53f813d02d229ea09ec6af0cce0b143328a2b008103e6300860701f61abc3328d57220a3e5407c8a2b194a247c491891b124203c44a9891681f33e5448c86010c0e1abc33380fb058a19846ab91051f2a04f41e7891b01fa180430380d10d5e19fc6ab8f9501f227540d7845481f303f40c289cf01f22bd40d785a709e22be20c2c0fd030a274c0d786c91625061627984850b4e0e9c6188ee505661fca09ec0fd254227544e8813d139e05a61d38a7481a31abc33380fb058a19843328d57220a3e545848b1d150a181c3008afd163605a458280fd01a227649508b0082d328ac652891f12a62c0209eca7f01fa274a064c0c90d8e494c27d91c3032e13ec929813d1f4e470a09ed2531ae213bc80383c326ba13bc80381850a9204f41cf8cdd217e1f5439586c721aa1b1c2778fdb01f61b3c4ab8169035e23220c2c4ef24a640346b84143828603546ac81bc830743649d48ba882ff05fc103922c82ff1c64001417d962a0b2c4af4179812e0db20bad10b121505be01e859682cf15541e2920682bb059c0ae892b0d9625020aec0a30c0e05bc49c85fb12762504364893701e20264017815d126240d497b87d712661d844288de1063624420aec15d127205be0b78601127d05be3668053126d05760ae8167927e1b1c4a0415d805e250436486cb126e24ac4fe85fb122224ec05185a7107e37820a6c09706362182050c0a10b820ac40f240a18b820ac405082fd0bf6214416683ea814319dc2e082b10142155428b8e5d029a05748c28d2d0cd6130c166922882bb15542e0814d0a2e19dc15892410989053628b85fb1966446454740a18cee170415880a1230a05549818559029a023c8a681f10c362caa0a6c5c101e249c41e791df10c5028607885c1014205341e792710562045c0ae8e2d0d5a477c71c8d8107f238da0aec0a1056222d43658d08829b19dc2ab8e5d029a0a646fa815d117626244a3820f131a12ec4c0415d874e18d20a6c93111660e9c0ae40a18562045c33b80f123be028c0a680a1195a155c72e88610e920c6c857938d1bea0a6448840a181e2028c33b836123be0a342e09271079e218c35d816702ba22e445e8bd109de02820b3d27112da18d40698931024a24620a6c677106a170415886b11e2a32b41559271029a057431a893082bb03f40a4414d8c6a22ca0a4c2bd039a08543af40f1829225ac3658943013200bc364896112c64d444b480f1122a053442885fb05fa411c4b2414d92d605344b386b10d92258469c814d12ce4d444b4814912d617ec4b285770d96250c04c802f01e2245414b86b10cee1b244b0918512c6256c1d184850ca903c64b586cb128605344b386b126a225a433b86c912c2461445b8099005e049418d8f9513fa24b442884ef12b60a6407841518e061fb20a6c96b277a05244b1926b0cee02640178ecb12c2053449686b5024a055469c8915116e256c14b8476829b05244b18099005e14d457641498c0249aa0a3c2ff1a75028e7308179014613bc0a486af05fa05bc0ae88e1028e287c46c88d702c600bc2d387390f9a1f543eb87a90ec20adc2518221119e3e549dd414982de05744708147143e23640b1802f0cfe1a5434b869911c6236c46785a7090a170a0a3ce610c0e057447085fb11c6169c0b7814711b6074c0a490a702de05f446b414782ba05bc46b92ab02f9028e0a380fb11d2028c46d814d104a09e20a6c8e9028e058c9ea86c911be1b2c0d788d2814739840ae88e102de235c05188d912ba169c0bc40a3814613347308677028e03ec0b7815d11c2059c47181510b4e3e440a486650ce6181c1bf40a39cc2051c0b788d702c64f540bc815d014623820a3ce6102de05342fd8607028d05360b7815d11c2053450f88d9095a1e9c3e98163005e3f644f2414d829a05bc46b817511b6209446f86cd11ce4a8c2ae817c82eb05d417e8163005e05fc473868522ae1a9a0bfc14d02de235c0bf88df1ffe145c2aa888911ba14bc720841511ca34340be417f82ba238430388d512a605e20bac17f02ea236a0bfc14d104a237c52d849a82eb05340b7816702ea13340ae88e1028e18240a88e3082eb058c01e8e310c0e016a0a6c16302ea016c303816302ea016c0b785fb028f058c02d814705fa235c0ae88e111c6169c4ef88d914b6074c0d7814c82eb462c473816f11ae058c0ba811702fb058c0ae88e1029a05e62fd88e282eb462c473867702c600bc0ae88e1236e423c15e855d0eba3c543e9910b11c905be9dd88e92316239c0b786c911be19dc2ab8e5d11a222bc0fd86bb11ba181c8ec814123be1cfa0b7d3c3035e237a0b6c09722b60c5c99a830c82cf17ec730416382c602649dd41638c0e39820aec0530c020c4a0a9c1ad005d054628b851903a5053605188db0ed6155452f40a391d2028c472904904f1028e2d3843d11d219dc305862d01461b241b088de82931ac435988e50516028a028d3ab00a1051e04b8b94827f1acc17040c58b6a031208cc663023104e685d8a6681ff)) (q (ReplayFast.packedGroup 6 0x13491e82f708de068c16193610b1a06bc193404d809a025c0978f2b00f1016633d8001005601cc00480450d3e122c2fe8bbc808b1a7c245867b23761adc1ef83db1525007e04b902d10c100260538073006e000434f848b0cf600247a0801f016600640ed8ce1009a0124900804526da2dfc02c8161051a28148398e89225502ce0048d3b0cf60024015848b20c201cc872803708ea122c33d800900e61a7c6e7401f80562dac004c6b70d66000404b848b07c60f947ae929b001213248ef88611a322fca004c48b0d6e47e403983d31066122c35b91f900e60f4c00086b31eba19a433d8009134a07549718bf30586023c150400989161adc8fc807307a64a6c00086b31eba002404b82c7099a007c8d680b30ef213748ef878914061d24430893501ba01bc16c818d08c62fcc3c8915d048645b4407901920cd02ce24586690056000434f8097221e13b40978c1500f1007e24586b723f2142471f88251676007c13182691bf9029e03980370c11020e34f867b0b7e394a03cc6b31eba21847ea807a80e700ac5af86b7276e077c01b807900be01ca03cc2ff0d6600041ca843880e7025c430807b03ba190a01bc0010a1a00dc03983c707760f0c03c86b314b617e492e807b05b63e9203cc073006e00ac2e88e5280e701cc951850d091643a401b800100f2007c04186b3014e023c7ae8b86814f0ffc39a408380e631d200fc01f022501e6286903e80e700dc01580010d3e122c33d86b707223d1454940378a1a00ac9318fbd0d6e296c2c48e52805700ac01b850d0a1633840ef804d0092036c1468078806f122c874855d009a28cc7de402b85520a9c14e866d0cf600dc0158073104a461492a407380e619b469581b680f30a9c152829d0cda000434f848b0cf634ac8398e89220101ce3368d3b054a0004695810d00e60e1474481a680e719b469d8d2b021a00041468342806f00dc41a9278806f19b469c4001806e029c154807900021ac46958112806f0124000d14b014e0004338848b03e63c8431080f3014e19c4245800103e63c84310801d14823ef2018c6231ca2189a000c0a705520a9c338867b00e600c46cc82a100020ed46024001814e0a9c000803709ae449a01bc0a7054e0aa403c86b1079a07a2018c48b0aba4db40188180800301cc05382a9054e0a94338848b232a00042ae936d165600c696d82430c4d000605382a7055200ac03c800109de0e341af4001814e000416b8a5b05ca02cc412844716fd00060598073232a029c15382a9005620941528671052a01e424584cd046a127c2cd850d071a0e5461d86210c4e0304108823f048602d430580c10712025c163860f1eca32bc06d82cd06ee170400085c706b60374018802f02ba04a415a8eab0e261d847d78809020205040e589a08003000401b8d831b7e36446e38dc504f6362a01bcda3006e020c7068d9d1ba100de37786f70ef61b7c01b80c51d9e3b4422e841c818b082414140379d261bfc754400180020ebc075878107ea031437980831c05000601b8031000103ae1d7877d0f021dec37980831af234746bb40c580660fd41d787810f061bcc376808300021c7c70740b5854a025c11a82e305a63d84008800306ee32bc22190e105d600c4126827f0ea241640418e110de235ca059c073232a029c15382a900562094152867100f2122c62e850d072a189c1089397012e1b1c7198ac70d9a24dc8fa8c1e81570ad44824073814e0aa415382a5091601cc01580ab033a3174680850b071a1d6c9b68f028157029c15482a50d6234ac0ad40a7814e143428580aa814f02cc053882509163e440db40b3814e02d47de83ff016502d628580b381d602ae50786b11cea394a053c0a70d3e01e43588e530b5e1ac4245867b0275029e3588e530b5e1a7c0978107003e02ac06280a70d3e048a055c67b097a3c52053cfbf26f60bea03cc0790d62122c60185bb0b7a0a7450781db021242cc7a180ab016602d441a8a571ce20b0c41e8fbe80f32094100931716fd007e1ff8019003e009404b80790d3612fc475810b022e0b0c90640799ba61a7c013801f0032009440f846f273201e40d68117092e25f40538cdb236e3bb41e383b680f3125c09782a9004e1a7c94d8fbf00f24d62053cdd300324e640d6814b1996029c8db85f9064d06b616191df014d052e08b814b0032007c01384972732374c4be82a920a20f4c96291df17e5052e00c8025078e07a2053c4970552025c0a58861014d042e33c810b0ba21c2a0d5d085126d069e6a882468337137c7df401180220e1a099c19b1d5e321c09941a59e120b543a241a18ba6013451a81e4826704cc93d419b89163ef473284ec8327174c662413380320074860813283170fe4078418780ca017c0588b6e80fb181c0c3860100fa0c740f28189a3123cda0c3c60100fa0c741664169a36e164203ec607013201f4017413d827a0fdc1f98dd4827b3c141fc8dca81a349541f5407d81461804158807d0d5e19846ab8f9501a2005c0f240d1827a119a03ec07d1aae269c6ab819a80fb1abc332807d0aaa06bc0b482b10cc2181c3008281098901f60b482b10d5e198403e80178cee1aec14680170c8d01f635786610cee3c4c0b482b1035e045c0688d571fe60004461897700fa23c20c2c4350c6505a6005802e81a303440b486af0cce) (q (ReplayFast.packedGroup 6 0x3ec98b8926807b01a40368099137e20dc035803d03aa059c9334069813201fc0ae89bf0cfa45044d086031366021c034855f00de262c78a8487137605b42d48213124e1a343b6832c810f02648a089a1118e021c66880a50126249a052ccd11316121c03f815d028226fc1a986c9065e26ac2b1850f151d024e04c829d062e1a7c0f690f6810f45044d0807f02ba231c0a089bf0cfa265c8258f7d0f861dc450081f9124e0c5c98b902d21a24d247428f130b0d01fe4df807f22be499a03fc06d1366058c043807f131625ec1d4829f137e1b2c4aa8099085e3fcc0499215062e249c2fe89b7034a07bc5348e00810f01fc4c5897b00da26cc1d489bf02c6030c3658955051a191c2fe862b136e012c065892680ff08c42aa939680db26fc029926680d701b4035406f937e19f403f8955272e050c037407f8abe0a347a48f371e2a0c92037c08f0cfa3c4c8af900502ba0d2c39b4069821e01bc4df806901324e92034c8371016157401e806909fe021c991806b051e451c397803080df030c01e80a480db26fc824926680d726cc4df897b137616a49cb806b118e024c3658955013200f4687839f217e11243ea807f0e5637a47ed406b937e04e49d2406983b607540b74045808a1b3c02280db018a0114034806f0d8e229a034c06901b60364022806b00da1ac407582cb019e025c363886f1d56217c99a8317262e441c05a80de81d7011436380db1145037e075804481b30404034804500d601b406c80970d8e217c366889d00a6037c0378eab114e033c43740d981b6011406c8068820301a408087bd01bd040602286c7008a01bc453867d1cb203ae366889c81bf031402240d98596031636388a2816b01ac036855921a209848cb8e7a812b014c33c8b7d045205cc152828d1ea2191c2fb847c80df442c7fa8d6480d301143638886808b0254086810b01b2043404a804510ae014c2fd887d106204049499034808b20e40898045012a1b2c43d404580a6037c04a811b016a031407586cb012a01ac037806910fa041c02240eb81b219dc04a806b00de01a429987bf0f263c542aa86cb10fa3f3443a40c581b2031407580950d9632b443940b580d601bc05a87e50f82048c29885330d96011606c80c501d6025443a804510ed048e06f809502371b2c43c40b581b201bc036811b0c2e02d208dc095023501162aa80448227025492340df8226025406f80d9018a03ac4fa411b8d9621fa089c6cb01b20314075809518ea153408540d9812a0362062c095018a036644186cb1155031604a80c501b1043636588388217491c43d40d9a48e0362083c53107523f8a06fd2471139036643d86cb113903162ac8d0d18ea01bc034806d0d6a1acc81880c51902036464540c59f8240c204ac095035e031206cd243027d031604a80c500fa146c04c80d9005e01f427780de81d7476481840df8cee0d8440a8f63104d036604a80c500fa145c41040c5812a036406288a5012a35943f387e50ee2041c42c80eb01be21b46bd8890820f35943f3874d020301a4036823a818b040442c8095018a2174358806900da441c2aa8106818b040442c810b0d620314423809500d601bc03486bb06c2155444a87271121042e034806d0cf6041e44880df0e9608ea080c0c5108e0254034806d2092224406f876f01d621b441d822502020d8433e845718fe21740ac811b01fa326a080c88b108e01ac0378069112a14c43e1872d02d621742f585a50b5e22841d4844881d7031404a806b00d201b419491cd06620ccc42e8347053619f44338361062e4c5c8688387214208fc6fd40df818a211c04a806b00de01a439587c102d614c442e92b51129036e029809481b3014c45040c5835e025205ac5fb1061025641586c91071024604889b7012a02648694095812a343c048913f136d025604a85ff0cc23cd204ac5ff0cca02444db93170c1239e45c0409187c21a6481f80971eca2184048829d0cfa066c1b787fa812340fc26e811880974cd418b903706ba07f434f80d8808f0a7c1364021816a1a8c35e86a30096011c36380210d9a025461a404780421a8c048804716fd024671d82350d4644f43668b7f052e0a640be8539126d00863518b7f0d8e0b2c05a82350d46008429c86bc8043031427c80210596025c35186cd158e24dc0488c0e80430b2c04b80c5016a08d42e086a3062e4cd40f39197004240dc36384f90d9a38cc06f89371872148475e40c5846a17042508b8101b64cd40f380210189036e05a86a30d7a1b1c2508235170214e404b86a31c761bec3668803126e029c14c84fd227a17f461a40b58d9a1b1c0b280e5012e08d42e086a3113e2dfc05a8c3922161f4c40380db018a03249588c0e81b708d451e40c5862e4cdc0bd40b58d9a1b1c3518b7f113e05940728097046a17040678937016a30d434190350fae1f4c3b08807210a1a9c4828317266e05ec86a40b58d462dfc11a85c10bfa02ce04c81e4814f025c353864d0c9220fa03cc28d0c8e0cac6e4407386c6376a02cc6b50819011669d804522a24aa2026cb9f0bb20d02022c3ff180a28bc30187f1008a4ecc60282c307b62692022c28d145e422c0db403780520724111803080570a34185400989161a7c000802b006e01cc0048cd10a1601141da80590cd21acc887843900f60f7c359869f1f66) (ReplayFast.packedGroup 6 0x1cc15f85610ba600741af8188809b011414686470056180c06385f70046014c33c911f1e2a15840048252808b0a34323802b012a008c0229053011248dc2e98452808b00ac41a8603028e020c1468647018e008c02980730256075c21d8e890ade3ce42cc81b522e63174129402b9e6e1804301825f051a00ac2fb804304d6031c011805302560ce40ca8375066a11647a8847c808709ac8f980b88057031c01586030ba6031c30085f7236a0a341238ccb03be014c04c80e3004620d433c82ff028e414c35d8647089e32dc36d907f0086124486f87e9009a1d1c275812b1e7232bc2ee804505da0b3c1b440458a0613f409e85670865010e30180270311008e3018f750cf21acc7b8802b00863cdc02286790d661ef47ba914b0c0201e40938f7100a602543bb86390a7e149c08b8022808b1ef4035831b005e011401e40439e6e20d40ef81d7093217dc03c8f0d0cf21acc0938f71051a010c2a591f30c3a4a02021c043034601441ba40798d6619e47b88f75005601e41358f3680f301ec35986791ee23dd4015828d0bee191c03c86db0b0a064430e93ae80f30a34029914b1eea1acc33c8f71025601ec3018647005617dc8818f390c02133435d87bd06ee08d404985830a6e01e40548cff018215fc06a85af03420b1c8668117152e0b5c07885dd05da09cc1b4825904fe1d4c8118e99222a03747104093851a014c8a58f750d6619e47b8812b00f6180c3238f390c0217dc249802b106a104c88f857f00a21874805859a80f7180c14686470bee437a035c7bd0c020c8a022c09500a6025c03188030eb2421402240678c0e003a031c7e300c60574363806725ae01ac41a807b025606a41b181b1017e020e2388f3680f701ec79b828d106a06bc1858267147501ee18b828d0012014c2ab8647035e045c68481a902861d2435d8c4d193a46dc307815b1ade326464a89a30412320a035d2d700a6019c035850f001e0792035c0970d8e018c0ae806725ae01ac029869f00f606bc69981e5266a024c2458b5480f7014c03d406b80a601ac03dc31703c901ae02981af00d61ac40f28d39012501ae277807b00d606bc8cd89a301062124454885b10d6223a041c4ef00f6014c0d780a70106014c2c091c301260792053c00f03d61392041c4ef0d3e191c08a860f05e606c465e407b902e2a3c2c081b10c8e32f41c3406b853a014c0f240678d9a1b1c4d686c700d6025c03386c70d4e1a145458a37014e2aea035c0c92092435a033c05326b9018e3f182a525da2df481b835d05221ad4363806b01921a7c96a805300ce018c17d84e517ea03bc33d848b19c248ac965808280d7025c353867f25ae0a945be903706ba0a4403382fb00d64b82033c067220501ae070831700a60a949768b7d206e07940cc828d043a06bc0d89231017e47cc6a9406794b2179479b4063835e361491882fb0bfa440a022c6cd126d0056022801480c301141ac4035808a415a014c06b1a61008e04b90cd0b6e36e41d1832121c5007629280090a4d003e01a80270cfa0e6400e829d004600a41ca800f00f61c2c1cb918f07da02ec0588d250d32026430480530375003e01a8399072e0e5400e8027004600a414e80990cfa025c02f800f17123494385918f0d32437c1f68d4d25be18240ee8f7700c6109c07f8060801f0e54011829d0cfa0b7469286b522ba324c6a6880f001e41ea01ac035231219f43c24035a3460a7433e803513ae0f9c1f5807b017617a42ef8fe8806b00d418c809900ce0f9430480632435019e1f4929b053a19f47a284e30bd24e4201ad1df23460a7433e809710c200d40339189013218241f481dd1831019e8d1829d0cfa17ec81f83eb09ba134c39d40359e8a177c2f48c7d1aba0d140cf84e30269004e03380130132181c01a83090079004e01a8309007a019c01a8305016a253c17e85fb12a2255c30380f103de477c04b91b50f22036400986af0a22377a06cc95112922bbc3ed87cf0f46441c7149099128a156c4a34013806a0c1417e85fb12a207bc303806723be025c8da879101e2199c34b86a9058a25240098ad309ee34e44a640cb86da200401d40c5874a271205ac0350612180401e4035806a07e405a809700a6472a05ac03503f20c4404b8913012e00d40fc82cb124100d63038067016a026401a40c38306475a05ac0d9018a164c05a80c3005d02d606c80cb012e02d43638a8281b30fc40658099012e42d2033d0a500ce00ba062c0c50197025c49440c58d92031205ac30f0169031604b891e80cf02d40618301012e019a061c4830602025c48f807d0602025c17e88510a2e146c48d8919122a180497b8920816b0c040fc40a58d92268a043c6c9133501fe28b807c80df296c286807d063d01b60ed8f0a80d70f0464f406985be2ca202dcfad1dda061201ed397007a00bc03487d70ec2016c035803d0d6a4e7c69c8de280d3014c4d98069221626ea035c0691376014c4d9803d005e481431e405b82ba016c8424069a72e00f48fe895500a61a040f2403d937e4e9401e8a37136d00f603689b300d225ec03f815d137e20dc81a87cd0fae1f743a6803d11e610bc94b88c70d9226ec11e89ab04ea099c323403d80da26cc034897b02c640d401e898b07521f543d485a7137e1a2403f815d0d9226ac95a89a11e6e121c60e862b0c5e)))) (q (q (ReplayFast.packedGroup 6 0x200c3e785c1266a249431b903514dd008607187e30596018c40187cf0b82008451e8c2d266a451c0f39197206a072405f85fd188502fe94180bf0061038e3f182cb00c6200c3e7910a818319ac060408f8dd605d2034c06901e1022e8168145051a218404b86b300461ac435a81af070e344482f808b011e305c8d6815081c3146c03e40df8b3a168408a8f3681bb144c03e40db885636f411c40d99dce3b842958e8081a7108c6164015802a064a066c0150e8d032600a82ae8183005408e40bf802a396205cc01506fd02d600a91a88157005463b40a9802a3cfa053c0151811029600a8204813f00547894095802a3c5a049c01502a9022600a8e5c810f00548c34085802a3492041c0150d7501ee00a867480e70ef4668855b0bfa1f7a034c6a30d9a2b1c0748e3280af154401140338066010602992d6807f224c078403380661f8a01cd16500671b1c16589b48047008c03980330132268c020807b00e600cc01c80f1014a2c2c01f8c1b01a628fa019c01500ae01f42778073013200cc03d80f10a22145c48e802f1302263c14b8693090a2ba44cf92ad00d100e64b880730056015c03e80332542477c01c407b80ae1804041803300ae01cc011807b001e03c49508085157e2a941d28e290faa1ea40438aaf1ee6054c55b408780e6015c019802300f634aa042c08500ae008c092815c810b267404180971d8d020e019805700e6008c03d92a100ae008c01f812500e6003c04b80f10bf630845608b3f1bd62f1a03dc14d208a017a03cc3eb000e4a2a039c60700ad01ae18b8099051a4ecc0f6817a80c3003c0a7404f802a3d22019c033004500d61d380f08067015c03080331cd603c403e851709de049404b804f0c0200bc4ce815d130203dc45e4033806a01cc03580790066308c03589ef17d603f45878297057612543ae83a70fa603c481a809e80f300cc01a807300d62c3c6118a4324ae41249c68c28806b00cc035803480e7013c0358033158501ae027802f00fa0184288898f00fa13bc03588bd123a0a5c254406b80fa018428b898080d318044ce4061810e268a027c0570c0e013a02bc0330079013e04c80238046268a01fc0330c0200d6029925680671b1c4d14015802a19e433e803f03ca36a40e28b24805b260c45f890480530fcc078401580d6191c3078015005a01cc9e7838118bd005600a819700d600a432385fd0cae197c01982fb09ce0be48434033805a01ac33b867d259a4f4a016c02908060ffc0168d4f006601ac68f80290bfa0fc433c867d03ca15f411a865919ed00b603c84cd005201ac1ff8647002a19e433d867d078200d4027802d00661b9c65181e5236e01848d5404f806a01e426683c1005201ac1ff85fd0c8e005433c867b0cfa07948db857d046a013c02b91ab00c20124373406180ee023c0428f2120a2161410b405780d632746538df1193100d603c84cd00520ffc034806b0052208c1f880350f3641c4030805680d301ac35f403580d600a441183f10cf219f40f2823500c2013c01a802907e201ac68d8d551a2d013e01483f100d6013a030c6b908a20f0403586790cfa00b401986e70822328a027cd150cb233b201ac65919de3554679402981e200a401a806b0c8e03cc9d14035805203c4035864718d60fcc0798c64805300a401a8c6e805319e433d8029006a353c1c68cd8806b005403584d7010500a607883f5002a01ac32384291abd005601a801500f6314401484dd18dd00d600a807b005201ac3238823006a022403083f501e6013a030c07300d619dc33e80f108060ffc68f8d671a62353c22f832300d200cc16d8cf71a82063c127820900c1022626e8d5e809f13746a740358cae1974661877301e203cc1fa8cbe802b01ac0498823009e01ec01486b90cf219dc33e865d00e6005468f8d310b46357c6b38cc717060c8c16f845f25c2350467b8545031e093c08181c10412008401a401580e601ac0498823009e02241f8807b0cee19ec33e85210b26025465c8cb519863324193845f0702120465d8797049e005204ac6790cfa46dc8ed4093811200a42018c6e811301ac041c2530c8d01ee08f806b0c8e19e432b86770cba01e43b984b480f301ac32386790cfa0b342388c96805313bc32b865d0052047c276867b0d72168c33b806b173217f433e867900f6191a014c06b00f200a441180cd18b501e635c84ef0b4601ac32386790cee19ec33e8cc300f2329c1e084cd173217f403dc471059a0fba03cc0e70cf619f484740298d7213bc2d186770cf619f40148c7300f6314422f859500f231340738b1f219a045c9468c6507e205941bd8c4880f319dc33d83c1094a133463283ff173100a604480830f3641c483b86b909de168c32b86770cf619f432e807302be133427683c100f200a4073908e80f301ac1fc86470cee19f41918069058e01e464e81f51931022635c84ef0b4619dc33d867d199201cc0af8d35099a0c8c1e0812f0b2232aa041c59508be19e433d848108fe0fc41fc83f3087a303203dcc6f18d619ec63993a70b2a260a03cc6790cf619f40b440738cfa19e433b8137007901ae0ab867d0cf2079202dc75900a31b34055404d83562412022c54f091a3eb4776805b11da2d62015c0130145008e365894a803b014c33c8835004600ac3008603018e02640418045009a) (ReplayFast.packedGroup 6 0x19c002800f00161b240098364800b003c009800b000a288c00293be8017002c000400f8002181c00085fb002a003c8ef8db10042003c00a91df1b62011c0048c52808f1fe4010c04b1dad005604c803b06d9003e000800b0002019c0068015000100160008607000a0144007803b001900160288001001e00141b680158c0e00ea002c001001e2144023909306aa008402d80490a2e00ac6d880a3002a0b04002804318a63b5a00ac0010d5236c400a833f0097010c76d404980021abc34a802b1b623b7402087f91dad003e000903f0a36003a023c0a30002004c2fd91b5000600dc30391de807700042fd800100761ab496f8fd3008e167c0258231009205dc2ac8f6d01da147a025c00100761ab496f8047020a0a7c3548fd30d6a0214053404780020a7c01d86ad25be012435486b50132003c023804b00f602ac07a80891ef612f45a4404b8cde12cc05a404780020a7c35692df00921aa435a85cf046201ec25780b48077000402386ab0d6a0a7c04280010bf6026400783e9231202c401d8646808f00048ef809925be014c0239105009e0164025404f8bde013c190404780a6018c04c800f008e00ac00191df0146393c03482091b6600a40bf40699b4a010476140638132003c06580c280bb17ec000405b8c0e000202cc0010aba155403e81b680970004030802118e900f63b1803c8073013406c80430119008635a88610072008404b83730e6d0026000800900de016456d804b26c2296a02cc05b0bf6016202dc50d07fe3ef202cc50d22aa3ef40258697001204ca025c50d0096174c7de404b80b2048430286970a1a01f4004848b022204240258c79058201ea02cc50d00fa3afc004c00900a7180400040098012003c285903f0001002600481e4809b0134774405180b60262018c03112e9005e02d809900a2005c02980b280a3016c0d7805123be016202dc0e10001016604c83b927aa01f4356803880a301fc000404d9de214ac741404b8d62414402c40458d9626e2021c3f501e101061fb80f08047151c0114017802e000201ec01305a100e60098860806f004c0404033825a0272018c5c10be5008635a817910c10006000803c803b1ad4152807a80031a8c3e88041000200cc00e86b100ba00843638b4113f234e45fc84f50c950006010803900d200c4019801d00ba0084031800110061d6446082bc806701a48f6403180d201040f2401d806217dc02e80330062014400e80d30086018c4018759009a00c402891d1003b00cc02887e30062016c01b804b206e480400e90c8806f1f8c018801d00d2016c0288e250d6600cc02180311dda3eb490080451eb200da02dc05b00d2010c019806310061d6402e804c80b71f8c018801d00b501a65f7803080b700cc3f1804b054a40dc77681c503b101460188bef0062010c02e80c70c0601a2026c6cd0099010e0298030806f01cc24693810d461492018d35d0043008404b854280430084351804300d601c402d866f091e12342a1806310061f3c3ac808f0b9617141cf83a50ca203c40288077006e00c403a806d1e16012415a8a2123c901de028854300c6200c3e7910b25d101462a1806310061f3c035802100ee150c03188030f9e1714328875900d6022c82480508117150c03188030f9e022a047c05b0cd634ac035405b8a86016c035806310061f3c616808f0b960e7c4208b80811f018c40187cf00d6008403b805b80d601c403188030f9e172c1cf83a501e221042e2865100b500de00d8025006e07544f8408b8eb2023a041c75b004501c602186cf16ba01ac03886b50086020c072806310061f3c8858d39019e2f32041c06b00421b3c021808280e31b3c0358043004201c4041cb5d011634aa038c0e50086018c40187cf00d600843678b5d229601dc03886c7167101c601180e500c6200c3dd806b00420024021807115562a8c2b689c680ef00242e08317146e40d4048407181ca3e64031406b8a8601ac351905d00c6200c3e7806b1b2a1b3c0218b5c80d7018c40187590f9e010c885806b00e21b1c60080cf1c0901c6010828d0d464c5c18b84110256400404180df00e101ae010828d00c6200c3d187cf0086170403b9317062e28dc07d84110256400404180df1c121b1c0359035182501de0218063100649241d487cf221625e40218063100601dc078924907521d643e780cf0bfa40d459a9085154d01de03188030eb2010c1f8800f00ee033c92480c5210a2cca03bc0631006010c92483a70f9e442c88d924880e31b348fd40438a86018c40186fb0a86018c40187cf00421a8c05f8c2d00e6010c038910b00ee3a5498b8f1e80ef0ecc8a640718a86018c40187cf221602fc04f92b5017e027c2ab80210d46150c021807100ee026c0718451221a11b48508646813f1a8c02186148137010c3518543013606f430a409b80c6200c3e7809a80ef06fc18b8f1e80e330b4039806310061f3c0388077102e33945f9910b11321b44440931722b63a3a021c09f01ce02fc616802101b617f407486250486114c021864681d308fc9798624813f02fc01086b1013e150c2e086a300d62dfa073c0bf01c70ffc61640bf817e1ac404f8e3a817f150c0318807262a242a010c6c701c61f8c165806310061d6404b802114e2033c52e80bf210a294a05fc0e30fc6008453882cb00c6)) (q (ReplayFast.packedGroup 5 0x2ec1f64019800601b4032805f015e02b400d801903fe04d4944802905e1008e00180970cd61adc43080d500650086365804680070174001802100461b24027402380061b44010c0a3123e00ac4d381ef01f1000e02e802b000e009c00280030042342401786cb010100860028007004e000c08b80211c5601dc039808307d900860028007004e000c08b807700e6008c0158020804734249be834d010200ba001c00700e6477c04980a3000e01cc002802b00c6218403b806f019a03241f580bb0bd201e4001800d006d001e015805b23be00b403a8007004500b6035802c80530a940334007800e010c014818b1b65010e77280431b710106007803b002a01040068ef88083003c01d806300fe3bfc0208dc080ff01f401a807e8017002c6a6408780162cb2000c0a1000102160e780008107002c2c74081801622d203fc00b15b90036005800c80fb002c2b4407ba3ee000203cc00b010d01de428800080eb441400040738a360002038c513000101be354800080db1a64000406b8d2a0002034c00b128d019e005837080c7002c1b64061801606da02cc00b129d0146005894c809f002c4ab404d8016281a025c00b152101260058950808f002c489403980160c7a018c6ad000100b63578000804f145c0004023805600043038022804b000400582a9004a1a640ff82f71ebe2dda011c001004e008c0168db7220a04c2016c001004e008c77780411dc644143fc40278002355c011c00b0002008c0db921b10a201741f64023800218040168ee3004e00c402e855f1ff6413c0118452805b00040138d2f012a2782011c1710045009e02e80010012275c28b904f0c263bc2011c04d0045005e03080048027016400480788023002c05b400f80ce0002005c00100fa1ab4000801100fa004c266800b002e21c2005c013099a002c0158011001e045c02e805b0043061c6be80071c5a010c71740138022004c4bf800101ba009a009c0010c0e00040518011004201f4016851f002e004c3008992805b0004013c00b0022003c03e8511004e1d940164027800201f4005802b001e004408b84ef01ae003c0058011022e00ac02e81871afa010c6298e2c8027004c01a8148801f000402d8027001e4a82013c0010c02004402d83cf0062028c000800b005617ec30091df03ca46fc6d9828d22a50086005802e8023000403e80110a32002402e87f88023000403e802722fe1ab4010807f0021009e0008047010617ec03e86ad0042146403f8009005616e44eb83ed07d602ec013934f0071011e000807d0a3200242fd809901a20086000855d00fa146463a86ad001f00ac90640058002) (q (ReplayFast.packedGroup 4 0x477c007873722b6057446489290692050402b91068007011400180530146002401d800f00321b2c00980150022006c01e4003801200ec007800d00a6005c004800723be2de401a8dbf000a3bec0c580028013017400580090089000e00180408037000c01f4019800601f200bc003079d00560018b048027000c5fc401180062cf2005c05d00920026004800b00a626d2005c6cb00a60164004c009000200bc00580a3244e013c212815d0da2024c4d6400ba06a00bc3eb876100150026008800380b6017400280128003000c010805b001e00bc02986cb0d920164000805080071b2c001805b00a6005c01d80a3058e0034004806900b2057401a803c80071b2c001805300961a44026400385620b1c001400b80560af2003c00f0029000e01c8002800b00c4001c003012e001403b800700e6017400c886107da0fac5c7801b014a002a00dc003012e001403b800700e6017400c886100da0fb401280b88017000c03680050036007403b80bb001602a4178400580ba001200dc003000e030426a86c2800b001c00d80710006014c26e84d3023201ec0018005059a007c01183e8804b0a94011c003017a002c042401b80b6021c42280070a3e008c001806d03fe006c17b8085054a002c1f6401b8006001c28f801b004a0154030401b826a) (ReplayFast.packedGroup 1 0x2d800300ba0124000804e8007017400180450146002401d800f001a1b2c00480070076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34393 : (runProg 6 (evenMask 217) (s34393,get4 s34393 0) p34393).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  intro h12 h64 h76 h80 h82 h84 h94 h99 h104 h116 h118 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u18 := (R u82 Z864 82)
  have u35 := (R u99 Z1765 99)
  have u52 := (R u116 Z2666 116)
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
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have good : Claims4 f s34393 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5059 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u99 Z1848 99),(R Z5785 u127 127),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6963,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨Z269,Z4456,Z269,Z269⟩,⟨(R Z1207 u56 56),Z5322,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2055 u56 56),Z6056,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3019 57),Z7354,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4790 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1396,(R Z5463 u127 127),Z1396,Z1396⟩,⟨Z2256,Z6460,Z2256,Z2256⟩,⟨Z3386,Z7804,Z3386,Z3386⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4860 u12 12) u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u80 Z1638 80),(R Z5637 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2434,Z6740,Z2434,Z2434⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4011 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,(R Z5119 u84 84),Z1054,Z1054⟩,⟨Z1897,Z5823,Z1897,Z1897⟩,⟨(R Z2766 u118 118),Z7064,(R Z2766 u118 118),(R Z2766 u118 118)⟩⟩,⟨⟨(R u7 Z308 7),Z4687,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1270 121),Z5363,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2138,Z6136,Z2138,Z2138⟩,⟨(R Z3069 u127 127),(R Z7592 u104 104),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z505,(R (R Z4807 u12 12) u76 76),Z505,Z505⟩,⟨(R Z1442 u84 84),(R Z5505 u127 127),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2291 u76 76),Z6524,(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3445⟩,⟨⟨(R u71 Z749 71),(R (R Z4881 u12 12) u76 76),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1713,Z5674,Z1713,Z1713⟩,⟨(R u80 Z2493 80),(R Z6824 u104 104),(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4080,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R Z5168 u84 84),Z1105,Z1105⟩,⟨Z1928,(R Z5862 u127 127),Z1928,Z1928⟩,⟨Z2863,Z7159,Z2863,Z2863⟩⟩,⟨⟨Z334,(R (R Z4745 u12 12) u76 76),Z334,Z334⟩,⟨(R u82 Z1322 82),Z5392,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2180,Z6212,Z2180,Z2180⟩,⟨(R u64 Z3221 64),Z7688,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z609,(R (R (R Z4825 u12 12) u76 76) u127 127),Z609,Z609⟩,⟨(R Z1497 u94 94),Z5562,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2336,Z6586,Z2336,Z2336⟩,Z3521⟩,⟨⟨(R u1 Z823 1),(R Z4904 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1751,Z5715,Z1751,Z1751⟩,⟨Z2560,(R Z6851 u104 104),Z2560,Z2560⟩,Z3739⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4313,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u71 Z1161 71),Z5256,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1987 7),Z5992,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2954 121),Z7261,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4762 u12 12) u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1377,Z5429,Z1377,Z1377⟩,⟨(R u99 Z2226 99),Z6292,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3328,Z7742,Z3328,Z3328⟩⟩,⟨⟨Z650,(R (R Z4842 u12 12) u76 76),Z650,Z650⟩,⟨Z1582,Z5609,Z1582,Z1582⟩,⟨Z2396,(R Z6680 u104 104),Z2396,Z2396⟩,Z3570⟩,⟨⟨(R u82 Z910 82),Z4986,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u99 Z1802 99),(R Z5752 u127 127),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨(R u116 Z2643 116),Z6889,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3864,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z976,(R Z5077 u84 84),Z976,Z976⟩,⟨(R u116 Z1858 116),(R Z5795 u127 127),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6976,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z289,Z4524,Z289,Z289⟩,⟨(R u120 Z1217 120),Z5341,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u57 Z2095 57),Z6070,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3029 57),Z7567,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z476,(R (R Z4794 u12 12) u76 76),Z476,Z476⟩,⟨Z1403,(R Z5480 u127 127),Z1403,Z1403⟩,⟨Z2269,(R Z6474 u104 104),Z2269,Z2269⟩,Z3413⟩,⟨⟨(R u7 Z720 7),(R (R Z4864 u12 12) u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5646 u127 127),Z1659,Z1659⟩,⟨Z2449,Z6769,Z2449,Z2449⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4020 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1067,(R Z5127 u84 84),Z1067,Z1067⟩,⟨Z1902,Z5833,Z1902,Z1902⟩,⟨Z2771,Z7119,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z317 7),(R Z4720 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z5371,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6152 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u116 Z3105 116),Z7597,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R Z517 u12 12),(R (R (R Z4812 u12 12) u76 76) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1447,Z5515,Z1447,Z1447⟩,⟨Z2295,Z6546,Z2295,Z2295⟩,Z3454⟩,⟨⟨(R u80 Z794 80),(R (R Z4885 u12 12) u76 76),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1729,Z5680,Z1729,Z1729⟩,⟨(R u57 Z2512 57),Z6833,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4120 u127 127),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1129,(R Z5185 u84 84),Z1129,Z1129⟩,⟨(R (R Z1949 u46 46) u54 54),Z5954,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z7215,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4750 u12 12) u76 76) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1346,(R Z5402 u127 127),Z1346,Z1346⟩,⟨Z2187,Z6222,Z2187,Z2187⟩,⟨(R u64 (R u62 Z3267 62) 64),Z7693,(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z623,(R (R Z4829 u12 12) u76 76),Z623,Z623⟩,⟨Z1554,(R Z5576 u127 127),Z1554,Z1554⟩,⟨Z2346,Z6606,Z2346,Z2346⟩,Z3531⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z4950,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1756,Z5730,Z1756,Z1756⟩,⟨(R (R (R Z2585 u18 18) u54 54) u58 58),Z6859,(R (R (R Z2585 u18 18) u54 54) u58 58),(R (R (R Z2585 u18 18) u54 54) u58 58)⟩,Z3757⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4392,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1169 71),Z5285,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z6008,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u121 Z2958 121),Z7268,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1384,Z5435,Z1384,Z1384⟩,⟨Z2234,Z6412,Z2234,Z2234⟩,⟨Z3355,(R Z7754 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z4847 u12 12) u76 76),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1591,Z5615,Z1591,Z1591⟩,⟨Z2407,Z6692,Z2407,Z2407⟩,Z3589⟩,⟨⟨(R (R u82 Z914 82) u84 84),Z5010,(R (R u82 Z914 82) u84 84),(R (R u82 Z914 82) u84 84)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5760 u127 127),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u116 (R u99 Z2649 99) 116),Z6893,(R u116 (R u99 Z2649 99) 116),(R u116 (R u99 Z2649 99) 116)⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3880,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R Z5089 u84 84),Z1023,Z1023⟩,⟨Z1871,(R Z5806 u127 127),Z1871,Z1871⟩,⟨(R (R Z2740 u54 54) u61 61),Z6993,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z294,Z4583,Z294,Z294⟩,⟨(R u120 Z1228 120),Z5346,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2119 121),Z6092,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z7578,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z486,(R (R Z4799 u12 12) u76 76),Z486,Z486⟩,⟨Z1412,(R Z5487 u127 127),Z1412,Z1412⟩,⟨Z2274,Z6492,Z2274,Z2274⟩,Z3422⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4869 u12 12) u76 76),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1694 65),Z5653,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2453 u127 127),Z6810,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4031 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1074,(R Z5138 u84 84),Z1074,Z1074⟩,⟨Z1914,(R Z5842 u127 127),Z1914,Z1914⟩,⟨(R Z2848 u56 56),Z7133,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4736 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1288,Z5377,Z1288,Z1288⟩,⟨Z2164,Z6184,Z2164,Z2164⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z7607 u104 104),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z538,(R (R Z4816 u12 12) u76 76),Z538,Z538⟩,⟨(R (R Z1471 u30 30) u61 61),Z5530,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6554,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3500⟩,⟨⟨(R u80 Z804 80),(R (R Z4890 u12 12) u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1738,Z5689,Z1738,Z1738⟩,⟨(R u121 Z2541 121),Z6839,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4160 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z5206,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5962,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z2946 57),Z7226,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R (R Z4754 u12 12) u76 76) u84 84),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1363,Z5413,Z1363,Z1363⟩,⟨(R Z2210 u35 35),Z6248,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u64 (R u62 Z3280 62) 64),(R Z7707 u104 104),(R u64 (R u62 Z3280 62) 64),(R u64 (R u62 Z3280 62) 64)⟩⟩,⟨⟨Z631,(R (R Z4833 u12 12) u76 76),Z631,Z631⟩,⟨Z1564,Z5589,Z1564,Z1564⟩,⟨(R u126 Z2382 126),Z6626,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3546⟩,⟨⟨(R u65 Z854 65),Z4957,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1760,(R Z5737 u127 127),Z1760,Z1760⟩,⟨(R u82 Z2596 82),Z6870,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3778⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4420 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1175 71),(R Z5309 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u99 (R u71 Z2022 71) 99),Z6016,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u121 Z2962 121),Z7320,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4779 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1388,Z5441,Z1388,Z1388⟩,⟨Z2243,Z6428,Z2243,Z2243⟩,⟨Z3373,(R Z7760 u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4851 u12 12) u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1603 u127 127),Z5623,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2417,Z6719,Z2417,Z2417⟩,Z3596⟩,⟨⟨Z938,(R Z5035 u127 127),Z938,Z938⟩,⟨Z1818,Z5772,Z1818,Z1818⟩,⟨(R u99 Z2656 99),Z6898,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1047,(R Z5102 u84 84),Z1047,Z1047⟩,⟨Z1888,(R Z5816 u127 127),Z1888,Z1888⟩,⟨Z2757,Z7003,Z2757,Z2757⟩⟩,⟨⟨Z298,Z4660,Z298,Z298⟩,⟨(R u57 Z1242 57),Z5352,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2126 121),Z6118,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),Z7587,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z490 u76 76),(R (R Z4803 u12 12) u76 76),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1424,Z5497,Z1424,Z1424⟩,⟨Z2282,Z6512,Z2282,Z2282⟩,Z3428⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4875 u12 12) u76 76) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5665,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u64 Z2462 64),Z6817,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4047 u12 12) u76 76) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R Z5147 u84 84) u127 127),(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z1922,(R Z5849 u127 127),Z1922,Z1922⟩,⟨(R u120 Z2854 120),Z7148,(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4740 u12 12) u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1312 u18 18) u58 58),Z5383,(R (R Z1312 u18 18) u58 58),(R (R Z1312 u18 18) u58 58)⟩,⟨Z2171,Z6194,Z2171,Z2171⟩,⟨(R u126 Z3205 126),Z7633,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4820 u12 12) u76 76),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨Z1487,(R Z5541 u127 127),Z1487,Z1487⟩,⟨Z2326,Z6568,Z2326,Z2326⟩,Z3506⟩,⟨⟨(R u80 Z808 80),(R (R (R Z4897 u12 12) u76 76) u127 127),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1744,(R Z5704 u127 127),Z1744,Z1744⟩,⟨(R u121 Z2548 121),Z6844,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩⟩,⟨⟨⟨Z164,Z4247,Z164,Z164⟩,⟨(R u7 Z1146 7),Z5223,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5984,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u121 Z2950 121),(R Z7252 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1372,Z5421,Z1372,Z1372⟩,⟨Z2222,Z6272,Z2222,Z2222⟩,⟨Z3322,Z7735,Z3322,Z3322⟩⟩,⟨⟨Z644,(R (R Z4838 u12 12) u76 76),Z644,Z644⟩,⟨Z1578,Z5600,Z1578,Z1578⟩,⟨(R u126 Z2390 126),Z6660,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3564⟩,⟨⟨(R u82 Z899 82),(R Z4965 u127 127),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1764,Z5745,Z1764,Z1764⟩,⟨(R Z2635 u52 52),Z6880,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3784⟩⟩,⟨⟨⟨Z247,Z4439,Z247,Z247⟩,⟨Z1193,Z5316,Z1193,Z1193⟩,⟨Z2048,Z6030,Z2048,Z2048⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7332,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z436,(R (R Z4786 u12 12) u76 76),Z436,Z436⟩,⟨Z1392,Z5447,Z1392,Z1392⟩,⟨Z2248,Z6440,Z2248,Z2248⟩,⟨Z3380,(R Z7771 u104 104),Z3380,Z3380⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4855 u12 12) u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1611,(R Z5631 u127 127),Z1611,Z1611⟩,⟨Z2427,(R Z6726 u104 104),Z2427,Z2427⟩,Z3613⟩,⟨⟨Z958,(R Z5046 u127 127),Z958,Z958⟩,⟨Z1836,(R Z5778 u127 127),Z1836,Z1836⟩,⟨(R u116 Z2694 116),(R Z6912 u104 104),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3859,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5065 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u116 (R u99 Z1852 99) 116),(R Z5788 u127 127),(R u116 (R u99 Z1852 99) 116),(R u116 (R u99 Z1852 99) 116)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6966 u104 104),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨Z270,Z4463,Z270,Z270⟩,⟨(R Z1208 u56 56),Z5325,(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z2083,Z6060,Z2083,Z2083⟩,⟨(R u57 Z3020 57),(R Z7357 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4791 u12 12) u76 76),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1398,Z5471,Z1398,Z1398⟩,⟨Z2259,Z6462,Z2259,Z2259⟩,⟨Z3388,(R Z7808 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z705,(R (R Z4861 u12 12) u76 76),Z705,Z705⟩,⟨(R u80 Z1640 80),Z5641,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2438,Z6756,Z2438,Z2438⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4012 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1056,(R Z5120 u84 84),Z1056,Z1056⟩,⟨Z1898,Z5826,Z1898,Z1898⟩,⟨(R Z2767 u118 118),Z7097,(R Z2767 u118 118),(R Z2767 u118 118)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4691 u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 Z1271 121),Z5364,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2140,Z6138,Z2140,Z2140⟩,⟨Z3071,Z7593,Z3071,Z3071⟩⟩,⟨⟨Z512,(R (R Z4808 u12 12) u76 76),Z512,Z512⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5508 u127 127),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R Z2292 u76 76),Z6532,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3446⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,Z5675,Z1723,Z1723⟩,⟨(R (R Z2501 u104 104) u128 128),Z6825,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4092,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1108 82),(R Z5170 u84 84),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z1931,(R Z5865 u127 127),Z1931,Z1931⟩,⟨(R Z2877 u127 127),(R Z7163 u104 104),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4746 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u82 Z1328 82),Z5395,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2183,(R Z6214 u104 104),Z2183,Z2183⟩,⟨Z3231,Z7689,Z3231,Z3231⟩⟩,⟨⟨Z615,(R (R Z4826 u12 12) u76 76),Z615,Z615⟩,⟨(R Z1498 u94 94),(R Z5565 u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2342,Z6588,Z2342,Z2342⟩,Z3522⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z4920 u84 84) u127 127),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1752,(R Z5716 u127 127),Z1752,Z1752⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6852,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3741⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z4316,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1163 71),Z5258,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),Z5996,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2955 121),Z7264,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1378,(R Z5430 u127 127),Z1378,Z1378⟩,⟨(R u99 Z2230 99),Z6404,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3351,(R Z7743 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z651,(R (R Z4843 u12 12) u76 76),Z651,Z651⟩,⟨Z1584,Z5610,Z1584,Z1584⟩,⟨Z2401,(R Z6686 u104 104),Z2401,Z2401⟩,Z3574⟩,⟨⟨(R (R u82 Z911 82) u84 84),Z4989,(R (R u82 Z911 82) u84 84),(R (R u82 Z911 82) u84 84)⟩,⟨(R u99 Z1805 99),Z5754,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u116 (R u99 Z2645 99) 116),Z6890,(R u116 (R u99 Z2645 99) 116),(R u116 (R u99 Z2645 99) 116)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z978,(R Z5086 u84 84),Z978,Z978⟩,⟨Z1859,Z5796,Z1859,Z1859⟩,⟨Z2719,(R Z6977 u104 104),Z2719,Z2719⟩⟩,⟨⟨Z290,Z4547,Z290,Z290⟩,⟨Z1222,Z5342,Z1222,Z1222⟩,⟨(R u121 Z2112 121),Z6080,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z3030 57),Z7568,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z483,(R (R Z4795 u12 12) u76 76),Z483,Z483⟩,⟨Z1405,Z5481,Z1405,Z1405⟩,⟨Z2270,(R Z6476 u104 104),Z2270,Z2270⟩,Z3415⟩,⟨⟨(R u7 Z722 7),(R (R Z4866 u12 12) u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z5648,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2450 u127 127),Z6771,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3665⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4023 u12 12) u76 76),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z1070,(R Z5128 u84 84),Z1070,Z1070⟩,⟨Z1903,(R Z5834 u127 127),Z1903,Z1903⟩,⟨Z2825,Z7128,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z318 71),(R Z4731 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1279 121),(R Z5372 u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6158,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u116 Z3106 116),Z7599,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4813 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1461,Z5519,Z1461,Z1461⟩,⟨Z2310,Z6548,Z2310,Z2310⟩,Z3456⟩,⟨⟨(R u80 Z798 80),(R (R Z4887 u12 12) u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1734,Z5683,Z1734,Z1734⟩,⟨(R u57 Z2518 57),(R Z6834 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4121 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5188 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1955,Z5956,Z1955,Z1955⟩,⟨(R u57 Z2940 57),Z7217,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z341 7),(R (R (R Z4751 u12 12) u76 76) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1347,Z5406,Z1347,Z1347⟩,⟨Z2188,Z6224,Z2188,Z2188⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7696,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩,⟨⟨Z624,(R (R Z4830 u12 12) u76 76),Z624,Z624⟩,⟨Z1557,Z5582,Z1557,Z1557⟩,⟨Z2347,Z6608,Z2347,Z2347⟩,Z3533⟩,⟨⟨(R u65 Z849 65),(R Z4951 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,(R Z5731 u127 127),Z1757,Z1757⟩,⟨(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),Z6860,(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u18 18) u52 52) u54 54) u58 58)⟩,Z3763⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4408,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1171 71),Z5296,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2018 71),(R Z6010 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2959 121),(R Z7278 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4772 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1385,Z5436,Z1385,Z1385⟩,⟨(R u99 Z2235 99),Z6416,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3357,Z7756,Z3357,Z3357⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4848 u12 12) u76 76) u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1600,(R Z5616 u127 127),Z1600,Z1600⟩,⟨Z2411,Z6700,Z2411,Z2411⟩,Z3591⟩,⟨⟨(R u82 Z915 82),(R Z5011 u127 127),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5766,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u99 Z2651 99),Z6895,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3881,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1032,(R Z5091 u84 84),Z1032,Z1032⟩,⟨Z1876,(R Z5810 u127 127),Z1876,Z1876⟩,⟨(R (R Z2741 u54 54) u61 61),Z6995,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z295,Z4636,Z295,Z295⟩,⟨(R Z1229 u84 84),Z5348,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2121 121),Z6100,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3034 57),Z7580,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z487 u76 76),(R (R Z4800 u12 12) u76 76),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1415 u12 12),Z5488,(R Z1415 u12 12),(R Z1415 u12 12)⟩,⟨Z2276,Z6500,Z2276,Z2276⟩,Z3424⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4870 u12 12) u76 76),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1695 65),Z5656,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2454,Z6812,Z2454,Z2454⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4032 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,(R Z5140 u84 84),Z1075,Z1075⟩,⟨Z1919,Z5845,Z1919,Z1919⟩,⟨(R Z2849 u56 56),Z7137,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4737 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1291,Z5380,Z1291,Z1291⟩,⟨Z2166,Z6188,Z2166,Z2166⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7608,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4817 u12 12) u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5532,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z6556,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3501⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4892 u12 12) u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1739,Z5691,Z1739,Z1739⟩,⟨(R u121 Z2542 121),Z6840,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4172 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5207 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z1973 u104 104) u118 118),Z5964,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z2947 57),Z7232,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4755 u12 12) u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1368,(R Z5414 u127 127),Z1368,Z1368⟩,⟨(R u99 Z2217 99),Z6252,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3317,Z7708,Z3317,Z3317⟩⟩,⟨⟨Z632,(R (R Z4834 u12 12) u76 76),Z632,Z632⟩,⟨Z1566,Z5596,Z1566,Z1566⟩,⟨(R u126 Z2384 126),Z6628,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3547⟩,⟨⟨(R u65 Z856 65),Z4960,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1761,Z5739,Z1761,Z1761⟩,⟨(R u116 (R u82 Z2602 82) 116),(R Z6874 u104 104),(R u116 (R u82 Z2602 82) 116),(R u116 (R u82 Z2602 82) 116)⟩,Z3780⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4427,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1177,(R Z5312 u127 127),Z1177,Z1177⟩,⟨(R u71 Z2023 71),Z6018,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),Z7322,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4782 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1389,(R Z5442 u127 127),Z1389,Z1389⟩,⟨Z2244,(R Z6430 u104 104),Z2244,Z2244⟩,⟨Z3375,(R Z7762 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u80 Z682 80),(R (R Z4852 u12 12) u76 76),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1604 u127 127),(R Z5624 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2423,Z6721,Z2423,Z2423⟩,Z3609⟩,⟨⟨Z940,Z5040,Z940,Z940⟩,⟨Z1829,(R Z5773 u127 127),Z1829,Z1829⟩,⟨(R u99 Z2658 99),Z6900,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3988 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1049,(R Z5107 u84 84),Z1049,Z1049⟩,⟨Z1893,Z5817,Z1893,Z1893⟩,⟨Z2758,(R Z7004 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z304 7),Z4668,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u57 Z1248 57),Z5354,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2128 121),Z6122,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3058 121),Z7588,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z491,(R (R Z4804 u12 12) u76 76),Z491,Z491⟩,⟨Z1427,(R Z5498 u127 127),Z1427,Z1427⟩,⟨Z2285,(R Z6514 u104 104),Z2285,Z2285⟩,Z3430⟩,⟨⟨(R u71 Z745 71),(R (R Z4876 u12 12) u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5670,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u64 Z2471 64),Z6818,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4048 u12 12) u76 76) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),(R Z5151 u84 84),(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z1923,(R Z5852 u127 127),Z1923,Z1923⟩,⟨(R u120 Z2855 120),Z7149,(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4741 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1313 u18 18) u30 30) u58 58),(R Z5389 u127 127),(R (R (R Z1313 u18 18) u30 30) u58 58),(R (R (R Z1313 u18 18) u30 30) u58 58)⟩,⟨Z2173,Z6198,Z2173,Z2173⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z7647 u104 104),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4821 u12 12) u76 76),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1490,Z5544,Z1490,Z1490⟩,⟨Z2330,Z6572,Z2330,Z2330⟩,Z3509⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z4899 u12 12) u76 76),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1746,(R Z5707 u127 127),Z1746,Z1746⟩,⟨(R u121 Z2550 121),Z6845,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3735⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4252 u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1148 7),Z5224,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1977,Z5986,Z1977,Z1977⟩,⟨(R u121 Z2951 121),Z7253,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z387,(R (R (R Z4759 u12 12) u76 76) u84 84),Z387,Z387⟩,⟨Z1373,Z5423,Z1373,Z1373⟩,⟨(R u99 Z2223 99),(R Z6276 u104 104),(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3323,(R Z7736 u104 104),Z3323,Z3323⟩⟩,⟨⟨Z646,(R (R Z4839 u12 12) u76 76),Z646,Z646⟩,⟨Z1579,Z5606,Z1579,Z1579⟩,⟨(R u126 Z2391 126),Z6664,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3566⟩,⟨⟨(R u82 Z907 82),(R Z4978 u127 127),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u99 Z1793 99),(R Z5746 u127 127),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R Z2637 u35 35) u52 52),Z6884,(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,Z3786⟩⟩,⟨⟨⟨Z259,Z4443,Z259,Z259⟩,⟨Z1203,Z5317,Z1203,Z1203⟩,⟨Z2052,Z6032,Z2052,Z2052⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7333,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4787 u12 12) u76 76),Z440,Z440⟩,⟨Z1393,Z5448,Z1393,Z1393⟩,⟨Z2250,Z6448,Z2250,Z2250⟩,⟨Z3382,Z7772,Z3382,Z3382⟩⟩,⟨⟨(R u80 Z691 80),(R (R Z4857 u12 12) u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R u64 Z1615 64),Z5632,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨Z2428,Z6727,Z2428,Z2428⟩,Z3620⟩,⟨⟨Z961,Z5052,Z961,Z961⟩,⟨(R (R Z1839 u35 35) u52 52),Z5781,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6920,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3861,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z969 u67 67),(R (R Z5072 u84 84) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 Z1853 99),Z5790,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u116 Z2706 116),Z6971,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨Z287,Z4464,Z287,Z287⟩,⟨Z1210,(R Z5326 u127 127),Z1210,Z1210⟩,⟨(R u57 Z2086 57),Z6062,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3021 57),Z7359,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z472,(R (R Z4792 u12 12) u76 76),Z472,Z472⟩,⟨Z1399,(R Z5472 u127 127),Z1399,Z1399⟩,⟨(R Z2264 u12 12),Z6464,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3390,(R Z7809 u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4862 u12 12) u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1649 80),(R Z5642 u127 127),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2440,Z6760,Z2440,Z2440⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4016 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1058,(R Z5125 u84 84),Z1058,Z1058⟩,⟨Z1899,(R Z5827 u127 127),Z1899,Z1899⟩,⟨(R Z2769 u118 118),Z7098,(R Z2769 u118 118),(R Z2769 u118 118)⟩⟩,⟨⟨(R u7 Z315 7),Z4715,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),Z5365,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,Z6148,Z2151,Z2151⟩,⟨(R u64 Z3090 64),Z7594,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4809 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5511,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2293 u76 76),Z6536,(R Z2293 u76 76),(R Z2293 u76 76)⟩,Z3447⟩,⟨⟨(R u80 Z787 80),(R (R Z4883 u12 12) u76 76),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1724,Z5678,Z1724,Z1724⟩,⟨Z2507,Z6829,Z2507,Z2507⟩,Z3710⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4108,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z1114 82),(R (R Z5171 u84 84) u127 127),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1937,(R Z5868 u127 127),Z1937,Z1937⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7175,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4747 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1337 u94 94),(R Z5396 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2185,(R Z6216 u104 104),Z2185,Z2185⟩,⟨(R Z3237 u61 61),Z7691,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨Z620,(R (R Z4827 u12 12) u76 76),Z620,Z620⟩,⟨Z1499,(R Z5571 u127 127),Z1499,Z1499⟩,⟨Z2344,Z6592,Z2344,Z2344⟩,Z3524⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R Z4936 u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1753,(R Z5724 u127 127),Z1753,Z1753⟩,⟨(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),Z6857,(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u18 18) u52 52) u54 54) u58 58)⟩,Z3754⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z4319,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R u71 Z1165 71),Z5266,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),Z5998,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2956 121),Z7266,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1379,Z5432,Z1379,Z1379⟩,⟨(R u99 Z2232 99),Z6408,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3352,Z7744,Z3352,Z3352⟩⟩,⟨⟨Z652,(R (R Z4844 u12 12) u76 76),Z652,Z652⟩,⟨Z1585,Z5611,Z1585,Z1585⟩,⟨Z2402,(R Z6688 u104 104),Z2402,Z2402⟩,Z3581⟩,⟨⟨(R (R u82 Z912 82) u84 84),(R Z4990 u127 127),(R (R u82 Z912 82) u84 84),(R (R u82 Z912 82) u84 84)⟩,⟨(R u99 Z1808 99),Z5756,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u116 Z2646 116),Z6891,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z987,(R (R Z5087 u84 84) u127 127),Z987,Z987⟩,⟨(R u116 Z1860 116),Z5800,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2735,Z6984,Z2735,Z2735⟩⟩,⟨⟨Z291,Z4548,Z291,Z291⟩,⟨(R u120 Z1223 120),Z5344,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2115 121),(R Z6082 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3031 57),Z7569,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z484,(R (R Z4797 u12 12) u76 76),Z484,Z484⟩,⟨Z1407,Z5484,Z1407,Z1407⟩,⟨Z2271,Z6480,Z2271,Z2271⟩,Z3417⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4867 u12 12) u76 76) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5649 u127 127),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R Z2451 u127 127),Z6806,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3666⟩⟩,⟨⟨⟨Z35,(R (R Z4024 u12 12) u76 76),Z35,Z35⟩,⟨Z1072,(R Z5129 u84 84),Z1072,Z1072⟩,⟨Z1905,(R Z5837 u127 127),Z1905,Z1905⟩,⟨Z2836,Z7129,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z320 71),(R Z4732 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),Z5373,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6168,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u116 Z3117 116),Z7601,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z519,(R (R Z4814 u12 12) u76 76),Z519,Z519⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5520 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6550 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3458⟩,⟨⟨(R u80 Z799 80),(R (R (R Z4888 u12 12) u76 76) u127 127),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1735,Z5685,Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z6835,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R Z4124 u84 84),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u7 Z1135 7),(R (R Z5189 u84 84) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1957,Z5958,Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z7221,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4752 u12 12) u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1349,Z5410,Z1349,Z1349⟩,⟨Z2189,Z6232,Z2189,Z2189⟩,⟨(R u64 (R u62 Z3276 62) 64),Z7701,(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z625,(R (R Z4831 u12 12) u76 76),Z625,Z625⟩,⟨Z1560,(R Z5583 u127 127),Z1560,Z1560⟩,⟨(R u126 Z2377 126),(R Z6610 u104 104),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3534⟩,⟨⟨(R u65 Z851 65),Z4953,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z5734,Z1758,Z1758⟩,⟨(R u116 Z2589 116),Z6862,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3775⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4415,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1172 71),Z5301,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2019 71),(R Z6012 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2960 121),(R Z7283 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4773 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1386,Z5437,Z1386,Z1386⟩,⟨Z2238,Z6418,Z2238,Z2238⟩,⟨Z3359,Z7758,Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4849 u12 12) u76 76),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R Z1601 u127 127),Z5617,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2413,Z6708,Z2413,Z2413⟩,Z3593⟩,⟨⟨(R (R u82 Z916 82) u84 84),Z5014,(R (R u82 Z916 82) u84 84),(R (R u82 Z916 82) u84 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),(R Z5767 u127 127),(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2652,(R Z6896 u104 104),Z2652,Z2652⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3975 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R Z5096 u84 84),Z1044,Z1044⟩,⟨Z1879,Z5812,Z1879,Z1879⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6996 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z296,Z4643,Z296,Z296⟩,⟨Z1235,Z5350,Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z6106,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),Z7582,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4801 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R Z1419 u12 12),Z5492,(R Z1419 u12 12),(R Z1419 u12 12)⟩,⟨Z2279,Z6502,Z2279,Z2279⟩,Z3425⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4872 u12 12) u76 76),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),Z5659,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2459,(R Z6813 u104 104),Z2459,Z2459⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4036 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1076,(R Z5142 u84 84),Z1076,Z1076⟩,⟨Z1920,(R Z5846 u127 127),Z1920,Z1920⟩,⟨(R Z2850 u56 56),Z7146,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4738 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1310 u18 18) u30 30) u58 58),(R Z5381 u127 127),(R (R (R Z1310 u18 18) u30 30) u58 58),(R (R (R Z1310 u18 18) u30 30) u58 58)⟩,⟨Z2167,Z6190,Z2167,Z2167⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7623 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R (R Z4818 u12 12) u76 76),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1484,Z5537,Z1484,Z1484⟩,⟨Z2323,Z6558,Z2323,Z2323⟩,Z3503⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R (R Z4893 u12 12) u76 76) u127 127),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1740,(R Z5692 u127 127),Z1740,Z1740⟩,⟨(R u121 Z2544 121),Z6842,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3729⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4176 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1143 7),Z5210,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5968,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7244,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z4756 u12 12) u76 76) u84 84),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1369,(R Z5417 u127 127),Z1369,Z1369⟩,⟨Z2219,Z6256,Z2219,Z2219⟩,⟨Z3318,(R Z7723 u104 104),Z3318,Z3318⟩⟩,⟨⟨Z635,(R (R Z4836 u12 12) u76 76),Z635,Z635⟩,⟨Z1574,(R Z5597 u127 127),Z1574,Z1574⟩,⟨(R u126 Z2386 126),(R Z6654 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3550⟩,⟨⟨(R u82 Z895 82),Z4961,(R u82 Z895 82),(R u82 Z895 82)⟩,⟨Z1762,Z5741,Z1762,Z1762⟩,⟨Z2613,(R Z6875 u104 104),Z2613,Z2613⟩,Z3782⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4431,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,Z5314,Z1182,Z1182⟩,⟨Z2031,Z6020,Z2031,Z2031⟩,⟨(R u121 Z2964 121),Z7328,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1390,Z5443,Z1390,Z1390⟩,⟨Z2245,(R Z6432 u104 104),Z2245,Z2245⟩,⟨Z3376,Z7763,Z3376,Z3376⟩⟩,⟨⟨Z683,(R (R Z4853 u12 12) u76 76),Z683,Z683⟩,⟨(R Z1605 u127 127),Z5628,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2425,Z6723,Z2425,Z2425⟩,Z3610⟩,⟨⟨Z942,(R Z5041 u127 127),Z942,Z942⟩,⟨Z1831,Z5775,Z1831,Z1831⟩,⟨(R u99 Z2659 99),Z6909,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3992 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1051,(R Z5111 u84 84),Z1051,Z1051⟩,⟨Z1894,Z5821,Z1894,Z1894⟩,⟨Z2761,Z7012,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z305 7),(R Z4671 u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1265 121),Z5361,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2131,Z6126,Z2131,Z2131⟩,⟨(R u121 Z3059 121),Z7589,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4805 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1433,(R Z5502 u127 127),Z1433,Z1433⟩,⟨Z2289,(R Z6516 u104 104),Z2289,Z2289⟩,Z3441⟩,⟨⟨(R u71 Z746 71),(R (R Z4877 u12 12) u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5671 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2484 80),Z6819,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4052 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R Z5156 u84 84) u127 127),(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z1924,Z5858,Z1924,Z1924⟩,⟨(R u120 Z2857 120),Z7151,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4743 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R Z1314 u18 18) u30 30) u58 58),Z5390,(R (R (R Z1314 u18 18) u30 30) u58 58),(R (R (R Z1314 u18 18) u30 30) u58 58)⟩,⟨Z2175,Z6200,Z2175,Z2175⟩,⟨(R u64 Z3219 64),Z7648,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z599,(R (R Z4822 u12 12) u76 76),Z599,Z599⟩,⟨(R Z1495 u94 94),(R Z5550 u127 127),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2332,Z6580,Z2332,Z2332⟩,Z3517⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z4900 u12 12) u76 76) u127 127),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1749,Z5710,Z1749,Z1749⟩,⟨(R u121 Z2551 121),Z6847,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3737⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z4307,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5234 u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1981 7),Z5988,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2952 121),Z7256,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1374,Z5425,Z1374,Z1374⟩,⟨(R u99 Z2224 99),Z6280,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3324,Z7737,Z3324,Z3324⟩⟩,⟨⟨Z647,(R (R Z4840 u12 12) u76 76),Z647,Z647⟩,⟨Z1580,(R Z5607 u127 127),Z1580,Z1580⟩,⟨(R u126 Z2393 126),Z6672,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3568⟩,⟨⟨(R u82 Z908 82),Z4984,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R u99 Z1796 99),Z5748,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u116 Z2640 116),Z6885,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3801⟩⟩,⟨⟨⟨Z267,Z4447,Z267,Z267⟩,⟨(R Z1205 u56 56),Z5318,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2053 u56 56),Z6052,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7334,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z459,(R (R Z4788 u12 12) u76 76),Z459,Z459⟩,⟨Z1394,(R Z5453 u127 127),Z1394,Z1394⟩,⟨Z2253,Z6452,Z2253,Z2253⟩,⟨Z3384,(R Z7782 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u80 Z693 80),(R (R (R Z4858 u12 12) u76 76) u127 127),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R u64 Z1624 64),Z5634,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2429,Z6738,Z2429,Z2429⟩,Z3632⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5053 u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u99 Z1846 99),(R Z5782 u127 127),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6959,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3862,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z975,(R Z5075 u84 84),Z975,Z975⟩,⟨(R u116 (R u99 Z1854 99) 116),Z5794,(R u116 (R u99 Z1854 99) 116),(R u116 (R u99 Z1854 99) 116)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6974,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z288,(R Z4467 u127 127),Z288,Z288⟩,⟨(R u120 Z1212 120),(R Z5339 u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u57 Z2089 57),Z6068,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3022 57),Z7392,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z473,(R (R Z4793 u12 12) u76 76),Z473,Z473⟩,⟨Z1401,Z5479,Z1401,Z1401⟩,⟨(R Z2268 u12 12),Z6472,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3412⟩,⟨⟨(R u7 Z719 7),(R (R Z4863 u12 12) u76 76),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5645,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R Z2448 u127 127),Z6767,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4019 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,(R (R Z5126 u84 84) u127 127),Z1064,Z1064⟩,⟨Z1900,Z5830,Z1900,Z1900⟩,⟨(R Z2770 u118 118),Z7107,(R Z2770 u118 118),(R Z2770 u118 118)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4719 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),Z5368,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6150 u104 104),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3095 u52 52) u58 58),Z7596,(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4811 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5513,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨(R Z2294 u76 76),Z6538,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3451⟩,⟨⟨(R u80 Z788 80),(R (R Z4884 u12 12) u76 76),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1726,(R Z5679 u127 127),Z1726,Z1726⟩,⟨(R u57 Z2509 57),Z6831,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5177 u84 84) u127 127),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5871 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z7176,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4749 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1341,Z5401,Z1341,Z1341⟩,⟨Z2186,Z6218,Z2186,Z2186⟩,⟨(R u64 (R u62 Z3265 62) 64),(R Z7692 u104 104),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z621,(R (R Z4828 u12 12) u76 76),Z621,Z621⟩,⟨Z1553,Z5575,Z1553,Z1553⟩,⟨Z2345,Z6600,Z2345,Z2345⟩,Z3525⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z4941,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1755,Z5727,Z1755,Z1755⟩,⟨(R (R (R Z2584 u18 18) u52 52) u58 58),(R Z6858 u104 104),(R (R (R Z2584 u18 18) u52 52) u58 58),(R (R (R Z2584 u18 18) u52 52) u58 58)⟩,Z3756⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4363,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),Z5270,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1997 7),Z6000,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2957 121),(R Z7267 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1381,Z5433,Z1381,Z1381⟩,⟨(R u99 Z2233 99),Z6410,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3353,Z7745,Z3353,Z3353⟩⟩,⟨⟨Z657,(R (R Z4845 u12 12) u76 76),Z657,Z657⟩,⟨Z1590,Z5613,Z1590,Z1590⟩,⟨Z2404,Z6690,Z2404,Z2404⟩,Z3585⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5000,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u99 (R Z1813 u67 67) 99),Z5759,(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨(R u116 (R u99 Z2647 99) 116),Z6892,(R u116 (R u99 Z2647 99) 116),(R u116 (R u99 Z2647 99) 116)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z992 u18 18) u52 52),(R Z5088 u84 84),(R (R Z992 u18 18) u52 52),(R (R Z992 u18 18) u52 52)⟩,⟨(R u116 Z1864 116),(R Z5801 u127 127),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2738,(R Z6987 u104 104),Z2738,Z2738⟩⟩,⟨⟨Z293,(R Z4552 u127 127),Z293,Z293⟩,⟨(R u120 Z1224 120),Z5345,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u121 Z2117 121),(R Z6084 u104 104),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3032 57),Z7572,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z485,(R (R (R Z4798 u12 12) u76 76) u127 127),Z485,Z485⟩,⟨Z1409,Z5486,Z1409,Z1409⟩,⟨Z2273,Z6484,Z2273,Z2273⟩,Z3420⟩,⟨⟨(R u7 Z725 7),(R (R Z4868 u12 12) u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1692 65),(R Z5652 u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2452 u127 127),Z6808,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4028 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1073,(R Z5132 u84 84),Z1073,Z1073⟩,⟨Z1911,Z5841,Z1911,Z1911⟩,⟨Z2839,(R Z7132 u104 104),Z2839,Z2839⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1282,Z5374,Z1282,Z1282⟩,⟨Z2163,Z6172,Z2163,Z2163⟩,⟨(R Z3120 u128 128),Z7604,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z535,(R (R Z4815 u12 12) u76 76),Z535,Z535⟩,⟨(R (R Z1470 u30 30) u61 61),Z5523,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6552 u104 104),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3498⟩,⟨⟨(R u80 Z800 80),(R (R Z4889 u12 12) u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1737,(R Z5686 u127 127),Z1737,Z1737⟩,⟨(R u121 Z2538 121),Z6838,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4132 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5192 u84 84) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1959,Z5960,Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z7223,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4753 u12 12) u76 76) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1358,(R Z5411 u127 127),Z1358,Z1358⟩,⟨Z2196,Z6244,Z2196,Z2196⟩,⟨(R u64 (R u62 Z3277 62) 64),Z7706,(R u64 (R u62 Z3277 62) 64),(R u64 (R u62 Z3277 62) 64)⟩⟩,⟨⟨Z628,(R (R Z4832 u12 12) u76 76),Z628,Z628⟩,⟨Z1563,(R Z5586 u127 127),Z1563,Z1563⟩,⟨(R u126 Z2380 126),Z6614,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3545⟩,⟨⟨(R u65 Z853 65),Z4954,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1759,Z5736,Z1759,Z1759⟩,⟨(R u116 (R u82 Z2590 82) 116),(R Z6869 u104 104),(R u116 (R u82 Z2590 82) 116),(R u116 (R u82 Z2590 82) 116)⟩,Z3776⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4419 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5306 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z6014,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u121 Z2961 121),Z7287,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4774 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1387,Z5439,Z1387,Z1387⟩,⟨Z2242,Z6426,Z2242,Z2242⟩,⟨Z3372,(R Z7759 u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4850 u12 12) u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1602 u127 127),Z5621,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2415,Z6713,Z2415,Z2415⟩,Z3595⟩,⟨⟨Z926,Z5034,Z926,Z926⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5770,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨(R u99 Z2655 99),Z6897,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3976 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1046,(R (R Z5101 u84 84) u127 127),Z1046,Z1046⟩,⟨Z1885,(R Z5813 u127 127),Z1885,Z1885⟩,⟨(R Z2745 u61 61),Z6998,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z297,(R Z4648 u127 127),Z297,Z297⟩,⟨(R u57 Z1239 57),(R Z5351 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z6108,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),Z7584,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4802 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1421,(R Z5493 u127 127),Z1421,Z1421⟩,⟨Z2280,Z6510,Z2280,Z2280⟩,Z3427⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4874 u12 12) u76 76),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5661,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R u64 Z2460 64),Z6814,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4044 u12 12) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1079,(R Z5146 u84 84),Z1079,Z1079⟩,⟨Z1921,Z5848,Z1921,Z1921⟩,⟨(R u120 Z2852 120),(R Z7147 u104 104),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4739 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5382,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2169,Z6192,Z2169,Z2169⟩,⟨(R u126 Z3198 126),Z7627,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z4819 u12 12) u76 76),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1485,Z5540,Z1485,Z1485⟩,⟨Z2325,Z6560,Z2325,Z2325⟩,Z3505⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R Z4896 u12 12) u76 76),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1743,Z5696,Z1743,Z1743⟩,⟨(R u121 Z2547 121),(R Z6843 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3732⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4203,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1145 7),(R Z5221 u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1975 u118 118),Z5980,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2949 121),Z7251,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1370,Z5419,Z1370,Z1370⟩,⟨(R u99 Z2220 99),Z6260,(R u99 Z2220 99),(R u99 Z2220 99)⟩,⟨Z3319,Z7733,Z3319,Z3319⟩⟩,⟨⟨Z641,(R (R (R Z4837 u12 12) u76 76) u127 127),Z641,Z641⟩,⟨Z1577,Z5599,Z1577,Z1577⟩,⟨(R u126 Z2388 126),(R Z6656 u104 104),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3563⟩,⟨⟨(R u82 Z897 82),Z4962,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1763,(R Z5742 u127 127),Z1763,Z1763⟩,⟨(R (R Z2634 u35 35) u52 52),Z6878,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,Z3783⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4435,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1183,Z5315,Z1183,Z1183⟩,⟨Z2041,Z6028,Z2041,Z2041⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7329,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4784 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1391,Z5445,Z1391,Z1391⟩,⟨Z2247,Z6434,Z2247,Z2247⟩,⟨Z3378,Z7765,Z3378,Z3378⟩⟩,⟨⟨Z685,(R (R Z4854 u12 12) u76 76),Z685,Z685⟩,⟨Z1606,Z5630,Z1606,Z1606⟩,⟨Z2426,Z6725,Z2426,Z2426⟩,Z3611⟩,⟨⟨Z943,Z5045,Z943,Z943⟩,⟨Z1833,Z5777,Z1833,Z1833⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6911,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z3996 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1053,(R (R Z5114 u84 84) u127 127),Z1053,Z1053⟩,⟨Z1895,(R Z5822 u127 127),Z1895,Z1895⟩,⟨Z2764,Z7024,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z306 7),(R Z4672 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 Z1268 121),(R Z5362 u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2136,Z6130,Z2136,Z2136⟩,⟨(R u121 Z3060 121),Z7591,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z493,(R (R Z4806 u12 12) u76 76),Z493,Z493⟩,⟨(R (R Z1441 u76 76) u84 84),Z5504,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R Z2290 u76 76),Z6518,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3443⟩,⟨⟨(R u71 Z748 71),(R (R Z4879 u12 12) u76 76),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z5673,Z1712,Z1712⟩,⟨(R u80 Z2487 80),Z6821,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3696⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4064,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z1103 82),(R Z5165 u84 84),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1925,(R Z5859 u127 127),Z1925,Z1925⟩,⟨(R u120 Z2858 120),(R Z7158 u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R Z4744 u12 12) u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u82 Z1316 82),Z5391,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2177,Z6202,Z2177,Z2177⟩,⟨(R u64 Z3220 64),Z7654,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z606,(R (R Z4824 u12 12) u76 76),Z606,Z606⟩,⟨(R Z1496 u94 94),Z5561,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2334,(R Z6584 u104 104),Z2334,Z2334⟩,Z3519⟩,⟨⟨Z811,(R (R (R Z4903 u12 12) u76 76) u127 127),Z811,Z811⟩,⟨Z1750,Z5713,Z1750,Z1750⟩,⟨Z2556,Z6848,Z2556,Z2556⟩,Z3738⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z4311 u127 127),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R u71 Z1158 71),Z5245,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1986 7),Z5990,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),Z7259,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5427,Z1375,Z1375⟩,⟨Z2225,Z6284,Z2225,Z2225⟩,⟨Z3326,Z7738,Z3326,Z3326⟩⟩,⟨⟨Z649,(R (R Z4841 u12 12) u76 76),Z649,Z649⟩,⟨Z1581,Z5608,Z1581,Z1581⟩,⟨(R u126 Z2394 126),(R Z6674 u104 104),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3569⟩,⟨⟨(R u82 Z909 82),Z4985,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u99 Z1799 99),(R Z5749 u127 127),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u116 (R u99 Z2642 99) 116),Z6888,(R u116 (R u99 Z2642 99) 116),(R u116 (R u99 Z2642 99) 116)⟩,Z3803⟩⟩,⟨⟨⟨Z268,Z4455,Z268,Z268⟩,⟨(R Z1206 u56 56),Z5321,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2054 u56 56),Z6054,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3018,Z7337,Z3018,Z3018⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4789 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1395,Z5462,Z1395,Z1395⟩,⟨Z2254,Z6456,Z2254,Z2254⟩,⟨Z3385,(R Z7787 u104 104),Z3385,Z3385⟩⟩,⟨⟨Z696,(R (R Z4859 u12 12) u76 76),Z696,Z696⟩,⟨Z1637,Z5636,Z1637,Z1637⟩,⟨Z2432,Z6739,Z2432,Z2432⟩,Z3633⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z5056 u127 127),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u116 (R u99 Z1847 99) 116),Z5784,(R u116 (R u99 Z1847 99) 116),(R u116 (R u99 Z1847 99) 116)⟩,⟨(R u116 Z2700 116),Z6961,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34393 ok34393)
