import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s21274 : Store4 := (node (node (node (node (node (node (lf 1161964990027153412) (lf 139646433132596) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1499191) (lf 6494001586253917896712) (lf 1499191) (lf 1499191)) (lf 131407277777063) (lf 1138728)) (node (node (lf 14161191059) (lf 981896874993221690) (lf 14161191059) (lf 14161191059)) (node (lf 14161600707) (lf 7453205263087864905748) (lf 14161600707) (lf 14161600707)) (lf 2023603) (lf 864776894657544220)) (node (node (lf 88521223348365) (lf 14630469704) (lf 88521223348365) (lf 88521223348365)) (node (lf 8707854109071898132676) (lf 828759099465662500) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 3260675) (lf 1026920777309929512)) (node (node (lf 1035927981061849222) (lf 9371981942711529554020) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 6510321749) (lf 3490125) (lf 1144008871808499756))) (node (node (node (lf 1409392645) (lf 139646433427508) (lf 1409392645) (lf 1409392645)) (node (lf 32439015923739) (lf 891813890416492552) (lf 32439015923739) (lf 32439015923739)) (lf 57731139051561) (lf 1026920779927552054)) (node (node (lf 152835740327954) (lf 786490) (lf 152835740327954) (lf 152835740327954)) (node (lf 1026932878448541828) (lf 828753600967917590) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17114783975) (lf 9371810766343270563868)) (node (node (lf 12819095703) (lf 8412697194487219961932) (lf 12819095703) (lf 12819095703)) (node (lf 1712209) (lf 7674755355251759988778) (lf 1712209) (lf 1712209)) (lf 3277083) (lf 6443139112)) (node (node (lf 163831125205026) (lf 1103509463061299236) (lf 163831125205026) (lf 163831125205026)) (lf 140202699612367) (lf 3539297) (lf 100061195714612))) (node (node (node (lf 9195012228) (lf 112162400469046) (lf 9195012228) (lf 9195012228)) (node (lf 140200551833759) (lf 5682272791614206427148) (lf 140200551833759) (lf 140200551833759)) (lf 7315497005) (lf 85765799608348)) (node (node (lf 10805747849) (lf 112163071557696) (lf 10805747849) (lf 10805747849)) (node (lf 57729796874249) (lf 7453340374375221149722) (lf 57729796874249) (lf 57729796874249)) (lf 1711434936395595868) (lf 1144000075715477532)) (node (node (lf 3422871587) (lf 119854821228628) (lf 3422871587) (lf 3422871587)) (node (lf 102762974726246480931749908) (lf 936857586492899398) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3326251) (lf 1144040757645852712)) (node (node (lf 95119232770189) (lf 828739306377019400) (lf 95119232770189) (lf 95119232770189)) (lf 1892579) (lf 3449251) (lf 8053538868))) (node (node (node (lf 1695903) (lf 125356540198966) (lf 1695903) (lf 1695903)) (node (lf 106115288670369) (lf 828755799320117260) (lf 106115288670369) (lf 106115288670369)) (lf 974947) (lf 918820090991247388)) (node (node (lf 120407060603027) (lf 1026926276210622528) (lf 120407060603027) (lf 120407060603027)) (node (lf 59928820162635) (lf 909828290536620064) (lf 59928820162635) (lf 59928820162635)) (lf 14093884496544902398014) (lf 819749693805658152)) (node (node (lf 55528894341157) (lf 14630518874) (lf 55528894341157) (lf 55528894341157)) (lf 104576584825608357357895706) (lf 3506491) (lf 9371765739143089799212)) (node (node (lf 12886352044) (lf 6051252706886319079432) (lf 12886352044) (lf 12886352044)) (lf 107598678076773038304034852) (lf 3441023) (lf 8053653556)))) (node (node (node (node (lf 1335429) (lf 1144034160575987764) (lf 1335429) (lf 1335429)) (node (lf 105015777091763) (lf 8560036922513145774088) (lf 105015777091763) (lf 105015777091763)) (lf 131407143297191) (lf 100064886702132)) (node (node (lf 14161240211) (lf 119852807913530) (lf 14161240211) (lf 14161240211)) (node (lf 8338874188302428700867) (lf 855785094202769428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1108019663920054450) (lf 85768349892636)) (node (node (lf 8117288054694580748428) (lf 15301640264) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8707854107422429315212) (lf 1044936279626416164) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3514795) (lf 119852807700520)) (node (node (lf 57727112241189) (lf 139653412798566) (lf 57727112241189) (lf 57727112241189)) (lf 6241820701) (lf 3490133) (lf 11543511084))) (node (node (node (lf 13221568645) (lf 1026920777309962294) (lf 13221568645) (lf 13221568645)) (node (lf 11585104749883086422042) (lf 7453340364479616499720) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 1908966) (lf 1105992)) (node (node (lf 1302679) (lf 125352379449402) (lf 1302679) (lf 1302679)) (node (lf 13893165251) (lf 6125039693076896153626) (lf 13893165251) (lf 13893165251)) (lf 16577781943) (lf 10469572636)) (node (node (lf 4362346525) (lf 112158239883340) (lf 4362346525) (lf 4362346525)) (node (lf 14027440332) (lf 7305793455477668479024) (lf 14027440332) (lf 14027440332)) (lf 3490077) (lf 119853210615848)) (node (node (lf 26941055131685) (lf 134704134553680) (lf 26941055131685) (lf 26941055131685)) (lf 1144036915530023070) (lf 3506533) (lf 1035927976698888244))) (node (node (node (lf 1663115) (lf 1035927976699134006) (lf 1663115) (lf 1663115)) (node (lf 139650796011678) (lf 6272586616372495335436) (lf 139650796011678) (lf 139650796011678)) (lf 1941677) (lf 981870486713860124)) (node (node (lf 1220745) (lf 1026926274868314176) (lf 1220745) (lf 1220745)) (node (lf 181425458995266) (lf 6272631663363885400096) (lf 181425458995266) (lf 181425458995266)) (lf 2105533) (lf 1026906483659112476)) (node (node (lf 15235063971) (lf 786516) (lf 15235063971) (lf 15235063971)) (node (lf 1826967) (lf 7674755366246876266558) (lf 1826967) (lf 1826967)) (lf 3391797) (lf 94563637559340)) (node (node (lf 130304007577741) (lf 5903624711100845686792) (lf 130304007577741) (lf 130304007577741)) (lf 1859747) (lf 3187075) (lf 105558753935412))) (node (node (node (lf 401421) (lf 12214796342) (lf 401421) (lf 401421)) (node (lf 9445602264933595545776) (lf 936849886958714892) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1007699) (lf 1026906483658752028)) (node (node (lf 981870491076804746) (lf 1144019866925072448) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 100344827939107644646129676) (lf 7305793446681575456800) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 140204310388927) (lf 94566053412904)) (node (node (lf 94569074278532) (lf 14630715482) (lf 94569074278532) (lf 94569074278532)) (lf 122610245066955) (lf 3408193) (lf 11543199788)) (node (node (lf 1466419) (lf 828750301493461000) (lf 1466419) (lf 1466419)) (lf 128108474179749) (lf 774704907143184412) (lf 112156629106740)))) (node (node (node (node (lf 1597575) (lf 8053850164) (lf 1597575) (lf 1597575)) (node (lf 9076653869361651925158) (lf 828759097586614280) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076870067985174806694) (lf 125353654517812)) (node (node (lf 29139004465157) (lf 8053751866) (lf 29139004465157) (lf 29139004465157)) (node (lf 55530505183301) (lf 7453340371076686266388) (lf 55530505183301) (lf 55530505183301)) (lf 958517) (lf 7527136358968959959068)) (node (node (lf 8117414157133615890572) (lf 17046683720) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 14966989007) (lf 8560081975002093977638) (lf 14966989007) (lf 14966989007)) (lf 3227913) (lf 12885426216)) (node (node (lf 26940786647049) (lf 1103509461450686476) (lf 26940786647049) (lf 26940786647049)) (lf 14832738461) (lf 3440987) (lf 9371972904725949218860))) (node (node (node (lf 11074183301) (lf 8412580088802280210486) (lf 11074183301) (lf 11074183301)) (node (lf 1564735) (lf 7674737322161552801800) (lf 1564735) (lf 1564735)) (lf 130857723248842) (lf 1026932874555457612)) (node (node (lf 10134659209) (lf 17046683706) (lf 10134659209) (lf 10134659209)) (node (lf 57729259987013) (lf 7453205266386399789082) (lf 57729259987013) (lf 57729259987013)) (lf 206716307161204) (lf 112160655638556)) (node (node (lf 106113677910173) (lf 126457528238156) (lf 106113677910173) (lf 106113677910173)) (node (lf 6107603027) (lf 909831590682116158) (lf 6107603027) (lf 6107603027)) (lf 3211559) (lf 786472)) (node (node (lf 59926403964965) (lf 1103496271069052996) (lf 59926403964965) (lf 59926403964965)) (lf 1585320401457348640) (lf 3482023) (lf 105557411708980))) (node (node (node (lf 112710479093893) (lf 8412697182392592056374) (lf 112710479093893) (lf 112710479093893)) (node (lf 175926223028256) (lf 7453178237092054122508) (lf 175926223028256) (lf 175926223028256)) (lf 1957999) (lf 1144000075715117084)) (node (node (lf 1515681) (lf 981890278326222912) (lf 1515681) (lf 1515681)) (node (lf 13758980291) (lf 7305658338692754096160) (lf 13758980291) (lf 13758980291)) (lf 1941725) (lf 1144000075715575836)) (node (node (lf 12013887651) (lf 15301640276) (lf 12013887651) (lf 12013887651)) (node (lf 14967005335) (lf 8560289157077627813956) (lf 14967005335) (lf 14967005335)) (lf 3522869) (lf 11543150636)) (node (node (lf 8707655931444491223180) (lf 7674512142180183867400) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 59930162520133) (lf 3416479) (lf 12885426228))) (node (node (node (lf 663561) (lf 981890277923356730) (lf 663561) (lf 663561)) (node (lf 9445602263833815416992) (lf 7453160227091591118868) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 679987) (lf 819740897981153308)) (node (node (lf 18143888236557) (lf 1026932871938015304) (lf 18143888236557) (lf 18143888236557)) (node (lf 121509793849541) (lf 7674755349754201849888) (lf 121509793849541) (lf 121509793849541)) (lf 1153061708849987774) (lf 5637570600)) (node (node (lf 125355869642884) (lf 125352379449440) (lf 125355869642884) (lf 125355869642884)) (lf 999920078253801626) (lf 3547567) (lf 105564659515436)) (node (node (lf 12282388643) (lf 7674566185375712411656) (lf 12282388643) (lf 12282388643)) (lf 9003074083391570215076) (lf 85771235786780) (lf 112158239719476)))) (node (node (node (node (lf 1597587) (lf 1144039658134208564) (lf 1597587) (lf 1597587)) (node (lf 9076653868811560468630) (lf 7674638242969750470664) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 66527500755017) (lf 918834388870463542)) (node (node (lf 10537312403) (lf 14630469690) (lf 10537312403) (lf 10537312403)) (node (lf 125907840311429) (lf 7453205264187376533526) (lf 125907840311429) (lf 125907840311429)) (lf 8121147495) (lf 8412580074508629049372)) (node (node (lf 14966595743) (lf 13690896460) (lf 14966595743) (lf 14966595743)) (node (lf 16040714443) (lf 936849888703545382) (lf 16040714443) (lf 16040714443)) (lf 3277079) (lf 112156629106728)) (node (node (lf 10920940892388331929636) (lf 855771897982861344) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 192420978090074) (lf 3408225) (lf 100059450884148))) (node (node (node (lf 1237127) (lf 100063611781174) (lf 1237127) (lf 1237127)) (node (lf 69823216705591) (lf 8560289124092278980616) (lf 69823216705591) (lf 69823216705591)) (lf 130857051963562) (lf 15436177510)) (node (node (lf 12416458903) (lf 105561169920064) (lf 12416458903) (lf 12416458903)) (node (lf 57729259986953) (lf 6494019610548032061466) (lf 57729259986953) (lf 57729259986953)) (lf 1007675) (lf 85768350105628)) (node (node (lf 2617548835) (lf 1144026463994839116) (lf 2617548835) (lf 2617548835)) (node (lf 14698569923) (lf 999906881764573252) (lf 14698569923) (lf 14698569923)) (lf 3457321) (lf 15301640232)) (node (node (lf 11068262641749675245580) (lf 1103509466953613406) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 15504023779) (lf 3252619) (lf 6442926132))) (node (node (node (lf 918828891447050372) (lf 12214599734) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 106115691323553) (lf 7453205258689818394636) (lf 106115691323553) (lf 106115691323553)) (lf 17114718415) (lf 819740897712701468)) (node (node (lf 50031738724379) (lf 12885688384) (lf 50031738724379) (lf 50031738724379)) (node (lf 14698504387) (lf 7453277327278972731424) (lf 14698504387) (lf 14698504387)) (lf 2089087) (lf 9371981903129110954012)) (node (node (lf 29139809902627) (lf 17046683732) (lf 29139809902627) (lf 29139809902627)) (lf 52232909840411) (lf 3522871) (lf 8043600165833586163756)) (node (node (lf 1450033) (lf 7231799291609604079624) (lf 1450033) (lf 1450033)) (lf 59930162274341) (lf 3539325) (lf 119852807815220))) (node (node (node (lf 1543675923) (lf 105561169854522) (lf 1543675923) (lf 1543675923)) (node (lf 13624713411) (lf 7010456383720266088468) (lf 13624713411) (lf 13624713411)) (lf 2007251) (lf 8412535038512355262492)) (node (node (lf 10478164982626875817996) (lf 6443139144) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 121510062301325) (lf 8560036937906308562980) (lf 121510062301325) (lf 121510062301325)) (lf 17249059008) (lf 8053489704)) (node (node (lf 1324114368224616482) (lf 983136) (lf 1324114368224616482) (lf 1324114368224616482)) (lf 6510321755) (lf 3195211) (lf 981879282807242796)) (node (node (lf 1387172460461703204) (lf 6493992579054663139336) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 131407277777123) (lf 100064886702120) (lf 125351037141044))))) (node (node (node (node (node (lf 1106053) (lf 119853210615860) (lf 1106053) (lf 1106053)) (node (lf 34638307581975) (lf 828753600028393480) (lf 34638307581975) (lf 34638307581975)) (lf 135805324288199) (lf 819749699509993516)) (node (node (lf 10403111059) (lf 112156629106746) (lf 10403111059) (lf 10403111059)) (node (lf 15235342531) (lf 7674566191972782178324) (lf 15235342531) (lf 15235342531)) (lf 1859795) (lf 918820090991296540)) (node (node (lf 121506840682637) (lf 125351037239368) (lf 121506840682637) (lf 121506840682637)) (node (lf 8117504253868195217548) (lf 8560081973902582349860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 3318163) (lf 1035927976698888232)) (node (node (lf 126456052375686) (lf 15301804132) (lf 126456052375686) (lf 126456052375686)) (lf 6510321741) (lf 3391829) (lf 981879283209945132))) (node (node (node (lf 2483200005) (lf 100061195747382) (lf 2483200005) (lf 2483200005)) (node (lf 11585104751532957909034) (lf 909828288926007304) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 66527500509225) (lf 12214951990)) (node (node (lf 18656452626) (lf 8053850170) (lf 18656452626) (lf 18656452626)) (node (lf 125358017388676) (lf 7453250300183650320406) (lf 125358017388676) (lf 125358017388676)) (lf 2089207) (lf 918820090991411228)) (node (node (lf 14966841503) (lf 119860458373196) (lf 14966841503) (lf 14966841503)) (node (lf 53331750395977) (lf 909828291610361904) (lf 53331750395977) (lf 53331750395977)) (lf 3375389) (lf 125351037141032)) (node (node (lf 11611234467) (lf 1103492970789290026) (lf 11611234467) (lf 11611234467)) (lf 140202699612319) (lf 3391845) (lf 981884780365135924))) (node (node (node (lf 1155211) (lf 981884780365381686) (lf 1155211) (lf 1155211)) (node (lf 105565935550622) (lf 7453160222693544607756) (lf 105565935550622) (lf 105565935550622)) (lf 1639370194458083372) (lf 864776894657396764)) (node (node (lf 12416458901) (lf 918839885153534016) (lf 12416458901) (lf 12416458901)) (node (lf 12101532530700077023300) (lf 7453367395972985421850) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 2105589) (lf 981870487116922908)) (node (node (lf 11208532131) (lf 1144034160575987796) (lf 11208532131) (lf 11208532131)) (node (lf 12544308438262509764628) (lf 1044943977549987910) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3391789) (lf 983080)) (node (node (lf 103915460059277) (lf 7231754255613330292744) (lf 103915460059277) (lf 103915460059277)) (lf 15504007363) (lf 3473785) (lf 139646432919604))) (node (node (node (lf 113260301992070) (lf 9371972910223507357750) (lf 113260301992070) (lf 113260301992070)) (node (lf 141300197695665) (lf 7453250294686092181516) (lf 141300197695665) (lf 141300197695665)) (lf 974931) (lf 85767544537116)) (node (node (lf 120407194820755) (lf 9371972915721065496640) (lf 120407194820755) (lf 120407194820755)) (node (lf 59928551710789) (lf 936849888300892192) (lf 59928551710789) (lf 59928551710789)) (lf 14093884496544365527102) (lf 94563637493800)) (node (node (lf 88255274378863047984037892) (lf 119854821277786) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 104576584816600607743361050) (lf 3522875) (lf 94563637608492)) (node (node (lf 1450156) (lf 6125039683181291503624) (lf 1450156) (lf 1450156)) (lf 128108474425541) (lf 3506559) (lf 139646433034292)))) (node (node (node (node (lf 1597573) (lf 125351037239348) (lf 1597573) (lf 1597573)) (node (lf 101717107957927) (lf 6494019600652427411464) (lf 101717107957927) (lf 101717107957927)) (lf 9076870068535266394310) (lf 112159514787892)) (node (node (lf 7748434236364146507923) (lf 6443139130) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1613893) (lf 891813891221798932) (lf 1613893) (lf 1613893)) (lf 991349) (lf 10469457948)) (node (node (lf 8117414157133615939732) (lf 15435874376) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8707854109071898083468) (lf 7453340379872779288612) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 3547567) (lf 6442926120)) (node (node (lf 26940786663433) (lf 17046683768) (lf 26940786663433) (lf 26940786663433)) (lf 6241755165) (lf 3539285) (lf 1144008871808598060))) (node (node (node (lf 10000375941) (lf 12214288438) (lf 10000375941) (lf 10000375941)) (node (lf 12953559213) (lf 7305793433487435923464) (lf 12953559213) (lf 12953559213)) (lf 1908964) (lf 1138760)) (node (node (lf 1499287) (lf 1144039658134208570) (lf 1499287) (lf 1499287)) (node (lf 15503777987) (lf 6272613645666841002010) (lf 15503777987) (lf 15503777987)) (lf 2023607) (lf 918820091528314908)) (node (node (lf 53330676293661) (lf 1144026463994642508) (lf 53330676293661) (lf 53330676293661)) (node (lf 1712334) (lf 7674728336952530599984) (lf 1712334) (lf 1712334)) (lf 3522845) (lf 14630469672)) (node (node (lf 26941055131661) (lf 134705745166440) (lf 26941055131661) (lf 26941055131661)) (lf 53332690051105) (lf 3244397) (lf 12214255668))) (node (node (node (lf 1155085) (lf 12214501430) (lf 1155085) (lf 1155085)) (node (lf 1581121) (lf 6493947545257412608012) (lf 1581121) (lf 1581121)) (lf 15906676941) (lf 85768349745180)) (node (node (lf 1515669) (lf 12885590080) (lf 1515669) (lf 1515669)) (node (lf 120410416455883) (lf 7305649331493499338784) (lf 120410416455883) (lf 120410416455883)) (lf 2007277) (lf 1035913683048071196)) (node (node (lf 11476983971) (lf 8053850196) (lf 11476983971) (lf 11476983971)) (node (lf 2023623) (lf 7674737355146901635140) (lf 2023623) (lf 2023623)) (lf 3424565) (lf 981879282806980652)) (node (node (lf 103915460010125) (lf 828743704423596040) (lf 103915460010125) (lf 103915460010125)) (lf 1876069) (lf 3219847) (lf 981890277923356724))) (node (node (node (lf 663565) (lf 139650191573046) (lf 663565) (lf 663565)) (node (lf 9445602264933595545760) (lf 1044936278015803404) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1007667) (lf 10469408796)) (node (node (lf 981871590588432522) (lf 112155823800392) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 100344827939109294114897932) (lf 7674728328156437577760) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 140203773386943) (lf 1144008871808172072)) (node (node (lf 125355869642914) (lf 139652607492186) (lf 125355869642914) (lf 125355869642914)) (lf 122610245001371) (lf 3440961) (lf 1144008871808286764)) (node (node (lf 3691421747) (lf 7231844327605877866504) (lf 3691421747) (lf 3691421747)) (lf 9003074085041039229124) (lf 85771235524636) (lf 1026932871938015284)))) (node (node (node (node (lf 1204363) (lf 139646433230900) (lf 1204363) (lf 1204363)) (node (lf 9076653869361651925142) (lf 7231916385199915925512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1908841) (lf 1138740)) (node (node (lf 46732801187861) (lf 139646433132602) (lf 46732801187861) (lf 46732801187861)) (node (lf 55531042054213) (lf 7674737328758622568468) (lf 55531042054213) (lf 55531042054213)) (lf 2007269) (lf 864776895999770652)) (node (node (lf 10805829787) (lf 981896874993287244) (lf 10805829787) (lf 10805829787)) (node (lf 16040730831) (lf 855785095410728998) (lf 16040730831) (lf 16040730831)) (lf 3195157) (lf 589864)) (node (node (lf 57727649128485) (lf 1103492969312894996) (lf 57727649128485) (lf 57727649128485)) (lf 121510666272924) (lf 3490139) (lf 126455380754476))) (node (node (node (lf 13221666949) (lf 864791192066850870) (lf 13221666949) (lf 13221666949)) (node (lf 35738356244535) (lf 8560181037701221892104) (lf 35738356244535) (lf 35738356244535)) (lf 130857723248810) (lf 14630871130)) (node (node (lf 12416376981) (lf 139646433427514) (lf 12416376981) (lf 12416376981)) (node (lf 40136939708425) (lf 6272631660065350516762) (lf 40136939708425) (lf 40136939708425)) (lf 206716307144808) (lf 918820093944234012)) (node (node (lf 12953329823) (lf 9371981929517390020684) (lf 12953329823) (lf 12953329823)) (node (lf 1794259) (lf 936853188446388286) (lf 1794259) (lf 1794259)) (lf 3227943) (lf 8053850152)) (node (node (lf 26941055082509) (lf 1103509465208782916) (lf 26941055082509) (lf 26941055082509)) (lf 1585320401323032608) (lf 3359091) (lf 112155286782004))) (node (node (node (lf 112711552966797) (lf 119858981978166) (lf 112711552966797) (lf 112711552966797)) (node (lf 175926222913568) (lf 6272613637970259607564) (lf 175926222913568) (lf 175926222913568)) (lf 24562753638) (lf 774704901304713244)) (node (node (lf 1515657) (lf 119859653066816) (lf 1515657) (lf 1515657)) (node (lf 14698520779) (lf 7453232291282698944544) (lf 14698520779) (lf 14698520779)) (lf 1941693) (lf 8486529180390187106332)) (node (node (lf 15235113123) (lf 1144039658134208596) (lf 15235113123) (lf 15235113123)) (node (lf 1108007568218308758) (lf 8560226107782356140102) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3359031) (lf 94566053478444)) (node (node (lf 8707709976289488486540) (lf 5903633718300100444168) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 59930162520101) (lf 3441021) (lf 105561169854516))) (node (node (node (lf 401441) (lf 105559559241786) (lf 401441) (lf 401441)) (node (lf 1597507) (lf 6125012668180596998164) (lf 1597507) (lf 1597507)) (lf 111830139851395718072385586) (lf 7084369465202851627036)) (node (node (lf 15944730714125) (lf 13690830920) (lf 15944730714125) (lf 15944730714125)) (node (lf 130305886871749) (lf 6272640672762163413028) (lf 130305886871749) (lf 130305886871749)) (lf 1153061708313116862) (lf 119852807651368)) (node (node (lf 1368103) (lf 1144039658134208608) (lf 1368103) (lf 1368103)) (lf 990912328639266970) (lf 3211591) (lf 11543314476)) (node (node (lf 12282388627) (lf 8560009900915381501960) (lf 12282388627) (lf 12282388627)) (lf 9003074085041038983332) (lf 10470121500) (lf 1144026463994478644)))) (node (node (node (node (lf 1597603) (lf 15435874356) (lf 1597603) (lf 1597603)) (node (lf 12953526455) (lf 8560081958509419560968) (lf 12953526455) (lf 12953526455)) (lf 66527500754985) (lf 100064886947894)) (node (node (lf 10537312389) (lf 119854821228602) (lf 10537312389) (lf 10537312389)) (node (lf 125358017388738) (lf 7674566193072293806102) (lf 125358017388738) (lf 125358017388738)) (lf 8121147447) (lf 8486367050803601473564)) (node (node (lf 10671579287) (lf 112158239785036) (lf 10671579287) (lf 10671579287)) (node (lf 14966972615) (lf 1044936279760633894) (lf 14966972615) (lf 14966972615)) (lf 3293463) (lf 13690830888)) (node (node (lf 10920940892388331913224) (lf 1103490771094913056) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 14967070927) (lf 3440993) (lf 864791188308672564))) (node (node (node (lf 1368199) (lf 918834385179476022) (lf 1368199) (lf 1368199)) (node (lf 106115691372703) (lf 6272559594774731063308) (lf 106115691372703) (lf 106115691372703)) (lf 1941613) (lf 1138808)) (node (node (lf 1319063) (lf 918839882737614912) (lf 1319063) (lf 1319063)) (node (lf 57729796874309) (lf 7453250302382673575962) (lf 57729796874309) (lf 57729796874309)) (lf 1007725) (lf 1026906483659014172)) (node (node (lf 2885984291) (lf 119853210615892) (lf 2885984291) (lf 2885984291)) (node (lf 14698569875) (lf 1044942878038360132) (lf 14698569875) (lf 14698569875)) (lf 3195179) (lf 125352379449384)) (node (node (lf 11068532859376786243596) (lf 5534653800828964536328) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1876195) (lf 3375481) (lf 125351036928052))) (node (node (node (lf 1302667) (lf 100063611977782) (lf 1302667) (lf 1302667)) (node (lf 141300197744817) (lf 7674566187574735667212) (lf 141300197744817) (lf 141300197744817)) (lf 140203773452495) (lf 85765799706652)) (node (node (lf 1270046982634954770) (lf 105561170116672) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 8043708269824413548682) (lf 7674638256163890004000) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 69826438225983) (lf 10469965852)) (node (node (lf 29140078370853) (lf 139646433427540) (lf 29140078370853) (lf 29140078370853)) (lf 50033349713947) (lf 3359035) (lf 819749696624312364)) (node (node (lf 35737416605737) (lf 7453160220494521352200) (lf 35737416605737) (lf 35737416605737)) (lf 107598678076773038304280644) (lf 3359103) (lf 6443040820))) (node (node (node (lf 1812111379) (lf 589882) (lf 1812111379) (lf 1812111379)) (node (lf 14161584323) (lf 7453178241490100633620) (lf 14161584323) (lf 14161584323)) (lf 2007219) (lf 100066027552796)) (node (node (lf 10478164980977407000588) (lf 125351037141064) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 130306155323533) (lf 6494019616045590200356) (lf 130306155323533) (lf 130306155323533)) (lf 3195139) (lf 139646432870440)) (node (node (lf 127005875298467) (lf 17046683744) (lf 127005875298467) (lf 127005875298467)) (lf 6241869909) (lf 3342667) (lf 94564443127852)) (node (node (lf 1387172460461703188) (lf 828752500516749320) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 128108608643271) (lf 112159246352424) (lf 126450682986548))))) (node (node (node (node (node (lf 1138821) (lf 1026940568519524404) (lf 1138821) (lf 1138821)) (node (lf 11437512784544503578662) (lf 7453232278088559411208) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 128108608413863) (lf 981879286095626284)) (node (node (lf 12013723795) (lf 13690830906) (lf 12013723795) (lf 12013723795)) (node (lf 14161633475) (lf 7453223277486374420500) (lf 14161633475) (lf 14161633475)) (lf 1859763) (lf 85767544586268)) (node (node (lf 121506572181645) (lf 786504) (lf 121506572181645) (lf 121506572181645)) (node (lf 8707800064226900869260) (lf 855785095276511268) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 3326211) (lf 12214255656)) (node (node (lf 26940786663461) (lf 139653278580836) (lf 26940786663461) (lf 26940786663461)) (lf 6510321693) (lf 3424597) (lf 119858310889516))) (node (node (node (lf 9463472261) (lf 981884780365168694) (lf 9463472261) (lf 9463472261)) (node (lf 11585104751532957909018) (lf 936849886690279432) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 15638249700) (lf 1138746)) (node (node (lf 1237139) (lf 139646433230906) (lf 1237139) (lf 1237139)) (node (lf 56629748359235) (lf 909828289865531414) (lf 56629748359235) (lf 56629748359235)) (lf 17114783927) (lf 85768350007324)) (node (node (lf 8191210140627843104918) (lf 1026932871938179148) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6510223433) (lf 936849889374634032) (lf 6510223433) (lf 6510223433)) (lf 3391773) (lf 688168)) (node (node (lf 94569476931722) (lf 1103509463866605616) (lf 94569476931722) (lf 94569476931722)) (lf 17114587343) (lf 3424613) (lf 100062001020980))) (node (node (node (lf 1269899) (lf 100062001266742) (lf 1269899) (lf 1269899)) (node (lf 139650863194294) (lf 6051225687487578062860) (lf 139650863194294) (lf 139650863194294)) (lf 1941733) (lf 918820090991149084)) (node (node (lf 1319061) (lf 981890277923520576) (lf 1319061) (lf 1319061)) (node (lf 1663051) (lf 7453376403172240179226) (lf 1663051) (lf 1663051)) (lf 2105581) (lf 119857237147676)) (node (node (lf 11476967587) (lf 125351037239380) (lf 11476967587) (lf 11476967587)) (node (lf 1728711) (lf 936859785516154954) (lf 1728711) (lf 1728711)) (lf 3457325) (lf 17046683688)) (node (node (lf 97318390243469) (lf 7453115184498247565320) (lf 97318390243469) (lf 97318390243469)) (lf 15504007331) (lf 3506553) (lf 105557948629044))) (node (node (node (lf 106505) (lf 126456051843126) (lf 106505) (lf 106505)) (node (lf 141300197630113) (lf 855785093665898508) (lf 141300197630113) (lf 141300197630113)) (lf 974899) (lf 981870486713958428)) (node (node (lf 711654513434574986) (lf 12885884992) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 44535388872717) (lf 1044936279357980704) (lf 44535388872717) (lf 44535388872717)) (lf 141304358953151) (lf 94564442800168)) (node (node (lf 125905692565667) (lf 1144034160576036954) (lf 125905692565667) (lf 125905692565667)) (lf 122610379350219) (lf 3350935) (lf 981879282807029804)) (node (node (lf 1573041) (lf 6272613635771236352008) (lf 1573041) (lf 1573041)) (lf 128108474425509) (lf 3539327) (lf 112155823800372)))) (node (node (node (node (lf 1138823) (lf 126450683084852) (lf 1138823) (lf 1138823)) (node (lf 105015777091735) (lf 7010528434717234380808) (lf 105015777091735) (lf 105015777091735)) (lf 9076870068535266394278) (lf 9328820276)) (node (node (lf 1220629) (lf 125351037141050) (lf 1220629) (lf 1220629)) (node (lf 46734143692867) (lf 909828289731313684) (lf 46734143692867) (lf 46734143692867)) (lf 958565) (lf 85769960505372)) (node (node (lf 8117414157133615939724) (lf 126451891093576) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14027448523) (lf 6494019617145101828134) (lf 14027448523) (lf 14027448523)) (lf 3383707) (lf 475176)) (node (node (lf 57727649128487) (lf 1103509461182251016) (lf 57727649128487) (lf 57727649128487)) (lf 14832853197) (lf 3359067) (lf 125355869110316))) (node (node (node (lf 11074117765) (lf 100063611666486) (lf 11074117765) (lf 11074117765)) (node (lf 12953559197) (lf 7674728314962298044424) (lf 12953559197) (lf 12953559197)) (lf 16040878283) (lf 112159514853452)) (node (node (lf 12282224791) (lf 15435874362) (lf 12282224791) (lf 12282224791)) (node (lf 1035941177349128326) (lf 828750302701420570) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1693419988264583272) (lf 918820092333621276)) (node (node (lf 6510092321) (lf 125358016593996) (lf 6510092321) (lf 6510092321)) (node (lf 1712332) (lf 7674737344151785357360) (lf 1712332) (lf 1712332)) (lf 3227941) (lf 125351037239336)) (node (node (lf 59926672416811) (lf 127555697860712) (lf 59926672416811) (lf 59926672416811)) (lf 53332689952801) (lf 3285391) (lf 100063611633716))) (node (node (node (lf 42334217805837) (lf 1144014369366638646) (lf 42334217805837) (lf 42334217805837)) (node (lf 35738356162593) (lf 828747003226963980) (lf 35738356162593) (lf 35738356162593)) (lf 15906676909) (lf 1026906483658653724)) (node (node (lf 12416458889) (lf 105561170018368) (lf 12416458889) (lf 12416458889)) (node (lf 13893214411) (lf 7453223284083444187168) (lf 13893214411) (lf 13893214411)) (lf 2007261) (lf 10469769244)) (node (node (lf 12013854883) (lf 139646433230932) (lf 12013854883) (lf 12013854883)) (node (lf 2023575) (lf 8560181070686570725444) (lf 2023575) (lf 2023575)) (lf 3473717) (lf 94564442865708)) (node (node (lf 6936768500368374268044) (lf 7305577260705321746440) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 59930430972003) (lf 3375485) (lf 105559559241780))) (node (node (node (lf 270345) (lf 1144014369366933558) (lf 270345) (lf 270345)) (node (lf 9445602264933595480224) (lf 7453340366678639755276) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 811091) (lf 85769960456220)) (node (node (lf 1286173) (lf 981896874993221704) (lf 1286173) (lf 1286173)) (node (lf 114912724082885) (lf 7453376406470775062560) (lf 114912724082885) (lf 114912724082885)) (lf 1153061708850118878) (lf 100059182432296)) (node (node (lf 1026915284114751620) (lf 1035953265466703968) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 999920078253867210) (lf 3506497) (lf 864785692092792876)) (node (node (lf 3959857203) (lf 7305631303900850290696) (lf 3959857203) (lf 3959857203)) (lf 9003074085041039229092) (lf 819740903416971292) (lf 1035940071326974004)))) (node (node (node (node (lf 1335435) (lf 15301640244) (lf 1335435) (lf 1335435)) (node (lf 9076626847213796245654) (lf 7305703361494888349704) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66527500755045) (lf 864791193341919286)) (node (node (lf 46732801122309) (lf 119853210615866) (lf 46732801122309) (lf 46732801122309)) (node (lf 55531042086981) (lf 5903651740395191353366) (lf 55531042086981) (lf 55531042086981)) (lf 2023543) (lf 8043645193033766928412)) (node (node (lf 10805829783) (lf 112156629172300) (lf 10805829783) (lf 10805829783)) (node (lf 13893198023) (lf 891813892429758502) (lf 13893198023) (lf 13893198023)) (lf 3211543) (lf 8053653544)) (node (node (lf 57727112224777) (lf 1103492969715548186) (lf 57727112224777) (lf 57727112224777)) (lf 1826911) (lf 3539291) (lf 11543707692))) (node (node (node (lf 13221798021) (lf 1035927976699035702) (lf 13221798021) (lf 13221798021)) (node (lf 69823350956091) (lf 7674755336560062316552) (lf 69823350956091) (lf 69823350956091)) (lf 130857723052202) (lf 1138784)) (node (node (lf 1237141) (lf 105559559307328) (lf 1237141) (lf 1237141)) (node (lf 57729796874311) (lf 6493992588950267789338) (lf 57729796874311) (lf 57729796874311)) (lf 1040507) (lf 9371864809538799108124)) (node (node (lf 12953329821) (lf 13691191372) (lf 12953329821) (lf 12953329821)) (node (lf 1728707) (lf 1044939579503476798) (lf 1728707) (lf 1728707)) (lf 3260711) (lf 139646433230888)) (node (node (lf 59926672416805) (lf 1103509465343000646) (lf 59926672416805) (lf 59926672416805)) (lf 1859683) (lf 3391859) (lf 5637619764))) (node (node (node (lf 774704907278172292) (lf 9371927874227233570870) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106115691421873) (lf 7010483400919983849484) (lf 106115691421873) (lf 106115691421873)) (lf 17114718439) (lf 8412490002516081475612)) (node (node (lf 828750302433935496) (lf 9371927879724791709760) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 13893198019) (lf 7453250305681208459296) (lf 13893198019) (lf 13893198019)) (lf 1810621) (lf 125354795368476)) (node (node (lf 8338730055520019054755) (lf 15435874388) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1794139) (lf 8560289163674697580624) (lf 1794139) (lf 1794139)) (lf 3408183) (lf 1144008871808237612)) (node (node (lf 8707709974640019669132) (lf 6272568599774962565128) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 59930430971973) (lf 3473789) (lf 1144019866924613684))) (node (node (node (lf 663585) (lf 1026926274868150330) (lf 663585) (lf 663585)) (node (lf 5033746499) (lf 6272586620770541846548) (lf 5033746499) (lf 5033746499)) (lf 2023669) (lf 819740899725983772)) (node (node (lf 18143888187405) (lf 112158239719496) (lf 18143888187405) (lf 18143888187405)) (node (lf 112713566560397) (lf 6494001601647080685604) (lf 112713566560397) (lf 112713566560397)) (lf 1148553160883421374) (lf 6442876968)) (node (node (lf 56628540153895) (lf 15435874400) (lf 56628540153895) (lf 56628540153895)) (lf 999919527894007962) (lf 3342663) (lf 112161729380396)) (node (node (lf 100067571941522) (lf 6125057697579801018376) (lf 100067571941522) (lf 100067571941522)) (lf 1892455) (lf 1144000076588236828) (lf 119852807913524)))) (node (node (node (node (lf 7158066364012550996100) (lf 983092) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12886417590) (lf 855785093397463048) (lf 12886417590) (lf 12886417590)) (lf 66527500738633) (lf 981884783653765174)) (node (node (lf 85771907383428) (lf 1144034160575987770) (lf 85771907383428) (lf 85771907383428)) (node (lf 112163408068740) (lf 6272631657866327261206) (lf 112163408068740) (lf 112163408068740)) (lf 8523800631) (lf 105563585773596)) (node (node (lf 12819095707) (lf 1144026463994544204) (lf 12819095707) (lf 12819095707)) (node (lf 16040714439) (lf 909828291207708714) (lf 16040714439) (lf 16040714439)) (lf 3326231) (lf 1144026463994478632)) (node (node (lf 1400875) (lf 1103492970118201376) (lf 1400875) (lf 1400875)) (lf 17114587355) (lf 3490145) (lf 100060390408244))) (node (node (node (lf 1630343) (lf 918834385984782390) (lf 1630343) (lf 1630343)) (node (lf 140200686117047) (lf 7010429357724455305228) (lf 140200686117047) (lf 140200686117047)) (lf 7315693645) (lf 774704900767809564)) (node (node (lf 12416376969) (lf 918839883542921280) (lf 12416376969) (lf 12416376969)) (node (lf 44535120437257) (lf 855785094605422618) (lf 44535120437257) (lf 44535120437257)) (lf 1007709) (lf 10469670940)) (node (node (lf 6644080675) (lf 1026940568519524436) (lf 6644080675) (lf 6644080675)) (node (lf 12544308438262509879364) (lf 1071964475802632260) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3244331) (lf 1144039658134208552)) (node (node (lf 97318390292621) (lf 6272523563778688778248) (lf 97318390292621) (lf 97318390292621)) (lf 15369789635) (lf 3408249) (lf 126450682773556))) (node (node (node (lf 1695883) (lf 1144014369366736950) (lf 1695883) (lf 1695883)) (node (lf 106115557171377) (lf 6272631652368769122316) (lf 106115557171377) (lf 106115557171377)) (lf 139654017630414) (lf 864776894657495068)) (node (node (lf 1270064574820999186) (lf 1144019866924875840) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1679437) (lf 855785095008075808) (lf 1679437) (lf 1679437)) (lf 14093884496544902529118) (lf 139648446742556)) (node (node (lf 55528357437477) (lf 1026940568519573594) (lf 55528357437477) (lf 55528357437477)) (lf 104576584825608357357961290) (lf 3391803) (lf 8412535047308448284716)) (node (node (lf 4362477613) (lf 7674521149379438624776) (lf 4362477613) (lf 4362477613)) (lf 107598678076773038304280612) (lf 3383707) (lf 125351037042740))) (node (node (node (lf 1812127763) (lf 8053653562) (lf 1812127763) (lf 1812127763)) (node (lf 15235326147) (lf 6272613642368306118676) (lf 15235326147) (lf 15235326147)) (lf 2023651) (lf 819740902141902876)) (node (node (lf 10478164982626875768844) (lf 688200) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 121509793800333) (lf 7010528450110397169700) (lf 121509793800333) (lf 121509793800333)) (lf 3227907) (lf 100060390408232)) (node (node (lf 100066766635142) (lf 139646433427552) (lf 100066766635142) (lf 100066766635142)) (lf 6241869901) (lf 3391821) (lf 1026915279752036396)) (node (node (lf 11363716796102272647188) (lf 8560027915313891016712) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 135805726957799) (lf 9060483112) (lf 688180))))) (node (node (node (node (node (lf 1204357) (lf 14630469684) (lf 1204357) (lf 1204357)) (node (lf 11437512784544503578646) (lf 7674593206973476683784) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 131407143526599) (lf 11543863340)) (node (node (lf 12013756563) (lf 112158239719482) (lf 12013756563) (lf 12013756563)) (node (lf 15235375299) (lf 828753600833699860) (lf 15235375299) (lf 15235375299)) (lf 1728691) (lf 981870486714007580)) (node (node (lf 6936696433977169445004) (lf 139646433230920) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8707854109071898132620) (lf 909828290805055524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 3449251) (lf 5637619752)) (node (node (lf 22542605918217) (lf 15436021862) (lf 22542605918217) (lf 22542605918217)) (lf 6241820749) (lf 3473749) (lf 1026915279752134700))) (node (node (node (lf 11074084997) (lf 100062001053750) (lf 11074084997) (lf 11074084997)) (node (lf 11585104751532957843482) (lf 1044936277747367944) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 15638249700) (lf 12886040640)) (node (node (lf 12282224791) (lf 15301640250) (lf 12282224791) (lf 12282224791)) (node (lf 179227241013314) (lf 7674755344256643710998) (lf 179227241013314) (lf 179227241013314)) (lf 2023655) (lf 1026906483658915868)) (node (node (lf 1318945) (lf 13690994764) (lf 1318945) (lf 1318945)) (node (lf 14027440332) (lf 1044936280431722544) (lf 14027440332) (lf 14027440332)) (lf 3440925) (lf 139646433132584)) (node (node (lf 1417261) (lf 134703731900490) (lf 1417261) (lf 1417261)) (lf 17114587295) (lf 3457381) (lf 1026920777309929524))) (node (node (node (lf 1400971) (lf 1026920777310175286) (lf 1400971) (lf 1400971)) (node (lf 139650863194270) (lf 6125012663782550487052) (lf 139650863194270) (lf 139650863194270)) (lf 1941709) (lf 85767544438812)) (node (node (lf 12416360585) (lf 105559559405632) (lf 12416360585) (lf 12416360585)) (node (lf 181424519471170) (lf 7674755346455666966554) (lf 181424519471170) (lf 181424519471170)) (lf 2105565) (lf 981870488727535644)) (node (node (lf 12013838499) (lf 126450683084884) (lf 12013838499) (lf 12013838499)) (node (lf 1827015) (lf 1044949475108126800) (lf 1827015) (lf 1827015)) (lf 3375413) (lf 819749693805723692)) (node (node (lf 130304007577765) (lf 7674476113383164837896) (lf 130304007577765) (lf 130304007577765)) (lf 1859779) (lf 3539321) (lf 918839882200645684))) (node (node (node (lf 270349) (lf 9371981917422762115126) (lf 270349) (lf 270349)) (node (lf 7121298999747529801888) (lf 909828289194442764) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 1007715) (lf 85768349843484)) (node (node (lf 981871590655615114) (lf 139650862661696) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 100344237589254090412032012) (lf 7453340377673756033056) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140204310388959) (lf 11543085096)) (node (node (lf 125905692565637) (lf 125358956118106) (lf 125905692565637) (lf 125905692565637)) (lf 121510733439179) (lf 3375425) (lf 94564442914860)) (node (node (lf 12886352044) (lf 6493974564656153624584) (lf 12886352044) (lf 12886352044)) (lf 125909316706469) (lf 85771235426332) (lf 981896874993221684)))) (node (node (node (node (lf 1335431) (lf 786484) (lf 1335431) (lf 1335431)) (node (lf 7010591510958326464662) (lf 7453250292487068925960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9076843046387410583718) (lf 119856096297012)) (node (node (lf 46732801122323) (lf 688186) (lf 46732801122323) (lf 46732801122323)) (node (lf 46734412161093) (lf 936849887495585812) (lf 46734412161093) (lf 46734412161093)) (lf 958549) (lf 1144000075715264540)) (node (node (lf 8117414155484147122316) (lf 983112) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14027448519) (lf 828759099599880230) (lf 14027448519) (lf 14027448519)) (lf 3178761) (lf 139646432919592)) (node (node (lf 57727112241161) (lf 134702523580428) (lf 57727112241161) (lf 57727112241161)) (lf 14832853149) (lf 3391835) (lf 1026915281094344748))) (node (node (node (lf 13221601413) (lf 864791189650931766) (lf 13221601413) (lf 13221601413)) (node (lf 12684992669) (lf 8560172030501967134728) (lf 12684992669) (lf 12684992669)) (lf 16040681643) (lf 981896878281670732)) (node (node (lf 10805764245) (lf 983098) (lf 10805764245) (lf 10805764245)) (node (lf 44535120453701) (lf 7010483408616565243930) (lf 44535120453701) (lf 44535120453701)) (lf 1693419988264583272) (lf 8412634117704157593628)) (node (node (lf 10805829789) (lf 1026932873280389196) (lf 10805829789) (lf 10805829789)) (node (lf 1728595) (lf 882809992917844030) (lf 1728595) (lf 1728595)) (lf 3162407) (lf 126450683084840)) (node (node (lf 24741897609229) (lf 1103492972131467326) (lf 24741897609229) (lf 24741897609229)) (lf 1585320401457348688) (lf 3342703) (lf 1144014369366392884))) (node (node (node (lf 95118293049477) (lf 981884780768084022) (lf 95118293049477) (lf 95118293049477)) (node (lf 175926223028272) (lf 7010456379322219577356) (lf 175926223028272) (lf 175926223028272)) (lf 15906480301) (lf 10469310492)) (node (node (lf 1319049) (lf 1144019866924777536) (lf 1319049) (lf 1319049)) (node (lf 120410282221763) (lf 828753601639006240) (lf 120410282221763) (lf 120410282221763)) (lf 2007229) (lf 85769960816668)) (node (node (lf 15235080355) (lf 1035953265466703956) (lf 15235080355) (lf 15235080355)) (node (lf 14967005383) (lf 8560226106682844512324) (lf 14967005383) (lf 14967005383)) (lf 3506485) (lf 1035922479140732972)) (node (node (lf 8707709976289488486564) (lf 7453151213295266594824) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 57731139264581) (lf 3391869) (lf 1026926274868150324))) (node (node (node (lf 401417) (lf 105558753935418) (lf 401417) (lf 401417)) (node (lf 9445602264933327044768) (lf 5682272796012252938260) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 811059) (lf 1144000075715215388)) (node (node (lf 18143888236565) (lf 112156629106760) (lf 18143888236565) (lf 18143888236565)) (node (lf 114912724082829) (lf 7674737335355692335136) (lf 114912724082829) (lf 114912724082829)) (lf 1153061708850118846) (lf 3892740136)) (node (node (lf 125355399856260) (lf 15301640288) (lf 125355399856260) (lf 125355399856260)) (lf 999920078253867162) (lf 3522881) (lf 864785692898099244)) (node (node (lf 3959873587) (lf 7453205256490795139080) (lf 3959873587) (lf 3959873587)) (lf 9003056068993060733092) (lf 864776899690758172) (lf 13690830900)))) (node (node (node (node (lf 1335443) (lf 125352379449396) (lf 1335443) (lf 1335443)) (node (lf 9076653869361651826838) (lf 7453277314084833198088) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 57731273498665) (lf 100064886849590)) (node (node (lf 10182836931262867980292) (lf 1026940568519524410) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 125907840311491) (lf 7453178242589612261398) (lf 125907840311491) (lf 125907840311491)) (lf 8523817079) (lf 864776896805077020)) (node (node (lf 12819112095) (lf 1026932871938080844) (lf 12819112095) (lf 12819112095)) (node (lf 14966972619) (lf 909828290939273254) (lf 14966972619) (lf 14966972619)) (lf 3227927) (lf 112155823800360)) (node (node (lf 57727649128457) (lf 134702523744288) (lf 57727649128457) (lf 57727649128457)) (lf 69825498701915) (lf 3342687) (lf 139649520484396))) (node (node (node (lf 1122439) (lf 12214403126) (lf 1122439) (lf 1122439)) (node (lf 69823350956087) (lf 8560226073697495678984) (lf 69823350956087) (lf 69823350956087)) (lf 129757540335786) (lf 15301959780)) (node (node (lf 10805764233) (lf 12885491776) (lf 10805764233) (lf 10805764233)) (node (lf 44535120453641) (lf 7453223280784909303834) (lf 44535120453641) (lf 44535120453641)) (lf 1007707) (lf 981870486714220572)) (node (node (lf 105563922088092) (lf 139651667968076) (lf 105563922088092) (lf 105563922088092)) (node (lf 1728659) (lf 936856486981271620) (lf 1728659) (lf 1728659)) (lf 3309863) (lf 1035953265466703912)) (node (node (lf 59926403915789) (lf 1103509466014089296) (lf 59926403915789) (lf 59926403915789)) (lf 6913040483) (lf 3506547) (lf 119852807700532))) (node (node (node (lf 918820095354028164) (lf 1026920777310273590) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 106115691389105) (lf 7305631306099873546252) (lf 106115691389105) (lf 106115691389105)) (lf 16040911055) (lf 94568469331996)) (node (node (lf 1269787) (lf 1026926274868412480) (lf 1269787) (lf 1269787)) (node (lf 14698537163) (lf 7305703374689027883040) (lf 14698537163) (lf 14698537163)) (lf 1153055660864929980) (lf 9371972895929856196636)) (node (node (lf 1351717) (lf 983124) (lf 1351717) (lf 1351717)) (lf 52232909905947) (lf 3424567) (lf 819749695819005996)) (node (node (lf 8707709976289488437388) (lf 828744803935240200) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 57731139018789) (lf 3506557) (lf 112155286896692))) (node (node (node (lf 663601) (lf 12885426234) (lf 663601) (lf 663601)) (node (lf 13356277955) (lf 828747003763834900) (lf 13356277955) (lf 13356277955)) (lf 2007267) (lf 819740900531290140)) (node (node (lf 10478164982626875818004) (lf 119852807913544) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 114912724033677) (lf 828753601907441700) (lf 114912724033677) (lf 114912724033677)) (lf 17249067201) (lf 426024)) (node (node (lf 1324087979945549858) (lf 1144040757645852768) (lf 1324087979945549858) (lf 1324087979945549858)) (lf 1810525) (lf 3457353) (lf 9371864818334892130348)) (node (node (lf 29140480991253) (lf 6272631650169745866760) (lf 29140480991253) (lf 29140480991253)) (lf 57731273252903) (lf 9328558120) (lf 6443139124)))) (node (node (node (node (lf 1409359877) (lf 17046683700) (lf 1409359877) (lf 1409359877)) (node (lf 34638576050203) (lf 882806691161735176) (lf 34638576050203) (lf 34638576050203)) (lf 66527500738601) (lf 100064887046198)) (node (node (lf 1237015) (lf 125351037239354) (lf 1237015) (lf 1237015)) (node (lf 125357547602052) (lf 7453223278585886048278) (lf 125357547602052) (lf 125357547602052)) (lf 7986798647) (lf 864776898415689756)) (node (node (lf 14966579355) (lf 981896875395989580) (lf 14966579355) (lf 14966579355)) (node (lf 16040845519) (lf 7453340383171314171946) (lf 16040845519) (lf 16040845519)) (lf 3244315) (lf 119852807913512)) (node (node (lf 163830185680930) (lf 1103509462792863776) (lf 163830185680930) (lf 163830185680930)) (lf 14967070879) (lf 3514795) (lf 918834384642424884))) (node (node (node (lf 1188989886728839172) (lf 8412634131997808754742) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 140200686117023) (lf 7453151215494289850380) (lf 140200686117023) (lf 140200686117023)) (lf 7315693613) (lf 85765396955164)) (node (node (lf 1515671) (lf 8412634137495366893632) (lf 1515671) (lf 1515671)) (node (lf 57729259970569) (lf 909828290133966874) (lf 57729259970569) (lf 57729259970569)) (lf 893021) (lf 85769960718364)) (node (node (lf 2886000675) (lf 14630469716) (lf 2886000675) (lf 2886000675)) (node (lf 12544308438262509879316) (lf 909835988728627270) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3260715) (lf 15435874344)) (node (node (lf 103915460059301) (lf 6493884492663606050824) (lf 103915460059301) (lf 103915460059301)) (lf 15369789603) (lf 3424633) (lf 475188))) (node (node (node (lf 1695879) (lf 8486529194683838267446) (lf 1695879) (lf 1695879)) (node (lf 106115557105825) (lf 828753600296828940) (lf 106115557105825) (lf 106115557105825)) (lf 1007735) (lf 85766739230748)) (node (node (lf 120407194837147) (lf 125357211287616) (lf 120407194837147) (lf 120407194837147)) (node (lf 44535388921925) (lf 891813892027105312) (lf 44535388921925) (lf 44535388921925)) (lf 14093884496544902529086) (lf 1144000075715772444)) (node (node (lf 55528894308389) (lf 1035947767908532314) (lf 55528894308389) (lf 55528894308389)) (lf 104576584825608357357961242) (lf 3440955) (lf 100067101294636)) (node (node (lf 12886352044) (lf 7453178234893030866952) (lf 12886352044) (lf 12886352044)) (lf 107598678058756990325784612) (lf 3408255) (lf 589876))) (node (node (node (lf 10403094675) (lf 112155823800378) (lf 10403094675) (lf 10403094675)) (node (lf 13624729795) (lf 7010483405318030360596) (lf 13624729795) (lf 13624729795)) (lf 2023635) (lf 9371765730346996776988)) (node (node (lf 88521223397517) (lf 1026940568519524424) (lf 88521223397517) (lf 88521223397517)) (node (lf 130305886822541) (lf 7453250307880231714852) (lf 130305886822541) (lf 130305886822541)) (lf 3252619) (lf 100061195714600)) (node (node (lf 126455045701766) (lf 126459138850916) (lf 126455045701766) (lf 126455045701766)) (lf 6241869853) (lf 3457357) (lf 11543412780)) (node (node (lf 1387172460461588500) (lf 6272640657369000624136) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 131407277777095) (lf 125353654517800) (lf 8053751860))))))
set_option maxRecDepth 524288 in
private def p21274 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2a9250bc1ed044504260698109142e03440368ad8971707e42a48569049d13fe0d384fe8a03028c5c585008213034c0848c04820b041417c805696cb13ac22e410981a604242ebc0730bad147e051851f01b9175e03785d68a3304fc28c81770402090a5b1c4d7089605aa2ebc5d716c627bc5b2813f0352067c29e8ae10b92031c05e8a81179a2a625b1c0cf16c5306e17d805897f7128c2764bcd80f6028a5dfc449039d2eb603e80a283a30c7403141cd83a2134c0e64b65804e2b325b1c0d11445177622384d68bb309dc14f45d78baa01cc56944ff89fe067a13ec4c10ade094213dc27d04f612222eac0d1162d14b6296853c8ba703cc10b45358b9e16741d740a18a6a2e2c05045d18956086210bc07b1805083e1078481042d138625a84e0880700f420145cb896a2d8a2e0c03d17f516e625c8bcc8b6f12e42ee45b1896a2efa2d7c4b517590d8625b836086bb12dc1ae43df891a0f7a0fec49103f907ee24881fa83ff12440ff4343891e0d0a1a0c48f06810cfe247833e83f312440fc44dd896a1372111c4b904450d8e25b836286bf12dc1af45a5896e2d92114c4b90451089e25c8226844b12e411244b3891612ca19ec48f0679137e25a84de89c712d427143e1891a0f821edc48d07b50f7624683dc8aaf17042ab459f8b8216922bec5d10b6d15c62e8857c8a8717442a145258ba2149227ec5b909f914b62dc852c8adf15c42b745638ae2158a2a8c5710aa114ae2b8852a8b3b167c2ce45938b3e164a2c4c59f0b1116062cf85808a53167c294457f8b6215fa2bbc5b10aed169e2d885a68acb15942d745978aca165a27dc5cb09f513062ec84c08b9f175c26045b78b9e13022d5c5d5098114162e984c088e716dc23944438b56110a000c50500011406280800089fb13f400044fb89f600025e9c49117a52e3e0238b8e85b7012416d4059808601621f6c49307d905f601d817c830300ec0c0417f807605fa0c1c03b0305069602381a496d3011c5b442ad807a0ab202bc04300ad0156021805487d7124c1f543f389260fca1f7c49307dd0fc624983f081cb011407240e9808a03a260cc44b09ad305e4e780f3138930561e3801c982702e458e4c1189f2135a2a2c5b10a89042603789de820f042426a8106947f304407880ef147d304652c80f31501303e05e8abe981b2b840778a8c9807087c06dcc0301b5302e0668b308a2f16e428b8c069813033455f4c0784062f9a602c06f141d300e13781a08a7f0ea4290c33306e509be29f852084d3131c26a826884cf09bc264826698032c5c1018aa48af715942bd4bff80f202825fec045023e2fe25fdc30f00c52fe6188806297ef19c411b86808ae715cc2bcc5cb0af12fd602380628b6b17442da847297e709dc14e4bf185ee0c9a5f7c07d043e080c06d8be70a3f172428f45758aca15d25f6c25703c92fae0a2816897d32f7c1294be780fa0282123c11d048d2f662458bd897cb076c1294be3846a093a5f0c1e5039d16b62ef855d8ba2157229fc5ad0a7d2f2602181c517912f7e2df856a895f12bc5eec4c10b7a17442e745398b6214e25edc0b3015e09aa284c5090b112f6624b84ae89ff13fc29e458f8ba2163a5ebc5c90a7916fe2e085be8b0717442c14bd5892207b40fd4baf849e156e5d7855a97a707b40fc4bd1882a2d9a2eec1ef047208922edc5dd0bb62eca5e7c31300c52f3624881ed179914ce2dc85328a2316e42884bcd83f2053c1124bcb8bba156a5b5c061049116ce24881f9176212ba286c47309822dac2d944e18a1a13825e4c02d00a914c609f8179033e14c429dc5cb0a752f1e021802500a905e609f8178804f009c5bb4bc380920c3403145c98b72145a29bc04302022f0a297c15f0ea1010601b8025008114662e4852e81cf011407344ff89fe145c05145138a3216b429a45038b96144a0b8c5030a6d05ae0b5800902e103ae02280ea978b04fc0bb40eb810603aa5e1c02b00a92f0601d814302f92efe24b84df177b2d842564bbb8016006c0b44bb980522dda286c5db0a1a17362e684c0974701140754b63892e2d8a2acc4ab043602ac0f882128a17142c2ac414f9746156a0a6c14d029e1222284c5090b8908560558214976f126420c84ac976b036407b4bb3892e2e9a5cfcb9f0ab52ec62de85498ba21522283c5bf0a0e15ac1274baf8a1a159a5d6c49d09c1154e2ee855297570ebc2c185d10b312ea60958250974f12d4270454b8a960944283856a974b176c5d1c5dd0a8d2e860fd8b8789822e1c2a544b1891612c22c2c5c10b0916362ee858c973f17742dd4b9d8a0e155c1034b9b8a4e2e662e0854a96df11dc5b74b97888e0e341698300972b0ebc5c9c5bf0b82166a5c8c00700320a725c7c145037e06925bec27f16f92e3627b822b09ad2e2e2d6851888070ab41fd840309112e2626085a5170f17042e94b85828e05242444b83863e018a5c0c31106552dfe13081e496fb012418a82da96f700f413b82ac96f30c3c1954b77806e01025bac44f08f22dce1c8822f09ad2dc623c8b6f845a0e4426b4b6d86ba13042c68b6b8bba17325b4c14b03492d9e24584af07ba16f42d1c5d10b452d961bc835e96c712bc26f8b618b762d7e2ee85da96bb122c21184b296b7122c24d84b096b3122c258846503f12d5e25c81ef0466088a256c48b0959) (ReplayFast.packedGroup 6 0x5fa164c275054e15cc16441df84c2077a08cc11900c509660a281a4822f045c12c824294e3106420a89088bb7176c2dd4a6d893612b2203c31d09d90a0e1a3828309da101c1564a638b3a173a52cc447086529460438ba2948700d400e413b827606a40cf42a3862a0a8a51fcb990ad528a611c8b5b16c22e9a507c39100a604424efc81d13b71bdc20f8814939f0edc1ee49c58b3a178a4d7c5850bc1269e145833c854709fc156429b8536002c15149a3805e0bd44cec279053926560f5855103f1264e2c485ce8ba70e5c1bc83b08b93160c2d183db08da0cf229ec38d092e0eec169836d0a7a10c22e0c0ab0b3712ac1a9453d88a20e5426e453783d608dc1034213895602ac1094533872a0dba296c3bb0861146e1c682d306d914661df801c8a2f161419f4511892e12c2287c5bd0961140e2cc859b0b0613fe2df833f08c612c2187c33f067a023414581110616049c19083b285ef0ccc1b7410586f60412152cbdf04a10a06118825084e7032c08542178982117c25841e78b9a07b45e5822883430e74278417783da08a20b8cbdd0961048609580f8822b1644084c5bf0961041619883628207001c0b44101872208b403180430219039e1c6837281b700bc02b40c3806205ba060c49302dd02f61e0843081630e6c057c33306d9020e08d808301c90286227830880b311145e6403f81ca039c044836c80570f2460a402585060a04244401f821214b400f8025141e01b4038806515aa2c845318abb134600ac57f8bc9005a048405e402b9842061c09c8b1f0056304c551402b8406301c2898176804b2c7400fc52d021204fc012806d00e2019402c899515622b1c52880af003e29ec01585370202048408281a7016e067c09b853d022e0454061853318462b0200fc0af0086007c0508259022e170428c8ac50a1e00fc1598ac305ee0cb2057c995030e2adc5b18abe81432b0454b820300f202845e24059804a0194036852d0212016452c80b1015e29b453380b302e2290a057c13f043e068429e85c9180e02bc52140b18162308453640b1827e087c0d0853d0b92301c2e94059804a01b4296810900b2036c06080c50161036e0c380db0a6e07145bf8b0681830164012806d0a5a04fc0608ae7043e068429e85c9180e30a454c40c1827e14dc0d3819f0a7a14cc5e280af018630045984059804a0424060805881b726745668b6315c103060368c2101632fb4570409784f60a7202cc02500e201b4296813f021201645738a8115e2087c03d801f0342036c29e80ed0a2214cc27e8bc904e62b340c3803f02f20a941fa809715d90166012852d027e042402c818701622cc45468b07043e01ec5e480ed01b502c6058807b018226bc5b18b0a818304fc10f81a10a7a17246038c0301da2f2405c8a9e8163264c5b18a8480b30094038852d021201645bf8a8d00f6007c0588b30817b040c0f280b784ca097c26b40b1827e087c0d0853d0a2214cc27e803f02f209cc15283f5167e025e18782ac80b304fc5a4821f034214f42e48c07154e02e45a240258a5a042402c89df004a2b040208a5100ce146a012cc25004a29440338c091561009653d8c09184e03b40128ab7181e080c04b40598a5a042402c80b7016202f44e2806713de288c059817113b502f606380c103cd02c605b80b1144602cc4ed807d04ae04fc05e40b1816230840638ae100ea2d14063802b020a048410b813f154a01f405e421784aa096c4d384d68243072460d40b7824202dc4e2806713de05c428140b797da02dc0f3ca6700ce2b8205bcbed016e05c455241218082273c511807b027e095c09089db017b13fc0ef4059817a0164296821703ce288a10bc0c716622fbc56c40bd8a5a016410b8a23011a02f451f80ed0162145a10bc0c703cf02cc5e340bd98162f5c51140598a5a04fc05e821701a62b4a012c0251792071402c8391021608b40f342179452085c4e740bd827e305c548821f034214f42e48c0714e2307405e8c0c982f03b460b8bd70a2e02dc5114517827e145c5e34bd7817203345e3c13f1452276c10f8c0717ae068228bca67178e069c0cf853d1662145c5524c1d939e03bc4f74a71953203bc5384a91952203bc5734be786620d7258ec0d316392a5e54b80b9157d097612e84d68ba7174c05c8be714cd174e52185d314e12d8e5e481c5005a01641c88c2b183a2d8a615c26303cd30a60598ae097ff111c21b4be78ba62a3228dcc211561140e4ed8121144508361dd83ea8243048412b820d048505c608b8259027e090c1008be70a2a077c29d81a7033d025e09f8bff004601e428a851b0a0614ec0b88097033e056c5e24c27827e2f1c0d3819f0a7a17246138c0f981e2a5a613c20317fe29ec612c0c7157d28fe025813f01e228fc4f78ae7043e068429e85c9180e02c454c4c17809604fc0798c0b1452305c10f81a10a7a172460380af13b5302e605813f043e068429e85c9180e02dc0608a70984730045e24c1d84ba079a569cb31027e300c03d8a8c940b307421a45d589ee13ba296c5d515a614b40368a04984309640f24c1f8246090a296c0d3162d071e0e3843702920eec0b741638276067c2968162983b1174591c3c1086d175e22481d48213042459181090bae2c72602c38709812d9618f8b64979b0eec21b45d78212175c55f4ad98162)) (q (ReplayFast.packedGroup 6 0x1826199836d05460d4a303c291083a0f6a2ffc2930b9117e65c780588beb0b4c18445f387da0fac01a899c8be3131c26282cd060d17b61bc839706b917ae117844f00a6074a2f3c23704a1175e02480471645172e248860e80270124023801300b2109a009c517002a05f400986230c0218e40ba8b1a8a2f18ec30084230c550036312800d0c7511ce0248045071e0dc2101ca63076100360068634818711cc04fc5890679003630382030026030c006809e869b0e44183409f8026030c24d848b0972010c02385f1070217ac25885bd0a9215f45e981b703622982006c1ef091612e402e805b001a010c022822d026a0434083810106ee0e3c046851703f615442608441013d030e24584b9153217b4116861b0702173c2c4859d0702010c02280c3024e0434083838f0699030e1c0804900860ecc1d883950b960e441c786190c3a0cc4061833c8b970e040248043008a043c1b8834d811a28f2101c3850c0e122c25c85ef0406126c25885bd0afa10fc31b422188a2137a101c38509162a64310857d0b7a12cc20e861681870b9416f8a66803f16f42a48bd48027007c31d80130c4a030c30341b381e607ea061c0c30365077e0218005008e00540b781d4818700540be822b0086011c311849b018611340ea81570c2606be5e980f38aa2171c25840c384ae0984079822b0086011c00a80c30bad03ce0218045020e17cc079834d043e06ba0d9c22b0357010c02381d3039a113409b40f18b4e1532066c1eb03f5004e312863b003e182c0d580cd0bce034400940cd802a069c0028169019a00540be81a7008e01145598af301e2088457d40f1808a011c559801502fa095c0ef85fe819b00540be81a7008e056c0d980cd01e227fc0c881e3161903c60218047030e18444ea89bd04ae077c50689e5040603c42f640cd819a031c07985ea8367069c0218047008a06cc5244221831627dc066860c840f122c11c85ca8357069c0f181aa835f010c0228207069906ae31d8015034e01240028047044206bc30481aa8443182c0248047044201642fa861f0b7a2d6c2fc85ec8c3f15240fc86128c23061c0c28a0a8c1301640b645f98972122c2fc861f153218241c2815b0c1f2e1c5e94013802603ca306c60d0be517fe522860d0bd917de2de854917a506ce0d981e3157106be0218045035e06a452545f58bea056c0b085fe8beb17dc0ae861081e7011c2fa860f01e203cc53e460f8bea010c0238a3b01de294a306c043008e29740788ac889ff0e0424585cf0a0a162427f409f8092011c21f809e8c1708b402e805b001a010c0228135020e0434080808d06ee0e3c28b8bd50a9e15442c4860b0c5a2814317460b8972122c52045178972122c305860d0c1e110428b4a4595fa2a741018af2948311042604a3d867e0cc430e4a0586620cfa319c33f0c6307ec313c5510b1506ae0218047008a291455981ab15691856002801502d1081e103820314de2a5407a8a40803f007c31d460589ee13c21fcc1e5039909a61fc8488840f010c0228aa914e603d452340c18456010c0028047002a2e3405ac0c103a9007e31280b5003e081c13486230466189a134c23103c609a2301c5ab0b4e0f6a134c4d5098e09a405c826c8beb010c023804514922aac07a8a74840f02d410385ef808e012402c45e987721222103c4d1008e010c26a81d5026f001400a816e803f2a4400f85f2813f0164318401f80b6189405a81370bd2092400f8a7f0bde0ddc04f848b097215f426085550ac6089406c82070c3917be024804506b70ccc1ce8374838f12e42be401f816a04dc31285e90c461354268809f0092010c0238045038e074c21b83c1086a120c1da8b6506ea00540be8049008a011c00f849b03de122c25c82070c2615542a4855d0b6a07e4112822306b606c430241c7816a135426880490086001402381e3038e07522f4c5e909aa131c5ed45e9869a02e402180451509081e24d8206826f02d4548862500b6090c09b85ed0c2a0ddc24584b9008601142f4857d0ad20944093834d01662a0455e45e989aa134402180471532180c0e981d503b2055c12785690a922f4c3044137816a0ddc26a84d109162a4431284b9013e010c02381ef093604dc2f782070aaa155c2ae857d0ad62d5c12781d9035a074c2f4413780b6090c5488043026e0d340598a81008a2af21a6c043008a28f452740b58c6602fc05d80b5152218941a68a4d0bd90d36312834d0c6602fc05d80b51522027c5268aae869b0d241a68a910c4a027c5028a7f153e17b452a8231047213c42fa4a9f8c4a02d405f86330176293253fc1ef03da1822502c4f7008e0124262805d140918ce54f863294ab126c5534a3d947a29fc0798a54955f126c0f7848b0972012402385f10bde0cc41bd8233040e15542da857d076a10ec21b4aad973a1782527ca4f155d29e6285820694ef154453c4a4d81b2010c0228aad149a03d453b4aa7840e12c4285c50b0b8d2a660248047087e2a62552c1ed1741004e009800501392a8e1cb835e953f01240228520953301643104a97826a09aa548c043008a02d405d81068a2f0cc428b8504951b264c19e4a89891612b42de85a30afa119c1ee4a798b8e12b2527ca7901ea293a51ec0ef01e228f2542cabd14ca03cc5444a8194ca03c456e4a7b82a2054c24445738286) (q (ReplayFast.packedGroup 6 0x285a503cbd517622f624f9c4a108210a1e143827907d5045624b811513b127c6258833f8b7a15242c1833e93df291c25949e98a9603324f3c5bd0965278e2be85050b7a2e6453784ac93c3127c28649dd94c216f24ecc3310bd9275e19b848893a717242de49d1872e2a424e6ca3f04a5272e5cc85909393002c0b749c788ea135a4e1c177029e2f4a2edc5db096122a611a88a8938328b45ad49bf854a2d6a4ddc29902ce0fc24dcc6db0126255a4d8c55f173207ea4d4c48b091e1ffa3eec29906151a9e11a85b88cd312d42be85bd17b119562de84ac8ca7129c214464d825603da31ec12b11c90eb64cf89b9075a26da19fc33f0c5f11c40fd41e78972079a316c4b5092e05c22fecbdd096517d624b849b0f5d0a0e1a582828bab1274514453d888e14f201cc415007102d626580b485f30c8417c42b185720ac22cbc38d0be915ee1c88a4a8aeb08dc2d7451d89ee1472296c4450a59147611e861889f7005c003816e87ef128c2ea43db877611141f642fd873a0bda17cc2b70bf50bce3ee88fb01261a9a176c37f17690a9e1e2801c84cb125c5de84dc84c70ffc310425f84be098c329815f0ca9098e0ad815d0cd1097e31e864d02c218fa12ec135045a13dc135405f887a0f6a01cc499076e1844256403787060b9a007c3910221000600082f900be003c14582b30656165a007c00f01a200e401b800105f209744e989d900ea27741328067137509760688039056e18b40368a9a8047008c25941c9865e0cf20b6c37b06620cf2011c5bd00430dec198816c802313745b084b080030be4131800f00420bf40e4825d064203444e682f904c6003c01082fd0392097406880750001000e28384b280030044001829d05ba01e401b89ef13e609d431789e1004604e4000857b058d0976068803704ba18b403389f084bb18b453f80d100f200ec01b8a35140e27c44e3827504be01cc50c80a30a3a15d415383f7139228da0e4c2fd0022000c14e82fd14fe003c17882f304ba0bf40e48021001e034401b82ed13e201dc4f342ed85fa0bd4010803700ce01cc4df41c985da072223cc47908ea0d4a17ec62d05f2008401b82fd1396003c068807313c50bf6010800f01a20be401b862d13c6274453181e314ce071403389c28393017c19340218c5a0be400780d105fa01b415982b7004200f453981c90bfa0bfc12e806f15b50bf617c800f056e0acc068803d00da29cc12f81c980ca296a0b6c5830679008653f89b0801f0be413180370006003c0e4862d144a0abc51e8a1f00ee284417e8021004627040b689fa85fb26a401b81c904c600e44eb80790c5a289417c82af143e0bf428a8a3d0076280c31789fb027213ec13a8a2305ea01ac4e049a9806e07243168a2505f20abc2fe8a1e85fb072401b82630072266c4eb426580be2fc20e4c06f05f20adc0e4862d1649072602f832b007a0be415b8a5d00ca29a40368a751352072212fc01100060bf414e41c9800607940f1813504ca097c0e4805705fa135a4cdc07901450be64f482f9007a18b40388b408bfb0044001829c85f3034417c45fb8bf60af415f8b528bf72d2c1608b4c85f327a401e803b14a62b7c5688a8315ae295c0f182f9038a2b2c0c3803d00be17ec19385fd06462bba17cc1e3039200f44cd825d05f20bf45454a57807a019452b4a8b95d20af45774a8380de27a2529c06d13d127b61c6830693d708d454849e9806e00f451080d113da18b403a8a3093c700f401b89eb13e20abc4f649d1807a00dc4e88a2b14620aec51949d1856228bc1578a369387271c15789c29397284c1578a188b2f00e401b89d9055e2772158c2b505610e661cc85970a39098e4e580cb04c5273601d8037140e01d44f149c994c60972131c9c91396273431689d084bb0794131825c93a303440368a82939b00dc4e849c9939a272c15b803700ea03444e449cd807a18b44f48a93007a00dc03889cc93d3032c4e545098a1212ca4e5c62d006e272c5478a25018a294a4e5ca8b006e0adc4e580c500ea27a2545c03d1516031401b803d144201b456f4a99890e12062408352952b12b45d881fa9523176c5ec4a8594ee0332540c45509dd29fe008800309260a7a53ec37b140903ce0798bd494eb2b8c15b8ade94e72ba415b8aea94df11940fd4a2d8b7a152406649d18c5a2742158c2b1145928261dc83ec93cb27945044a67885610a41dc83f094c710ac22681e294c315240ff4a5d96820acc59b4a5380da2b8a317c3e90c5d05b61f481c502d9293e24b84dc949b0b4c2184a4b889e014c1854a49846a2eca523c5bd148b15240fc4a4182be2f4a00fc01f096528f601e803714420ad451349f3807a00dc4f982b513d928ee1bc84e0943711345c64a0f889a135a506c1eb1715282e07881f893ff093c4fbc56f0bc927960c28a1a93ab08bc50749bd8a9207ea4cec38f09ad18e63138bd48c6b062c0c38b008c670ee4207462f8006003c0b7462d80be0caa05ac4cf01691896004817c8c470e3c0884621863a0ab230fc4570782102a30ec2f50c3709e416d4619894a13ba0a6c14d02f9159607f80548a830cd414384888a3f0e3416580b080fb01f4077851e88a7067c2a0856508a5185e15284b28c2316f42d183da8c1f1284276460d89561222303c43d0c0d182e23184650c651816252823d0c09) (ReplayFast.packedGroup 6 0x29419b84810115314e1998c3c9423314c50844dd89ba10ca62dc1f30039137e24b84de8023125c0084c5988c60cf262ac38318a9315e43c82391065315619183b298a706440c28a0298a3037c097810a989f12ac19b81f3091131361ca8264824b04bc092421589560852625c1ed13dd31264498bd310010d36029834c988f02ac10741e78922079a622c2350445284658786351421310e4378239105d310611b8235105930fe1c780df06e5138e11a82230b5a138a050c391014130f61c7836c986b0cd41444c1197a608d451a4bd783da07ac4134bab8bee2f6226ec449077613741f58437045e124c6088baa97a32f5c1c08bd0975709e418c82db03ca17aa26ec449186a104c1dd8449086e0c641628451045e124c0ab8c3d07fa0ffc27c84d706ee0e3c1c882db050a12240f48bab187e0e544f781f90a8e13742c6896908c60d7261fc493089208bc27c84d707220eec21b838f05b600640b28285091230fc0fa40ad815a049261fc0ab06a530f61dd8449187710dc18c845c98230e3c6084c3993962f4a5d5c81f100e203c3ef87fd0fde0e5c5d54c3786760dba61ac22f17c128361198a0c8ddf1ef437781750f3113762a3855116be171c26e84ad131530ce20f86e69863129c2064c2f892e126c4354c2d882a206a615c41d083e1c4a614c237049d309e20f871091eb0a5414988f4909f0dec4274a0b94160f72153c4a709120f0c1534c2588e20d7a2edc4970bb51c7e1c0871e9847107c3a24c1b891a10fc60d4c2195aa16f260ec3a509d9306e0b08bbc982f107c37f4627882a107c397450f8936143a1a0c6270681305614a829311e5304e14a829311dd25964b2894c981f014400746eb82c21baa606c3810ff9250e1c083791285302e06b810a8dd71bac3aa4c0987021dea5f4c38117d1301e1c083791279300e0af86e696c30a4c0b640b9947e07ea059c0b30172042a0b4c3eb006a05a226fc4b116c2137a314c061064d000600086288c5b122c3164aa9865e2aa2600c33509112eae1478323175605b25f8c5910b0a05b25f7c02f021d2fb6145816c97d30de449f427381a209ca5ebcbd712912f6e1c183810fc92f5e1c3892697a30e0c48c4bcd86420e541d743ef87720fba109c21b04252f261af891f872a13c2489c91f12252f1e147816c972b2e5425845a5866216922e8c0ab0ba12456004801b0539244e48a838306f2244a48ac91506fa24ea2f4c4930bd12f16475838311f12ef610b855103f211ac232817095470cc45514b6589222d925acc33d0b1616242a885c516b1212624d849910911f761c8844b00a21f725dac16d100d2ec60f5849b04092e961c0837b12c52e860ed824e973f258c198894a973b0e041bd88d0971f0e041a1494186f22502433c497093612644334b8b891615f2329c65309112e2637b84230fbd2e1e20d881a8bfb122c2fe4b7f89222e8210bc5c7042d2d9625985bf13de11ac2824b63898a13ba5a6cba503f527fe4ff84de9697056c0fc4b4981ae0d8a5a2c0930c992cfe0ad89949663126c5584ad7896e2b5a592c57d0ad2094a590cb670b7a11bc5224a0b88ca282a078c0f1139d19361c2864c963f05840af86e4963b12a41e28488961b05840af86e88d8f1b1c4b1837f0d9d1b1e1bc83850d8d2c2e585866706fe200a585c379070a1992583c48b02e12bfe19183ae95fb1a541bc8696895f122c2574933892e12644994afb82b61cb2579c1eb13dd2bc657886b307061b3a578c38b070a24a2577c23716b629d42dd83ab16be16ba575caeb07060e143574aed8716192a575c92507161b22574cae912560e2c3684ae987060e1435a4ae78256179a330c6610fd20e2c333466187060e14330484390860de4422477b8ef20de43bd4ae3892215f235bc6b706f20dfc35c46b792760e1435b45078a0e12b2570c16115bf08dc5064adb83b22b022d4c43f0af9027e04f85a892430e2456d47e786f60e1c490450d86f60e1c3f344ff812613fa1e7c3cf0a192b76149833c95b70dec1c086c295b312645584ad786622a32287c1eb0b6a143a56ac2950b912b4e1bd83811005247e1bd83870702247a4b2c37b070225924f4c12b13d12b461c486ac959b056c39146318c620d0a375c15f0dd52b2e1c0867695930edc24c8bd08f5312643d4451987e60fb414c8518958f12d424b8ab0958b122414581c88bd312ac2f44a8d891e2a32561c161148f291c5ad4ac1824e094a55ac499156926560f581f88b03265426042e9809a173c2c082e88d5b024c4f846ab8d5a2b0435583830d712b061c2838b12291ab61c3838107121ab255fc02d00ad2af6095827c957708dc13e4ab983b2073a4f8c60b13e127a611b89e8956f035c17b4ab5882a12b2559c4a509e118be3178340956312440b84aaf97120f72523c1eb148d2aae1dc8aa9894e1222553c30d06551cde21184190e6d2a960f489ee953f2ec42594a9d883a1f7a54dc41d0d512a4e2518488951f157c084c49702112a2e245848d102d2a0e11989be94ff04ac53ac237137d29ce53383f294df03640bb4a698aba298e06b8176861f0c3c2594a61866a007252ecbe90961296e04689d494af127411b84de94a704bc0314a4b811a035c087430f872216f42e285830b3a0c3a51ec4f709d928d60a78a16945b12e4514c4911549288e11a8bd9173e)))) (q (q (ReplayFast.packedGroup 6 0x204530486d93f621b230ec43703aa0c6430e4737883a1cda526c447149933c600d81a499df057c676c1ed0b6533ae14a805e96cf119c5b34ce9833a088a205c22f02150f0e1e182ab0815248e20282a284f7248c21e8966807700ec13d46398712024c31c834285d311041744ce7889a0fc2672c451192109be58d85b7033e037613780dc99c708dc5d04ce181322752662c2d317fd2e966628389070a252a4a0cba51282252a1a6c44f0699337e116826c99bb06f40f14cdb859a111c05e427b828609ea131c27704c53366189832a9487139c24448e189da11f4218427b84f6290a312c62516ed09a61fe8268915322a44704cd7919208d44464c4190c6238c11988aa94032804418823910e9280611b8235105127e61a58345091127d65ad8862909b233434f80930fa5209e1c78c4086030e4418042a1806a0a8204ec033013905a60b4816a8eb71e943ad816110ad065611a8237104d063e1c083850c8d062604380e4830f061c0c4818f13ea061c0c4818f13f1064e42688930466233a0c4c187032606540c48a0093eb06344fa49af935e05b2517c2b7055e28ba658c2f106ca32aa5b9c12b05d92c960498cb08bcf122c592453f8bce15d202dc05d00b60124022853e95eb010c02384c50992075255ec4490bad0bae2278b72809b013417545fb870a2af205cc1ed0171065e20982b90bf5063e0c78197032a2bd266ac21f049d334e02d800d04852f3e25083c1179d334619983748a33112c28c4ccf803600640fa4ccd88960faa657c3b9195d332e665868907021a12665c3850712222a664c0190672039c652836c998f231c1c28692998b1afc1c086ce998712fc588c41f16211aee1c283810d752bf657e8895070a1a1a57ec37f06f21a22468cafd070a0dfc4684bfb873a2fea660c3850af932fe11a8c8518ad32f64c68cbd136d176615b82bd0bb126d61ca851a8bb317644da4cbd856e26d258fcc2d102902d600a8047000a010c05a800c948b168c0a0ca4508de0f7a09cc139028207e257dc6f5101605743a64787963e2bec3c34cbb88de07e263fc49308552f765ee8ab4936710fc63f45d9936600d42ec48f991f2024c35242a589360a922ecc4930bb130c62158c30997311241e08432996f057c5d54cb5878232ce22a8432957308cc5ab824f033a2ae2658c38916fd32be650841098ff058450545c98b9219525e7c45508152ebe00d817c9623057c5054af988aa14724fec44d07d91206240801c82330c7c08c49e589460e9c278450b8472126c20d81750a162f620c8c31f062e02f20c5c4a108aa10320bac17518fd061e0c389e513f9061e0c8818b030e2c0a0c8caf903222c42593c397149d2c6e11c81ef04452c3e22583f29603011c5e74af796ae08cc5d7418595ee2c24593818516352bde57b819303122c3a57bcb01031a2bda4c3c4f718e613c22f3c9f70bcd1be63ae89870e851ba639d86f902c21ba240bc15b02ba205a3aeccaf19621ce23a3c7470f4e056c3ae474782be05743a34cb1882a1cfa657c41b083e25fa4c3c983082e261a210c421130532b6116810c99570c5c30d4ca994f60692653c1ef0449329608f80e4994711341f54ca1829605f2648c44519212c8616980e694172c842308a0a96432c84256450f8922143a64fc38504052abe1e182ab081d2a262468a8908c2117c5574c9d862e0b6a64dc4510b6104ce099823b04cd326616c836c992f00d413c4c95873a314a556c49d155a16ba649c11301c9054e0d28153086132461dd8432990b32142b4491f8462247a647c38113e132362ae856918ad322e1198c8099130e0c2be407780ee094a643c2c5086132162ae8c809907024c0664c8183da089263fc1ef040931f62288010969f035c2db42b385662d3a63dc333073a0d4a634c389068524861b284308143014c05046b792421ada4ddc44f1375165e2238596986f0e3c61b4ba7889a31a2545c4b516790c162488a8a86070c142688302939b27345ea45a9891a16a24e2c3af138a2e9a63cc37d0a0931de0498bd497372e6c5ea42a5854a12b263ac2cb06d931ce11f8062817302e462b4c7182560e141d84c6f872e16ba636c43316d21042635c04500920dca240c0a50901152e11a854a81630e3c0584ad786f62b5a058cc3d06e602c408f8062978b2f141c0838711dd31a61df816507d92c4e0898ba2943b2c4c0c38a1c980312ac6004bf197e22762286c50d0fea0df43f24c6783da1dba596c15b165906a60d4824e98cb12e43e14b3d896e12e444e4b3988ca2e9a4ebc4a713ad2cbe11a8ba089b72cbc59c84db167909e6024827898c70e04393476f846a08923b6c76d07021dba1d9c38107653186052860c986f038461b460d8666183229fc53f06e10cde1dd83ed066e317e01a83ea82d312140a38168935304745d14103802e040a13cc279003919a62458668850b0a1416d44dd877613722a5c54b03f10d5e2ae85b506ae0892108c491135102fe10880bf0431317624e853698af08d41284b2d974228fc5e94b2b85b214b250cca1916560acc5964c4181be0dba53cc49714f21442508c4a9014a12224fdcc4118ad18d650889fb0c6a2bda62dc15b17a5259646682351121250e4a1896494430ad41608a20890312ac4eb4337877610dc5f583ec82e3122c4338170814b07c462d408b8132) (q (ReplayFast.packedGroup 6 0x246451188848d030ccc26a836d045e0bdc041859b04fe00f463584d30d0217a4504816701491a0619984d506da08bc17b80830546166a32cca8f18cd155e11784d50bf2155a2f2ccd712a5155e199836d05a614fe29f892f0d5e245c56887ea8a7f30543f78919110a18e43584247845e135417b85330456091a299c33309aa133c264839d17f63404216836c80fb08ac26a84c900fa0e745de82fc80fb17e425f822f04561a04299853f00fa08cc11a867f0326024c4f8886c80fb1964299822b045e17e4340807d04b6155c422882f1295155e11785330cb201f412d822b0bf21a040958675105e1afa12dc94d02561b0203ec6590a7e14cc115822f0bf21a0425f835504b601f4049812b13e225f203ec1ed0dbe19fc4f88a5516b601f467e425b8cb214fc299822b045e17e434084d5025a07b425f83550f3617941ca82f701ae322c2af8b990aae07ec12d8c5c8f3719dc04989f110b51966115822f0bf21a0429f81ed0a6612fc199835509aa09442b4856d0a9215742ce81fb1902035c1b783950762196404986d10bca19da32cc94d0bca211229fc533045608bc2fc86810a7e1ebc32c87a502560ebc3d6453f8a6608ac11785f90d0208cc29f89bf105e19bc09588128a7f2084299822b045e17e434081ef09aa2044336812b0a7e0e5417b80d7191a1dba299c22b0a661f4c2fc822b0a661e6c3ea822f0d0220be24e823909aa176c25883950b7a0bdc2ae8b4e8b5f2e6c07b4533845608bc2fc868103da14cc4748833109a27ec2d78395169916be115822f109a20cc0f684d505ee035c4d88ca68a6708ac11785f90d02135419985330ce62b444174533893612c407985bd0b7634342ae8b5f047216dc29985ae8d0312fc4da886f0f621a0404989f110f126d64da87c30cb61ee43cc8237025626fc3e049b5897e0ccc53f89e9012626d434749e993e2228c4f488b294ff29fc41149b58d0619c43468237136a176a4f4cd1303d612744f481b30d19344e41189f1105933ce347889315a222ca53fc89311221a1453f888a996f223c34580930f7d179611981ef0bca15d25d6c09317592d365a685ae977b128c278811d19e51f163f886b3110e230c4948bad12711ab60ca88d88c7b25e431e86da8413082412246a782ae1a9a2fcccb705ba0d54117822b09aa133c26487c50d5a255c465888f077617e40f68d01082612cc4ac89ef0b7a171c503855d0ade01ea356c7c5097e08bc5de88af0d5a1a2a5dec7c5045e344c4878bbd0db5344e3e28cb705ba08bc11581a7144707b426a84cf09922b441dd85f90c9e1a74680841308521b744f783f5046a288c0ac84530b6101ee0f6876f00f603bc62b407b846a01ec5f147c58f8a2072683c2350bb53406199839d05fa128c2788a9315ff04740c447c5996e0b74117822b09aa133c26485f9082612cc2de85bb0b8a15745af859d0f892ade1a486088f8b0ccc2148d0103d21f1422a8bfa8f8b1f443df881f0f8a2adc3b747c5897e0e546648aff07621f14095865e99931ee43e68a49102517e61dd84d307da17cc2fc4cb7887a12fc628c22f1881232634c80931191310636a881512a21ab44c14bbd851e18e25d6c12b01710d261a4808305ed2c765248a9b92a62b4436b4a0194023102299c0d70a65144e54d86d482f3329c1118bad0a2605e2203c3a5080d03a6074837295bb0f046834ad5887a2b52517c38115b90ad615a8a2e859f0b3c6644aaf883e32da090c38502410f0e25383c283170f040c5420d894e2aba099c21b0265046e222820c81d7046c075435789720d5a55dc4b51575030e24780c2954712445de42178916085a303c38f18a117261bd8aa2873307c458e425b8732266a0e8c1d10861095612a825b09ad167e1c182950b9114d62458505095e167c230860686bb173c56b85930a6a0d721d7cc5717be1442190c3af06ba0c84162830093a7274c2594cfd8b7a1574653449f89ee33f20bac49f02e9184625784ad08ce184254bc22d152d14fe095853e9a2305ec0aa4a05866228141af8c0b811a302a56ac38715a9283e2498a0e98d3024c63440f781260e2407b4d0f92d6036436e4c93810e324a686c8cf01261a82685cd0900c60e8c4c34d098742116451e40b181620b5c031839f104d341e22a80bd087211245b44d05891a123c47d4085810a07d2660c4411981340e22e84309a0310ac555842899ff07b40fe4cfd823213c267dc49b095d33a62228a72997f057c2d345ab846233a20fbc4b903de16d209dc39d01bb0ccc28d407b83ee1dbc03d8a170ede037409d45a7892216ac26085a70aa232ee65d83dc84430ed4230822108652ab6662848316410eae11a862d0a22176c2e383ab1559155611a85550bb52ab62b78c568bcb2ab42ef85e50a9215742b78cfb17a915561ca83ab05ee035c65f4537893a08dc0f58491096a15f426084e116fe15542b48563072e14dc67dcc5700fa1dba2fbc5f70a212ac61c08ab085cb0aec1724c15982a23f4148891899f30e0c57f4cf7892626ec6304cf5877633142258a730b2e00b40e08054984b10040c1445b88b613b22d9c415093216ca08cc4f704d604642774bb39766177c2ae858f184a0892074c0e501d2047c1b642e585ca0f5c4784c5998b212c254bc21b152d33ce12184f08a6b0b7c171853494c300c4016810e8103) (ReplayFast.packedGroup 6 0x36404985ae821303641bf8bb281f308bc65b40e38f3219c40498822813b2fdc02bc67f00ae1a8203dcb910139015e11c8672807b27c44374007807a12ac2538495045608bc003807b0a66015c10884d501c603e40848ba50d3e1a3429b867c821312d4084838102e1042634286930aaa2b1a07cc4b50a6613541c2857d0b9a15a45e580f909c20e5417b80d702e21e9207cc4b502e227ea071c4b50422038c3d685fb0d6a27ea071c6b50fa501ee115822f000e14cc01e8495094e12ac02b84b5042201ec3e686670fee06541c4812904f901ee01e84ab045e001c2998495094e015c25a8bd700f61a24592888a80f700f42558bd7045e001c2998495094e015c25a807b164a1b3c36586770a16192a03dc03d095608bc0038533092a129c02b894b128e2114285872080af015c40986d1114a25345eb84b91649015e07180570972080a02bc0570cde2ac43604057870a05c201ec22b045e14cc003833309aa00f41b7839500f6038c108853309a6015c409866f0faa1f0c1c2812b037d015e07c86d1114a015c4a640f999e612e407c83850afa166427f8c71119d03e634786a10d8212e41c08ab10afa172c2fe8ad908c6177c0ab84130db22a3450481cc80f703e4115822f0a6601ea07cc4b5045608bc00384d3091603e412385051732161433481090826232c3e8869d01260d0c67f828b02ae0f5c1f988de821308ac43b40f981f2203c07c84d5066600f41b78395045e001c1d5848b096a0b3c32d40f989aa08bc07c820909aa0ccc01e836f072a341c45040f9800e2b1a01ec0f9031e00f41ca8007096a035c0848497160d0426115822f09aa085c1c283890212096c4634109845608bc2998cc90212178212dc25b1995085e10b86670d121a5c12dca490b5a319a10bc2470702198c104c555199503e6117853301f2082436883810d8108261c28389129903e6117853301f2080e67987c281f3063c117822b0a6603e42a586a081f3001c0c7848b045e14cc25c857d0b3200f41ca80f9102631c433740f9831e08bc01e839f03120e5406b8533000e0ccc25c8ad90bfa172c0ab81e7033a122c2e68bcb190207b428285850afa177c2de822f01f219fc36086d918b217a40e6c3d7163903e624585cf0a5208bc592825b01f2179c02581c383b207320c7c22f007a0e541158533000e063c36f897d104223a4459812b070a12440dfc4b90405063e117803d072a035c1158007096a08445d2857d0a0a17342e785df17322f2c294818f114621e434687c1168a22420c7c18f046a06ce59c876e831f21345ea87d281c71b7c41088b312b6015e25c829e807b015c19984d506da08bc041835304fe0c5401e80d7045614cc00384cf0c12038c209840307f61abc0f481b3096616f40df818f0cd2332c32c8246831f08bc2998cf3045e14cc20980070666135463584b90bfa2ba467b807d1622063c39a41bf8aba122c0df88130cde1f0c1c281c6837f1ad43dc876f0f9906ce11584cf0666100c11785330412324c0f480d7000e06fc0d988110cda1f4c41087c1025608d425a899904f906ce0d9898a837f08bc5d241b3896a12442e68bcb03661a7c633868c8367124425a85cd17962c944668c671121047625c85fc81c7135411780830c12015c199835301ae08ac2998007099e146c1e089f903d21a0418280e302ae06fc65c8451023a06cc0e1862d0736137a0e1c4b515e221342e684c1179615443b781f90f810476574898b042e15440fc881e81c7015c11784cf0666020c1a984d50c120f044fc8189023a1a0428d862903d2035c1158533000e038c1058409197206740e182e515d2262c10b856304521f0c4558b110e1d06ce25a84db092e18b40d9866089b72bc42be8b7f0ad2204433687d30d221f02172c29b09b60b941cd862d115223d44b242e596662cd458282e514c9038e10781e501a6061c3988745031e038a3d6c66d0d6a19ba357c27f062a020c491840315fe083a071c07b158e1bda02bc33309aa08bc04183530456133c35780e301ba18241e089f903ea002453d8b8500ae0fe23d2c7a5105a21b464047a58f4a16dc64588e88f4b22cc43c8ae70d191e6e1198ca68d6b18b41c2865b07561972357c33309aa0db4117808306a6133c0c486af09111ace54e881c8d5f0f04151467f846a08cc33f46918256315c40f45f98b6e03bc62a453f8702199a1cdc247046a332a167c12b193d0a7e1c480931451091e663838907021a5a05cc959070225ea03dc81d0db618f4472898b115e02e44ab4007853e01ec123839b0666001a05cc09301710a7e03d85f9045e14fa003c22f09aa0b3c16980e9000e0a7c2abc32b172d01f654d881880f7091c26a822f00fa14cc2fc822b099e134c03d833305a60eec62780e88a97233c56887d480f701ec359891b0fe2024c3e2407b8d2201ec35787b280f70e5403d83b9126612c42dd85c516be1674524892b18e21ad203dc39506660d54627860d01d207a42f984130aae12cc2a585bd0b8e055c2a4855d0b0615bc1f881fb00f60a2c35a8c6912391abe43f8ad10d05155e3e387b30fe627ac3f8454b83d22a9449c8929110e1acc461812b0a95091e2ab8247066613541b6807d045e0bdc041859b04fe00f425585f918d608ac0d38681124608642428cf70d5d1a4645d87c715a21a42357c9350fde))) (q (ReplayFast.packedGroup 6 0xe3c4d440f3887e10f43ba40f18fc221f4486871502be290420b80f08123035c12d403d83460f240aa4007807a08bc36d803d045e001c0cf80fd01ee228c363894b12c60364264809318ee03cc2a3854f10b616345e585290956024207bc03d000e25a407b80d9007a22ba07bc0fd0386024c0cf812b007a001c07b85271732161453e8c771135070e01e8956833f00f411588e4829f12dc25c87b68213067411340fd807a2072079c0cd029e1e6a048cc8118ce1934118897d12c62e7c5e4403d81e603f4084803d0122007c211822b0e21065624d8a9482c729dc5ea40f3821200f40f68091000e08bc26484d317aa151c2c68bcb02c603cc0ca8a07152a118c24a849912c20dfc06c822502ee0d7c1b18231033a0e5416284f1164625da0cac4c9045e001c0488109007a03f40b180f308461cc2079cbd50a9215a42a885c70a9e167429485110c9a2ea40798c71046212541ca84f11a1d058e0848091007a2f542a885c701fa001c11786b716ba27c432340fd8122042407e8163000e08bc35b89f1007a2f542a785290d7a2dcc49f4163845622da07ec22b116a00f400380fd032a08bc35240fd845e058c07e86a482c7001c4b040fd8212024401e8bd50a8e2f2c0f682250462319c0bb858d01fa13241bf819d120e128c2788395059e0d8207ec9030456236407e84bf021200f40f68091000e08bc5ea854d0a8e153c2a88539179614a42e38ab502c61b2c4af82ed01b2189c397822501f6057c12680650335058e0848091007a2f542a38bcb000e08bc3668163032b03644b0416383da322c633885905ee25ea07ec109007a07b425c8091000e08bc35b8b7e80d3122c4f1403d9142001c0488109045e2bf401e822f13e201a4342403d800e08bc57e8109012208ac01e4069825601a41298a5d0ad211944de4069825603f4258846503f6153c294806881fb16f4292806980d203f2090c43d110904260488007045e08ac2648b0b024204243dc87b10f6e058c3da413f89e2167409f4163825629f42818c710ba6162c1ca87c30ade128c0cf4109901e001c40384c9045602440908007021204ac0ca410985da149c29585290b0a16842b68a7d0f9209441188233027e1e845598108827f0e546384121845e19aa07cc45501790246048813f0956001c1178b0b01f208ac0e181210fee1f24331828102562e240b141c396161f2c40186650fb21bcc0958423075e058c4044121812204fc2558007045e2c2c11580f90242197432f86670c7e070c211866f025a058a090c091000e08bc58580f90972135426980d902421f6c37a84230bfa12cc2de85830b1e05b4082828b05c60a4c16287e910160c240e58a72824303e406c8091000e08bc585822b097213542698209171217f425985bd0a4a160c2c7816d020a172414582e3058a1f543f9812100960c22104c091027e12ac07c84c909a62e2425985bd0aba163c08285a5058a0e5427884ed0462089c0ce8459086e120c14185c08213200411a820902110a063fa87c90386200209fc091027e1eaa102c41d087a14d2048c22b0122232c1158007045e0244049869506620c6446880f903da12e4269820502ae0d4c20984b3050216f21a9c3f314120fb4145869b076a12640614205812603e45e985510b8e08142594319812203e4117822b0632024c4648643083e057c62543198456024446543058932106c25641cd846a0732140c583048d04f620e8509145d02460488093027a0a02179c42907b50a06003822f0d8904f611780910126025404780070d6e03e40f684b90662081425989ef0bfa16f40ab858302da0a2c1ec8281051a0a3c09e82f318a20ee467342f78992115430c85ab197104f625985bd0916069c24c85b5027a13f422142f3845e33a43694281845e33a41794205840a08bc3544205845e108c32741c3872e341a048c091045e1af20b1c4b30b8a16742648617123e0ec2048c007127e03e41028091000e08bc35b81a701b2070c47e812b01b21074211816317a6153c2a485290ad20a020b1c12b01b2096c11883af03da132417b84b1092a058c2cc83b1072a13c44ac41638aba058c11442f7825616f42e385250ade0a06090806904a5070e09581ed096627bc2de85c702ae14942ae856f024208a4129804b0385081607c8007045e0814140893b01b21ae2140c22f11f2001c35b80f903da12e404986c3050212cc2fe85bd0b0605b44f7828b02ae0f6467486c88503108c3254205845e23e400386b701f204fc26484d30cb20a0411882f7012619dc36186d109560cc4278839506be16445cc85bf17a612cc5db81570826081428942f781f2001c11786b711f20a04118865903da04fc264893b108a253425584f1072a1c8421184b313de16f40af855d0b1e2514114836105cb0674167c2c500b10a06640825b0aba15a4039824e84b73214128424797da33a210bc15f0c95081650486ca833f0a04278413f81f2001c115822f027e234425c849b033e081434a865d0662291c598850f0962055c1e983b50b7a1a642c189a719cd081604987d0833f08ac465813f83de126c0d3823316b629542de85bb133615742a9851516ae081429d813f033d08263fb83970fe9080e18c82da836716542c985630bc606ca0e6c25117be2f620e1c19d038506fe442843d114d065611587d0831f) (q (ReplayFast.packedGroup 6 0x145c627803b003a082c106429d88260bdc1dc803513fa145c0b38027015611341f5828b02ae2e9c2498c4f0076007424381e9052e09dc1e185c108a20e5418f829d01aa15b4008862b0846244214ec29d171202340fe85470a9e2d7c2c48a4f0686256229fc41307d6333421d8aa3053b2f1421181038a7e1c9201ac2f7088a0bdc2098a0907720fac0818bbb006a0a72081c2f708262824081851705ee124c20983b907d6282401a8297014a12a400e814313f218ca315c6fb0e4e194431c870e8c53124c1dd8c4e8753048c1d446278972224a0e9cabf03a5188e1ca8c7c87e7145c20983f3052e146201dc3b90952124c28b8413189e27e401d86328c3310f464446098c12186230fc3871289186639e841b1301182620a841f0e81054e0a984348107314c0418cd08bf708b4311453f87020e1c38c453186f60e0444a4529892e0de41cb8b948a4f0e2429f450f8c0a0c7c28e44a5897216a212ec21b04b9127e5e98a3f17c5108611e849e866b0e0c1c08916854f254462086bb07121b220ccc335054d05ce0b9819887ab154c5d8434186f60cc41a08bd487a30cc421043b785b210c21abc053072204320fbc56f01e105e61cb8a3a8187243c47e887b07a2242441b817910f6030c1e8883703de125c35487df01262a52061c8fd10f60f4448483d5018607dc0bcc6b314e2107c11c81ef092e12c453c85bd0b7615742a98179176107de1c783d11a0a08e424b8bd90a4e2a442de85bb072a15742a985b71636035c0ce836f065e07dc1db8357155e2b0c2988bb086af2ab43eb40c390f60f441ea81ef1212125c68284d306ae2404198837b01850f56484887b07a21e7455786fc87a300844884357804220dc24d84ad07aa21ec1ab823912210d5e47e81ef0936341401089110baa240425685bd0b0605b41bd835707a219a21eac5bd0b1e160c26988fb11fe0dec1988a7d02da17f41ea808d05161294281c3910a1d0f562df85bd1a0a134c281857d07aa23dc1e788ea894b14a4484440388ae018a05ec4570c3e0c5405e4025804a100a0d0c4a30341127e252821b093d17a617b890910f6243c25985bd0a921f7c52087128a6b14d41c5838511dd14d635283830d450f361ce83cc89eb128422a84f48a07140c29a88f08bcf0e9403145e3847a334c2ca445b89460e9422d44438886043a066c995019a17860ab85b5811a03c208cc2d3023103c64ea8adb077d027611780f08003000404e42278002089a126c0010499074600081d08163000405845af8002342a24fc001093d02060008080854f000415345ad80022f0a2d5c001192d16860008a108b3f00044c3459980022c022cac00118e515b60008a5284f3000413c455580023182052c0010149146600085188a9700045fa41018002040229dc00117f914de0008bf880c70004031401d8002007229ac43d11e514a621f877287ab0dec1c388ec879b128c55b403f807e0dc21d7c44f1719030e1d783cd07aa030a010c021027614a2299c24f033a14ae0ec85ea8a5323f448484d3178a23cc4878c150a060ed65468463160d027e1ce860480bf0e1c14a83b508c2118c04f805e8a4f2b5432a434f869e32a2287c22f00a6028408782c5169114261e08c6c86bf06742194119888e03e2010c8fd05ee243c0008d050042242443d89010c561f7c198837b0a1220dc252823d0c0a0e5410d8119045608b43b986a902c20364049835f139633fa284c49b06f60cc426984af095a16f42c1842183ee0f440b64021804223f2078c44f00a60752010c901121221ec07882f7121e1f7c0f684b313de16f41ec802081e30bdc1bd83311a0a143c484887b088e134c28484a50982158c0788527121a0f0407c845508660b140ce8421072a13d411885290445149e1bd84d30bf903c61fa852701e114a60f687e08a4f0dec293450986f60cc422384d30a1215f426085bd0ac614a42958a6d117114ae2698b57033a33ec65a890c8a53134c2608563106a20e425083c101f2115421982c5033a10841ca84f5046212bc23282228a130dec19884d3076e14240f789e08a13134c28488388a4f134c5ee450f91e623f44848d050a1e2402292cad513cd144e5e7818b16fa2b72287c37d0a060a54269899302d910e61e084550871142624c84ae8a0710f448444ff8002089c64c801c8057000401544fd871a1772270c19d19c9136e22a860e81cb0e3416984470a360dc45b8833b01c9097611e825c89a712e443d44cf8892135a240c3c108aa10cc262860e88872c4c0884421896e2db220bc157148d10261c0839714090fee224843287af0d5416d41a9846606a45ab43d3846217421e7c4b718f106560f58194877f08bc029844f03ad0ed621e859e875f0f3c54643ab88aa27ca1cfca4d0906146a15ac03317dd0ace15a8a3705662d4a1cdc49909361c0a17ccca9086d0ad617c82b51465050e1df814307d90da63c38afa86a7033c176431993560bde17b8c2b1212108c39c42f7921e10843a14243848628f4124428586d20c5c14242ed95ca019c53542818f2e076c473425b83b61e52126cc010901089e19d83390039089643488e5046622ba104c8df184e23920e5c38315d9070e63b8950833f11241e481a3086502760238b8280af027402b868e82ab2e5c5e6851a81fb1bac37d815d02be1d5207bc1070222) (ReplayFast.packedGroup 6 0xeec24982f30c8e0acc1698a4d07fa222e19982f8856733a41ed82f31722245437e8647108a078410e828b088a17bc42e8493056618d401482270df60afc1fe8ca8856712cc2de8583105a0aca422c49309420ccc379c39d1089191e1ed86fd043a078442e8ce90516191c5dc86348c8f12cc2de85830c8e1c940b68c690de5191e324816d0c8d221e0ad8af2856718ac1da82b291030d0c0b68cb70d8a18e4403487d88821ac456887ee90f31d44634865690e70cf441c866912b11fd625b87f48c97192c2be41ef82ee08a40f787aa90e30ffc5be852c90df24444bd8cf9126d21562e3856f0b7a157442a889d15722352436cc9b19211ea60b687a9047208dc19e8871065e14f2384c70702da1c2242ec41307b5216e50e8b0490af069464847f18fe21da2427c19700411e260d1861c8dcb1e241c0877e8dc71b941c086e284b7096c3a144818892175a21cc3c108aa30c21fcc04700860fe2142c481050a10e2426c455192118862f78842886b0a8c310843484b7096c472475d8826062c3ae46a5852e1a92422cca90901210e22c8062907b0e9c2cf4839923211043bf47f188822212208c3c10892128422a87f101f22df4208418183021ce241bc3c108aa2b746184835926210f44bf47f188aa328465c87f0906708a41728104904f1284224845501f2209c5c6482f887a21020c0c43d0e35050e22281810dfa050a416c6e708821c6a0bac55302e9119e25684af0b7a12dc23384b90ef6168c4448ceb1101209e1b28a3c9043104c08d480390061e523e5c7f103150ade3e5896e855f286415b82ae84830ccc54940ad80c60e9c12080ac90170a641f8480984b210da401c44112691e761d1882685ab0b543c3c45908611dbe4b7843d124d139e01983bb0bde24545c880810f390ede2738c9d08610b6e16d8cab0f0d0a261138288805700ac3b7801c857f0afc023802b076e00723fbc31f1a051fc61e0845509422da42408433183e2d8a3f5c43f0ebd1f9e453843f0ed11f5e3cd87d716ad1036250840c8fc70e0444f47e191420e0444747db90e60e0443747d9870e222a3e0cbe912c20dec4a446ad8d5a1f023ebc19d01ae2ab23eac51f05a6340a3e9c29700391f361ca8451073d10361e08a5916d210323a0c7410f291f2e21f87888f93117c30847c7954e0c223d6c7ad13051f161e3876f99e21dba3e0c8a511ba08cc42e47b1804e0ae2144c2d905111eb621e89348f53015c1c4819383261e966218235046e208a3d0c1a517fd1e76674844504f20be23ccc40108651e1e22c84f28f07128c22c8c1c8ef712dc25c88968edf0b445ff4757897222aa079c0f30f1a11044964741887e260a397c4470581175e2eb870e8e5b126c34947158d5612ba387c3c103311c0e4fc840e8333275c0cc801c856f0af415b8b288dfb32846128c908df733a413c8058858330ec21942bf886610d4024802a856719a439342af94260abc50a4197832e0aca15dc2bf0df60b0415d8a1e8df7289c15e8b3a85730ae45138b47056e2d0a375c32312690afe5a38a25057e2cda36fc38f141d1b6601087e28da322f414a88c68d9f10f433446cd98aa2e4c5ae46cb8cf6212c56887aa8ccf199c42543d18b060f42281ca7d02da023428146c7808e010c0ea46c38082280a360c1570d351aee1c184ae8cfb19f4603837b12b91ae63a483810e991ad61c1887e8d671ed41c087b88d5f08cc3cd80ef05491a962258a67161d1a8e1178053061d1a860af89948d3f2cfc3bf469b83ca0efa34cca830f7d179e2bd827906990e9e1d385e68d2f11041c3828f07691a564d987568507101c141469188be1a4228cc3f30a31101e251840687e70ef41f9432186f20c82187c381061d187630e84328717107c67742e987160ba2349c381095d02c619980b08d2312ec5b345d9858217622e5c4b90b950cde222833689bb112426e468f96762d0c1578b468d1b21641c0884a8d13254c1c089728d0b211c1c088568d0322241bc888a8cff210c1c0884e8cfb301c4a24677915a105445345038516140a33ac3810e5919ce40683810ff519be01a8b5b0f5519b601a8861082a2192332c0350cca1c12188c03510c2107c382424386220c4c12143858cda1af41c289488cdb0e041c486cc8ccf2b4433d466588362192331c1eb1055197e24d849910bd19765e9899510510df63f3891706fa24f230fc49b0f510cd619a861f1249196e5ed87f7070e1fa2322c645107a0e1c422464587060e0441d463f8c8a21141c286748c5718fc1c4862a8cb300d460b884683a7074c0e742b18712024c3184197832e0ac451582bb14610ae65108a2505722d02326c1570c9919560ad8712876b192c1da464d948e20da325c469067919161c48aca8be72d6c2e3856f14ea01cc614453f883a030a293c549167d145e604877b06f61e0a1f9c29719990fbe648805908b20b6a1a8c5270cc60e143fb4219970e1bda01dcb8506a2086201acb89041a0bdc1dc8035082600ec22285f301f100ee28b82f707de124c1dc8c4f08960a6414b83f3014a00ea057c39d015d0fbe17b841307720fbc0ab853e8c7f1c5c1c586468c570e1c3224035806a08321f3c3e704990f0e24c8988853b1cc41c08724841b0834389841b1215083621184190e7d00d601a82f7053a104c1dc89fd02ce11341f58ba70926))))) (q (q (q (ReplayFast.packedGroup 6 0xf0e21e8936838704540178984822b125c25a82df005e045420881c3080a1a4c22941c3805e104424b84b50d7612d45ec85bd07861b3c6618720822b070c017896f125a2f642de85830c6e254408a80b112cd114e4418aaf0e310f0e1c383c283870b7c01781c2882310f4208818088831aac21e86b1058624621fcc6d515a225421e1c43d15c5070e0e183f907861046557888483872f642de854915d619a40df81c30da90f0e0c083c2880b21fc557871687f310f41e1cb110c5619a21b3c29510010b7e01789df0fde0b7c1b343ab8fde0b7e407805f0ff9045608a852905be05b21b3c02f10290d263f682950ff50cfe611898485b730cc3c64245936620020eaccc30cc1065e09a8cde830f034c0c340db999e1502053c19701a61a3a026c04500920dc2017c2f303aa00cc017844d0772339c07c89a3048900be01981e510ba013401982f303aa036c0178487077227f44388ce707f2113416d822f03ae268c29684510806029c25985c50b3a166c1ca826510dd0b6e17981d50772339c226800705b500be22683b919ce12a42498097005e0916003864681b700cc0f280da83df08bc36f40db80660bcc27c81d5089a0ee4673800703ae1b7c06d41d599d20bcc22283db009a0ee4019885d048a0a2c0ea8bd103dd091648a833e83df12cc2de8583048a21ca0eac28b0952124c25f8839059220b425985bd0a9215742c1833d065e11c45a581ef0fe21dc40ea86f308221dda19fc1a51965098e2288c868477160c325420f927e067453741d5988a08d40ce886c826712b45ec83c281ab07c4688407b885227f2019cce90bde0f6c0268441177210a403d80b1026a21c45c889150bde1114055825d01aa00cc04082790b8214b40c883a90802311a03dc04d07b604cc2228ce904562ee422083bb0bde124c03d820f01b6075411d8393016e095605580d4847701ec214823b01560ccc62380d5080a100405b89210b8108ee11d854b08060b5c218420f99d211141d5413387b633a40f7804d07b604cc21484a919d22e4448a8493071e139c09a822d19d20444017833e82671104674891507b61114026849305e6098c0f7813304aa069464884010692083a099c4a9077617bc22284930c1a0ccc099818906de0d1c201850884c701341c9844507760f6c6748915034a10dc6488cb106ce098c2e0444184360132208c4410f2d0eae11582db81b6075a0f7c3bb088a10a448a885708ae186c0d2843682b31bd434986f0809b21740ac8ce90516013416d81ef07b50b86425802310a50b6e322884b10822164429886b17e214a4170866883df1bf421481bd877621c41d5404d809a17bc058415990ba126c0f782db08a612b41ed8159037a1044214445382b221742f7849b095a06f41dac4f70f06128c41e42db83de0b6c026822f076a1b7a16dc04d03de0e3c42e849b095a11340ac8493171a06f20f7c159093621740f782db07b6211421441ef891620b40f742db90ba056424d84ad037b16f42ae81bc83df12b42df872b079e1c6a0dec7450e1a081c2708b1a82c7116c41e415999d20f6c37e8159043a2ee40f2863482b32174229804d02b2113411783bb19d218742f784bb093612b42de85830aba0674145853503de2c6c50b80d70462182c0b184f7011a06f4098884300c610c416a82da837b08bc08381bd04d9182e4b5816d12b114d644c816d111d114e0268159045e1b7c57a80b0876b0eec67484930a6a13e20acc3db19d21bf40ac821d076905660268ce9051612ec42e860b045a1114249899d09ee126c25685bd0a922cfc2ae87970ed22eac1038b1b02b2142c229460b893612b444385bd0b0617e63bf816d0f0915de5da87fc8977126c42e87fd095a16f42c1865b19d20a2c1dd83db09260cf4197865287eb0b242fe43b583c22e4448a863500520cfe0d286fa85931d4422087ee8587024c305833f0959091623485fc80af071c3da404d809a199c3d5804d89360f6c2148ce91722245414584450776015c42e8493095a16f42e2855d0b061674355804d03ea09143438cb70592209c161891911fa1af44ac85f912910b2611586ab05160e4c30e8881171a067458d895885872aa419e42458d56217424d84ad0b8615dc2de85830ae20f6c21483f519d20a2c40787df0dee19ac3f787fd0d9a0c8c1a1816d01ea0b0c1648036809b1aac42e849b095a16f42c1854919d20a2c02683fd048a0ed434f43fd8e4a320c327404d8916217425985bd097619842b883fd19d20a2c407866b0ea21fbc191804c897712ec407866b0ea233043f74687952a2a140f6882a856711340eb4245907221f443c419989721a1a0c9c0d9100d015e15981990326015c003849309f213f202bc2b3033208740c98ce907b611140038bb90dfa0eec4dd828b0bde2174249861d0f1209140ce82f30e1e07a425985bd00ae15742c1885b04461c220c9cce907b61114003842901f20bd4323405799d2111415985bb16be16f42c181990516064c02b816d18d221543d487a2807f0b4c526838d1a060c7c030803e81cf0b4c5268cc50346007411380e70a36021c521419999d20f6c1dd849303320ccc329c915172207d4329419999d20acc5c883bb088a001c3c481f507b617bc2498429033200bc323c1e503ad14d648a8b9103ea09021fec4d30a6a17f2159c44507b6) (q (ReplayFast.packedGroup 6 0x219c25685bd0aba060c2238057072208b41a482d3149a3314681831f033a0c4c1b88b9701ae0a2c01c89b302ee1da2124c8670492145c3b487510b0612341ec424993660eac25283f681ff120c22382d30a362c8407f8b8113d9002602b8131024e060c1c8800915160b5428b82490bf90b5625985c50b3a16f44d982d507ef1ee43e185d30f6d002622382d3149a33143d08403000216640048d0301ca0dc42b285f087c3111c1698a4d0812100c681434980ae0e4424684b30b7a160c2c783e11366145c12481c706910f8625985bd0b1e160c02b839107c20fdc16ac4a512860b5433f43e18f720f843e1440987220b4c06f837082e3219c02b81710b1e160c24689b30a2e0d241eccced038e0f642fc43f78e9a1d543a484090e9505c61d88a8b075605c21f0c7b508121eda01cc3b100721d3c3de867309490eae56987fc86931d943b3876b08121d8a148c7eb0d421b9a124c3cb0fce1fac16a87968247048c1244183896616f42a4801302ae060c2d182911975060e1d584b30b7a168c009815707960f1c25d83490cb6273c650843903050d2625d83e1139e112465a83488757004c0ab83ab07ee282a1fec01b13910fde1e5841107850afe0cf82be87a32f546058c808387070c409436786ce1eba1e3c16b00250b7e06c85c8854b16c43e68a90829f32d4650818a80af0b7c365849b095a16f42ae82a500ae0654049814f11961abc65b42a5829e0a9436541938936064a152c49b0d3a1a2c0c9c233054a01cc2834057829e1b2c02b866b093612b42de855d0fa21efc3eb81930f350f1652b87cd0ae90d4625985bd0bfe17f425b877885c3125c24d83670be9053e0a782df883a06661e580c2832f1154206414f878a053c170819708be126c31f85fc832f0b8416f8057091a12b42de81970d6e15f425b84b903322b4444442e185c2126c33342e180ae0b7c09d84ad0d0e16f465b854917a6057c1ec83fd05c1066625b819885bf0b7c4ac8ad10db9053e1e283c706a2015c1e88197029e17f20cbc4f70456113c1c6819709f90f4624687fd0f561efc24d84ad0b7a0f4409d8806878f0b7c40f43c5878a26cc3af8c0315e50f1616f83b1103e015c09d814f161617f21d8c43f0ea10d9e4d9876084c72c9c13185ec85bf0d9c5ec85c50b3a16f42c785830a920b7c1cd86a107f90e6e35b866b100e1ff44078a7d072e172407783b086cf0b7c02b833317b216f42ae8b2101ae16dc34587bf15a2223a16fc63f0cf61eac161884a85b7293428d845118990b565ec85bd0aba081c58d8451033a296202bc3cb00ad0a46579882e80af0a4420f80570e350a46148806902ae2bcc0348157105e282a148c7ef00af015c0348157087a14fc505405793b610f402b41d582ae122c188833f096a1602094c1ed0cc5047625a875680d314d435581d5025200d4148811d00d2015e02b84b2852304a401a802f08820642034cb1100d2024c38b411d823a1a0a102c09303fe0f6431741d5887a0754588862b087a07545888129006a081414a8129006a04743834209878216820eac2d503aa04a401a8209087a00bc102829100410b560948035087a198410282950de1082621e86610cd20d9c1024129825207541048129083e0b5424d84ad0b7a1524350802f0916064427342d58f3e20bc5884209841207540944209887a04a420f8205052219a4588802f0db1072e0ce8c4482531c6c009802f087a0b5420a81cb05be082432787050e7e04a460d84550eba0b6c6508cb885bf00bc4ed412982521d1216ac62b087a081414a82910dfe134c67d4129891604a455d420589161844230845f0c0506ae21e81aa838726cc3c541ab840a0a443e440578d56122c02b4191897620520c2c09300d301a422f846b1529060e3fd834913a503561e280d4822f0f1c16a4115809a13fa009c11509ee004c11e802f029a2a5c0e14013822a004c22a8115030a0b7c009c1150306061427b8013047e183c2248abd0322018a009c11509ee00bc0a68183030a06ac08b8257047e109c0098ae500c611241fb853707350fde470830d073701d45a341ab805e04540a681c3030a060c11681ab0b2a13dc3c14285822201fc4d44197818211d42d7418788fe30f20c2c11509ee0fdc22a801313ca210a0c1c02f022a05340e1818308b2178c27b81e3032d060e08a802f029a0a141fb845301e6244c0c281830736119a0c2c3c1106e30c45d78c9c8307109c0c1818504ae061a229c115094628f20c2c183084e078c0c24285822a13dc5fd414d806a1be43ae84a108aa0f0465082850866132c0a641c3805e125408a84530a3a00bc2a0854b1622045422981c30456184c210454b897606fc22a815f03da16cc41a4541822a114c0e1822b005e18dc2104453805e114c24ac62b030217f425c870c88a714d4229815f0d22330c24a882f0b4d125629a845302be2bca229c115038614d427b802f092a114c0cf817d0a8210e430f44958a821254540861e8a8312ec330848b095a015e2de8057091619842de84e700be198461087e88a6b00bc1fcc3f91029139e0e387b2897710f43f7445388aa0b7e22c80130b29070e01781c301e60b7c588840593661b9a16fc6610dee03cc3a8815d1511070e0178739005e03cc5758815114e172c0ad878c822b00bc17b81c3022a0b7c1e18b110e89) (ReplayFast.packedGroup 6 0x112411781d7177e013c06a430992a20e044b742d18a621a02028c05105320c22113ccf5077633140d1853d0532089a148c2990aa9054e2b7806717c9044e28b867d03060eac33f8ae1128502de11f89e480ff26e440e4019845e02dc4ea835700fe0062073c391069a14ec1b640b7816e026400cc019077626ec2f7814702a6007205bc019045e0e44029810f022617bc1dd89bb0926177405084f901ce110c5288089152500660298391089a006c00c800b052e0b442f340a18bde0d9c1dd89bb0bde08bc05089d506ae01fc05b809d19d2068c3e940b78bde0fa4148814681430e442268493016e04c41df83e9014216b42bd4367826a0d9a172cc770a8e16345e5810505ca05da208c1570ade16d2048c091011a2f542a38549179615a42998a1681230e44029822f13aa043c0938090881b08d4029840d0ad215242ae8bd514963202206cc5717c6049c0ec8357077e035c3534409810e07d20bcc49d047205e21b1c9af18dd0b3e0ce82cf06c5071e24881c687ef21a41c5c00910c1092e374824b102e2c343a9424b8e76205c3c741f78d4a00ba0f7c22d092613dc18e403380661f7c209890f006a030c32683da8067243c3ef887b03da00cc0ab89ee806721ec0f78911006622dc3ef802107ee1aa4487802f1896092c47e8905191e12cc04681f70b8d092e3b986550fbd00ce0f789110042243c24983f70d5208b427b831d0066055c3ef8c4b10f507be487838b0fbe243c5ec85bd0a9207bc0ab8bd310f507be0f788b70fbe0fdc354890f17b216f42a4802f10f6281c046813513aa1dcc62d871283df243c5ec85c70ade24142f487130496136427c85bb16be0fdc354890f08121dcc0f78901072e292443d4409965e21ea1fbc3f70fbd101e1c482c2880728d45ea43f7921e2b4447e438b8042244424b89090fbe21ec1c58712840b0e2410243f382ae004a1bcc37911bd0f8e3c281db0e55051e0b38165003902160a3808487c312245c280870b550f663be8acd0ff10c1e0218049060d00fe223803e84430b14114819d00b1072e23781cb04410ec612c8058874b102407243a18b7a16ec2c78b5f04c503ae1698cf5014203aa1bcc73903b61e321b8c12b07650d9e1f98ce106cd0dae249829705320f8c052824c86cf2e9c00e81670a3100f60b2803c866f0b4c19b42678666099a074c38d05a603a2133c4930776099a1a8c3bb1499074618a81d086930f045b48798863b0e4460c43138dae0c4c40c431b852e0a6405243138126254a188c6f9084e2c0a185c1e105ee10ac58142df891a18620d9c235072e0b7c06c81b2860325e417fc38112ad0bee17d872106f61ca217dc3790e3d0be6606880e85db23641c088ca85c3076c3a842cd87960da41c082e102ba0b32170c6e302be1ae216ac2d50a5e1b9a16ac15d02c21bda168c7c706590b360b086f0857f25f41c0895a85230b44050427390220e043ff4271919a0e0446d409b845a04d404d426d896a189a075c0eb0aad099e16982f8849325e4375890e848b0e8403141d5888e146c16981008387318c39a4183973a060a0a5c8130702200206ac1a3022900a60208b7700520c2a01ec0d503e2052c01e419381c20afa0b8c487049905562a4855d07a1054e0d1809c82031fdc218400d8012015c1e5800d0202277c0a9831082030404006412385a20072006c3cb0856015c006812302a9054e3608a468247032406789d4801b12cc2de85490326111c09182d302a603e4170800d02e1054e00484b30b7a15240c9855d079605ac10e8427135a2c241b485fd070221240a987fc82470f2c09180c2832710fc14883b0830723141bc88c682e32c1c33484b90f8626cc3b5400d80120b8425f84bd001a0a943d286930d59055602980d10299048e25985bd0b06048c0aa843f0f0a2d843bf4155896616f42ff83510bfa26cc3fa40d181a2032c4ea4153936600243b684bd0796054c349875b03261d9a0a9c7630fae1a520a6ca2700ca29aa091c51713660eaa08ac38f186e045208fc33302a90026004811f083e0f2c00989df029a040c0c081d4823f015c09a80090796047c4ea808d13be2704188411f8012040620f83cb13be0c4456186e681d7111c16680eb02a503fe1d08c7481d7111c16683130601003e22387d48013015c0c18009001e04d401cc391089e030411684f716de2dd402989d5195a01fc01c89a9149a13ac28d400f80ae04d400740b386360c74279400f801213dc02b8183072208b400784d7024603fc669823f0166178c1d2851f080e03ac23c40b3845a13dc1388391020202cc1d3840708f1003e02b822d001213dc09182710306003c0c1800909ee03fc1e582ff05f6047c2f141238796002407f84f700ae060c1c8822d04ae048c26b842b1355048e2238182823f116c20380c3084a029a07fc00909ee015c11681e304d9003e065800e8073271c278811f0a6e2e8c1b583068013015c09a8057030600241e580530057275421580cb05d900361b381c30e5a09143c040098306015c006802b024e002407f83c1096616f42e2859d049100ae006818300ae0e44116803907920f0443384ad0b7a026c0158099021603840b8409b8136303a01cc00d0306015c116834900722dac09183e0807300e4006818300ae0e441168349149a115c0f1840307c2047c13982668073))) (q (ReplayFast.packedGroup 6 0x2ad42e2859d0b7a163c2c18381088e1efc252875100e201d440f407181420a2c2bb833316420a9403880e9010e08c4109409d902a206c55a85c50b3a16f42c785830ffa30b402f87ef0702027440f84f9096a16a43a8800701420a2c2bb833303aa11dc27e40a18ffa0e04064811f073502763e887fd185a017c3f7800d0956206c55a85bd0b1e160c1c080a10276201c2bb84b7051616a43a880c9013a19aa051c815017e2a743fe881500be12cc3f785bd0b060f04051828b0aee0ccc08c80ba81471ff440a84b30b8e15bc2e2859d0b7a163c2c1805f0fde1f441c08003019219ac09580a2819301b40298597100d02fe3fe8815001200d402f84b30fde02fc14585c50b3a1ff41c0844715f20f0440f80c5023e201a062c331074102fe3fe8815001200d425985bd0b06017c3f785770666027c1e080bb85b6207a050c0a10b7a02e633784b281431ff409d8807066212dc050800109ee1f4440784c9098a150c2c1858f0aee01b414587510b5220541dd811b19d2104c0ab84b3061e171c025856f0f7e202416286f7020a076c5d0821f0371028627b880f0fa219ac09587fd014200d425985c50b8e16742b780a380ee0dc2050c7d10cd604ac34c87aa813b04ac30b84b3046204fc2e24079888a21341a7850880eb08ac0ef842080e3039c311851a80db0cc4281406b872208bc029810f01390196224878680070bdc032816b03c201ac1bc878d11be1ce440a815b15e60c4443084a9096627bc00185c303d208c405f853902e501ae17b806505aa01ac0368751141612cc2de854914821f9a036c06505ee01ac16a816b00da1f44170830a80db019417b89b280d7101437b406584b605ac125830a80b7001c159405180da280c0288071163101465bc8065159e02ec02d8a8700d62a8403c8051162e2c5413a80a30a2a15e4163406d80ca033c567406b80da01ac58c406d80ca02e4567406b85ba0cb2032c06700da1b0c52f405180ca2b3c03a8a5f00d60c34028832680eb02841778b1900ca01d456740a180ca2b3c0508075163101960328a5f018a0c341778328818b2c6405cc071019e280a032c0cf00c901ae0358b1881430c34193405185de014202dc0c900b6280a032c0651405016e062806d159d01460338a5e804b0d2c1a2802480032f443e0813b17a2016c05c805100b60004050818312860b4433e8233093a0bec0ed8af709c227fa028c00100b6080405081a7079601440c181dd022502e600080a102060bb405c829d0fae156c671410380b62f4400080a10fb6040c0988ce313ee0f1202dc05b0d19014614e80b90fc20144209810917a2111c00080a1097e0bb41848b2f046a05742b485670b4615745af81cb07b904265e882d3000202841a8805908a2067417681db165e08d42b489ff0aba119462240518fc20a7408480a103b62f440d3833700a202e424f82f8826322941c0889280b7016c01a830080b70c0402d829c82130004176405b85f20004050815b00b6312c3ed405b82b612fc0ed805b095a11945a5854d0a7215140cd80650375016e0ed815b097e16f42e3854302a606ea000c00117a1014605081a7059a0da41c083d880030144180818d006a000405081a7097a12fc02d81030386125c0ac89b3175619d41ec405b80a20c040c680350002052c5ec85bd0a9204c417c4051831a04241dc8377070a1f04249800100b602840d3822917760144165855506561f72028c0a1034e0e145dd83b90896124c1bb805b00a21552114c7c102120ee4225837709260634000805b06020fc40fb8290831b1f0408480a1034e08a426284c305a6129c0c64229860200241c2822d0612124c18e4001870a1f0427b844705a60e945b78b71086210dc61f80008213042414e414b8d12330c0a54131814212fc5888c5b0451042608483010612330c17c41098fc20e140f780b906020284084897508362f642de854918b60be2084c3850f8207bc05c844b0142069c180838112aa142c34684ab04cd040e38583810e0d0286098894102060e145e886e50142042433e4131870a040c5e886e506ee04c402d80b081cf0b4c526848301ce2c82098c44f00720ebc060813108ee210c52642298fc622320c6c3c11115040e0818bd0821f043c0ce8a628207063417f8102831b040c0c686e4821312fc084418d866a0e0425f87fd16220a72081c6e5020625040c6813b057d06361c2818d04e208bc1bb840d04e5040e08182ec82130eac58882fa82071b9419a84bf02061acc588870a82071b9419a838500a6040c1178377097e04241d58a0b02ae08a2084c6e502120e1419a8103097e007c34d8157159204644064109870a040c084801f102504261178bd9039a08d42de85c7024e15742b78357049e076406b81090bd5007e0f684b3003e27bc20885c6866b0e1400c83088207040c1804229813a075c0ce808d01e2043c534856883af2f542a38bcb03da08bc04e83bf033a076411489cd01ae049c1ab418d91220e04451410385da00d41c2810312260064006867c820700d41a6864506ce0cd4017865b02ae075c4ca8a0d020608cc2a3818d07a90d9e1a6841f02050d3601a838500320d3400686850d122bbc1e2889f0bbe15743eb434d870a006401a81190cee2c7c006809104661a120aac12702a9075e0eb87d91105075e1c086b481ab) (q (ReplayFast.packedGroup 6 0x11400a8005008606dc08641a184ba002a090c19117a604820cbc06902ae1524245857d031306440c3cbd3114d04de1b4816a8017002c28e8009030e1be402ac6d5001e101c4a8400b80aa11640058069026e018a005c4590016112402a8cd900c608ac00a8005036e0c1a02ac4f7016d002e00781870016008439b838b00160024579825f15a20f62005c00b0a1e0caa005c50f006a061c21583c7032e002c0c4827f16f601541814189831200820cbc0210856061c2878035055a062610d81db0571061e2158af9030e11240a74187810610ac072c1970a25036e27b84490182271c421859509dd020e1ce808301b611cc27b85950b3e13cc23f879d1085036e16b81871a11020e27b84a309e208fc072806902ae020c302800915d6136c32f81bd013f06445238175107d02161648bd30fe1020e24984f7013e2fec0d0823f010602141c681ef079a0ee46804085810a00ba041c4a3192a0d6c041818905060902042c4a30926036c216842f088a11541208435010a31ea0e1c1c3001d091600085fc846f08dc2b7824f00e60942121cce90a5a18a4017829904f108ee405802e8467060c2de8035091615f43348b3c8453059c4dd802e80f708a4242807a845312142268ce7044f11ec5c684f701f2209c3c182f10c3508861bf8bcb0b1a03641678176843f0b14098420387c6234a0fec93f15a21b12035c06b0ab603c20efcbd315e620920eec471061d076e02083528397129c31941bd89162a8c0de84b90f75070e094818083330234035417f891e301209ec15b023d03a6200817e818700341e5800101862524609819911de1dbc0e540c381d2030c615805e81870f2c06180e903b600040068057034e107409e8293096611b44e985bd0b8e10ec2d1855d0ade0f7c0ab88410eea08bc0e140e9801a066441d8b5b0b7a20ec3f280e90e2d06660cc841d000206aa0edc00903b6232c006800911820f2c29f805e83b70024000800d117a1b444a488b5087a072e20e89d281ab03541d1824483872ae444241a7879606ec0d380028377002401a89b3025905ce0b9880e8037006c0dd41bd898212bc2a8866d132a2c7a0ddc449079206ea0a4c44902de05240ddc1a3033506e65a88b55057a28e20dbc4d102de1b1a091c0490245066e2198203086d0636249831b07cd020e1ce808318f5062e1de8c3482d705ac4074183806a12ca0c0c1f9025905d621e886082e72f54450416b97a622820b0c1130039057611784ce82b30064113415382be047a0a5c43d070632fa0a0c5a302be050208fc7310dee007c0468725191e1d0a00fc6f70e4a00043a18ad10c9e054c388801f0e0a2d6c52385bd0b8e055c2ae856f023e1a6c0a5411f8e3600bc39c8181052a047a00fc0010dee1d0c392815315a2193c3a18035096616f42a486f70e1a071c5e98157003e00bc0c0401f8dee1d0c01a84b30b7a15243868bd302ae10ec2e3856f0e22180400f86e7000606d41ed8ce905e6093c18d834907a5054e37b87430e4a2b443278001045a054c3828035096616f42a4855d0e1a071c5e98157026a004c03583910dce042c0d88a6282a71bdc3a1872515a2193c09a87250e86126c25885bd0aba080400487390dee2b44327822d02b21d140a983910216035c2db870c82a7054c37b41598402002439c86f703de054e20b802e82971c340d486e6827f0184121413186f62f9a07fc38d01fd04b6007881c8257115c66d411f891e08ea089c4490f11043e00d8288821311f41db4105837a062a081c49b15be08dc0ab885d0a0d03f600082c3129103d62c1858f00d903be2498a1a81d70a043a240e98a921a82073c98b046a2392071c4190065032607181fe817f317c1f640bb81b20b9205cc493155502be3a386ed0dc2058438040a181fa1cf43c8815b103102761e0835e80ef06dc0fe400f8ffa003c3e8880f017217142e3859d0ade00de0968077076500462c8855f1065003e0388011006e003c03cc4f70926115426d84a100f1003e01b80110ffa003c403837b096e01c410c82f3013a07bc1fa409d8f7e003c403866b01b201c41dd84450ffa202416281050b2216fc25940378456004427b87bf001e201c03887fd0c26203c01b81ef0cd6036405c85bd084215742c784a30f56169448f8ca6806f003c3fe87ef017216f42c180a30aed004640f80710776111400788070ffa203c0628510801f01c424980a10c26003c01787bf02ce027440f83bb006e0e5400885d508a21eac5958554806f01c4007802f0142027440f8497096216f42c187fd0fde0e1c057833d08e2203c5c785c50b3a15c42ae87bf02ca059c08a866b006e0c8c0194037876603d40778221006d02be3fe800f0fde028e147803281431ff400787ef070e027440f82c90c59027603883bb001e00bc24986130f7e0274263838f0666128c1ce824109e2136c1188aff10360dd424c82c505b2028437b8167060a15542dd81750f55028633587bf09721fbc038848b05921d4438a82e90516208204ec0710f7e12e404e882107761ff400787ef070e00bc249861305fa02bc12082d9010e051c1fa409d80e20eec007802f09260ccc25182fd07c202ba007c13b05a601c41dd8cc5071a124c30980eb05320a5c1998555001e1484253848914f61022038c80f0146027440a87fd185a017c3f7800d1036) (ReplayFast.packedGroup 6 0xf4200fc3bb0452060c2dd8b5f0b7a15242f78493000e18a400f815702ca04fa00fc3bb045217bc674802f03ee05640b0401b8036007c007801500ae060c2de8549006e2524450816b18ee085a01bc01500ae060c2de8549001e00dc520811e806f223c0078c8f002a015c0c185bd0a92003c08f8a41196d009640780fd0d91006e012801b05e6055c00781830b7a152400a8082804b001400d8015043a0bcc0a1805102ae00943778a47007619c2012c01b05e6055c0078a4703da19944f74021880e19ea00dc01b08aa14b4251884d006e32bc18a8021092600143e581a502a2009201bc0210036213422283b9092600040c185bd0b0603540d28399028a0cbc4d383f08043006c00a8455001e067c0108183048616f42a480c0804311540cf801b077208a40028015001e11142968493029e120420981e913de055c03483f105ea079402d401b80420054000801b006a060c2de85a30b06007c007803705262d84203833d08da0f7c0ab815f00d204643244037801e069c0c185bd0aba00d400a8001035611541e0877f12321af41fd8119041e223a00fc015054d006e00a8057054d005600a801b071e0134058401b873a005600f8001002a00dc00c802f003605f40ab81050086011425984b110420864231828b16b1010e4478849035e04b201bc015003e030c000848b0ef6017c20980370b9a173c583858d0b12126c32f865910a201b42894037803e030c00288df003e030c01b85bd16b6218201bc05f0826005400f80c30892000400280370ad616fc5ad866d0cb2214407a8512806f030c3bd8001008600da02fc015003e030c3bd80050892000412284b30b7a171c2b7803711be010e021885102ea03d441f40438aba15241178043019a03d44024043813e055c55c88a6806f152406189491196211c3fc810d019a245a00ac0050006007c00a841310ba03940ab80e31036291c43240158966171c2b785bd0aba001400f80371196010c00a40378966171c2b785bd0aba152400f8005006e003c03c81de806f16f42c18549003e05b41458ce902ae070a00fc01f00be006406a87c5000a17bc1dd84470306171c2b785c50b3a16f42a480010946003c052815702d62f4c01b8876814b124c0c185bd0b0608ec1f880a5158903560c185bd0a92003c3bf80db111d017e00f800500be232c06481830b8e15bc2de8549001e223c5e985e117a903263bf81a712a1017e096801f088e060c2de855d0a920004002805f02ae03a406482b7114206640b940c9800a000400f844700be055c0c185c70ade16f4647808d019208bc07a89d501e20354363856d11a60cbc07f40e9888e060c2de848b038e22842be84690006035601a86a280bf060c2de8549006a05ac5b281830b7a15245e980350fce07e4117805303b9007e0c185bd0a92000400f815700be03540748aa317a606fa074c7b3032203a206ac157030616f42a4848b01aa031c04284e681ab17bc1dd849302ae059c0b2812d030616f42a4813e80bf044c0c185bd0a92007c0ab816b006a000402f80d509260eec2f780f3010a059c0b2800f027f07e40f4824c81e7055c551800e81ab060c2de8549006a00040c480e916ca1eea00fc113000a060c2e3856f000200bc09f801f01d210ec079876f032210f40b48c8f11be18dc06a808d03b22b040a640e9897203a20b4c1830b7a160c21e896702bb2f1c019401f827e12e401781830b7a1524245857d0ede06445e9801f12590536117838f0c0e04442058843009e064a00fc02f091615f40c88c8f011a057c00f413f805e2284442803500be229a089c949022612e44474113830616f42a4812d111e2f4c0ab802f1232043616f895081d3060c2de80011715036e62d811e818f060c2de8549006a00bc0ab80c68193001400140c7810a2d92060c15701072f4c65b81fe80f72f4c06440798f0a226442981a911a5005600a812c8087212c3bf81a9111d0056579884a800b001400a844d008601ec01c807880f7104c0a7820c80f3005400283bb045208ac226849301060bcc6748113044e175a022c5bd0a92070a021c51d047a00d400280150456086c2ac82130842311c03d804301d2009c0a6403b95a2208a00ac045000a01e400a82f30ae6181411e85ef0776112c25184930852333405f816900760632022c005008a01e417940b7880e05b436240b38efe101c32b4045800a01e4106803982ae2a7c0e140318772072c5f983ea802b020c002802f04b22eec1f7400b97d6066a002c4f7016e0684005822d09ee00141c885dd016a0ed2002c3c7002a112401c800508fa13a42d68430800b00e422480150342002c1168083027e00c400d800500c500c6116839101b5001600281b70181005600581350062002c116808309ee005466f826b00c602cc084847505d60114009810d07fa0a84063410989e20c7c27740c789422e8c2138107018e213a01cc00b010613dc224815d002a00e40318459022e13bc08484f2806300c40aec135001505260e3800e8063002c27b80150b2a00c40ae884308ea11dc0de4031801600c40278053002a165404184d1021a05220dec4ed062e01920a4c01b047d01160e280128063002c0418045072206f4083801307fa00c40a4423f822e00720dec00b010601141c889a9021b13ec0094045845a0a146564015845a)))) (q (q (ReplayFast.packedGroup 6 0x311c05584870752027454c83ff1921009e2f78021030616f42a4802703d20c6c67481570301009e010821b004203441f48157078201e400a84a900d60cbc0f080cf0036111401981830b7a152412c816b19220e841ff80eb004e0aba068c021078201e400a801b088a00d4674834905161744011823112b227444a440cf82560caa01ccbbb03ed0086010811f0066108c01c40cd87ca18545dd8072818700241fc40c1801e229c5ec85bd0aba15245d580a707e502de62d878c813f006c0048984808f037400a400d88922f82004c0c3006a0034292804700122212023c0470002060c2de854900120f2c04f83f30241027e0c181490b79011e25c800d030616f42a4801b0012122c02383c30afa0e1c3f98bd302be1c72023c00d006a14940c185c70ade0024460804718ad00360048919030616f400d826d05be2522004c00d006a00240ab800f0066060c2de8a45052615245e9888e8013027c004869b013e003c00d8033001a060c2de85830a9200d40608293016e0504328864300921902060c8cb111e006c007800d030616f42a4803514820124393409f801e003401a83cb0856086c0a98b08809b08b41c8809e801303040268009030616f42a482d50ed22f4c00740cb86da0052060c1bb009902f6245857d0cd2319205bc2050712061205ac01b002a060c2df848b079e08cc1be850d06f6330c38b403b8b96055c01d40b386620e041ae406d8076055c5e985470a9e16342c4806c81631d44049877e814f2f4c5ea8157033100960128702814b009426740a1804a267204fc0250bb902760128ca8812f00941754095804a313a047c025012d01e6012860c80e700942aa406f804a2e32035c0250911010601284d709ca1222015c025090605c2010c041005621740198ce90516008400a802300d62522020c02b10ba33a41458021002a008c020402180560eec00d802f07b63314169802100321e840a88333004a293413481d48083006c4ac4021805621740968021003630bc25685bb16be16f42c18549003633a414585ef005e217402086bd0dba02dc0ac80b3167e047a020c85d003600bc225840712b20bcc020888e80430084425402d871a0052015c0c3005300ac019802d005219e43d38ad1108d00b600d80ed00de232c41887cf11c607ac01689c10b7a16ec04780950a9215742c18553140221d45d885db09be29e409c839508a201cc0b6828d0a0101ce00a826f073e1a5c45f406f803601bc3d385f3103101be001801b089208bc500802d0b7a171c2a4855d0ade1974127815703b2073c0ce8a17105208dc455406b864a14a2016c51113e900ae035838b0936002401584b10b7a15244a88c830da900ae015802d00d60bdc1fb80050012019c5ec85bd0aba0e4409a822d032a023408580d70b6e12d43f3824480cf218c0508af2805b0f1c015c03300d600ac004802d0e46108c02a402d80122b4436a402b80d6002400280330056218c39e8b5d0b7a1524016813513aa02345ea88aa805b00cc002873d0846126c009815719da22aa015c5110b7a160c0158025053604d4009800900660bdc196842b00ce0aec05380cb068e0d2c1a281b9170a05bc01685fb002a0e5c4928bc7129100ae029813505ee00aa035c0091029019e069842b03b5017e0198423023d016e019832d17e61ec2028cb2d023d01265ec85c70ade0734023c07317c5005602d8049008e25a4469811f10a6017c10180150206201a00ac051002a25aa02fc96900a20064017880702ae2bcc211803280b701244b4811f12ce003413d8b11100d012602f896700a201244b481830b7a152400c802f02ae016c40340498f0a25a40c185bd0a92047c024880680bf017c08f815f100d017e4038969030616f42a4805b97a62262023c05b12d200144b58807008e226202dc899100e259c4b4800512d6016c42e81570bed016e0128967077611142f7805b12d200144b58bd9175616f40ab8583002633a41ed823b0f8a00041458429008204f43ac87790392082202dc96900a200640178157000a25ac40385f7113101065ec85bd0aba081c0208b1a807700ec0eb405180a225a202bc293006501460fe8806809b0f2c001404998b62262022c19f02450106228809c8053080402b88df0be600a400d833e805300a400d8201032a015c2f98312805308042f9805700362062012c02501a60094067899700ce01044c7402598fe0094028898d00de2692012cc7f004a079410d8493063100960f1802503ca0114249803308560bdc4d5826100920cac4db8249009a00a44c683470bb20eb44d08733101e057c4b84029899a132c014404d806611dc23a804d081d01260228475099602f2012c1e5016a0114249847509960024024801300a210ac01280bd00c501363128cbc804b0794249842b1356098401980610656034c0688cbd004a0d1c1d6404983ca00240248045092611dc0ab8bc11862114402885b1009a1e9c11c87ba80a3124c17b404d8012124c5d58af3105101260f280b5008a01244c5800909262612024c4750986058a022c493084e124c37c81e5135609844cf825708ee130c265804513ca0122022c1e5135609844cf8257008a11dc23a84c30996018c0848049858233740338990808f2abc08f404588ee132c0238049086d010e11a827c807702340354037846a) (q (ReplayFast.packedGroup 6 0x31dc2a3858d097207b459280ed087601bc0068033077618e414584291945018e02f80b880bb2f4401a8005023e056c2e5801280830674009812d005212fc0d183b5074e002c012804b008200cc036808e8083012c1d38041002a017c03d80cb00fa018a020c04b03da010406b89c30022055c2c2824680830e9c1dd822f013e0174031856d0152102c0568125010202640fa804080bb017408b808b0039003e025803f025a01ac1bb8094801b0ddc26384d101f2136c162839500e60034098800e80d7012c035819d0112004a04dc0210176002a044c4a3025a131c0428089046201542784089807e100a035c0350096135426881e503a50036098836101b20032025c4d100ce0e44044806b0066012c6488059109a11641eb8429050d012e044839100d600d40ce8013005200cc09684a30096019c263809b04620424011800b0ada02840ab81c117a6270c2a380d70b1a041c098808d05c60d02050c4a3098e13bc22a82f28137019c50b855f173216145e98157048e002a035c08900d610f400183bb009613441c88067025a00d400d800b004a004c26e823503da067450b84e30ac211442c9821f08610226005806700d60844025801f096e02ca035c3910045012e033804b0136006a025c39100460e5426384a309da13c41c8806706ee02240148033025a002c009845903da15b401c80a3068205b404685870b0a01ac2bf801100960d64173408980ce021e050800a80d7135408380f70112021c1dd806a8143028c56b407180e201e4041409f856a29841f8409d8662002a04dc397003d025e26c8013008a0094048812c812b28b4009406194fa002a02ec06100ba0742047c07f011d024e1c380a30685005e03f802d0f42020c06580171949023e02f80ca802b017c02a8014810b0d541c9401586de0052041c373002901fe169801480fb0b5c00a407b81be005203cc2d9002901ce1b2801480e30ce400a406986760052033c38f0029017e199801480b704ec00a4055873a0052029c0e1002901262a4855d014d000e0018982808b000c073403f800601fa01ec003137100e60018248806b000c401403380061eb2018c0030e8100be00182248057000c31e4029800618ea012c00311c9008e00189348043000c36d401f800625e200dc0031315004e00188ae801f000c448400d80061afa005c00312ad00260018868800b1e54001c00f000a017c004800b001a000c00c802f02ae2eac4474005800600340058019005e055c00d88b1000a2f4a004c12d001a000c01081830b7a15240058019005e055c00d8bd3116200840c185bd001a000c2a4800b003200bc0ab816b006a05941dd82290bde11240628015022a0e541328451165601ca001c013001a006c005800300121be406089848027004c00a809f003e000c00486f9114e237c11a89d0803f000c08f800912da228446b841b0091004e005838f0012002c006822f0036000c37c8985114e04b446f8133046a07340aa85bc801b004c006801b0006002400f88190c12019a00fc013000600244bf8023003e004c08f8009060a142c2de85270f75008e009800d0006047c00487a7105202bc42f841b1755007e01480138036000c10681330b7a15241798157001a047c0968bd302522d2c3b4400d80360024006811d030616f42a4811f091600042be800f016e1f9a006c00307761114006800305e6006c01583bb17d61cba006c429017d002e005806902ae004c007400b800610a408f80330846030c1dd800f0016000c08d83db0516055c00d803f026600542de80230a92312400f800c8017003c001811f0012002c012841b0da62b444a7402580160092014c0090f19002e08f800b02b6004e04180058aa2171c00d8003000900364ca807a8017000c08f82f30f26195c0ab830501622772002c05f0265000e0058009005200c40f881e9030616f42a4800b0782047c0068447007204dc3d0800305a6001400a8013018a032201cc00d025600c4005801b006a002402a81f303e2025c27c809b0656179a012c00900a9004e004879116962062006c00b004a060c2de854900160024006801302ae061c038400d8062002c00481830b7a000400d811d032e08bc22481e90aba15241e0848b114e13e42be80a1032200545e98157001a067411185e5066200f2018c0310072001c22383c100f2005400d8095095201ac19781830b7a160c2a4800b001201141c88053088602340b98a7d0742254a022c01b0b762d7c2de858f0a92002403e82631292203c364809302e500e601883c1001601e4254806b065e00e40c185bd0a9204da01cc4470782005400d81830016002401c403180620f0403c84a900d60f04224800b002a0cbc05a803d8036060c004876f00730e844c24031801600961e38002801711142f7802109520f0400583db023602fc013818d063605ec01240278952016c047820b0061002e0108027005e002c0b3802b803600040c185bd0a9200bc0ab8085006a031c05e400b804e00bc1f4844500420f040158039019a002a015c02f02ae17bc01981830b8a16742de858f0a9218a41e08165028e05ac01582ab186a043c2e082c5002a0e540988cf91231009e01086290782009c114804507fe00f431485ef003a0dac0918c34808b011429640278042006c09584450952009c1338349042a) (ReplayFast.packedGroup 5 0x4b40f68ce90516002c25f82b10c6200840468135007d00b6008802b003e08ac0118033001a006c00584bf001212740518039025a07ac1588631004202340338013026a08e4088840b138a035c1ca85b900be055c06589a319d100ae09680110056004c0118033001a006c005809b003e0e5c09a802d068202340188bd302ae00fc004823906c500fe674821b17720952018c0110046002c2a7858902b900b614582e319d204c40ab8c388057004c008800d0036002c008801f004a06cc00bc007001a13e4010804b014900460098011000600c400b812d0016015c25f81ed0c720084318813514b5005e0088031002e006c04b80210026000c00580570c7204b200bc011000612fc21d812d001600c402b802b004a00b4010801303da01243188569011a27540938016805b18e4009402b88760044001812d001600c402b84bf00ea13dc0268129007e18c200bc0410a56094a008c0110042002c25f812d007e00ac0028013077607b400b833101b20884291854700ee03ea015c12d002200840058029087600ac0094011825a00440f78013003210ec00580050036007c016804713b20b141d88ce9051605b42c5855101b5011e2c88b9901b500b61dd807f008e01643d0802d020100460968025002607b400c804f0016001400d805b027a07e42a48b990ad2004402981ad19a9014e00981ed009e0064002843b003604f40fc854f0b3a16242a38bcb0b1a016c04e801f0016285c118816d0516046c190839509ea10a2027c019046a001402781b5036201b45f1404f982206b424f402f80f2062c29682ab05521172016c15100c5005e02f8016805700ac05d802c80570eec4dd8c770176151c03f8bcb086e06740d1817701ae01c404180690039003e030800e802b14145cc80db0009003e00984b9001a04b45e884910b9a2f2c01584a3001e005402a805f01ae032c64081e7046200bc0ce84f10b82131465a82a2805700340438022801b004c0158035025a10ec027806f00ce0084006800a809f008c09681ed009e07ec2a785890126002a027c06b005600d4019812d00520234029803d045e013a029c03500660eec0158053025a00a42b6803c80a701f4032404f88160444029807b0c42013c296819f00f20072036c55b142d018601483b4805701cc2a78589001604b40158035045e00cc00981ed1732004406b8061011a01b2039c035005608bc039402b801600d4019812d00420214077802b031e004a039c12d002607b40058331006612fc0fc81fb02ae0234674828b00da035c0088585067901b60198035005201b41da804a80db0eec21d810b025e01043108432801b))) (q (ReplayFast.packedGroup 3 0x2340ab8135002e002411c817900ce0f4200bc007043609545dc8a72802304b4005802118ee004a002c12d0016008c1c3848f001a003c00d84b5098215440028c5b0025001e0968007007a0e140068094800f003401280070036003c000812d002600ec0968001001a172c096813d0009001e096802509b212d4005848f0096003400980450022008c1c3817f008615442b18127006e001c02e4011802602440288004801b004401a8011003a002c096800d0026009400d801f175a005a00ec01100660eec014802b001a10ec016803102ca059c02f8629003a01e4017827707d2009c08085c080630044019802d0026) (q (ReplayFast.packedGroup 2 0x2c247800d098215442b18003014e04b2001c0070006004c000800d025a0b542e54007801a002c24780050026000400c84b9002a04b2002c00f003612d4011811f003e0014001812d05ee052a002c11f000a1134003822b0016008c1c3848f001a003c00d84b50982158c2a8812d0022004c00f8a2d0b96) (ReplayFast.packedGroup 0 0x25a004c0058001004212e4006829e8003004c25c8001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21274 : (runProg 6 (evenMask 217) (s21274,get4 s21274 0) p21274).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h56 h64 h76 h84 h87 h90 h93 h107 h108 h117 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u15 := (R u8 (R u7 Z304 7) 8)
  have u23 := (R u8 (R u7 Z305 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u12 := (R u76 Z546 76)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s21274 := ⟨⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5381 u90 90) u106 106),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1341,Z6807,Z1341,Z1341⟩,Z2646,(R (R (R Z4180 u56 56) u84 84) u120 120)⟩,⟨⟨(R u65 Z422 65),(R Z5534 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1700 65),Z7076,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2957 121),(R Z4966 u93 93)⟩,⟨⟨Z689,(R (R (R Z5684 u56 56) u100 100) u120 120),Z689,Z689⟩,⟨Z1971,(R Z7512 u28 28),Z1971,Z1971⟩,Z3323,(R Z5096 u84 84)⟩,⟨⟨(R Z967 u84 84),Z5856,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u62 Z2360 62),Z3677,(R Z5276 u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5417 u90 90) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1464,(R Z6841 u28 28),Z1464,Z1464⟩,Z2682,Z4348⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R (R Z5569 u56 56) u93 93) u112 112) u120 120),(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R Z1763 u106 106),(R Z7217 u28 28),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R u121 Z3055 121),Z4990⟩,⟨⟨(R u71 Z748 71),Z5726,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z2030,Z7673,Z2030,Z2030⟩,Z3446,(R (R (R Z5150 u84 84) u106 106) u112 112)⟩,⟨⟨(R (R (R Z1049 u5 5) u23 23) u53 53),Z6394,(R (R (R Z1049 u5 5) u23 23) u53 53),(R (R (R Z1049 u5 5) u23 23) u53 53)⟩,Z2441,Z3764,(R (R Z5317 u90 90) u106 106)⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),(R (R Z5461 u56 56) u120 120),(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨Z1598,Z6901,Z1598,Z1598⟩,(R u62 Z2792 62),(R (R Z4907 u84 84) u93 93)⟩,⟨⟨(R u76 Z583 76),(R (R Z5605 u56 56) u120 120),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1837,Z7364,Z1837,Z1837⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z5020 u106 106)⟩,⟨⟨(R u1 Z825 1),(R (R Z5766 u106 106) u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2161,(R Z7749 u28 28),Z2161,Z2161⟩,Z3525,(R Z5186 u84 84)⟩,⟨⟨Z1108,(R Z6721 u28 28),Z1108,Z1108⟩,(R u121 (R u117 Z2544 117) 121),Z3861,(R (R (R Z5338 u90 90) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5496 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1649,(R Z6972 u28 28),Z1649,Z1649⟩,(R u57 Z2939 57),(R Z4941 u90 90)⟩,⟨⟨Z632,(R Z5641 u124 124),Z632,Z632⟩,⟨Z1927,(R Z7447 u28 28),Z1927,Z1927⟩,(R Z3234 u64 64),(R Z5058 u84 84)⟩,⟨⟨Z882,(R (R (R Z5820 u56 56) u112 112) u120 120),Z882,Z882⟩,Z2319,Z3595,Z5221⟩,⟨⟨(R (R (R Z1230 u84 84) u87 87) u120 120),Z6779,(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,Z2586,Z3883,(R (R (R Z5361 u90 90) u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5396 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1368,Z6816,Z1368,Z1368⟩,Z2658,(R Z4256 u90 90)⟩,⟨⟨(R u65 Z431 65),(R (R Z5543 u93 93) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1706,(R Z7128 u28 28),Z1706,Z1706⟩,(R (R u121 Z2964 121) u125 125),(R (R Z4972 u93 93) u112 112)⟩,⟨⟨Z700,(R (R (R Z5695 u56 56) u100 100) u120 120),Z700,Z700⟩,⟨Z1975,(R Z7529 u28 28),Z1975,Z1975⟩,Z3337,(R (R Z5107 u84 84) u93 93)⟩,⟨⟨Z974,(R (R Z5867 u56 56) u120 120),Z974,Z974⟩,(R u62 Z2367 62),Z3713,(R (R (R Z5295 u56 56) u112 112) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5425 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1472 u30 30),Z6850,(R Z1472 u30 30),(R Z1472 u30 30)⟩,(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R Z4502 u56 56) u100 100) u120 120)⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R (R Z5575 u93 93) u124 124),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R u107 Z1802 107),Z7294,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u121 Z3059 121),(R (R (R Z4999 u56 56) u100 100) u120 120)⟩,⟨⟨(R u8 Z772 8),(R (R Z5736 u112 112) u124 124),(R u8 Z772 8),(R u8 Z772 8)⟩,⟨(R (R (R Z2080 u72 72) u112 112) u120 120),Z7705,(R (R (R Z2080 u72 72) u112 112) u120 120),(R (R (R Z2080 u72 72) u112 112) u120 120)⟩,Z3456,(R (R Z5165 u84 84) u112 112)⟩,⟨⟨Z1077,(R Z6550 u28 28),Z1077,Z1077⟩,(R Z2451 u112 112),Z3782,(R Z5322 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5468 u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1605 u87 87) u93 93),Z6920,(R (R Z1605 u87 87) u93 93),(R (R Z1605 u87 87) u93 93)⟩,(R u126 (R u117 Z2807 117) 126),(R Z4913 u84 84)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5611 u106 106),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R (R Z1897 u5 5) u39 39) u53 53),Z7399,(R (R (R Z1897 u5 5) u39 39) u53 53),(R (R (R Z1897 u5 5) u39 39) u53 53)⟩,(R u126 Z3203 126),(R Z5036 u112 112)⟩,⟨⟨(R u65 Z847 65),(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z7782,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,Z3564,(R (R Z5198 u90 90) u106 106)⟩,⟨⟨Z1118,Z6733,Z1118,Z1118⟩,(R u121 (R u117 Z2551 117) 121),Z3866,(R (R Z5342 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),(R (R (R Z5506 u56 56) u120 120) u124 124),(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨Z1654,(R Z6996 u28 28),Z1654,Z1654⟩,(R u57 Z2943 57),(R Z4946 u90 90)⟩,⟨⟨(R Z650 u93 93),(R Z5652 u124 124),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1949,Z7461,Z1949,Z1949⟩,Z3255,(R (R Z5071 u84 84) u124 124)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5835 u56 56) u120 120) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2332,Z3615,(R (R (R Z5232 u56 56) u93 93) u120 120)⟩,⟨⟨Z1235,(R Z6783 u28 28),Z1235,Z1235⟩,Z2602,Z4056,(R (R Z5366 u90 90) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5401 u90 90) u112 112) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1389,(R Z6829 u28 28),Z1389,Z1389⟩,Z2665,(R Z4292 u90 90)⟩,⟨⟨Z457,(R (R (R Z5549 u93 93) u106 106) u124 124),Z457,Z457⟩,⟨Z1724,Z7139,Z1724,Z1724⟩,(R u62 (R u57 Z2972 57) 62),Z4980⟩,⟨⟨Z704,(R (R (R Z5706 u56 56) u100 100) u120 120),Z704,Z704⟩,⟨(R u71 Z2012 71),Z7586,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3353,(R (R (R Z5124 u56 56) u84 84) u120 120)⟩,⟨⟨Z982,Z6094,Z982,Z982⟩,(R u126 Z2394 126),Z3737,Z5302⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5437,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1553,Z6864,Z1553,Z1553⟩,(R (R u117 Z2766 117) u125 125),Z4532⟩,⟨⟨(R u76 Z574 76),(R (R (R Z5585 u56 56) u93 93) u120 120),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1821,Z7301,Z1821,Z1821⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨Z787,(R (R Z5744 u56 56) u120 120),Z787,Z787⟩,⟨(R u57 Z2089 57),(R Z7735 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3500,(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120)⟩,⟨⟨Z1083,Z6610,Z1083,Z1083⟩,(R (R Z2477 u44 44) u64 64),Z3830,(R (R Z5327 u90 90) u93 93)⟩⟩,⟨⟨⟨Z291,Z5482,Z291,Z291⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6926,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2825,(R Z4920 u84 84)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5625 u112 112),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u117 Z1903 117),Z7416,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u126 Z3207 126),(R Z5041 u112 112)⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5776 u56 56) u106 106) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u107 Z2228 107),Z7815,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3570,(R (R (R Z5205 u56 56) u90 90) u120 120)⟩,⟨⟨Z1125,Z6743,Z1125,Z1125⟩,Z2566,Z3875,(R (R (R Z5349 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),(R Z5513 u93 93),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1658,Z7047,Z1658,Z1658⟩,(R u57 Z2947 57),(R Z4952 u93 93)⟩,⟨⟨Z654,(R Z5657 u100 100),Z654,Z654⟩,⟨Z1955,Z7474,Z1955,Z1955⟩,(R Z3260 u125 125),(R (R (R Z5078 u84 84) u90 90) u106 106)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5841 u112 112) u124 124),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R Z2345 u125 125),Z3620,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R u121 Z1276 121),Z6788,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2611,(R Z4084 u106 106),(R (R Z5371 u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5407 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1393,Z6834,Z1393,Z1393⟩,Z2674,Z4328⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1757,Z7196,Z1757,Z1757⟩,(R u57 Z3020 57),Z4985⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5714 u56 56) u106 106) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u71 Z2019 71),(R Z7592 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3427,(R (R Z5141 u84 84) u112 112)⟩,⟨⟨(R Z992 u28 28),Z6313,(R Z992 u28 28),(R Z992 u28 28)⟩,(R (R (R Z2423 u15 15) u39 39) u43 43),Z3759,(R (R Z5313 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5452 u100 100) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1566,Z6881,Z1566,Z1566⟩,(R (R u117 Z2771 117) u125 125),(R (R Z4700 u56 56) u120 120)⟩,⟨⟨(R u76 Z578 76),(R (R Z5596 u100 100) u124 124),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1828,Z7332,Z1828,Z1828⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z5014 u106 106) u112 112)⟩,⟨⟨(R u1 Z814 1),(R Z5752 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2126 121),(R Z7745 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3512,(R (R (R Z5180 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z1097 u30 30),Z6702,(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u121 Z2535 121),Z3854,(R (R (R Z5333 u90 90) u93 93) u112 112)⟩⟩,⟨⟨⟨(R Z296 u72 72),(R (R (R Z5491 u56 56) u112 112) u120 120),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1640,Z6940,Z1640,Z1640⟩,(R u117 Z2865 117),(R Z4937 u90 90)⟩,⟨⟨Z609,(R (R (R Z5635 u56 56) u112 112) u120 120),Z609,Z609⟩,⟨(R u117 Z1914 117),Z7438,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z3211,Z5050⟩,⟨⟨Z866,(R (R (R Z5787 u56 56) u106 106) u120 120),Z866,Z866⟩,Z2310,Z3579,Z5214⟩,⟨⟨Z1182,Z6756,Z1182,Z1182⟩,Z2579,Z3879,(R (R Z5355 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R Z5519 u93 93) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1692 65),Z7059,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 Z2952 121),Z4960⟩,⟨⟨(R Z676 u30 30),(R (R (R Z5665 u100 100) u106 106) u112 112),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1965,Z7499,Z1965,Z1965⟩,(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,(R u62 Z2351 62),Z3663,(R Z5269 u106 106)⟩,⟨⟨(R (R Z1310 u28 28) u30 30),Z6795,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,Z2640,(R Z4132 u84 84),(R (R Z5376 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5390 u90 90) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1358,(R Z6808 u28 28),Z1358,Z1358⟩,Z2647,Z4196⟩,⟨⟨(R u65 Z424 65),(R (R Z5535 u93 93) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1701 65),Z7077,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2961 121),(R Z4968 u93 93)⟩,⟨⟨Z693,(R (R Z5687 u100 100) u112 112),Z693,Z693⟩,⟨Z1972,Z7520,Z1972,Z1972⟩,Z3326,(R Z5097 u84 84)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R (R (R Z5860 u56 56) u120 120) u124 124),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,(R u62 Z2362 62),Z3708,(R Z5285 u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5421 u93 93) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1469 u30 30),(R Z6842 u28 28),(R Z1469 u30 30),(R Z1469 u30 30)⟩,Z2686,(R (R Z4360 u56 56) u120 120)⟩,⟨⟨(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R (R (R Z5570 u93 93) u112 112) u124 124),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43),(R (R (R (R Z515 u3 3) u12 12) u15 15) u43 43)⟩,⟨(R (R Z1764 u100 100) u106 106),Z7232,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,(R u121 (R u107 Z3056 107) 121),(R Z4991 u100 100)⟩,⟨⟨(R u71 Z751 71),(R (R Z5729 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z2041,(R Z7691 u28 28),Z2041,Z2041⟩,Z3451,(R (R Z5151 u84 84) u106 106)⟩,⟨⟨(R u117 Z1056 117),Z6470,(R u117 Z1056 117),(R u117 Z1056 117)⟩,Z2443,Z3776,(R Z5319 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5465 u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1600 u87 87) u93 93),Z6911,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,(R (R Z2795 u53 53) u56 56),(R Z4908 u84 84)⟩,⟨⟨(R u76 Z584 76),(R Z5606 u124 124),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1839 u44 44),Z7371,(R Z1839 u44 44),(R Z1839 u44 44)⟩,(R u126 Z3200 126),(R Z5029 u112 112)⟩,⟨⟨(R u65 Z840 65),(R Z5767 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z2162 u44 44),(R Z7752 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3528,(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124)⟩,⟨⟨Z1110,Z6723,Z1110,Z1110⟩,(R u121 Z2547 121),Z3862,(R (R Z5339 u90 90) u93 93)⟩⟩,⟨⟨⟨(R (R (R u71 Z333 71) u72 72) u87 87),Z5498,(R (R (R u71 Z333 71) u72 72) u87 87),(R (R (R u71 Z333 71) u72 72) u87 87)⟩,⟨Z1650,Z6976,Z1650,Z1650⟩,(R u57 Z2940 57),(R (R Z4942 u90 90) u106 106)⟩,⟨⟨Z638,Z5642,Z638,Z638⟩,⟨Z1930,(R Z7448 u28 28),Z1930,Z1930⟩,(R Z3235 u64 64),(R (R Z5063 u84 84) u106 106)⟩,⟨⟨Z887,(R (R Z5821 u112 112) u124 124),Z887,Z887⟩,Z2320,Z3596,(R (R Z5225 u93 93) u106 106)⟩,⟨⟨(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),Z6780,(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1231 u72 72) u84 84) u87 87) u120 120)⟩,Z2589,Z3885,(R (R Z5362 u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5397 u90 90) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1369,Z6818,Z1369,Z1369⟩,Z2660,(R Z4272 u90 90)⟩,⟨⟨Z436,(R (R (R Z5544 u93 93) u106 106) u112 112),Z436,Z436⟩,⟨Z1712,(R Z7130 u28 28),Z1712,Z1712⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4976 u56 56) u93 93) u120 120)⟩,⟨⟨Z701,(R (R (R Z5699 u56 56) u100 100) u120 120),Z701,Z701⟩,⟨Z1976,Z7533,Z1976,Z1976⟩,Z3339,(R (R (R Z5108 u84 84) u93 93) u112 112)⟩,⟨⟨Z976,(R (R (R Z5872 u56 56) u120 120) u124 124),Z976,Z976⟩,(R u62 Z2368 62),Z3715,(R Z5297 u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u126 Z1541 126),Z6856,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R Z4504 u56 56) u100 100) u120 120)⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5576 u93 93),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R u107 Z1805 107),Z7295,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 (R u107 Z3060 107) 121),(R Z5002 u106 106)⟩,⟨⟨Z774,(R Z5737 u112 112),Z774,Z774⟩,⟨(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120),Z7707,(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u100 100) u112 112) u120 120)⟩,Z3458,(R (R (R Z5169 u56 56) u84 84) u120 120)⟩,⟨⟨Z1079,(R Z6562 u28 28),Z1079,Z1079⟩,Z2458,Z3813,(R (R (R Z5324 u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5470 u56 56) u106 106) u120 120),Z247,Z247⟩,⟨Z1606,Z6921,Z1606,Z1606⟩,(R u126 Z2815 126),(R (R Z4914 u84 84) u112 112)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R (R Z5614 u56 56) u106 106) u120 120),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1899,Z7404,Z1899,Z1899⟩,(R u126 Z3204 126),(R Z5037 u112 112)⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5772 u106 106) u112 112) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z7798,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3566,(R Z5200 u90 90)⟩,⟨⟨Z1119,(R Z6738 u28 28),Z1119,Z1119⟩,Z2560,Z3868,(R Z5344 u90 90)⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),(R (R Z5507 u56 56) u120 120),(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨Z1655,(R Z6999 u28 28),Z1655,Z1655⟩,(R u57 Z2944 57),(R (R (R Z4949 u56 56) u90 90) u120 120)⟩,⟨⟨(R Z651 u93 93),(R (R Z5653 u100 100) u106 106),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1950,Z7463,Z1950,Z1950⟩,Z3257,(R Z5072 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5836 u56 56) u120 120),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2336,Z3616,(R Z5234 u93 93)⟩,⟨⟨(R u57 Z1239 57),Z6785,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2607,(R Z4060 u90 90),(R Z5367 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5402 u90 90) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1390,Z6831,Z1390,Z1390⟩,Z2666,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩,⟨⟨Z459,(R (R Z5550 u93 93) u106 106),Z459,Z459⟩,⟨Z1726,Z7153,Z1726,Z1726⟩,(R u126 (R u121 Z2996 121) 126),(R Z4981 u106 106)⟩,⟨⟨(R u71 Z733 71),(R Z5709 u106 106),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u71 Z2013 71),(R Z7588 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3413,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120)⟩,⟨⟨Z983,Z6146,Z983,Z983⟩,(R (R Z2396 u106 106) u112 112),Z3739,(R (R Z5304 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5441 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1554,Z6867,Z1554,Z1554⟩,(R (R u117 Z2767 117) u125 125),(R (R Z4640 u56 56) u120 120)⟩,⟨⟨(R u76 Z575 76),(R (R Z5586 u93 93) u124 124),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1822,Z7308,Z1822,Z1822⟩,(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z5010 u124 124)⟩,⟨⟨(R u76 Z790 76),Z5746,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7736 u28 28),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3501,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩,⟨⟨Z1088,Z6622,Z1088,Z1088⟩,(R (R Z2480 u44 44) u64 64),Z3833,(R (R Z5329 u90 90) u93 93)⟩⟩,⟨⟨⟨Z293,(R (R Z5485 u56 56) u120 120),Z293,Z293⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6934,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R (R (R (R Z2848 u23 23) u39 39) u53 53) u56 56),(R Z4921 u90 90)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5629 u56 56) u120 120),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u117 Z1905 117),Z7417,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u126 Z3208 126),Z5042⟩,⟨⟨(R u65 Z856 65),(R Z5778 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u107 Z2241 107),Z7825,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3572,(R (R Z5206 u90 90) u124 124)⟩,⟨⟨Z1126,Z6749,Z1126,Z1126⟩,Z2567,Z3876,(R (R Z5350 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),(R (R Z5514 u93 93) u112 112),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1659,Z7055,Z1659,Z1659⟩,(R u57 Z2948 57),Z4953⟩,⟨⟨Z657,(R (R (R Z5660 u56 56) u100 100) u120 120),Z657,Z657⟩,⟨Z1956,Z7489,Z1956,Z1956⟩,(R Z3261 u125 125),(R (R Z5080 u84 84) u90 90)⟩,⟨⟨Z917,(R Z5842 u112 112),Z917,Z917⟩,(R Z2346 u125 125),Z3644,(R (R (R Z5255 u56 56) u100 100) u120 120)⟩,⟨⟨(R u121 Z1277 121),Z6791,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2612,(R (R Z4112 u56 56) u120 120),(R Z5372 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z1426 76),Z6837,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2675,(R Z4332 u106 106)⟩,⟨⟨(R u76 Z477 76),(R (R Z5564 u93 93) u124 124),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1759 u100 100) u106 106),Z7197,(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,(R u57 Z3022 57),Z4986⟩,⟨⟨(R u71 Z742 71),(R (R Z5715 u106 106) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2021 71),(R Z7595 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3428,(R (R (R Z5145 u56 56) u84 84) u120 120)⟩,⟨⟨(R Z996 u28 28),Z6322,(R Z996 u28 28),(R Z996 u28 28)⟩,(R u107 Z2438 107),Z3760,(R Z5314 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5454 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1585,Z6889,Z1585,Z1585⟩,Z2772,(R (R (R Z4724 u56 56) u120 120) u124 124)⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5598 u106 106),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1830,Z7337,Z1830,Z1830⟩,(R u62 Z3181 62),(R Z5015 u106 106)⟩,⟨⟨(R u1 Z817 1),(R (R Z5761 u106 106) u112 112),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u121 Z2128 121),(R Z7746 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3519,(R (R Z5181 u84 84) u124 124)⟩,⟨⟨(R Z1102 u30 30),Z6714,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u121 (R u117 Z2538 117) 121),Z3858,(R (R Z5334 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 Z324 71),(R (R Z5492 u112 112) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1641,Z6941,Z1641,Z1641⟩,Z2868,(R (R Z4938 u90 90) u93 93)⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5636 u112 112) u124 124),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1919,Z7439,Z1919,Z1919⟩,Z3231,(R (R (R Z5054 u56 56) u120 120) u124 124)⟩,⟨⟨Z875,(R (R Z5788 u106 106) u124 124),Z875,Z875⟩,Z2313,Z3589,(R Z5215 u112 112)⟩,⟨⟨Z1193,Z6758,Z1193,Z1193⟩,Z2581,Z3880,(R (R (R Z5356 u90 90) u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R (R (R Z5529 u56 56) u93 93) u100 100) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1694 65),Z7062,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2953 121),(R (R Z4963 u56 56) u120 120)⟩,⟨⟨(R Z677 u30 30),(R (R Z5666 u100 100) u106 106),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1966,Z7501,Z1966,Z1966⟩,Z3319,(R (R Z5087 u84 84) u90 90)⟩,⟨⟨Z958,(R (R (R Z5851 u56 56) u112 112) u120 120),Z958,Z958⟩,(R u62 Z2354 62),Z3670,(R (R Z5270 u106 106) u112 112)⟩,⟨⟨(R (R Z1311 u28 28) u30 30),(R Z6796 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2642,(R Z4146 u84 84),(R (R Z5377 u90 90) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5391 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1363 u28 28),Z6812,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2649,Z4224⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1703 65),Z7089,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2962 121),(R (R Z4969 u93 93) u106 106)⟩,⟨⟨Z696,(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),Z696,Z696⟩,⟨Z1973,(R Z7522 u28 28),Z1973,Z1973⟩,Z3327,(R (R (R Z5099 u56 56) u84 84) u120 120)⟩,⟨⟨Z971,(R (R Z5861 u56 56) u120 120),Z971,Z971⟩,(R u62 Z2364 62),Z3710,(R (R Z5289 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5423 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1470 u30 30),(R Z6843 u28 28),(R Z1470 u30 30),(R Z1470 u30 30)⟩,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z4412 u56 56) u93 93) u120 120)⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z5571 u93 93) u112 112),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1768,(R Z7251 u28 28),Z1768,Z1768⟩,(R u121 Z3057 121),(R (R Z4995 u100 100) u112 112)⟩,⟨⟨Z754,(R Z5732 u112 112),Z754,Z754⟩,⟨(R u8 Z2048 8),(R Z7692 u28 28),(R u8 Z2048 8),(R u8 Z2048 8)⟩,Z3452,(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120)⟩,⟨⟨(R (R Z1070 u87 87) u93 93),Z6526,(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,(R u107 Z2444 107),Z3778,(R (R Z5320 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5466 u106 106) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1601 u87 87) u93 93),Z6918,(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,(R u126 (R u117 Z2803 117) 126),(R Z4910 u84 84)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5609 u106 106),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1871,Z7377,Z1871,Z1871⟩,(R u126 Z3201 126),(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R u65 Z843 65),(R (R Z5768 u106 106) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R Z7754 u28 28),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3531,(R (R (R Z5191 u56 56) u84 84) u120 120)⟩,⟨⟨Z1114,Z6725,Z1114,Z1114⟩,(R u121 Z2548 121),Z3863,(R (R Z5340 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),(R (R Z5500 u56 56) u120 120),(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨Z1652,(R Z6992 u28 28),Z1652,Z1652⟩,(R u57 Z2941 57),(R Z4944 u90 90)⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5650 u56 56) u120 120) u124 124),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1937,(R Z7451 u28 28),Z1937,Z1937⟩,Z3244,(R (R Z5066 u84 84) u112 112)⟩,⟨⟨Z897,(R Z5822 u112 112),Z897,Z897⟩,Z2323,Z3613,(R Z5227 u93 93)⟩,⟨⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),Z6781,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u120 120)⟩,Z2590,Z3886,(R (R Z5363 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5398 u90 90) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1373,Z6820,Z1373,Z1373⟩,Z2661,(R (R Z4276 u90 90) u106 106)⟩,⟨⟨Z440,(R (R Z5545 u93 93) u106 106),Z440,Z440⟩,⟨Z1714,(R Z7131 u28 28),Z1714,Z1714⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4977 u93 93) u124 124)⟩,⟨⟨Z702,(R (R Z5700 u100 100) u124 124),Z702,Z702⟩,⟨(R u71 Z2007 71),Z7567,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3341,(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120)⟩,⟨⟨Z977,Z6022,Z977,Z977⟩,(R u126 Z2382 126),Z3733,(R (R Z5300 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5429 u93 93) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u126 Z1542 126),Z6858,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u117 Z2757 117),(R Z4516 u106 106)⟩,⟨⟨(R u107 Z538 107),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1814 u100 100),(R Z7297 u28 28),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R Z3092 u44 44) u64 64),(R Z5005 u112 112)⟩,⟨⟨(R u8 Z778 8),(R (R Z5740 u56 56) u120 120),(R u8 Z778 8),(R u8 Z778 8)⟩,⟨(R (R (R (R Z2082 u72 72) u100 100) u112 112) u120 120),Z7713,(R (R (R (R Z2082 u72 72) u100 100) u112 112) u120 120),(R (R (R (R Z2082 u72 72) u100 100) u112 112) u120 120)⟩,Z3491,(R (R Z5172 u84 84) u112 112)⟩,⟨⟨Z1080,(R Z6563 u28 28),Z1080,Z1080⟩,Z2463,Z3823,(R (R Z5325 u90 90) u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5472 u106 106),Z267,Z267⟩,⟨Z1614,(R Z6922 u28 28),Z1614,Z1614⟩,(R u126 Z2816 126),(R Z4915 u84 84)⟩,⟨⟨(R u76 Z589 76),(R (R Z5615 u106 106) u124 124),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u117 Z1900 117),Z7405,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u126 Z3205 126),(R (R (R Z5039 u56 56) u112 112) u120 120)⟩,⟨⟨(R u65 Z851 65),(R (R Z5773 u106 106) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u108 (R u107 Z2225 107) 108),Z7801,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,Z3568,(R (R Z5201 u90 90) u112 112)⟩,⟨⟨Z1123,Z6741,Z1123,Z1123⟩,Z2561,Z3873,(R (R Z5345 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),(R Z5508 u124 124),(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨Z1656,Z7003,Z1656,Z1656⟩,(R u57 Z2945 57),(R (R Z4950 u90 90) u124 124)⟩,⟨⟨Z652,(R Z5655 u100 100),Z652,Z652⟩,⟨Z1951,Z7468,Z1951,Z1951⟩,(R Z3258 u125 125),(R (R Z5073 u84 84) u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z5838 u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,(R Z2342 u125 125),Z3618,(R Z5237 u106 106)⟩,⟨⟨(R u57 Z1242 57),Z6786,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2608,Z4064,(R Z5368 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1391,Z6832,Z1391,Z1391⟩,Z2668,Z4320⟩,⟨⟨Z460,(R (R Z5559 u93 93) u112 112),Z460,Z460⟩,⟨Z1729,Z7173,Z1729,Z1729⟩,Z3018,Z4983⟩,⟨⟨(R u71 Z736 71),(R (R Z5710 u106 106) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u71 Z2016 71),(R Z7590 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3424,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩,⟨⟨Z986,Z6270,Z986,Z986⟩,Z2401,Z3741,(R (R (R Z5310 u56 56) u120 120) u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5449 u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1557,Z6869,Z1557,Z1557⟩,(R (R u117 Z2769 117) u125 125),(R (R (R Z4664 u56 56) u112 112) u120 120)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5591 u100 100) u112 112),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1824,Z7309,Z1824,Z1824⟩,(R u62 (R u57 Z3125 57) 62),Z5011⟩,⟨⟨(R u76 Z796 76),(R (R (R Z5750 u56 56) u120 120) u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7739 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3503,(R (R Z5177 u84 84) u112 112)⟩,⟨⟨Z1089,Z6646,Z1089,Z1089⟩,Z2507,Z3835,(R (R (R Z5330 u90 90) u93 93) u106 106)⟩⟩,⟨⟨⟨(R Z294 u72 72),Z5487,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1634,Z6937,Z1634,Z1634⟩,(R u117 Z2862 117),Z4931⟩,⟨⟨(R u76 Z593 76),Z5631,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u117 Z1909 117),Z7428,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u126 Z3209 126),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨Z859,(R (R (R Z5780 u56 56) u106 106) u120 120),Z859,Z859⟩,⟨Z2295,Z7846,Z2295,Z2295⟩,Z3574,(R Z5207 u90 90)⟩,⟨⟨Z1127,Z6752,Z1127,Z1127⟩,Z2572,Z3877,(R Z5351 u90 90)⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),(R Z5515 u93 93),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨(R u1 Z1672 1),Z7056,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2949 121),(R Z4956 u106 106)⟩,⟨⟨Z663,(R (R Z5661 u100 100) u124 124),Z663,Z663⟩,⟨Z1957,Z7490,Z1957,Z1957⟩,(R Z3263 u125 125),(R (R (R Z5081 u84 84) u90 90) u112 112)⟩,⟨⟨Z926,(R (R (R Z5844 u56 56) u112 112) u120 120),Z926,Z926⟩,(R Z2347 u125 125),Z3651,(R (R Z5265 u56 56) u120 120)⟩,⟨⟨(R (R Z1282 u90 90) u93 93),Z6793,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,Z2613,Z4120,(R (R Z5374 u90 90) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R Z6839 u28 28),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,Z2680,Z4340⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z5565 u93 93),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R (R Z1760 u100 100) u106 106),Z7203,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,(R u57 Z3031 57),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨(R u71 Z745 71),(R Z5716 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2022 71),(R Z7646 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3430,(R Z5147 u84 84)⟩,⟨⟨Z1023,Z6326,Z1023,Z1023⟩,(R u107 Z2439 107),Z3762,(R (R Z5315 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5457 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1586,Z6892,Z1586,Z1586⟩,(R u62 Z2789 62),(R Z4904 u84 84)⟩,⟨⟨(R u76 Z580 76),(R Z5601 u112 112),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1831,(R Z7353 u28 28),Z1831,Z1831⟩,(R u62 Z3182 62),(R (R (R Z5018 u56 56) u106 106) u120 120)⟩,⟨⟨(R u1 Z821 1),(R Z5762 u106 106),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z2157 u44 44),(R Z7747 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3521,(R Z5182 u84 84)⟩,⟨⟨Z1105,Z6719,Z1105,Z1105⟩,(R u121 Z2541 121),Z3859,(R (R Z5335 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R Z5493 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1643,Z6947,Z1643,Z1643⟩,(R (R Z2876 u87 87) u120 120),(R Z4939 u90 90)⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5637 u112 112),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1924,(R Z7444 u28 28),Z1924,Z1924⟩,(R Z3232 u64 64),(R (R Z5055 u56 56) u120 120)⟩,⟨⟨Z877,(R Z5817 u112 112),Z877,Z877⟩,Z2316,Z3591,Z5216⟩,⟨⟨(R u8 Z1196 8),Z6759,(R u8 Z1196 8),(R u8 Z1196 8)⟩,Z2582,Z3881,(R (R Z5357 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u65 Z1695 65),Z7070,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2955 121),(R Z4964 u124 124)⟩,⟨⟨(R Z678 u30 30),(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1968,Z7503,Z1968,Z1968⟩,Z3321,(R (R Z5090 u84 84) u100 100)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5852 u112 112) u124 124),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,(R u62 Z2356 62),Z3672,(R Z5271 u106 106)⟩,⟨⟨(R Z1312 u28 28),Z6804,(R Z1312 u28 28),(R Z1312 u28 28)⟩,Z2644,(R (R Z4162 u84 84) u112 112),(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1364 u28 28),Z6813,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2651,(R (R Z4244 u56 56) u120 120)⟩,⟨⟨(R u65 Z430 65),(R (R Z5540 u93 93) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u65 Z1704 65),(R Z7097 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z2963 121),(R Z4971 u93 93)⟩,⟨⟨Z699,(R (R Z5692 u100 100) u112 112),Z699,Z699⟩,⟨Z1974,(R Z7525 u28 28),Z1974,Z1974⟩,Z3333,(R (R (R Z5105 u84 84) u93 93) u106 106)⟩,⟨⟨Z973,(R (R (R Z5866 u56 56) u120 120) u124 124),Z973,Z973⟩,(R u62 Z2365 62),Z3712,(R Z5292 u112 112)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5424 u93 93) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1471 u30 30),(R Z6846 u28 28),(R Z1471 u30 30),(R Z1471 u30 30)⟩,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R Z4460 u56 56) u120 120)⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R (R (R Z1791 u3 3) u39 39) u43 43),Z7278,(R (R (R Z1791 u3 3) u39 39) u43 43),(R (R (R Z1791 u3 3) u39 39) u43 43)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4996 u100 100)⟩,⟨⟨Z758,(R (R (R Z5735 u56 56) u112 112) u120 120),Z758,Z758⟩,⟨(R (R (R Z2078 u72 72) u100 100) u112 112),(R Z7695 u28 28),(R (R (R Z2078 u72 72) u100 100) u112 112),(R (R (R Z2078 u72 72) u100 100) u112 112)⟩,Z3454,(R (R Z5156 u84 84) u106 106)⟩,⟨⟨Z1076,(R Z6546 u28 28),Z1076,Z1076⟩,(R u107 Z2446 107),Z3780,(R Z5321 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5467 u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1603 u87 87) u93 93),Z6919,(R (R Z1603 u87 87) u93 93),(R (R Z1603 u87 87) u93 93)⟩,(R u126 (R u117 Z2806 117) 126),(R (R Z4911 u84 84) u106 106)⟩,⟨⟨(R u76 Z586 76),(R (R Z5610 u106 106) u112 112),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R (R Z1894 u5 5) u39 39) u53 53),Z7383,(R (R (R Z1894 u5 5) u39 39) u53 53),(R (R (R Z1894 u5 5) u39 39) u53 53)⟩,(R u126 Z3202 126),(R Z5034 u124 124)⟩,⟨⟨(R u65 Z845 65),(R (R Z5769 u106 106) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z7761 u28 28),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3563,(R Z5193 u90 90)⟩,⟨⟨Z1115,Z6726,Z1115,Z1115⟩,(R u121 (R u117 Z2550 117) 121),Z3864,(R Z5341 u90 90)⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),Z5502,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨Z1653,(R Z6995 u28 28),Z1653,Z1653⟩,(R u57 Z2942 57),(R (R Z4945 u90 90) u112 112)⟩,⟨⟨(R Z649 u93 93),(R (R Z5651 u56 56) u120 120),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1946,Z7455,Z1946,Z1946⟩,Z3254,(R (R (R Z5070 u56 56) u84 84) u120 120)⟩,⟨⟨Z909,(R (R Z5825 u56 56) u120 120),Z909,Z909⟩,Z2326,Z3614,(R (R Z5228 u93 93) u112 112)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u120 120),Z6782,(R (R (R Z1234 u72 72) u84 84) u120 120),(R (R (R Z1234 u72 72) u84 84) u120 120)⟩,Z2596,(R Z4052 u84 84),(R Z5365 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1388,Z6823,Z1388,Z1388⟩,Z2663,(R Z4284 u90 90)⟩,⟨⟨Z450,(R (R (R (R Z5548 u56 56) u93 93) u106 106) u120 120),Z450,Z450⟩,⟨Z1723,(R Z7132 u28 28),Z1723,Z1723⟩,(R u62 (R u57 Z2971 57) 62),(R Z4978 u93 93)⟩,⟨⟨Z703,(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),Z703,Z703⟩,⟨(R u71 Z2010 71),(R Z7578 u28 28),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3351,(R (R Z5114 u84 84) u93 93)⟩,⟨⟨Z980,(R Z6062 u28 28),Z980,Z980⟩,(R u126 Z2384 126),Z3735,(R Z5301 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5433 u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u126 Z1546 126),Z6861,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u117 Z2761 117),Z4524⟩,⟨⟨(R u76 Z573 76),(R (R (R (R Z5584 u56 56) u93 93) u120 120) u124 124),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1819,Z7298,Z1819,Z1819⟩,(R (R Z3093 u28 28) u64 64),Z5006⟩,⟨⟨(R u76 Z785 76),(R Z5741 u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z2083,(R Z7733 u28 28),Z2083,Z2083⟩,Z3498,(R (R Z5173 u84 84) u112 112)⟩,⟨⟨Z1082,Z6578,Z1082,Z1082⟩,(R (R Z2475 u44 44) u64 64),Z3825,(R Z5326 u90 90)⟩⟩,⟨⟨⟨Z290,(R Z5481 u112 112),Z290,Z290⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6923,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u126 Z2818 126),(R (R (R Z4918 u56 56) u84 84) u120 120)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5616 u106 106),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨Z1902,(R Z7413 u28 28),Z1902,Z1902⟩,(R u126 Z3206 126),(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u65 Z853 65),(R Z5774 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u107 Z2226 107),Z7810,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3569,(R Z5203 u90 90)⟩,⟨⟨Z1124,Z6742,Z1124,Z1124⟩,Z2563,Z3874,(R Z5346 u90 90)⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),(R (R Z5511 u93 93) u106 106),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨Z1657,Z7037,Z1657,Z1657⟩,(R u57 Z2946 57),(R Z4951 u90 90)⟩,⟨⟨Z653,(R (R Z5656 u100 100) u112 112),Z653,Z653⟩,⟨Z1954,Z7469,Z1954,Z1954⟩,(R Z3259 u125 125),(R (R (R Z5074 u84 84) u90 90) u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5840 u56 56) u112 112) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2344 u125 125),Z3619,(R Z5240 u112 112)⟩,⟨⟨(R u57 Z1248 57),Z6787,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2610,Z4072,(R (R (R Z5370 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5406 u90 90) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1392,Z6833,Z1392,Z1392⟩,Z2670,(R Z4324 u100 100)⟩,⟨⟨(R Z461 u12 12),(R Z5560 u93 93),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1744,Z7182,Z1744,Z1744⟩,(R u57 Z3019 57),(R Z4984 u112 112)⟩,⟨⟨(R u71 Z739 71),(R Z5711 u106 106),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u71 Z2018 71),(R Z7591 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3425,(R (R Z5138 u84 84) u106 106)⟩,⟨⟨Z989,(R Z6310 u28 28),Z989,Z989⟩,Z2404,Z3757,(R (R Z5311 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1560,Z6876,Z1560,Z1560⟩,(R (R u117 Z2770 117) u125 125),(R (R Z4684 u56 56) u120 120)⟩,⟨⟨(R u76 Z577 76),(R (R (R Z5595 u56 56) u100 100) u120 120),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1825,Z7314,Z1825,Z1825⟩,(R u62 (R u57 Z3130 57) 62),(R Z5013 u106 106)⟩,⟨⟨(R (R Z808 u72 72) u112 112),(R (R Z5751 u56 56) u120 120),(R (R Z808 u72 72) u112 112),(R (R Z808 u72 72) u112 112)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7743 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3505,(R Z5178 u84 84)⟩,⟨⟨Z1095,Z6682,Z1095,Z1095⟩,(R u57 Z2509 57),Z3840,(R (R Z5332 u90 90) u93 93)⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z5488 u112 112),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1637,Z6939,Z1637,Z1637⟩,(R u117 Z2863 117),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z599,(R Z5632 u112 112),Z599,Z599⟩,⟨(R u117 Z1911 117),Z7437,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 (R Z3210 u125 125) 126),Z5046⟩,⟨⟨Z864,(R (R (R (R Z5786 u56 56) u106 106) u120 120) u124 124),Z864,Z864⟩,Z2308,Z3575,(R Z5212 u106 106)⟩,⟨⟨Z1128,(R Z6754 u28 28),Z1128,Z1128⟩,Z2576,Z3878,(R (R Z5352 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u8 (R u7 Z344 7) 8),(R (R (R Z5518 u56 56) u93 93) u120 120),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨(R u65 Z1689 65),(R Z7058 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2951 121),(R Z4959 u112 112)⟩,⟨⟨(R Z675 u30 30),(R (R Z5664 u100 100) u106 106),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1963,(R Z7491 u28 28),Z1963,Z1963⟩,(R u126 Z3294 126),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩,⟨⟨(R (R Z938 u3 3) u23 23),(R Z5846 u112 112),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,Z2348,Z3656,Z5267⟩,⟨⟨Z1296,Z6794,Z1296,Z1296⟩,Z2623,(R (R Z4128 u84 84) u90 90),(R (R (R Z5375 u90 90) u106 106) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1461,(R Z6840 u28 28),Z1461,Z1461⟩,Z2681,(R Z4344 u112 112)⟩,⟨⟨Z493,(R (R Z5566 u93 93) u112 112),Z493,Z493⟩,⟨(R (R Z1762 u100 100) u106 106),Z7209,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,(R u57 Z3033 57),(R Z4989 u124 124)⟩,⟨⟨(R u71 Z746 71),(R Z5725 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2023 71),Z7654,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3445,(R (R Z5149 u84 84) u106 106)⟩,⟨⟨(R (R (R Z1046 u5 5) u23 23) u53 53),Z6342,(R (R (R Z1046 u5 5) u23 23) u53 53),(R (R (R Z1046 u5 5) u23 23) u53 53)⟩,(R u107 Z2440 107),Z3763,(R Z5316 u90 90)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),Z5458,(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1589,Z6895,Z1589,Z1589⟩,(R u62 Z2790 62),(R (R Z4905 u84 84) u90 90)⟩,⟨⟨(R u108 (R u76 Z582 76) 108),Z5602,(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1834,(R Z7356 u28 28),Z1834,Z1834⟩,(R u62 Z3191 62),(R (R Z5019 u106 106) u124 124)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5765 u56 56) u106 106) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z2159 u44 44),(R Z7748 u28 28),(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3522,(R (R (R Z5184 u56 56) u84 84) u120 120)⟩,⟨⟨Z1107,Z6720,Z1107,Z1107⟩,(R u121 Z2542 121),Z3860,(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5494,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1646,(R Z6961 u28 28),Z1646,Z1646⟩,(R u57 Z2938 57),(R (R Z4940 u90 90) u100 100)⟩,⟨⟨Z629,(R (R Z5640 u56 56) u120 120),Z629,Z629⟩,⟨Z1925,(R Z7446 u28 28),Z1925,Z1925⟩,(R Z3233 u64 64),(R Z5056 u124 124)⟩,⟨⟨Z879,(R Z5818 u112 112),Z879,Z879⟩,Z2318,Z3593,(R (R Z5219 u56 56) u120 120)⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z6773,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,Z2584,Z3882,(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R (R Z5532 u93 93) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1698 65),Z7073,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2956 121),Z4965⟩,⟨⟨Z680,(R Z5681 u100 100),Z680,Z680⟩,⟨Z1969,Z7506,Z1969,Z1969⟩,Z3322,(R (R Z5092 u84 84) u106 106)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5854 u56 56) u120 120),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,(R u62 Z2358 62),Z3675,(R (R (R Z5274 u56 56) u106 106) u120 120)⟩,⟨⟨(R (R Z1314 u28 28) u30 30),Z6806,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2645,(R Z4168 u84 84),(R (R (R Z5380 u90 90) u106 106) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21274 ok21274)
