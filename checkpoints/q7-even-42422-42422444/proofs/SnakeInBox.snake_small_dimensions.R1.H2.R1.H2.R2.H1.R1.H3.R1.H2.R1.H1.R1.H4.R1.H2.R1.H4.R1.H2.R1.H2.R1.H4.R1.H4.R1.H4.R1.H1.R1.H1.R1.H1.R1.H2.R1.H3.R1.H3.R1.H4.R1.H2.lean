import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1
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
private def s42230 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391789) (lf 6493992588950267789338) (lf 57349)) (node (lf 1351717) (lf 1026922976333217803) (lf 1351717) (lf 1351717)) (node (lf 125908377247941) (lf 8264961094718503436332) (lf 125908377247941) (lf 125908377247941)) (node (lf 140202833862815) (lf 1103492968507588616) (lf 140202833862815) (lf 140202833862815))) (node (node (lf 110511187370117) (lf 3277145) (lf 999900283486847014) (lf 110511187370117)) (node (lf 59926403964941) (lf 1117015860944044043) (lf 59926403964941) (lf 59926403964941)) (node (lf 13893214411) (lf 954873077803057204) (lf 13893214411) (lf 13893214411)) (node (lf 1108016365720617126) (lf 6124985639985762959368) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 11879456905) (lf 116557561364487) (lf 114356189331536) (lf 11879456905)) (node (lf 12550824099) (lf 7822257240352062128152) (lf 12550824099) (lf 12550824099)) (node (lf 114912858317001) (lf 8412724203990356328502) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023669) (lf 74773770731528) (lf 2023669) (lf 2023669))) (node (node (lf 10268876937) (lf 1035922479140667403) (lf 10268876937) (lf 10268876937)) (node (lf 11732412989545260630046) (lf 1008906378532012072) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 66526426865689) (lf 9150620998433449492552) (lf 66526426865689) (lf 66526426865689)) (node (lf 140204243271870) (lf 828744804740546580) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 1597573) (lf 3359031) (lf 792718202718519322) (lf 1597573)) (node (lf 125355869642884) (lf 1026930675532202056) (lf 125355869642884) (lf 125355869642884)) (node (lf 12027736546106405347334) (lf 8412616112101741101100) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 15101321437) (lf 134702523645972) (lf 15101321437) (lf 15101321437))) (node (node (lf 1155085) (lf 3490145) (lf 891806191687614506) (lf 1155085)) (node (lf 792728653582860428) (lf 1144040758250029158) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 100344237589254090412032012) (lf 1026937269984591924) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040681643) (lf 6272586614173472079880) (lf 16040681643) (lf 16040681643))) (node (node (lf 12013756563) (lf 1116976279800709144) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 8265060162915189489688) (lf 105015777091735) (lf 105015777091735)) (node (lf 8265082710607389065360) (lf 7822338323837052616762) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2040053) (lf 8781316788803793485836) (lf 2040053) (lf 2040053))) (node (node (lf 981871590588432522) (lf 116557561364532) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200551833759) (lf 1008916274136809512) (lf 140200551833759) (lf 140200551833759)) (node (lf 104576584825607806998102042) (lf 8486529206778466173004) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3178761) (lf 7453232284685629177876) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 828755800930730020) (lf 1409392645)) (node (lf 22542605918217) (lf 1035940071326973963) (lf 22542605918217) (lf 22542605918217)) (node (lf 57730333745223) (lf 9371900847131911159852) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930162520133) (lf 134701181108260) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 385041) (lf 3260783) (lf 107764488273988) (lf 385041)) (node (lf 11879702695) (lf 1116976278524985368) (lf 11879702695) (lf 11879702695)) (node (lf 990904631520952460) (lf 1117019159478976564) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503584176538181550126) (lf 747672310840082440) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 954846693886673028) (lf 119852807553035) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136901614297241) (lf 8486529178191163850776) (lf 136901614297241) (lf 136901614297241)) (node (lf 46734814781461) (lf 8486511182484352008250) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783927) (lf 828752500785184780) (lf 17114783927) (lf 17114783927))) (node (node (lf 6375858207) (lf 139646432870411) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 1117009263874179112) (lf 5033746499) (lf 5033746499)) (node (lf 6241869901) (lf 9371972926716181774420) (lf 6241869901) (lf 6241869901)) (node (lf 3195157) (lf 855765300040679444) (lf 3195157) (lf 3195157)))) (node (node (node (lf 188423) (lf 3375437) (lf 882795693897973796) (lf 188423)) (node (lf 10994520702001000833034) (lf 1144030862645379156) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 114912455614601) (lf 918834384642424884) (lf 114912455614601) (lf 114912455614601)) (node (lf 61029942616103) (lf 16443179112) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433759) (lf 3539321) (lf 891817186803892286) (lf 1433759)) (node (lf 1450159) (lf 954846689523826712) (lf 1450159) (lf 1450159)) (node (lf 16040730831) (lf 8043699250522946633782) (lf 16040730831) (lf 16040730831)) (node (lf 1949872) (lf 101164197412872) (lf 1949872) (lf 1949872))) (node (node (lf 12282159251) (lf 139647305891880) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 1116987273641295912) (lf 102816351084699) (lf 102816351084699)) (node (lf 14161600663) (lf 8043735289215570313288) (lf 14161600663) (lf 14161600663)) (node (lf 1007709) (lf 7010555458514021908492) (lf 1007709) (lf 1007709))) (node (node (lf 1843353) (lf 1035927978913873974) (lf 1843353) (lf 1843353)) (node (lf 97926090784102505085681668) (lf 819749693805723692) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69825498701915) (lf 9371972933313251541088) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 828753600967917590) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548869) (lf 3522861) (lf 738675008263716890) (lf 548869)) (node (lf 55528357437477) (lf 1116994971229945914) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172896167502018) (lf 7379535393577343860780) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 140202699612367) (lf 1103472078054785036) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 900799099506311300) (lf 3440987) (lf 882796792335859750) (lf 900799099506311300)) (node (lf 11068532859376786292772) (lf 1035953267681312868) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 14698537163) (lf 1035937872303685684) (lf 14698537163) (lf 14698537163)) (node (lf 57731273498665) (lf 7453151213295266594824) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 14027202705) (lf 83572212170776) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703204) (lf 8486340027006813945880) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14027448521) (lf 9150611981338590085174) (lf 14027448521) (lf 14027448521)) (node (lf 2023651) (lf 6124985642184786214924) (lf 2023651) (lf 2023651))) (node (node (lf 828746454143238280) (lf 1144008872681259052) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12819325103) (lf 1144014369366392872) (lf 12819325103) (lf 12819325103)) (node (lf 66526426767385) (lf 8265096220299510841420) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162371) (lf 693635713455046676) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3359035) (lf 101165405241370) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 1117002668079775816) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503794375) (lf 7822338316140471222316) (lf 15503794375) (lf 15503794375)) (node (lf 1859683) (lf 1103490770289606676) (lf 1859683) (lf 1859683))) (node (node (lf 81000834017446539126980612) (lf 3424613) (lf 101166881767472) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 1144050653250650123) (lf 1433647) (lf 1433647)) (node (lf 121510062301387) (lf 1008926169741606964) (lf 121510062301387) (lf 121510062301387)) (node (lf 15973564586) (lf 7674539163777948139528) (lf 15973564586) (lf 15973564586))) (node (node (lf 3556941843) (lf 9328558120) (lf 3556941843) (lf 3556941843)) (node (lf 105015642841239) (lf 8265096191712208519192) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107586579) (lf 8486421110491804434490) (lf 6107586579) (lf 6107586579)) (node (lf 8523817079) (lf 7453160222693544607756) (lf 8523817079) (lf 8523817079))) (node (node (lf 156132396138508) (lf 123151745187847) (lf 156132396138508) (lf 156132396138508)) (node (lf 1564861) (lf 1144024264971190312) (lf 1564861) (lf 1564861)) (node (lf 121510733373595) (lf 9371981929517390020684) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 765693306419363860) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4630683653) (lf 3342661) (lf 828759099465662500) (lf 4630683653)) (node (lf 57727112241161) (lf 981901276059746388) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874309) (lf 9371927868729675431980) (lf 57729796874309) (lf 57729796874309)) (node (lf 107598678076773038304280644) (lf 1103492970520854566) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 81605370723245044590002182) (lf 3482023) (lf 108863999901766) (lf 81605370723245044590002182)) (node (lf 12819226795) (lf 6862963498122637312024) (lf 12819226795) (lf 12819226795)) (node (lf 5436465223) (lf 7527109351664846848054) (lf 5436465223) (lf 5436465223)) (node (lf 1958063) (lf 7305676339897124077576) (lf 1958063) (lf 1958063))) (node (node (lf 84022336846697872777953286) (lf 123154631229480) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 34638576115739) (lf 9371981900930087698456) (lf 34638576115739) (lf 34638576115739)) (node (lf 102762974726248130400632852) (lf 9150611983537613340730) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2039929) (lf 8191093036038052151308) (lf 2039929) (lf 2039929))) (node (node (lf 1826975) (lf 900819990360948790) (lf 1826975) (lf 1826975)) (node (lf 15235326147) (lf 1117012562409111592) (lf 15235326147) (lf 15235326147)) (node (lf 794717) (lf 8412724223781565628506) (lf 794717) (lf 794717)) (node (lf 3277079) (lf 891794097059708948) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1237127) (lf 3178833) (lf 6494019617145101828134) (lf 1237127)) (node (lf 102815948431523) (lf 1026940571136852058) (lf 102815948431523) (lf 102815948431523)) (node (lf 936859236700815496) (lf 1026920777309929524) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 108203214782563847118798918) (lf 134703328460868) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187857) (lf 3391869) (lf 891820484265033796) (lf 1187857)) (node (lf 1450129) (lf 1035911484024455192) (lf 1450129) (lf 1450129)) (node (lf 14966972615) (lf 9150503894947532996662) (lf 14966972615) (lf 14966972615)) (node (lf 958547) (lf 7305793433487435923464) (lf 958547) (lf 958547))) (node (node (lf 13745439023113) (lf 837764092583575563) (lf 13745439023113) (lf 13745439023113)) (node (lf 846779546229620890) (lf 109955995041832) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 16577519767) (lf 9150539933640156676168) (lf 16577519767) (lf 16577519767)) (node (lf 2007261) (lf 882806691430170636) (lf 2007261) (lf 2007261))) (node (node (lf 2617548835) (lf 1116992772475125814) (lf 2617548835) (lf 2617548835)) (node (lf 112713432342723) (lf 954857684640104492) (lf 112713432342723) (lf 112713432342723)) (node (lf 69825364451359) (lf 9150621013826612281444) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227943) (lf 909828289865531414) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286739) (lf 3260721) (lf 747682207518474266) (lf 286739)) (node (lf 88255274378863047984037892) (lf 1144016569262653498) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 8264979109117012951084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9371954918371161129118) (lf 1103478675124649996) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 106507) (lf 3244383) (lf 936839987864404006) (lf 106507)) (node (lf 97318390292621) (lf 1117018059967332363) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 981896874993221684) (lf 44535388921925) (lf 44535388921925)) (node (lf 66527500738633) (lf 666607518621007880) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1812127763) (lf 837753102903230488) (lf 1812127763) (lf 1812127763)) (node (lf 1499191) (lf 7822320290746845429784) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 9372062982216054931510) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859763) (lf 7010429357724455305228) (lf 1859763) (lf 1859763))) (node (node (lf 6107389979) (lf 102263641554996) (lf 6107389979) (lf 6107389979)) (node (lf 12819292319) (lf 1008908577555300392) (lf 12819292319) (lf 12819292319)) (node (lf 103972048137830297449857048) (lf 9371900864724097204300) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3252619) (lf 7010501419716539875348) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1597587) (lf 3506491) (lf 855768597501820954) (lf 1597587)) (node (lf 127005875298467) (lf 954875280248963148) (lf 127005875298467) (lf 127005875298467)) (node (lf 1646665) (lf 8486421102795223040044) (lf 1646665) (lf 1646665)) (node (lf 15369789635) (lf 134700241453078) (lf 15369789635) (lf 15369789635))) (node (node (lf 774698310208405636) (lf 3359079) (lf 936845485422542896) (lf 774698310208405636)) (node (lf 7449485359) (lf 819738698689347608) (lf 7449485359) (lf 7449485359)) (node (lf 121509793849485) (lf 1144034160575987764) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693613) (lf 7231862342004387381256) (lf 7315693613) (lf 7315693613))) (node (node (lf 46732801155093) (lf 102258474024971) (lf 46732801155093) (lf 46732801155093)) (node (lf 135802505322647) (lf 9371900836136794882072) (lf 135802505322647) (lf 135802505322647)) (node (lf 14295916691) (lf 8265096210403906191418) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 6272586616372495335436) (lf 8523800631) (lf 8523800631))) (node (node (lf 1279072873453092876) (lf 125353386082356) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12685090993) (lf 1026932871938015272) (lf 12685090993) (lf 12685090993)) (node (lf 999920078253867210) (lf 9150566961834990714964) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 855785094202769428) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 855785095276511268) (lf 13221568645)) (node (lf 57727649128457) (lf 1026937272333533268) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 8486529189186280128556) (lf 57729259970569) (lf 57729259970569)) (node (lf 107598678076773038304034852) (lf 1103492970789290026) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 1433745) (lf 3506547) (lf 936859785516154954) (lf 1433745)) (node (lf 16040583343) (lf 8264916047727113371672) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 7527172402059630149686) (lf 6375989323) (lf 6375989323)) (node (lf 17114718415) (lf 7453277314084833198088) (lf 17114718415) (lf 17114718415))) (node (node (lf 10256632915856606773254) (lf 125353654517800) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104751532957843482) (lf 837764092583575592) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 121510330671253) (lf 9372062984415078187066) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693419988130267224) (lf 7453232280287582666764) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 12819095703) (lf 954863182198259723) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1117015860944044072) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305051) (lf 8486529214475047567450) (lf 15101305051) (lf 15101305051)) (node (lf 3490073) (lf 81370840498196) (lf 3490073) (lf 3490073)))) (node (node (node (lf 22541666230281) (lf 3375445) (lf 7453277330577507614758) (lf 22541666230281)) (node (lf 12550791339) (lf 1117012563684425818) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 900822184887795764) (lf 1663051) (lf 1663051)) (node (lf 131407143526567) (lf 134703462809670) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 3288473609) (lf 3506557) (lf 107759119564868) (lf 3288473609)) (node (lf 3557187619) (lf 7379517368183718068248) (lf 3557187619) (lf 3557187619)) (node (lf 1712209) (lf 8412670160794827784246) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 7453376393276635529224) (lf 974899) (lf 974899))) (node (node (lf 1261056275853262868) (lf 954857684640038919) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1548461) (lf 123151745187880) (lf 1548461) (lf 1548461)) (node (lf 135254024700054) (lf 9371927884122838220872) (lf 135254024700054) (lf 135254024700054)) (node (lf 2089087) (lf 101164465717260) (lf 2089087) (lf 2089087))) (node (node (lf 11476967587) (lf 918836587893719098) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311491) (lf 1035922479140732972) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101321435) (lf 134703328747588) (lf 15101321435) (lf 15101321435)) (node (lf 3408169) (lf 101165136936982) (lf 3408169) (lf 3408169))))) (node (node (node (node (lf 1106053) (lf 3424565) (lf 7453250302382673575962) (lf 1106053)) (node (lf 125355869642914) (lf 981894678989979720) (lf 125355869642914) (lf 125355869642914)) (node (lf 56630151012419) (lf 7527172396562072010796) (lf 56630151012419) (lf 56630151012419)) (node (lf 1585320401457348696) (lf 1103472078591655956) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 1155211) (lf 3342687) (lf 855785095679164458) (lf 1155211)) (node (lf 97318390243469) (lf 1144039659006836836) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140365) (lf 1117004865827602484) (lf 51132727140365) (lf 51132727140365)) (node (lf 13282128667113555558440) (lf 7453160220494521352200) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 14161191059) (lf 954846693215076376) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 8486403077401597247512) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101206729) (lf 8265042167208377647162) (lf 15101206729) (lf 15101206729)) (node (lf 991349) (lf 7674512144379207122956) (lf 991349) (lf 991349))) (node (node (lf 120407194820755) (lf 112159246352436) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911309487) (lf 1144016568389681192) (lf 105015911309487) (lf 105015911309487)) (node (lf 104576584825608357357961290) (lf 9371927886321861476428) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3449251) (lf 8781388850795878055956) (lf 3449251) (lf 3449251)))) (node (node (node (lf 872488965) (lf 3244351) (lf 828753601907441700) (lf 872488965)) (node (lf 1035927981061849222) (lf 1008918476045942860) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 40136939708425) (lf 8265096202707324796972) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504007331) (lf 1103478676735262756) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828891447050372) (lf 3342697) (lf 999903583229689918) (lf 918828891447050372)) (node (lf 4228243495) (lf 981868287690604568) (lf 4228243495) (lf 4228243495)) (node (lf 121509793800333) (lf 1144037459110920244) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826438291535) (lf 6494001586253917896712) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 117108257235077) (lf 112155286634507) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 8412724187497681911832) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14698569923) (lf 8412697184591615311930) (lf 14698569923) (lf 14698569923)) (node (lf 2040055) (lf 7453178237092054122508) (lf 2040055) (lf 2040055))) (node (node (lf 4228112411) (lf 126450682724363) (lf 4228112411) (lf 4228112411)) (node (lf 104466222612656) (lf 981901273039798312) (lf 104466222612656) (lf 104466222612656)) (node (lf 999919527894007962) (lf 9150593983432754987092) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3244303) (lf 101165002719252) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 101166076461092) (lf 11074183301)) (node (lf 32438747504683) (lf 1035944469373550603) (lf 32438747504683) (lf 32438747504683)) (node (lf 57730333745161) (lf 9371981911925203976236) (lf 57730333745161) (lf 57730333745161)) (node (lf 1099004218327990436) (lf 134703329247300) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1695883) (lf 3424633) (lf 12348883032) (lf 1695883)) (node (lf 11215841098488869093392) (lf 819738698689445912) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7449862223) (lf 8486403093894271664182) (lf 7449862223) (lf 7449862223)) (node (lf 16040911023) (lf 891813890416492552) (lf 16040911023) (lf 16040911023))) (node (node (lf 10671562903) (lf 136348502523944) (lf 10671562903) (lf 10671562903)) (node (lf 103916399583387) (lf 981879282806915112) (lf 103916399583387) (lf 103916399583387)) (node (lf 9003002017000365523092) (lf 8412634141893413404744) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1040507) (lf 7453250294686092181516) (lf 1040507) (lf 1040507))) (node (node (lf 15100797081) (lf 1008906381418037302) (lf 15100797081) (lf 15100797081)) (node (lf 55530505183301) (lf 1144039658134208552) (lf 55530505183301) (lf 55530505183301)) (node (lf 15101305037) (lf 9371981937213971415130) (lf 15101305037) (lf 15101305037)) (node (lf 3375389) (lf 7453178242589612261398) (lf 3375389) (lf 3375389)))) (node (node (node (lf 79791760533807327459983364) (lf 3490133) (lf 891813892429758502) (lf 79791760533807327459983364)) (node (lf 26941055131685) (lf 1026943869671735392) (lf 26941055131685) (lf 26941055131685)) (node (lf 12175202411205714526218) (lf 1026922976333217844) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135805189808295) (lf 828739306377019400) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1187981) (lf 3408255) (lf 108858631192646) (lf 1187981)) (node (lf 3959840787) (lf 9150404799263056248856) (lf 3959840787) (lf 3959840787)) (node (lf 53331750363153) (lf 8265123229802647207990) (lf 53331750363153) (lf 53331750363153)) (node (lf 811091) (lf 909801897425715208) (lf 811091) (lf 811091))) (node (node (lf 101715094462613) (lf 1008900883859898412) (lf 101715094462613) (lf 101715094462613)) (node (lf 69823216705591) (lf 139646432870440) (lf 69823216705591) (lf 69823216705591)) (node (lf 66526963769429) (lf 9371954905720602493000) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902398014) (lf 855760901994168332) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013854883) (lf 981886979388424203) (lf 12013854883) (lf 12013854883)) (node (lf 112713432342661) (lf 7379517379178834346028) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321423) (lf 1103478674856214536) (lf 15101321423) (lf 15101321423)) (node (lf 3244331) (lf 82470352125974) (lf 3244331) (lf 3244331)))))) (node (node (node (node (node (lf 90117) (lf 3440941) (lf 828752501724708890) (lf 90117)) (node (lf 29139809902627) (lf 1026922978950807610) (lf 29139809902627) (lf 29139809902627)) (node (lf 117111747289221) (lf 8412535047308448284716) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070927) (lf 134699301928968) (lf 14967070927) (lf 14967070927))) (node (node (lf 110511187435657) (lf 3342681) (lf 101166210678822) (lf 110511187435657)) (node (lf 26941055082509) (lf 1144037459715145824) (lf 26941055082509) (lf 26941055082509)) (node (lf 120410282221763) (lf 981894675969933364) (lf 120410282221763) (lf 120410282221763)) (node (lf 9076870067985174806694) (lf 6493920521460625080328) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14026940553) (lf 126452897726475) (lf 1071971067906293840) (lf 14026940553)) (node (lf 12550824083) (lf 8043618169236979400728) (lf 12550824083) (lf 12550824083)) (node (lf 123709085573325) (lf 9150593966940080570422) (lf 123709085573325) (lf 123709085573325)) (node (lf 2007267) (lf 5534689831825006821388) (lf 2007267) (lf 2007267))) (node (node (lf 12416393365) (lf 1035922481624170540) (lf 12416393365) (lf 12416393365)) (node (lf 11732696719070832476190) (lf 1026920777309929512) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 66526963769417) (lf 9371981927318366765128) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204243140798) (lf 675621314945531924) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 1204359) (lf 3408183) (lf 855785094605422618) (lf 1204359)) (node (lf 1368103) (lf 1035937874518523976) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 8486403088396713525292) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15101321425) (lf 101165002874900) (lf 15101321425) (lf 15101321425))) (node (node (lf 42334217707533) (lf 3514795) (lf 909820589123387434) (lf 42334217707533)) (node (lf 846773498580123788) (lf 1144040757645852683) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 100344827939107644646129676) (lf 1035944469373550644) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15235375275) (lf 828747002958528520) (lf 15235375275) (lf 15235375275))) (node (node (lf 14161240211) (lf 94560953106443) (lf 14161240211) (lf 14161240211)) (node (lf 101717107859607) (lf 8412634115505134338072) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 8043699252721969889338) (lf 1728595) (lf 1728595)) (node (lf 2007269) (lf 5682272791614206427148) (lf 2007269) (lf 2007269))) (node (node (lf 981886983952621706) (lf 119855827861556) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 9371806279240076607646) (lf 1026930672914726952) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 122610379350219) (lf 9150611993433217990732) (lf 122610379350219) (lf 122610379350219)) (node (lf 3211529) (lf 747678908983590932) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 7010528450110397169700) (lf 2483134469)) (node (lf 57727112241189) (lf 1117004866834595916) (lf 57727112241189) (lf 57727112241189)) (node (lf 48933166964745) (lf 8265123224305089069100) (lf 48933166964745) (lf 48933166964745)) (node (lf 59930430971941) (lf 101166210785318) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 647185) (lf 3285391) (lf 107764488405060) (lf 647185)) (node (lf 12819243183) (lf 1143997876691861528) (lf 12819243183) (lf 12819243183)) (node (lf 990906280989720716) (lf 1144040757645852724) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1958119) (lf 747672311913824264) (lf 1958119) (lf 1958119))) (node (node (lf 116558232961156) (lf 119856096297000) (lf 116558232961156) (lf 116558232961156)) (node (lf 16711622809) (lf 9150611964845915668504) (lf 16711622809) (lf 16711622809)) (node (lf 51133264076821) (lf 9150593969139103825978) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023655) (lf 7010501415318493364236) (lf 2023655) (lf 2023655))) (node (node (lf 1302683) (lf 837769590141796363) (lf 1302683) (lf 1302683)) (node (lf 13356277955) (lf 1144030862041055272) (lf 13356277955) (lf 13356277955)) (node (lf 761947) (lf 9150621005030519259220) (lf 761947) (lf 761947)) (node (lf 3162391) (lf 7453367392674450538516) (lf 3162391) (lf 3162391)))) (node (node (node (lf 319495) (lf 3391821) (lf 909817291662245924) (lf 319495)) (node (lf 10994520702000933650442) (lf 1144030862913814612) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912455598217) (lf 954863182198259764) (lf 114912455598217) (lf 114912455598217)) (node (lf 57731273252903) (lf 1103492972131467326) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695903) (lf 3187075) (lf 909831584239665214) (lf 1695903)) (node (lf 11879686289) (lf 981868287690702872) (lf 11879686289) (lf 11879686289)) (node (lf 13893198023) (lf 8265060179407863906358) (lf 13893198023) (lf 13893198023)) (node (lf 15973613744) (lf 7305766411889671651336) (lf 15973613744) (lf 15973613744))) (node (node (lf 12282224791) (lf 94561490010123) (lf 12282224791) (lf 12282224791)) (node (lf 855787295844221098) (lf 1144008871808172072) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 16577716423) (lf 8265096218100487585864) (lf 16577716423) (lf 16577716423)) (node (lf 958573) (lf 7453277316283856453644) (lf 958573) (lf 958573))) (node (node (lf 1843345) (lf 1035927979182309430) (lf 1843345) (lf 1843345)) (node (lf 97926681079912863791333380) (lf 837764092583641132) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69825498701903) (lf 9150621011627589025888) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227941) (lf 7453232285785140805654) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155659) (lf 3178801) (lf 6272640667264605274138) (lf 155659)) (node (lf 29139809902597) (lf 1116994970222805003) (lf 29139809902597) (lf 29139809902597)) (node (lf 7822338331541218279556) (lf 7527109346167288709164) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 140202699612319) (lf 738667312957390860) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 900803497552822404) (lf 3490139) (lf 891803991590617126) (lf 900803497552822404)) (node (lf 11068532857727317475340) (lf 1035953265466703883) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698504387) (lf 1117002666804314164) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755017) (lf 7674512142180183867400) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1204243) (lf 774702708119928856) (lf 1204243) (lf 1204243)) (node (lf 1387172460461703188) (lf 9150422813661565763608) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101206735) (lf 9371972910223507357750) (lf 15101206735) (lf 15101206735)) (node (lf 2023635) (lf 6272559594774731063308) (lf 2023635) (lf 2023635))) (node (node (lf 1269787) (lf 100064618266676) (lf 1269787) (lf 1269787)) (node (lf 12819325087) (lf 900822184887795752) (lf 12819325087) (lf 12819325087)) (node (lf 12691792317210304249880) (lf 8412670172889455689804) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3187075) (lf 6125057704176870785044) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335435) (lf 3391803) (lf 999900282681540634) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1144024265575612488) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15503777987) (lf 8043699245025388494892) (lf 15503777987) (lf 15503777987)) (node (lf 6913040483) (lf 1103492969312894996) (lf 6913040483) (lf 6913040483))) (node (node (lf 112709673787525) (lf 3457381) (lf 7453340386469849055280) (lf 112709673787525)) (node (lf 3288719403) (lf 1144050654123114616) (lf 3288719403) (lf 3288719403)) (node (lf 114912724082829) (lf 1026940568519524404) (lf 114912724082829) (lf 114912724082829)) (node (lf 15168258218) (lf 6125057697579801018376) (lf 15168258218) (lf 15168258218))) (node (node (lf 5704425491) (lf 100064618266664) (lf 5704425491) (lf 5704425491)) (node (lf 100617327796375) (lf 8412670144302153367576) (lf 100617327796375) (lf 100617327796375)) (node (lf 1745107) (lf 9150503897146556252218) (lf 1745107) (lf 1745107)) (node (lf 8121147495) (lf 675616916899020812) (lf 8121147495) (lf 8121147495))) (node (node (lf 1279072873453092876) (lf 123154362794036) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12819308721) (lf 954875276826345512) (lf 12819308721) (lf 12819308721)) (node (lf 122610245066955) (lf 9372062994310682837068) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326217) (lf 765693307493105684) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3162439) (lf 7010555471708161441828) (lf 9463472261)) (node (lf 26940786647049) (lf 981901276328181844) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535120437257) (lf 8412724198492798189612) (lf 44535120437257) (lf 44535120437257)) (node (lf 107598678076773038304280612) (lf 134701315194918) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1187979) (lf 3359091) (lf 999907981276201030) (lf 1187979)) (node (lf 16040452267) (lf 7379472332187444281368) (lf 16040452267) (lf 16040452267)) (node (lf 6376005711) (lf 7822257256844736544822) (lf 6376005711) (lf 6376005711)) (node (lf 17114718439) (lf 7453250292487068925960) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256524826167014998022) (lf 125351036780551) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 34638576050203) (lf 9372062965723380514840) (lf 34638576050203) (lf 34638576050203)) (node (lf 102762974726246480931749908) (lf 9371972912422530613306) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13872496543863466164312) (lf 738667311682322444) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10671579287) (lf 918834388602028086) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 1144034160575987752) (lf 13624729795) (lf 13624729795)) (node (lf 6241820749) (lf 8486511200076538052698) (lf 6241820749) (lf 6241820749)) (node (lf 3293463) (lf 7674755343157132083220) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1368199) (lf 3211601) (lf 828755801064947750) (lf 1368199)) (node (lf 11611234467) (lf 1035947767908483083) (lf 11611234467) (lf 11611234467)) (node (lf 110514207752328) (lf 1035927976698888244) (lf 110514207752328) (lf 110514207752328)) (node (lf 108203214782563847118798886) (lf 134703328591940) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1140957193) (lf 3416479) (lf 891820485338775620) (lf 1140957193)) (node (lf 1466419) (lf 1116976278525083672) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 9371864823832450269238) (lf 16040714439) (lf 16040714439)) (node (lf 1007735) (lf 7674728314962298044424) (lf 1007735) (lf 1007735))) (node (node (lf 48929945346069) (lf 837764098019508268) (lf 48929945346069) (lf 48929945346069)) (node (lf 855786745484361882) (lf 112155286732840) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 135254830104774) (lf 9371900862525073948744) (lf 135254830104774) (lf 135254830104774)) (node (lf 2007229) (lf 891813890684928012) (lf 2007229) (lf 2007229))) (node (node (lf 2885984291) (lf 900822189115768890) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853827) (lf 981879282806980652) (lf 117111478853827) (lf 117111478853827)) (node (lf 12913153249393756454942) (lf 9371981942711529554020) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260711) (lf 936849887629803542) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548883) (lf 3309873) (lf 6494019610548032061466) (lf 548883)) (node (lf 125905692565667) (lf 918844284206678088) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167501956) (lf 8412553061706957799468) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1843297) (lf 882782501033508876) (lf 1843297) (lf 1843297))) (node (node (lf 221195) (lf 3277151) (lf 91266445148198) (lf 221195)) (node (lf 103915460059301) (lf 1117018061242564708) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 1008918473160097844) (lf 44535388921869) (lf 44535388921869)) (node (lf 66527500738601) (lf 828744803935240200) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 10134659219) (lf 900803497418096664) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 8043681219631762702360) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101206733) (lf 7527172404258653405242) (lf 15101206733) (lf 15101206733)) (node (lf 1728691) (lf 7231790286609372577804) (lf 1728691) (lf 1728691))) (node (node (lf 50031738740763) (lf 102258474123275) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325175) (lf 1026922976333217832) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 8265123241897275113548) (lf 1794139) (lf 1794139)) (node (lf 3260675) (lf 7231862348601457147924) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597603) (lf 3522875) (lf 891797395594592282) (lf 1597603)) (node (lf 127005875364007) (lf 954875280517398604) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535120453701) (lf 9150503889449974857772) (lf 44535120453701) (lf 44535120453701)) (node (lf 15369789603) (lf 134700241584150) (lf 15369789603) (lf 15369789603))) (node (node (lf 918813498284261508) (lf 3408231) (lf 96764003287088) (lf 918813498284261508)) (node (lf 3154468903) (lf 837753097467265048) (lf 3154468903) (lf 3154468903)) (node (lf 121510062301381) (lf 1026943867054456884) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 7453223270889304653832) (lf 7315497005) (lf 7315497005))) (node (node (lf 5704687637) (lf 102263909990440) (lf 5704687637) (lf 5704687637)) (node (lf 7010591510958326464662) (lf 8412697165899917639704) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1794259) (lf 8412670162993851039802) (lf 1794259) (lf 1794259)) (node (lf 7986798647) (lf 6493947545257412608012) (lf 7986798647) (lf 7986798647))) (node (node (lf 156136825323532) (lf 125351036878859) (lf 156136825323532) (lf 156136825323532)) (node (lf 1548473) (lf 1035940071326973992) (lf 1548473) (lf 1548473)) (node (lf 999920078253867162) (lf 9371927890719907987540) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3326221) (lf 909828289731313684) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3293511) (lf 882806693040783396) (lf 10000375941)) (node (lf 10920940892388331929636) (lf 1026937269984591883) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 57730333810761) (lf 9150611975841031946284) (lf 57730333810761) (lf 57730333810761)) (node (lf 125909316706469) (lf 134701583630378) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1695889) (lf 3252619) (lf 111063023288394) (lf 1695889)) (node (lf 1450033) (lf 8412490000317058220056) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 7822320307239519846454) (lf 7449731147) (lf 7449731147)) (node (lf 17114718383) (lf 792708308187611144) (lf 17114718383) (lf 17114718383))) (node (node (lf 100615582834835) (lf 126452897726504) (lf 100615582834835) (lf 100615582834835)) (node (lf 11585104749883086422042) (lf 900814488306286632) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1098999269653364932) (lf 7822338331533634011208) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712122612) (lf 747674510937079820) (lf 16712122612) (lf 16712122612))) (node (node (lf 14966579351) (lf 954863185889493046) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1144037459110920232) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 9150612001129799385178) (lf 14832853205) (lf 14832853205)) (node (lf 3195163) (lf 6051225692985136201750) (lf 3195163) (lf 3195163)))) (node (node (node (lf 40134926016521) (lf 3391829) (lf 792724800862027814) (lf 40134926016521)) (node (lf 12550758563) (lf 1144034161180262490) (lf 12550758563) (lf 12550758563)) (node (lf 50033081294923) (lf 918836583665713204) (lf 50033081294923) (lf 50033081294923)) (node (lf 127008828350631) (lf 134704133898320) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 5435957257) (lf 3539325) (lf 909835983359918150) (lf 5435957257)) (node (lf 3557187603) (lf 7822239225953552613400) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412361) (lf 8486457137089800208438) (lf 53331750412361) (lf 53331750412361)) (node (lf 1007715) (lf 7674737322161552801800) (lf 1007715) (lf 1007715))) (node (node (lf 1261056275853246472) (lf 954857688331354156) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1564735) (lf 125351036878888) (lf 1564735) (lf 1564735)) (node (lf 135254830006422) (lf 8412724213885960978504) (lf 135254830006422) (lf 135254830006422)) (node (lf 69826438225983) (lf 101164465848332) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013838499) (lf 954865384644313146) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182403) (lf 1116987273641361452) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025195727) (lf 1103458883646619656) (lf 123710025195727) (lf 123710025195727)) (node (lf 3457321) (lf 7453340372176197894166) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138821) (lf 3473717) (lf 765696604954247194) (lf 1138821)) (node (lf 1026915284114751620) (lf 1008916276754251848) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027628456416746422278) (lf 7822320301741961707564) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1585320401457348688) (lf 738671711003901972) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1269899) (lf 3408225) (lf 909828291207708714) (lf 1269899)) (node (lf 103915728511117) (lf 1117019160485757030) (lf 103915728511117) (lf 103915728511117)) (node (lf 59928820162573) (lf 1144026463994478644) (lf 59928820162573) (lf 59928820162573)) (node (lf 13282196222757233557544) (lf 7674521149379438624776) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10403111059) (lf 981868290979348504) (lf 10403111059) (lf 10403111059)) (node (lf 101717107957927) (lf 9150485864056349065240) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709085524113) (lf 8412616119798322495546) (lf 123709085524113) (lf 123709085524113)) (node (lf 958565) (lf 666609716570521612) (lf 958565) (lf 958565))) (node (node (lf 120409073901723) (lf 112159514787892) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551866551) (lf 918844280247222312) (lf 140200551866551) (lf 140200551866551)) (node (lf 104576584825608357357961242) (lf 8412724216084984234060) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3514795) (lf 6494001592850987663380) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1409359877) (lf 3277119) (lf 7453232293481722200100) (lf 1409359877)) (node (lf 1035927981531652230) (lf 1026932874287022156) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 48933703852103) (lf 8412670155297269645356) (lf 48933703852103) (lf 48933703852103)) (node (lf 1859779) (lf 134702523777060) (lf 1859779) (lf 1859779))) (node (node (lf 139275) (lf 3195245) (lf 104465953521726) (lf 139275)) (node (lf 7449468967) (lf 1008889885857480728) (lf 7449468967) (lf 7449468967)) (node (lf 990906280989769924) (lf 1035953265466703924) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 69826438291503) (lf 828753600028393480) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83572884127876) (lf 116557292929064) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653869361651826838) (lf 8486511163792654336024) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569875) (lf 9150566947541339553850) (lf 14698569875) (lf 14698569875)) (node (lf 16712130743) (lf 693631314334793740) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375596059) (lf 136348502523956) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 1008922871206674472) (lf 1597507) (lf 1597507)) (node (lf 1810525) (lf 9371954912317672259668) (lf 1810525) (lf 1810525)) (node (lf 3260687) (lf 7305766418486741418004) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221666949) (lf 3195211) (lf 7453340379872779288612) (lf 13221666949)) (node (lf 32438613270563) (lf 1117009264881107028) (lf 32438613270563) (lf 32438613270563)) (node (lf 99135754527527676485877768) (lf 9372062976718496792620) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 134155788124324) (lf 134703463465030) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1302663) (lf 3449251) (lf 130854232637544) (lf 1302663)) (node (lf 1369121227842879504) (lf 837753097467363352) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14027448523) (lf 9150485880549023481910) (lf 14027448523) (lf 14027448523)) (node (lf 17114718415) (lf 909828288926007304) (lf 17114718415) (lf 17114718415))) (node (node (lf 12282175639) (lf 136347495235595) (lf 12282175639) (lf 12282175639)) (node (lf 105015911276715) (lf 1008900880973791272) (lf 105015911276715) (lf 105015911276715)) (node (lf 1098999269653250196) (lf 8486421118188385828936) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 1007707) (lf 765688908372852748) (lf 1007707) (lf 1007707))) (node (node (lf 1843359) (lf 1026920779659116598) (lf 1843359) (lf 1843359)) (node (lf 55531042054213) (lf 1117019159478976552) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832804045) (lf 9372063002007264231514) (lf 14832804045) (lf 14832804045)) (node (lf 3391773) (lf 693636812966674454) (lf 3391773) (lf 3391773)))) (node (node (node (lf 79791760605864921497911300) (lf 3539285) (lf 909828290939273254) (lf 79791760605864921497911300)) (node (lf 26941055131661) (lf 1035951068658057312) (lf 26941055131661) (lf 26941055131661)) (node (lf 12175256455500821782538) (lf 1116994970222805044) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1108016365720846534) (lf 7305541231908302716936) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 11879456909) (lf 3441023) (lf 999907975907491910) (lf 11879456909)) (node (lf 12550856883) (lf 9371765728147973521432) (lf 12550856883) (lf 12550856883)) (node (lf 101553310987325458780586000) (lf 8412697182392592056374) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811059) (lf 936823495189987336) (lf 811059) (lf 811059))) (node (node (lf 10268893321) (lf 1026915282100977708) (lf 10268893321) (lf 10268893321)) (node (lf 69823216705583) (lf 900819985864507432) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332287332377) (lf 8486529204579442917448) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310388959) (lf 7453376395475658784780) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 15235080355) (lf 981886982677020730) (lf 15235080355) (lf 15235080355)) (node (lf 125908377215173) (lf 7527091331768779194412) (lf 125908377215173) (lf 125908377215173)) (node (lf 17114603743) (lf 134702523547656) (lf 17114603743) (lf 17114603743)) (node (lf 3260715) (lf 999881587628425238) (lf 3260715) (lf 3260715)))))) (node (node (node (node (node (lf 155653) (lf 3457325) (lf 7010501423015074758682) (lf 155653)) (node (lf 29140078338083) (lf 1035930175722176523) (lf 29140078338083) (lf 29140078338083)) (node (lf 125907840311429) (lf 9150404810258172526636) (lf 125907840311429) (lf 125907840311429)) (node (lf 17114587355) (lf 134699302060040) (lf 17114587355) (lf 17114587355))) (node (node (lf 684626317392527492) (lf 3359067) (lf 1071957877524906022) (lf 684626317392527492)) (node (lf 59926672416781) (lf 1144037459110920203) (lf 59926672416781) (lf 59926672416781)) (node (lf 13758980291) (lf 1008916274136809524) (lf 13758980291) (lf 13758980291)) (node (lf 66527500755045) (lf 828743704423596040) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1450129) (lf 136348770959367) (lf 122052770775128) (lf 1450129)) (node (lf 837769598262853778) (lf 8264979098121896673304) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 14027448525) (lf 9371954895824997842998) (lf 14027448525) (lf 14027448525)) (node (lf 2007251) (lf 5682263784414951669772) (lf 2007251) (lf 2007251))) (node (node (lf 101715094446217) (lf 1116987273641295883) (lf 101715094446217) (lf 101715094446217)) (node (lf 96114251522628260181950494) (lf 1035927976698888232) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332287234073) (lf 9372062992111659581512) (lf 53332287234073) (lf 53332287234073)) (node (lf 140203706269886) (lf 828747003763834900) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 1335431) (lf 3424567) (lf 891813891624452122) (lf 1335431)) (node (lf 30239321546787) (lf 1035937872303685643) (lf 30239321546787) (lf 30239321546787)) (node (lf 13490512067) (lf 9150485875051465343020) (lf 13490512067) (lf 13490512067)) (node (lf 15101305041) (lf 1103489670777962516) (lf 15101305041) (lf 15101305041))) (node (node (lf 42334217674757) (lf 3375461) (lf 909828291610361904) (lf 42334217674757)) (node (lf 846771849111306380) (lf 1144040758518464614) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939109294114897932) (lf 1117009263874179124) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15973761226) (lf 7305604282303086018568) (lf 15973761226) (lf 15973761226))) (node (node (lf 7748434236364146507923) (lf 94567328481320) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 9150503878454858579992) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107603027) (lf 8265060181606887161914) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 6051207673089068548108) (lf 2007253) (lf 2007253))) (node (node (lf 981886983751221386) (lf 119852807651339) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 12819341497) (lf 1035937872303685672) (lf 12819341497) (lf 12819341497)) (node (lf 122610379350171) (lf 9371972922318135263308) (lf 122610379350171) (lf 122610379350171)) (node (lf 3227913) (lf 7010528441314304147476) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3195205) (lf 7453250307880231714852) (lf 4630618117)) (node (lf 26940786663433) (lf 1117004865827602443) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259986953) (lf 8412697176895033917484) (lf 57729259986953) (lf 57729259986953)) (node (lf 57731139018789) (lf 134702523793446) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647199) (lf 3309935) (lf 909835988728627270) (lf 647199)) (node (lf 16040468655) (lf 774702702281457688) (lf 16040468655) (lf 16040468655)) (node (lf 1695823) (lf 1144050653250650164) (lf 1695823) (lf 1695823)) (node (lf 2089199) (lf 6494019600652427411464) (lf 2089199) (lf 2089199))) (node (node (lf 116558434312324) (lf 123154362794024) (lf 116558434312324) (lf 116558434312324)) (node (lf 136351858475160) (lf 9371972893730832941080) (lf 136351858475160) (lf 136351858475160)) (node (lf 48933972254741) (lf 9371954898024021098554) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 7231862344203410636812) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302679) (lf 837769595577647158) (lf 1302679) (lf 1302679)) (node (lf 13624713411) (lf 1008926169741606952) (lf 13624713411) (lf 13624713411)) (node (lf 6510321749) (lf 9371981933915436531796) (lf 6510321749) (lf 6510321749)) (node (lf 3211543) (lf 7453376399873705295892) (lf 3211543) (lf 3211543)))) (node (node (node (lf 581639) (lf 3457357) (lf 936838889426518052) (lf 581639)) (node (lf 102816082665643) (lf 1008926172627337306) (lf 102816082665643) (lf 102816082665643)) (node (lf 114362699792580) (lf 981884780365135924) (lf 114362699792580) (lf 114362699792580)) (node (lf 61029808136231) (lf 134702925938750) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1695919) (lf 3219847) (lf 936853183077679166) (lf 1695919)) (node (lf 1450157) (lf 1008889885857579032) (lf 1450157) (lf 1450157)) (node (lf 14966972619) (lf 8412634131997808754742) (lf 14966972619) (lf 14966972619)) (node (lf 15973613744) (lf 7453340364479616499720) (lf 15973613744) (lf 15973613744))) (node (node (lf 6715326495144419672198) (lf 94567328546860) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855787295844221082) (lf 100059182432296) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14966907031) (lf 8412670170690432434248) (lf 14966907031) (lf 14966907031)) (node (lf 893021) (lf 792710507210866700) (lf 893021) (lf 893021))) (node (node (lf 123155906756752) (lf 1116992772206690358) (lf 123155906756752) (lf 123155906756752)) (node (lf 97926681115941660810297348) (lf 900814488306352172) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 69825498701855) (lf 9371981940512506298464) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162407) (lf 7453250300183650320406) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 286731) (lf 3211569) (lf 828753601236353050) (lf 286731)) (node (lf 55528894308389) (lf 1116994971498381370) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412634141899923931268) (lf 7822257251347178405932) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587343) (lf 747674512212148236) (lf 17114587343) (lf 17114587343))) (node (node (lf 900803498022609030) (lf 3539291) (lf 891803992664358950) (lf 900803498022609030)) (node (lf 11068532859376786243596) (lf 1035953267949748324) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8043708269824413548682) (lf 1144024264971190324) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 66527500754985) (lf 666607517547266056) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1543675923) (lf 83571943833624) (lf 1543675923) (lf 1543675923)) (node (lf 11363716796102272647188) (lf 9371783742546483036184) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123709085556937) (lf 9150620988537844842550) (lf 123709085556937) (lf 123709085556937)) (node (lf 2023603) (lf 6493920523659648335884) (lf 2023603) (lf 2023603))) (node (node (lf 3959676955) (lf 100059182432267) (lf 3959676955) (lf 3959676955)) (node (lf 17114325179) (lf 918836583665713192) (lf 17114325179) (lf 17114325179)) (node (lf 12691900403601361141784) (lf 8486457149184428113996) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3195139) (lf 6493992585651732906004) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1597579) (lf 3440955) (lf 101165405372442) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 1144024264971190283) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15503843527) (lf 8265060173910305767468) (lf 15503843527) (lf 15503843527)) (node (lf 15504023779) (lf 134700107235348) (lf 15504023779) (lf 15504023779))) (node (node (lf 112711552868493) (lf 3506533) (lf 891809489148756016) (lf 112711552868493)) (node (lf 3288719399) (lf 774702701744554008) (lf 3288719399) (lf 3288719399)) (node (lf 121509793849541) (lf 1035947767908483124) (lf 121509793849541) (lf 121509793849541)) (node (lf 130857051963562) (lf 6493992579054663139336) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3556974613) (lf 100059182333963) (lf 3556974613) (lf 3556974613)) (node (lf 105015642742935) (lf 8486457120597125791768) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698586323) (lf 9371864826031473524794) (lf 14698586323) (lf 14698586323)) (node (lf 8121147447) (lf 6051225687487578062860) (lf 8121147447) (lf 8121147447))) (node (node (lf 156136825372692) (lf 123151745187851) (lf 156136825372692) (lf 156136825372692)) (node (lf 1564857) (lf 981896874993221672) (lf 1564857) (lf 1564857)) (node (lf 122610245066907) (lf 8265123246295321624660) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178765) (lf 7453277320681902964756) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3211591) (lf 7453277329477995986980) (lf 10000343173)) (node (lf 57727649128485) (lf 1008922873824018516) (lf 57727649128485) (lf 57727649128485)) (node (lf 57730333745221) (lf 9150593961442522431532) (lf 57730333745221) (lf 57730333745221)) (node (lf 107598678058756990325784612) (lf 134701315325990) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 1187975) (lf 3391859) (lf 108864000032838) (lf 1187975)) (node (lf 12819226791) (lf 7527046284777389129752) (lf 12819226791) (lf 12819226791)) (node (lf 7449747535) (lf 8264979114614571089974) (lf 7449747535) (lf 7449747535)) (node (lf 16040911055) (lf 828759097586614280) (lf 16040911055) (lf 16040911055))) (node (node (lf 10256632912558071889926) (lf 125353386082344) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11585104751532957909034) (lf 94561490010152) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 102762974726248130400518164) (lf 9150620990736868098106) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1693419988264583272) (lf 828753600296828940) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 12819095707) (lf 918834388870463542) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 1026943867054456872) (lf 14161633475) (lf 14161633475)) (node (lf 761941) (lf 9150593986731289870426) (lf 761941) (lf 761941)) (node (lf 3326231) (lf 909808494495481876) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1630343) (lf 3244369) (lf 7453250308979743342630) (lf 1630343)) (node (lf 12550774955) (lf 1117012563415990362) (lf 12550774955) (lf 12550774955)) (node (lf 114362699792520) (lf 1116992771199516724) (lf 114362699792520) (lf 114362699792520)) (node (lf 108203214755541699262988326) (lf 1103496271203270726) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 3288473613) (lf 3441021) (lf 936856480538820676) (lf 3288473613)) (node (lf 3691421747) (lf 1143997876691959832) (lf 3691421747) (lf 3691421747)) (node (lf 16040845519) (lf 8043735279319965663286) (lf 16040845519) (lf 16040845519)) (node (lf 974947) (lf 882780299661443080) (lf 974947) (lf 974947))) (node (node (lf 48929945346057) (lf 900814492534374444) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548475) (lf 116553870114856) (lf 1548475) (lf 1548475)) (node (lf 122059885166742) (lf 8412697192288196706376) (lf 122059885166742) (lf 122059885166742)) (node (lf 1810621) (lf 909828289194442764) (lf 1810621) (lf 1810621))) (node (node (lf 2886000675) (lf 900822189384204346) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 1008900880973856812) (lf 125907571876035) (lf 125907571876035)) (node (lf 12913288357932668928030) (lf 9372063007504822370404) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3309863) (lf 101165136805910) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 548899) (lf 3375413) (lf 828755800259641370) (lf 548899)) (node (lf 125905692565637) (lf 954873081225707592) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 9150422824656682041388) (lf 1630279) (lf 1630279)) (node (lf 53332690018385) (lf 134699570364428) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 352267) (lf 3293535) (lf 7453277332776530870314) (lf 352267)) (node (lf 95119232770189) (lf 1144039658738401380) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 1026932871938015284) (lf 42336231399437) (lf 42336231399437)) (node (lf 57731139051561) (lf 7231799291609604079624) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 10403094675) (lf 900803497686532120) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 8265042148516679974936) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709085556881) (lf 7822320309438543102010) (lf 123709085556881) (lf 123709085556881)) (node (lf 1108019663920054450) (lf 7305577262904345001996) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 50031738707987) (lf 102263909990452) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114325167) (lf 1035930175722176552) (lf 17114325167) (lf 17114325167)) (node (lf 52232909905947) (lf 8412697194487219961932) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293443) (lf 7453223277486374420500) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7158066364012550996100) (lf 3162431) (lf 6272640672762163413028) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 981896878281670732) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964805) (lf 9371864818334892130348) (lf 48933166964805) (lf 48933166964805)) (node (lf 1892579) (lf 765696606900404250) (lf 1892579) (lf 1892579))) (node (node (lf 7527046280383705464964) (lf 3457383) (lf 909831590682116158) (lf 7527046280383705464964)) (node (lf 4228243499) (lf 918817891967893528) (lf 4228243499) (lf 4228243499)) (node (lf 114912724033677) (lf 1035951066443415604) (lf 114912724033677) (lf 114912724033677)) (node (lf 1639370194458083372) (lf 738665112659066888) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 83418980840614172431630340) (lf 109960223064104) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9076653869361651925158) (lf 9150566928849641881624) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728707) (lf 9150539925943575281722) (lf 1728707) (lf 1728707)) (node (lf 17114800375) (lf 828747003226963980) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302559) (lf 125353654517812) (lf 1302559) (lf 1302559)) (node (lf 1548465) (lf 1117004865827602472) (lf 1548465) (lf 1548465)) (node (lf 999920078253801626) (lf 8412724220483030745172) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162383) (lf 936849887495585812) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 909828290805055524) (lf 11074117765)) (node (lf 10920940888539839889416) (lf 1026937272601968724) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 48933703852041) (lf 9371972904725949218860) (lf 48933703852041) (lf 48933703852041)) (node (lf 134155788370116) (lf 134701986283568) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 1302667) (lf 3375481) (lf 114361558040656) (lf 1302667)) (node (lf 26941189365801) (lf 9150359763266782461976) (lf 26941189365801) (lf 26941189365801)) (node (lf 6375989319) (lf 8265042165009354391606) (lf 6375989319) (lf 6375989319)) (node (lf 17114718439) (lf 855785093397463048) (lf 17114718439) (lf 17114718439))) (node (node (lf 10268893331) (lf 126450682626059) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559979) (lf 918828887084204072) (lf 105016045559979) (lf 105016045559979)) (node (lf 1098999269653364884) (lf 8043699260418551283784) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905708437688) (lf 828755799320117260) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14966841503) (lf 981884783653765174) (lf 14966841503) (lf 14966841503)) (node (lf 55531042021443) (lf 1035953265466703912) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832853197) (lf 9371972930014716657754) (lf 14832853197) (lf 14832853197)) (node (lf 3244315) (lf 6272586621870053474326) (lf 3244315) (lf 3244315)))) (node (node (node (lf 40134926082057) (lf 3424597) (lf 855785095410728998) (lf 40134926082057)) (node (lf 6862972516324592599178) (lf 1144034161448697946) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50032947060803) (lf 981886979388424244) (lf 50032947060803) (lf 50032947060803)) (node (lf 135805726941351) (lf 16442523736) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 5436219409) (lf 3359103) (lf 936857580050448454) (lf 5436219409)) (node (lf 3959873587) (lf 8264961083723387158552) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395977) (lf 9150539923744552026166) (lf 53331750395977) (lf 53331750395977)) (node (lf 1007699) (lf 891787498916200456) (lf 1007699) (lf 1007699))) (node (node (lf 10268893333) (lf 981879286095626284) (lf 10268893333) (lf 10268893333)) (node (lf 34638576148527) (lf 126450682724392) (lf 34638576148527) (lf 34638576148527)) (node (lf 1108007568218308758) (lf 8486511190180933402696) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 14093884496544902529118) (lf 7453340366678639755276) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15235063971) (lf 954865381221548043) (lf 15235063971) (lf 15235063971)) (node (lf 117111747322053) (lf 1144008871808237612) (lf 117111747322053) (lf 117111747322053)) (node (lf 140202833862875) (lf 1103463281693196296) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 891795195497594902) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204357) (lf 3506485) (lf 828759098794573850) (lf 1204357)) (node (lf 125355399856260) (lf 1008916277022687304) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217785703672605851654) (lf 8043681230626878980140) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1585320401323098192) (lf 1103475377126588436) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 1400971) (lf 3440993) (lf 101166479114282) (lf 1400971)) (node (lf 103915460010125) (lf 1117019159478976523) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551661581) (lf 981901273039798324) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040878283) (lf 675614716802023432) (lf 16040878283) (lf 16040878283))) (node (node (lf 12013723795) (lf 1008889888475185176) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 9371846792941266337816) (lf 101717107957911) (lf 101717107957911)) (node (lf 14027399313) (lf 9150485882748046737466) (lf 14027399313) (lf 14027399313)) (node (lf 958549) (lf 8191020978444014092300) (lf 958549) (lf 958549))) (node (node (lf 120409073868947) (lf 116557292929076) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 954873077803057192) (lf 140200551866543) (lf 140200551866543)) (node (lf 104576584825608357357895706) (lf 9150593979034708475980) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 828753600833699860) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483101701) (lf 3309887) (lf 747687705076613156) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1026932874555457612) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874311) (lf 8486457131592242069548) (lf 57729796874311) (lf 57729796874311)) (node (lf 1859747) (lf 101166076616740) (lf 1859747) (lf 1859747))) (node (node (lf 139271) (lf 3309933) (lf 891820490707484740) (lf 139271)) (node (lf 7449600047) (lf 1026904284635398168) (lf 7449600047) (lf 7449600047)) (node (lf 936861435992506508) (lf 1117018059967332404) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1648378493358686254) (lf 7305658325498614562824) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 954846693886673028) (lf 116553870016523) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653868811560468630) (lf 9150593950447406153752) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1744981) (lf 9371927876426256826426) (lf 1744981) (lf 1744981)) (node (lf 17114783975) (lf 693631315408535564) (lf 17114783975) (lf 17114783975))) (node (node (lf 4228112407) (lf 136347495333899) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 1026937269984591912) (lf 4765294659) (lf 4765294659)) (node (lf 6510321755) (lf 8486529211176512684116) (lf 6510321755) (lf 6510321755)) (node (lf 3293455) (lf 7453340371076686266388) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 855774096133701668) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 1117009263874179083) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614661) (lf 837769590141796404) (lf 114912455614661) (lf 114912455614661)) (node (lf 1892455) (lf 134703731900490) (lf 1892455) (lf 1892455))) (node (node (lf 1433735) (lf 3473785) (lf 882809986475393086) (lf 1433735)) (node (lf 1369121227842846736) (lf 900803493190074392) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 14027448519) (lf 9371846809433940754486) (lf 14027448519) (lf 14027448519)) (node (lf 16040730801) (lf 936849886690279432) (lf 16040730801) (lf 16040730801))) (node (node (lf 100615985488019) (lf 136348770959400) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911276699) (lf 1026915279751708712) (lf 105015911276699) (lf 105015911276699)) (node (lf 14967005383) (lf 9150503904843137646664) (lf 14967005383) (lf 14967005383)) (node (lf 1007675) (lf 765688909446594572) (lf 1007675) (lf 1007675))) (node (node (lf 1253521) (lf 1026920777309929483) (lf 1253521) (lf 1253521)) (node (lf 55531042086981) (lf 1144040757645852712) (lf 55531042086981) (lf 55531042086981)) (node (lf 1008927827197329612) (lf 8486529217773582450784) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3440925) (lf 6272631657866327261206) (lf 3440925) (lf 3440925)))) (node (node (node (lf 79791760605869319544422404) (lf 3178841) (lf 936849888703545382) (lf 79791760605869319544422404)) (node (lf 24741897609229) (lf 1035951066443415563) (lf 24741897609229) (lf 24741897609229)) (node (lf 12175256455500754599946) (lf 1144016568389681204) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1108016365720846502) (lf 7453115184498247565320) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 14026940557) (lf 3506559) (lf 936859780147445834) (lf 14026940557)) (node (lf 12282388643) (lf 7379535382582227583000) (lf 12282388643) (lf 12282388643)) (node (lf 12396576851988690042896) (lf 9150566945342316298294) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 679987) (lf 936823496263729160) (lf 679987) (lf 679987))) (node (node (lf 12416393367) (lf 1026915279751708683) (lf 12416393367) (lf 12416393367)) (node (lf 69823216672815) (lf 918834384642424872) (lf 69823216672815) (lf 69823216672815)) (node (lf 66526426865737) (lf 9150611991234194735176) (lf 66526426865737) (lf 66526426865737)) (node (lf 140203773386943) (lf 891789699013197836) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 12013887651) (lf 1008908580172857402) (lf 12013887651) (lf 12013887651)) (node (lf 117111478853765) (lf 7822239236948668891180) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101321375) (lf 1103489669972656136) (lf 15101321375) (lf 15101321375)) (node (lf 3309867) (lf 6125057707475405668378) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 286725) (lf 3506477) (lf 7453223280784909303834) (lf 286725)) (node (lf 29140078370853) (lf 1035930178205564986) (lf 29140078370853) (lf 29140078370853)) (node (lf 125908377182341) (lf 9371765739143089799212) (lf 125908377182341) (lf 125908377182341)) (node (lf 14967070879) (lf 1103463281961631756) (lf 14967070879) (lf 14967070879))) (node (node (lf 7379382255801213173892) (lf 3391835) (lf 7453340380972290916390) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 1144037459983581280) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698520779) (lf 1026930672914726964) (lf 14698520779) (lf 14698520779)) (node (lf 57731273498697) (lf 7305577260705321746440) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1712273) (lf 83571943735320) (lf 1712273) (lf 1712273)) (node (lf 29140480991253) (lf 8412553050711841521688) (lf 29140480991253) (lf 29140480991253)) (node (lf 123709085573321) (lf 8486529194683838267446) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007219) (lf 6051198665889813790732) (lf 2007219) (lf 2007219))) (node (node (lf 12416393353) (lf 1116987274916986924) (lf 12416393353) (lf 12416393353)) (node (lf 12819325111) (lf 1116992771199516712) (lf 12819325111) (lf 12819325111)) (node (lf 66526963769369) (lf 8043735291414593568844) (lf 66526963769369) (lf 66526963769369)) (node (lf 1148553160883421374) (lf 7453178241490100633620) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1597575) (lf 3522871) (lf 909828290133966874) (lf 1597575)) (node (lf 56628540153895) (lf 1117002667811340360) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893181639) (lf 9371846803936382615596) (lf 13893181639) (lf 13893181639)) (node (lf 123709958095056) (lf 882786899080019988) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 5167751181) (lf 3391845) (lf 936849889374634032) (lf 5167751181)) (node (lf 846773498580074636) (lf 1144050653854679160) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724082885) (lf 1144030862041055284) (lf 114912724082885) (lf 114912724082885)) (node (lf 15973761194) (lf 7453178234893030866952) (lf 15973761194) (lf 15973761194))) (node (node (lf 1220629) (lf 3489988619) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 8043735262827291246616) (lf 105015642841255) (lf 105015642841255)) (node (lf 6107586627) (lf 8412634134196832010298) (lf 6107586627) (lf 6107586627)) (node (lf 2023543) (lf 828744804203675660) (lf 2023543) (lf 2023543))) (node (node (lf 1812111373) (lf 119856096297012) (lf 1812111373) (lf 1812111373)) (node (lf 12819341489) (lf 1117002666804314152) (lf 12819341489) (lf 12819341489)) (node (lf 121510733439179) (lf 9150621000632472748108) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260681) (lf 7453250299084138692628) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 765702103586127908) (lf 2483200005)) (node (lf 57727649128487) (lf 1117004867103031372) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933703852101) (lf 9150566939844758159404) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930162274341) (lf 101166210834470) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 647215) (lf 3342703) (lf 936857586492899398) (lf 647215)) (node (lf 11745452199) (lf 6715389545532692463640) (lf 11745452199) (lf 11745452199)) (node (lf 5436465227) (lf 7379535399074901999670) (lf 5436465227) (lf 5436465227)) (node (lf 1958095) (lf 828755799051681800) (lf 1958095) (lf 1958095))) (node (node (lf 1237015) (lf 123151745089547) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 9150620972045170425880) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632900) (lf 8486529196882861523002) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023607) (lf 7453223273088327909388) (lf 2023607) (lf 2023607))) (node (node (lf 1564831) (lf 900819990092513334) (lf 1564831) (lf 1564831)) (node (lf 14161584323) (lf 1026940568519524392) (lf 14161584323) (lf 14161584323)) (node (lf 6510321741) (lf 9372062998708729348180) (lf 6510321741) (lf 6510321741)) (node (lf 3227927) (lf 891794095985967124) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1122439) (lf 3490125) (lf 90166933520420) (lf 1122439)) (node (lf 11745468587) (lf 1026940568519524363) (lf 11745468587) (lf 11745468587)) (node (lf 936859236700815496) (lf 1008906378532012084) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 65427854647335) (lf 1103490773510832196) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 7600842271574581133446) (lf 3375485) (lf 7674737355146901635140) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 1026904284635496472) (lf 11879686289) (lf 11879686289)) (node (lf 16040714443) (lf 8486421108292781178934) (lf 16040714443) (lf 16040714443)) (node (lf 1704112) (lf 855758701897170952) (lf 1704112) (lf 1704112))) (node (node (lf 1253401) (lf 819749699509993516) (lf 1253401) (lf 1253401)) (node (lf 855787295844155546) (lf 102258474123304) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 16577716375) (lf 8486457146985404858440) (lf 16577716375) (lf 16577716375)) (node (lf 1711434936395595868) (lf 855785093665898508) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1335331) (lf 1116992771199516683) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 918828887084269612) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 69825364451407) (lf 9372063005305799114848) (lf 69825364451407) (lf 69825364451407)) (node (lf 3211559) (lf 7453277321781414592534) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548875) (lf 3244337) (lf 7453232287984164061210) (lf 548875)) (node (lf 55528894341157) (lf 1144016568389681163) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412670170696942895236) (lf 8043618180232095678508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114587295) (lf 1103475376589717516) (lf 17114587295) (lf 17114587295))) (node (node (lf 1138699) (lf 3162463) (lf 909818390100131878) (lf 1138699)) (node (lf 97318390292645) (lf 1117018060974129252) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679437) (lf 954875276826345524) (lf 1679437) (lf 1679437)) (node (lf 57731273269289) (lf 8191020976244990836744) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 1812111379) (lf 83572212269080) (lf 1812111379) (lf 1812111379)) (node (lf 1387172460461588500) (lf 7527172385566955733016) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14027432137) (lf 9371981917422762115126) (lf 14027432137) (lf 14027432137)) (node (lf 1859795) (lf 828743704692031500) (lf 1859795) (lf 1859795))) (node (node (lf 3959644179) (lf 100064886702132) (lf 3959644179) (lf 3959644179)) (node (lf 12819292335) (lf 954865381221548072) (lf 12819292335) (lf 12819292335)) (node (lf 12691900407449987383320) (lf 9150539935839179931724) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3227907) (lf 828752501322055700) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1335443) (lf 3473723) (lf 7453340374375221149722) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1144024265844047944) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486430125394151096454) (lf 8412634126500250615852) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876195) (lf 134700107366420) (lf 1876195) (lf 1876195))) (node (node (lf 112711552835717) (lf 3539301) (lf 891809490222497840) (lf 112711552835717)) (node (lf 4228259887) (lf 83566373699608) (lf 4228259887) (lf 4228259887)) (node (lf 112713566560397) (lf 1117012562409111604) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 828752500516749320) (lf 7315693645) (lf 7315693645))) (node (node (lf 5704458261) (lf 100064886702120) (lf 5704458261) (lf 5704458261)) (node (lf 135802505322663) (lf 9150539907251877609496) (lf 135802505322663) (lf 135802505322663)) (node (lf 14295916739) (lf 8043735281518988918842) (lf 14295916739) (lf 14295916739)) (node (lf 8523800679) (lf 6125012663782550487052) (lf 8523800679) (lf 8523800679))) (node (node (lf 156136825372684) (lf 123154631229492) (lf 156136825372684) (lf 156136825372684)) (node (lf 1564849) (lf 1008918473160097832) (lf 1564849) (lf 1564849)) (node (lf 122610245001371) (lf 8412697198885266473044) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195149) (lf 792714905257377812) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074084997) (lf 3227975) (lf 792723701350400036) (lf 11074084997)) (node (lf 57727112224777) (lf 1008922874092453972) (lf 57727112224777) (lf 57727112224777)) (node (lf 48933166948361) (lf 9371954890327439704108) (lf 48933166948361) (lf 48933166948361)) (node (lf 107598678076771388835266596) (lf 1103478677137915946) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1302673) (lf 3424627) (lf 1071965575314260038) (lf 1302673)) (node (lf 16040452263) (lf 7822194189957278826520) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 8412553067204515938358) (lf 5302214727) (lf 5302214727)) (node (lf 16040911023) (lf 7305703361494888349704) (lf 16040911023) (lf 16040911023))) (node (node (lf 10256632915856673923078) (lf 125351036780555) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11585104751532957909018) (lf 819749693805658152) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 117112149942421) (lf 9371981919621785370682) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693419988264583256) (lf 7231871351402665394188) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14966579355) (lf 954863185621057590) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1035951066443415592) (lf 15235375299) (lf 15235375299)) (node (lf 761933) (lf 9371954915616207143002) (lf 761933) (lf 761933)) (node (lf 3408153) (lf 936830093333495828) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1122313) (lf 3342673) (lf 828759099599880230) (lf 1122313)) (node (lf 102816082649251) (lf 1117012562409111563) (lf 102816082649251) (lf 102816082649251)) (node (lf 114362699776136) (lf 1144014369366392884) (lf 114362699776136) (lf 114362699776136)) (node (lf 108203214782563847118569510) (lf 134703462678598) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 5435957261) (lf 3473789) (lf 936856481612562500) (lf 5435957261)) (node (lf 3959857203) (lf 6863008534118911098904) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297862) (lf 8265096208204882935862) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974931) (lf 882780300735184904) (lf 974931) (lf 974931))) (node (node (lf 48929945329673) (lf 918828891312324652) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107373) (lf 119852807651368) (lf 12685107373) (lf 12685107373)) (node (lf 135254830104726) (lf 9150566955237920948296) (lf 135254830104726) (lf 135254830104726)) (node (lf 16376365244) (lf 936849886958714892) (lf 16376365244) (lf 16376365244))) (node (node (lf 11208532131) (lf 918836583665713163) (lf 11208532131) (lf 11208532131)) (node (lf 117111747289283) (lf 1026915279751774252) (lf 117111747289283) (lf 117111747289283)) (node (lf 12913288357382577569822) (lf 9372063008604333998182) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326247) (lf 999900282413105174) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391797) (lf 7010528444612839030810) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 954873081494143048) (lf 94569074278532) (lf 94569074278532)) (node (lf 56629748359235) (lf 9371783753541599313964) (lf 56629748359235) (lf 56629748359235)) (node (lf 12986944728738600517712) (lf 76974069055500) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 614411) (lf 3318163) (lf 792726999885283370) (lf 614411)) (node (lf 103915460059277) (lf 1144039658134208523) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 1035940071326974004) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500509225) (lf 7305586267904576503816) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013707411) (lf 954846692946640920) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 8412616101106624823320) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14027432081) (lf 8043681238323460374586) (lf 14027432081) (lf 14027432081)) (node (lf 2007157) (lf 7453151215494289850380) (lf 2007157) (lf 2007157))) (node (node (lf 85232590957989897410068490) (lf 109960223064116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17114325151) (lf 1116994970222805032) (lf 17114325151) (lf 17114325151)) (node (lf 52232909840411) (lf 9150566957436944203852) (lf 52232909840411) (lf 52232909840411)) (node (lf 3318163) (lf 8191093040436098662420) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 3211583) (lf 6494001601647080685604) (lf 1089541)) (node (lf 1035923583015338118) (lf 1008918475777507404) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259987013) (lf 8043735273822407524396) (lf 57729259987013) (lf 57729259987013)) (node (lf 15504007363) (lf 1103475378200330276) (lf 15504007363) (lf 15504007363))) (node (node (lf 918828891648401546) (lf 3309929) (lf 936853188446388286) (lf 918828891648401546)) (node (lf 7449468971) (lf 954846689523728408) (lf 7449468971) (lf 7449468971)) (node (lf 121510062301325) (lf 1117015860944044084) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 6272640657369000624136) (lf 1957999) (lf 1957999))) (node (node (lf 117108257235091) (lf 109960491499560) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925142) (lf 9371927857734559154200) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728659) (lf 9371900854828492554298) (lf 1728659) (lf 1728659)) (node (lf 16712130791) (lf 7010456379322219577356) (lf 16712130791) (lf 16712130791))) (node (node (lf 2080595991) (lf 126452897726516) (lf 2080595991) (lf 2080595991)) (node (lf 1515697) (lf 1144026463994478632) (lf 1515697) (lf 1515697)) (node (lf 990912328639266970) (lf 8486511196778003169364) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3211535) (lf 101165002588180) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13221601413) (lf 3457353) (lf 101166076330020) (lf 13221601413)) (node (lf 1400875) (lf 1035944471588290644) (lf 1400875) (lf 1400875)) (node (lf 57729796874249) (lf 9150620983040286703660) (lf 57729796874249) (lf 57729796874249)) (node (lf 134155788370084) (lf 134701986414640) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 1433739) (lf 3408249) (lf 114361558171728) (lf 1433739)) (node (lf 11215841098488869093392) (lf 9371720692151699734552) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 7449731143) (lf 8412616117599299239990) (lf 7449731143) (lf 7449731143)) (node (lf 16040911055) (lf 882806691161735176) (lf 16040911055) (lf 16040911055))) (node (node (lf 100615985504407) (lf 126453166161960) (lf 100615985504407) (lf 100615985504407)) (node (lf 105016045559963) (lf 954857684640038952) (lf 105016045559963) (lf 105016045559963)) (node (lf 1098995421161226388) (lf 8265060189303468556360) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712106168) (lf 7010528436916257636364) (lf 16712106168) (lf 16712106168))) (node (node (lf 1302681) (lf 1008906381149601846) (lf 1302681) (lf 1302681)) (node (lf 46734412161093) (lf 1117018059967332392) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101305045) (lf 9150621008329054142554) (lf 15101305045) (lf 15101305045)) (node (lf 3277083) (lf 828747003898052630) (lf 3277083) (lf 3277083)))) (node (node (node (lf 79790579942186610048679940) (lf 3473749) (lf 882806693175001126) (lf 79790579942186610048679940)) (node (lf 1417261) (lf 1026943869403299936) (lf 1417261) (lf 1417261)) (node (lf 99739700883462732043010058) (lf 1008908577555300404) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407143297191) (lf 5460866824533992112136) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9731940489) (lf 3383707) (lf 936857581124190278) (lf 9731940489)) (node (lf 3959840803) (lf 8412535036313332006936) (lf 3959840803) (lf 3959840803)) (node (lf 53331750395921) (lf 9371900852629469298742) (lf 53331750395921) (lf 53331750395921)) (node (lf 1007667) (lf 891787499989942280) (lf 1007667) (lf 1007667))) (node (node (lf 84122774184073) (lf 1008900883591462956) (lf 84122774184073) (lf 84122774184073)) (node (lf 34638576148511) (lf 136347495333928) (lf 34638576148511) (lf 34638576148511)) (node (lf 53332287332425) (lf 9150593976835685220424) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902529086) (lf 855760900920426508) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 11476983971) (lf 954865384912748602) (lf 11476983971) (lf 11476983971)) (node (lf 125907840344261) (lf 6863008545114027376684) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025195679) (lf 1103472077786349576) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195179) (lf 891795196571336726) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1335429) (lf 3522869) (lf 7453277323980437848090) (lf 1335429)) (node (lf 1026915284114751620) (lf 1026930675263766600) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12027736542807803314182) (lf 8265042159511796252716) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 123710025212113) (lf 1103478675661520916) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 1663115) (lf 3473761) (lf 7453340383171314171946) (lf 1663115)) (node (lf 846773498580123812) (lf 1117019160754192486) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 100344827939109294114947140) (lf 1008922871206674484) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040878251) (lf 6051225685288554807304) (lf 16040878251) (lf 16040878251))) (node (node (lf 14161207443) (lf 1116976279532273688) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 7822338305145354944536) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101206673) (lf 9371846811632964010042) (lf 15101206673) (lf 15101206673)) (node (lf 958517) (lf 666609717644263436) (lf 958517) (lf 958517))) (node (node (lf 837756402512576650) (lf 116553870114827) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551833775) (lf 981894675969933352) (lf 140200551833775) (lf 140200551833775)) (node (lf 104576584816600607743361050) (lf 9371954907919625748556) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3383707) (lf 7010510426915794632724) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 6494019616045590200356) (lf 4630585349)) (node (lf 26940786663461) (lf 1035940073541779532) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453641) (lf 9150539918246993887276) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876069) (lf 134701180977188) (lf 1876069) (lf 1876069))) (node (node (lf 253969) (lf 3162479) (lf 936856486981271620) (lf 253969)) (node (lf 11879702699) (lf 1035911484024356888) (lf 11879702699) (lf 11879702699)) (node (lf 990906280989769868) (lf 1144039658134208564) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1648386740299874350) (lf 7453232278088559411208) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 116558434312338) (lf 116557561364520) (lf 116558434312338) (lf 116558434312338)) (node (lf 12416639129) (lf 9371954879332323426328) (lf 12416639129) (lf 12416639129)) (node (lf 48933972369429) (lf 8412724206189379584058) (lf 48933972369429) (lf 48933972369429)) (node (lf 2089207) (lf 6125057699778824273932) (lf 2089207) (lf 2089207))) (node (node (lf 6375596055) (lf 136348770959412) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 1035944469373550632) (lf 5033730115) (lf 5033730115)) (node (lf 6241869909) (lf 9150611997831264501844) (lf 6241869909) (lf 6241869909)) (node (lf 3326223) (lf 855765298966937620) (lf 3326223) (lf 3326223)))) (node (node (node (lf 73735) (lf 3342667) (lf 882795692824231972) (lf 73735)) (node (lf 10994466657705893576714) (lf 1117009265149542484) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 110514274869385) (lf 900819985864507444) (lf 110514274869385) (lf 110514274869385)) (node (lf 61029942616135) (lf 16443179096) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695879) (lf 3506553) (lf 891817185730150462) (lf 1695879)) (node (lf 11879702701) (lf 918817891967991832) (lf 11879702701) (lf 11879702701)) (node (lf 14966989007) (lf 7822338321638029361206) (lf 14966989007) (lf 14966989007)) (node (lf 1949904) (lf 101164197281800) (lf 1949904) (lf 1949904))) (node (node (lf 10671546515) (lf 139646432772107) (lf 10671546515) (lf 10671546515)) (node (lf 105015911211163) (lf 1035922479140667432) (lf 105015911211163) (lf 105015911211163)) (node (lf 14967005335) (lf 9371864833728054919240) (lf 14967005335) (lf 14967005335)) (node (lf 1007725) (lf 828759097855049740) (lf 1007725) (lf 1007725))) (node (node (lf 15100747921) (lf 1026920779927552054) (lf 15100747921) (lf 15100747921)) (node (lf 55531042021381) (lf 1144050653250650152) (lf 55531042021381) (lf 55531042021381)) (node (lf 1826911) (lf 9150612004428334268512) (lf 1826911) (lf 1826911)) (node (lf 3490077) (lf 7453223278585886048278) (lf 3490077) (lf 3490077)))) (node (node (node (lf 79791760605869320014209030) (lf 3227993) (lf 101166210547750) (lf 79791760605869320014209030)) (node (lf 59926403964965) (lf 1117015861950873696) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410416455883) (lf 918844280247222324) (lf 120410416455883) (lf 120410416455883)) (node (lf 1108012517094375590) (lf 6051198663690790535176) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1187977) (lf 3539327) (lf 111057654448202) (lf 1187977)) (node (lf 12282388627) (lf 7527109335172172431384) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632502259728) (lf 9371927874227233570870) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 111830139851395718072385586) (lf 999873890375893000) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 101715094462601) (lf 1026915282369413164) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823216672799) (lf 954863182198259752) (lf 69823216672799) (lf 69823216672799)) (node (lf 48933972287513) (lf 9371972920119112007752) (lf 48933972287513) (lf 48933972287513)) (node (lf 140204243271902) (lf 909804097522712588) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 15235113123) (lf 1008908580441292858) (lf 15235113123) (lf 15235113123)) (node (lf 125907571875973) (lf 8043600165833586163756) (lf 125907571875973) (lf 125907571875973)) (node (lf 140202833862863) (lf 1103490769484300296) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326251) (lf 6272631660065350516762) (lf 3326251) (lf 3326251)))))))
set_option maxRecDepth 524288 in
private def p42230 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x211e4698846a2a701648a9528b83e20a8a42ac83f10a91eb63d680c8a51307c410b52878f6e0322942c2c50dbd4a0e17282a2a40b07bc902528183222cca93fd2390f6149f60888148a3a701ac8e9425d812a097293dd26904a61fcc46e52698e3249a2415c8eb105549e617282168f6721bc41f87b2a4ef016409d5275813203ec14c91eea4e70b0411a52718e9a49be3b388d711d623a2936c81b0fe723243f952558136495290dc0cf01b6486a3a7c7190a4a16042df874e8f371e6c43c51d38582474a935d1830c3149a6394874ca4cf097c8f8d1f10ff1221e4758886a4cb48543fc52638d6e1b8246cc8db11b11ef63de80c890e723ac43952618e3e0bbc185522d83da48b48ef525f8a261b8a92ec2630fee239440682dca4b70bbc1845259839a0e8a92bc685223d495608a81a4a4a70bd41bc834ea4a303e48ec48f591ee23d48d8524f81fe05ec042524d89c2039a925c4ed0c21492607b87e4a48f07bc10b52358e3e48d2922c06903a20c840b251c3830e470a91ac2ef2469490e12f9241819247dc3fb47f591c61fd291fc80b05b91e2e04b84d301921ed43c5880b247b0ac416e523b91a61fa291cc8d30f4947160318245238948de030814aa42301849085235861246741a7482991ee20a2919c0e3074548c638f8309235e1d3290ec7f7243a0b628b2c04d22c9471601d80768f5f23943d751238dfe1d9c89188ca8ef347143bc522f8e3247148d8479f8f3e23d48d051e38dfe478c452522d84be1f9c915c8e50fed48a603192228f5b1ed447187aca41b03b4905c28305b11f9604c920a8f2f1f943f6878b0f2e1e84429920ca44f1ee4064479181921ed43dc878b0f221e84427920da41a01ea912c8d3109d488e0f6822aa4430f04211400580ee00140a4521f8f5e4876472880ca43701340425219813e485e26d80e6a427484c064521591a61f1a909c7bb22c20522908c0c90f72483e3c887c702a1204e3cb8812a41b002420e51d9813247623e1c8e30f85482e02580b0a3eb01848fa520982ce0212903c07723b703248ed87a0a40b0b34035831f04691f5e46187d6a407117420651e7a3ce1f92900c1b7029147fe1668338a3fb1e2c3e1814aa3f7238c3f251f980ce0212425c8e310951f4e06487d323ef23943db51f5822247ce06487b923e31e443e3814aa3df015405851ed822605923e4c7c911861faa8f5c14900ee47a63e191e791c61e823e0c8e50f814796230856aa3c723dc46551e18f2e1fb2110c7ed01921e5c3de42198432007c11041a38136068a8efc1ed04514776064880b23b7238c3da51d980a602c28ebc0cf01a20e8a8eac06b059a474e0f782348117019c04551d180d60b340f78236a39f1ca43bb91cda2261d2a8e5c021239300cc10b512f80a244ba8e3c777238b23d43cf88e791ce1d9a8e1c0ff010944563949114a3831b2c3c051bf8e8e0cfc0ad82fd066d209e39283f50bb6154a3cec79d104d46768ce8828a37b1c943aa51bb83f207ec38a474f8a9221e43a7879b8f36237a8dcc5c90c3146de0ad8338a36b1cac345874aa36706440d651b18e5246828d7c8d7102f23ac40b51a38ece186c8d188e8a35b1d1c3a951aba2aa00d28d4c1f100aa086a8d3c7310ef1208647b8820a34b21cc8d1c8eb113546863ac8778a33f23d48cec8f71029455e18588198ece455c40c519b8e321d3a8ccc5d50edd233e46786fea32f145c37151958fba21d646d8874910b221447b87d88fa31e6c3e8519380b2086a8c8c8f711091d4e39087528f331e644128316a31f1f748c6c8db1031462e17482e101cd462616482748a531494294878987c2005c42188e30f11461e2ea84870975461630b918391b2236c44e46558e4619528c0c01d0062102a8bfc1f303e20da2149c1f1052609d28bec38d06c945ee2b2855d024945e60338101010945de1b8836d181544e61e59138a2eb05d4089813aa2e745cc77d843d1de945ce8b58efd08823bca8b8c36f06d120d64718834a2df0dc43b7516d81a6038c0f2516b88a610ec77b5169a2be15c28b3c06d0e8610ba8b2c06701fe060404340018012001400084c90876106c0a5916390a2458646187c8a2bf072439f8610a2bb036406f8034a2b71c6c32891598ece22a48abc8db11d945560f981f50e2915b63a1856d00da138c2175153830604ea8a8c7390ea5453e36f86e7058a453627680e6a297176425f51498e121c3c2b751478bc2186a8a2c0ff038a05ec0f2514381fe019c0c38084911f238c447514182ea044c09e513f8bb2130a3abc7210ead44f60338101011144ee27d884b11c621a289cc09f09c612322b9c5730e1615b289bc6250edd187e30f876ea26b07240f286210edd44ce2b7856d0e8644c2893c09f078a449a898c4dd00da11741e1842ea25f019c0818463011144b60e4862309be1842895c06709ba1184217512980ce040c2318086a24f129c26d848ca24b1cb42c3874ea24723dc473512183ee09d288fc7190e9a192c88ec8d7114f23ac453511b8ece201446488eea23317643b745a18eb6179c2d084d30ee9445e33b91068a3716f42cd45078a0e146c07351158e9a1ddc889c8d5222323dc47a510f82460682886c70f0e1619fc33d82cf0469442e38c86970b061d42884c7190e5a1d3a298c52f0a6200d2883c1f7058e08f23a5c7190e95) (q (ReplayFast.packedGroup 6 0x214064902f23da3ef43db81a71ee91ede3db817d21691ede0e28e6325890b66034804b249d0326042920f05b2032480f8f631f5a42943d2c069038a05f40b240c9819240647ac91ed034e3e9a20cc277042d032615780950192403c75392f91e71032604a91ed038a0abc034834b1f4207b413187f911a603240b2816702fa49f2064c2af012a0d2c0f682630fee23943db87f911a61fa43d2878f00c606e4018810b1d1203c412280c92446131432e925d034e00ec00b807b083210c42178f7aa4bb19742628f170072005c03d8419086210bc7e24e899d12069c73e4fa19ea2069c7d051ed838a01a40ba91ec85b3021416c90a500d207140be925c85b3021416c92f2a5fb18ec01a52f3a5e64bee0be909aa5e7071472892c580d2059400e903a900b232440242d9812a0abc907808505b207b4933816702fa05d493e88d30ff2098c1a59026a4fb1e9476d8fb3238b03c48e25267838a01a492ec165003a392281dc0f9013202c44068ebf86e20a7a724c0f9013202cc05881e50bb20dc43b787030d550b6690780851d7e403c16c817d20f50b660e2806902ca007472482d9049640ea16cc01d01e2392407c82d903d640ee81d880d81f2026405980b103ca0a7488c42d9803a0d2c04a82af0132098c3fb88e50162203416c522d80d207140bd81649f5b044c0d38faca41f1f9404251f184f63db23f2c069038a05ec962414b84f609e47a340858296021484390ab205e0b6c84f47c781ee1f9216dc2db1eea1f1c82d804f2387450c85a47c7855a024c0f6827b04be1fdc472880d01da47c216dc0670096470c85a4085810a407c83890951fce024c0dc834b0222018c15c81ed06264bf2042c2af0f8e021416d90191fca06e408883130fda4114027920e8fdb018c0f4823f0fd90b6e157809503da0b6c7ec8f290696098c3fb88e5101a3fa413d80ed259a3f7c8f8c23f05ad0b6e0f68095055e3f8c79c80ed04f6097c3fb88e5101a0b6a8efc31303da025403182af1fc63ce413d825f0ff2234c3f491df047e47c402790069fc70c4c0de81ed012a018c157834b25fd0216033900f1ea2069c7d080ff009a060404247c79fc61f1c025920fa286426a3e3c7c7241d482602580f700ce4822907c04b23e3019c8e190268f8f07b404a82af0696098c3fc88d30f8e012c07b80672412423c9688fe8a11f06e4031831324f93f8e807804b01ee019c9048fe3022201840dc906d069603dc15791f123dd052e907814b210e42ac817909f1dca3fcc1568245012607b4078922d02d23ef407c908ea45b04440db81ed01260ab403191fd1f7a03e48ec827724cd47f608881b701e2018c8fe91c4a11f476413b92f48297483c916907120da3afc8078fe3069606e4088805f055e03e48f787f911a61f1c847814aa3df025404c826304c207ac13b91ef2075423e0b6908ea45b483c15c922d06263f647f38e991fca024c12280f1069607b492e528f80a604ea916c2b900c64bcc753901f20323f640788245012a07b40de91df23d61fa40b488d31f0e1fe4928827704bd483e97d920f245a41c48368ebf201e3d441578095069603c413d82610fee239440682af05b548b6189928f1fb1483e97d922d25f6024c0dc92f320e241b475f8fe31ea20abc1a5805f022209ec9078260a5e706e4049806305724bcc84a8fe7069607b497fc11125fb098c907d20f0ff14bce15c80630372024c979834b03da098c3fc88d30f8e1fa48ef82451d3204440a852f3857206e47f28ecb048a03c497952fba10e42ac817909f1dca3dd4156809325f307b412280f125ef09ec97ad21d04bd48b68078ea7203e3ce480c806305720914048827b24594bce8f5816d21454bc630892ef8a6616da976c6c50f094a3e04982b906263f9c74c8fe51e520914078834b03da09ec90e8262907b225c41e48398572018c0dc928f1072477a975c76d077120e63f488d310714ba685282451db54b9e83d92e586263fa242fc83f10bd45e60279178a587013496152e380621042970c09b039e4b2296fc11500694b7603581c50646059296dc1c501cd4b660f7821ca5af10a42b847bb81921eec46188930bd549069208262a253014489452d580ce013c04452d389be1b8a968c04b22854b3e3dd80c8a59b013c8a147e584ee1f92965c10909ba039a964c109258f137c07347ad8f5a02a2962c165003a493a961c17701094b0604a9210a57f212c3d052bd878211f295dc2b323bd4ae6426885b91ca216a95bc09d057e039a3dac05f01921ed447187a100f6001c11042e785ce039a427c10503c91ee606487b50f72238c46987a1109e01e4004841aa56b21a427f52b380d60b0407352b189e21b9a957c44b09f54ab628986e6a54f06e404992a6a557091416e52a9862647aa953c111254b0c4c90852a3807202a2950d2390ff14a5e07884cf252d4a6e94d80c8a53f03ec373529d8a2e039a94dc7b9247201ea3dfc7bf019117be3b985ee870b1dcc1c25299a47221b294bc251088a1e4602f8790a52b09e416b52938f6a032216cc27705b10886110822a919b23ac46686fe8fdb08a43f688970f960542948c05f048200f403b528f86960e028fed1fd0f414a363b986c0a3d7017c00288970fda08a4008800723d5001602f87a90f96001241dc8c3107547de00b80c923ee1e323fec8970ff9) (ReplayFast.packedGroup 6 0x3f963d4881305ad3f8e0f5803d04be4a8403b4fd9812a09e40f587ac9f4f487412f4f5987920f1c38a4f518376228a768c07723d24482765ce5120f53a9e26684fc9ca30eb400248378e7e17ec3bf480b8f421f0c91b4085862a208440a4005810a3d44002901f212a42ac0f682b506960c4441b441981fe0cee0c0804d23f10b6e47488a10c2d00167a882db000a08fc122904521364b347654005810a3d4416d9019000a3d6419d841921351fb6083852088331fb420c80ed23f6202c156920a8fdb0ab4188822903d2106682281a71c923e9a19dd09f03720c441998fe502220cec7658245062203b415681b902220cec76591eb02d23e9c3f681e9208a01640f3841901da0c4416b8f87101d1fb611487eb8fd645840a8433b855a4b343f6904485b73d441568005010a0c440f682db06763ce413d825f0ff248ec114823f048a401c81392cd1d4d0cee0f682ad06761fe43fd923b107608a411f824523123b9482d804f1f593926089915285b73d440f682ad000a0214188833305b640bc79c8fd904f6477c12f8ea70ff2091491d913c85b707b4156833b0ff2485491d8229048a392416d8ee49c93091411f81b91c9246f474c4e49a59a3f8c7ef433b84c6097c1a5827b1ee900167a88085067600147688311212a07b485582b5203e0d2c13187f9247608a4120904d00aa429472881c502fa3922728c1b9212a0d2c15a81ed04c61fe490a91bd1fcd001619d8f51010a001480c8ecb01e20914156907125f60ab412280f120e207147288311207607a4822908780aa203281dce51038a40ec7d38245055a08a48f087a9210e05bc851503b80a640ea843c0f1048a394403b8037207541c684f81b906223f948f5816702d23e9c94782ff20db1d1c19e40059ea20cec0028084906f4624131922b106d38063a38334800b07b41568311000a3b94122913d0fce478491587a904be09dc9288fbd238a05bc8714005862200140e2906d047e091475992e91c0201540be903aa0db03e40f682ad227a1f9c915826304be0d2c13b8279200e403e02a80b0800b07b41568005048a3a9c74c834b0372044413187f91f0f48540a8400583da0ab489e87e723c248ac131825f069609dc7538fd924a203c40de800502d23e1a19dc04b010a450c7d6833386661c3419d4f51810a0c44807908720da41c41a582b5234e3d4413d82610ff620ec8c451bd822205428d3d08720da0214188900f03720d2c07c82b523de1fec41d8380a2d7136494647ad85564bd23bcc0910f59088603182208a531d643bc45278a4e14a28a8c097252d1e5e03287968adb15b42b7511581e64aba47bc097257917be26c85ee91e70ae495348f189a24882477c759245d23b63ac911491d701b496548e581224a8a471c75d2469236e3ae925291a71d648e748d18eb2469a467c45522d501ee02f807a80ef017c03b407d80be01f203cc05f00f101fe02f807e8b3b1d6c2ce45998eb61662326c71b0c99193e38d864e8453018c11440a9812202a212fc09504bd065e0498196883f019420f441d80ca107223cc09708f1106e032841a88470194211442180ca1082117c063045d08ae031822a845b018c116415180c205420a6c0610299053e030814e829301840a44477812e11da23dc09708f50c3638f830c86171c7c185430f8e3e0c3a2a6c71d0a99152e38e854a8a931c742a443098e3e0c22131c09504c511f604b847c8e9b1c643a647758eb21dd21a6c75d0699167e3ad859e8b371d6c2cd451b8eb6146a1a9c75d06a50d463ae8350869f1d741a747518e321d422a3c71d0a8d1dde3ac877684c3025413046518e361942324c71b0c91192e38d864a91931c848a848c780d24b0a462c17d25b922fe46d88ce904b236c41248a991b622a245dc8eb11a1218e4758862900323ac40047db91d61f6a3c7c8d30f1d21fe469887e8fc7234c3f148a391c64a4a42cc8e3117d2106471885890672104419481f9082207a404c84110111f8642087e09143228c450488b9146222a43cc8a310f1219e45188668fbf228c3ef48b5919222d2432c8c910c9215e46488569157232445548b991ee22ea458c8f7116120fe41f88c6913320fc45c4897907e2262441c83f110521be41f886e909320fc42446b5912e1ad2461c897118922de44b88b69127230c4494881918622023cac8e50f291e36472878c908b2394422476791e61d9a474c8f10ecd23464748766919723bc3b348bd91da1d9a37fc8d10dfd22ee46586fe8d6b22f435a479591761ad200bc795002d1e4e3c980168f1f1e3c00b478d8f1a005a8c4c34b03720ad41c0513d80c64aea890c11100c2480288bc0f7009647e2887c06b24e5441e38f925a9f5b019c9274fa18e7246f27bdc09d23110a4e04e8292891b027c24640b9813202e205ac0990169195e39186569ec701ac88b423580d608d211ec06b047908e60358238846f01ac11b423b80d608ea13ac09d04e9398e04e91208aab1c942aa442f80da10ba0b2c06902c9021e0338086811b019c04640b3813202ca058c099016102de04c80b68cb71c8c32d46598e4619622adc7250ab5155e39285568aa71c942a945598e4a1562044c06701111d5639087548fef026c88741a1813606820cfc09b033d069604d81a48e6f1cdc3a947e9809e44f23dbc06b220d0326168924c810b))) (q (ReplayFast.packedGroup 6 0xfc078825108a201ea8f5c6350d49479e95f8078a38717442ec81a1003a02ca862c04b016542d604d85ff0bea039c84dc0230341423e30185330b61418e0e5811b033d16b62d687f69f871cfc3c04fb382f205920a4c1bd06260522724c5330ba217c42d8483b822a1fee0e1819e818303bc02284970151001600280c11c910e0631e92fc81830014905800523fa03041c082b303da0ebc1db91c321690e061d783b71f860edc85a816703da0acc1a582630ff620ec0dc83810622499c9724f758bf6189a7b6c85508353ca604a82b506964902772c5d90975030600280c11c913a268f3822a9c930edc84d48398626423c3e482288183001490588391d1203ac06091fd000a3b948f58f7503da0d2c13187f9242a48ec8478f2923da0c4489e82411e8e39247b64f75875e3dd2772ce8923fa00147729063075e3eca831c2410492494414c90629f673b9441c91fd018200140f6925104ee097c3fc923b227a0c448f683b725ce42d2772c005075e3a248fe80051dca09041db920e9dcb20e474480f3017603048fe80051dca0edc7d9810f0076431485a50d1876a1dba862c1ed00c60d2c13187f9247248ec3c7807d24520eec21884170cba43147f4c4dd085d3b961db90d09d1300149058005075e3a2274cc52b0aa53a268fe88390182001474483b71d323db416c8eda9d3307b47f481ed1dca3a641a5908f24ca098a7f4cf6d249209dc12f87f9216a48247f44839907247c484d4839800a0ebc41c522f90320c3290ec06903a2039a907d27520a920e641c920b000946261d8876e9f4f1cfc2fd87829cfb115403c87ab10de13fa41cc005243a47f415981ed0696098c3fd883b000a39f441c824104923e9c8c491eb876e3f0a7f9c1d302c93e9e93a9062907300148fe8e7d1fe60edc8f590b510720c447b691ed1f4d47ae1db9275216a0acc0f6834b04c641543fc923925213fce90791eb1fe620e41db92e4a3d70acc8f58313243b0edc85a4e7da3fa001473e921d245d490e36d877ea45f0eac813521d820a48741d58edaa43b48bc90e52358c5e1952917c3ad08323e9a911c6c50d51487690e82d91eda05ec8a1801d248948760e382c3075a3fa415981ed00c606dc7b68067012a026492480e704ee13149214e7d800a04140028e7d24170edc8134e7da3fa00147448e7c9f7b05fc8bc4e8981420acc0f681a71f7a3b9474491c38696098c3fd883b23113ef69058fbd009a470a905c2b303da0d2c13187fb10760edc8c48fb29cfb482c8fe82b303da0254031921d1dca39f41a581b90132098c3fc922b242a4a1c84784c51d32488603492daa43b47f415981ed012a018c0028067243a3dd41a581b904c61fe49159215250e423c2628f29038a05ec0738911076a0d9a90ec2b303da0254031924904ee097c915804b0132019c88b8fad03ae039c2629287241f06e40db8ff2a417001416286a8a4134854847520181ca14828c4c3b723120c448f692e6a3fb41ec8f8c3b7000947be1c580e6a3d30b0c0ea92c8a3bf075487151cf8c6a1aaa8d3c52b104d42961de841a9ca31b1c07340059ca20014852515380ba102a064c1d100d20322002ce51000a426a8a6c2ad0cc21af2871c2d1229942ae31786aa800b39440029026a10f0bbc1a64fe38f423f7e3e190708f2748dc8b087929f9b1374290429d853a1dba7e2c0fd096e02ca765c82911cd0b5e1e1840a829708ac3f78855083d0016765800505ae052a7e1cf6d1f4f069c7d942d7875a091c869414b9d9607b40a580051f4e0b5c8714fa781e20aac04a92f69f2b202c03f4e5d8bb61dba16bc14b1d96001416b83ad02ce071c0788e5d1f4e421c82a4eb3a2aa087a406d1e722791f1e91c807a8f5b13ac1e1842e85af03c43d6925104ee0b5a3d6c7c7101a1eb402a80f91d653a9e07884551d4d3ace0f682ab1f663e548e2480d8f5a015407c80f103da0aac0c1880d0fce478491587a904be471403f8eb304ee3f3422a80b5096a3f2a406c0f903da0aac914865d101a3e563d087f52156097a406c0f1238a01fc7598fcd08aa110c7e591311f891eb63d690550f5a060c0be8f9523fa3f7a3e3c1c7075a20343e34eb381e2471403b803f1f85203602a8e5d10191f1e1d690550f5b03c415582791fc5052e76580050f8e3acc8a981ed012a052c3d68e7c8297059c07f814b208b013c8fc4eb38f8e001490490448f8f001475987c722a703b4871c3ad1ed91f1e3e38eb2a15709dc05847c7800a1f1c822c3ad1db51f1e00281c701ea03a402587c722ca060405983ad03ca143486847c78f8e411476550a38e7e1dfa822c1ed0556097c3fc9215017e445c0bd81871f663fa408792369d673b2c75990448f5b09ec3d6509f83a242560898164a08b07b415590451cfa09ec12f87f9242a48ec11483111d1247b474c9071836e044491b505b8c56447a822d0450295413628c86e6a08b4b340f6809523e21eb281dc2d109d6039a0a5c1ed029640ea759cecb1d6607b404a925104ee1eb280fc50f0dcd403e10b81f50d553e9e0f682ab04f23e9a759cecb203e03e4822827704f2403c759504583da40ee1558fa6a03f1f1c80f502fa2b2193a80fcecb03da0aac12f87f9242a4b440258fb3021e3eb47f481b7246d0b5e155809505ae1eb44078007247201da803c0fd096a02d27f3c3c3081d) (q (ReplayFast.packedGroup 6 0x3c0a9a5c06d0ae54d26275877ea68f041c07c8f18a68b165c23b534380b205029a0d29909f94cfe45088e8a67b027416480e6a677113c99cc5450b1547ce03091f2a66f017401a425d83d609f412e42e385c60dc405682a2a66b0aac0f5827904bd4c5626b865f083929ae2718a6aa5ff171430b889b113a21cc46c854d0a9210dc377874aa5cf03ec05a528d870e0bec1b1526786f2442488991a09c5744443ba48b18c56192a452c8b111492a8e2eb8552828b04540cf413f828a007409f4a9d8a5a209a545c52d0aa529f6165829294d70f2c2174a598fc206c2520c30d0df6193a209c71f1195102620480210825281602b84af13030f1420541ab8356232454e495585da207c18446e990f223a2250c5e10b7a18621aac5d30a5a15520d5c1ab11ae0d5455192690942255454541ab910e128454583551546024c04b8a050eca1abc52081ab0dd2175497f8a7c835720ac50284a115161ac44c0928d110e06ac04b92e714d64c5499a8a590ede499c7155335940a1284545882b0d62260494689b8a5cf024c04b925b13722962502c35515461c643ac88bb140a29f444386e90356173498e8a58940b17241aa8aa30e321d6445d486390e6229c32486f90a8d12860d592e711ae221c2508a7d10c6290499a87db14094cd637485c30b9a29ac99a8a58a62714b42ac48638b9e4b9c46b8863110e128453e86e925f71c8c3b7486390560d5455187190eb24a3498988ba89434b9c46b88870356218c2508a590fb61714049809124ce06c2512c6b70ee912861aa8aa30126025c048933725f64bf453585d30ab20f4c1fd8401144a290427a84a0a66f16ec2de85c714d6290499ac52d265710042ac52e7a65628941aa8aa30e524b9c53e93338b06466a998c15b265f1d1c2ba532d8e8e0cda995d2e714fa06ac1aa8aa30e52466c2bc8a5926530fec992c52b0aad4b9e0d592e714824c94994932d14b2172c995532d87f6156a995c72325ce4ca4520835515461c643ac8a050fb21f7c41488e90d662604946876ea65316ec374888d0fc22812992c35515461ca4512932523354c9e38786570caa01741e3840aa64b06ac2be8a592647175c98ec52b0aa94b9e0d585d925ce17dc512857d14b210042ad45f787ee48d20d5c1ab0bee173452c49558d2625522fbc1ab0b9e290498e8a6b0a5a1c942dd876f090e17da990c4010cb117de0d585cf1482172453e931d14d616ec2d892410bee04541b6819ea63f121c724531d8b8606ae0938093012206ac0d8531b905a463493049b98e4a1dba0d5c1ab14d6049c04980970fba26e43ec53018e8e056c19b49b9a32246342cf86fd137106ae0d5812726014c5e1369170a6030d5455187190eb223a43ef9300835714cc0d58a7d0ba217c42d985b1262a2a2c391876f10760dbc98b53158d5e4c5298cc62f0d494c5e4c086b3262b121c52053138d662602988c37306c94c3e2ea84870b614c363ef88e8a61718c432a53038e8e056c2b752e9a306466a0d5c12706aa2a8c38c8759012602449748a592606160c512852b104e29040d587e10ece1abc54593098c5e4c1e1fd8654a60b18cc01a530386aa2a8c394919b11ae1f6c0939301812602440d852ff94d64bf62f0859ca5f7024c04b85230a5a167c53552f990f2237c8cd52f78a4a4bd644492f390ea1522974c1270126024497488d70fb606c2974c57925cf0d5455192e58e52466a96ec8d90a921bbc8cd49b9861626e296dc3d30c914b2e319863100694b1e278861ca58b14cc2d9528d812602541b7928c86ab0d5453e92bb8bf64aea173c2df05cd4aee36290a2a5470dbc3b7525b8b7e496a80cc6d301cd3ce609981b08dd3024c04b85bb0ba2175c79c43558dd21d941aa883101221f7c04981ae9e7329ac92d8a5892071cfc948435586aa1ba43b2873f1206024c04b8091012a4a8c3c187810bbe13b495d87d92322167453585a50b46182c80c8f390596493a95dc765140b024c04881ae86ab1ba43b2873f0126025c04a8355140a4aec54586af0d6229044c086c50efe1e042ef837306a220c4445859d14d645bc24387030d494aee1aa8a050e464aec8b78980a58720a43ec52bb8dd21d9439f8093012e02543598a410c5e1b14352877f25761e021aac73f25862a2c391876f0c5e1b1435383550f014b0e37486b113021b141b7826d0ede1c0c35352bd84da1a9a95dc5df06e6121c1a88a6b1062222c2ce46e98b921ba2957c62f0cad1ba604980950dd228143ae89b90e3e4a9e47382ef10520d4a374c6e914d64a3e39f838d0c0a1e0a38bd26f0e951ba6947875b0126025c374876f0e2e1c944738a592322496a374c75b0126025c374859f111623a438f89b8a547024c04a837306a20e3450246e98126025437486fd11ce20a41a9836d14094a861368362a51f1cfc9478a05252f0e34948529385ca1b8a947c75d0e7e024c04a928f06a20dcc948c6c50f014a3e0498097106220cc44587670e3a1ba452c859f0ba629aa946ca05137249f61778352a4e749bc8cd5265a4ca2222933c1331371499646c919aa4bb137c28f80e6a4b714942cf525985920d7c92c525380c6214c91291e1244e0034115524f813203e40735245803a085a920c5d50b6d483e02b80b2a417107495f807aa413072408392c691e30184478916302a147f6391821ca3e3) (ReplayFast.packedGroup 6 0xac39285d70ede0e941d88217132a081c7998f4326fa27c40538f2506263cfa48dc9191fa6246c09689a688e711cc23ac47523ed24be4648aab06ea263c4978eb700360edc1d691431d4206444a185d30ba24e7c49f89491eae15e47ad4eb7805609dc00d82171d6e035c0158235013a40d41db903f048e411a75bc0d7005608d404e8f371ec23adc12583b720d13d8604e83b727513cde00d91429e6702741d68fdc9e471c641bc88ec93bf277c1bc8a98925f0dd44648aab005609dc04f80990036027479983ab21561aa410d86c3125e0d2c79189579e5e254434289569e5f1a343498a8c9e473de413e905c925f09dc015801b0436035c11a809901360ddc49789df0d26082480443779e4609f41bb90049e473c8c79783131e6d296652c87669e6709dc04c801b00560eb4799834b1ec2085c7a14f3384ee006c015904a931f0dd44648aab003600ac1db83ad2286263c7508f331ffe47f49d24ea181ae00ac11a809d01363f548059013202e3a841898fa4931f263c0f08344a753090411f8ec49f4b09144974f57813202747d281a71ead3d8613e82791ec14e961d9876e931f0ecc1d683b701ae00ac11a8277013e026400d809d042e263c9d2834b215624a47a1498f8eba1c6449789d92726263c2e48207274f206488353a584ee006c0158217013a3f7497d8928a71f235c40b9106a0973ccc10b8ffe9e67026404d827d04f23cca7a1cf4304f6412a494c929040e083c4a84929925208244da537d813e026428984bea5bb027c04d85f50b69410e2e287190af223a445e887925b928f604f809d0d6228f27eed0431fba0c4c81a50318a4a15227e9c09f0136174c81849a19c92275248cc9a1121e04cc48c49a1825e04b44d04aab86ea28344f48fd3032229c49c785d314be26fc17a809f013604cc18588152222409c2998aab0b720de49be538f941a0dd47e98191271d4e8e2a4937f8616400640f887a9fff026404e809b1e5a3ffc13d9000a06314b42db4fd3a0623f4c4ae89bf040e238a818cfd313d2035c015809b206208d44ae8377040e26fa818c2772023006c7fec02b042d3f4e4c38f85a0624042765c099013a0a921bbcffd06263f4a1bac0d701aa0264014809d02ca4dfc1ba8ecb1f0a0e8c813837707560d0c4ae89bf14e206444718201040e0a844c3437781ae03549bf83751d963e141d190270e7e1d5c4f48a7105ea170c0c8834f1062222c1bb86ef0e66166c54f85df0d961dfa1bbd37f1d960dd406a875713d20bd406b8f850746409c1bb8a70a74300e403b538fa72e29c29bec5df11a13b2e9bf80d5005205941ba837313c627a41bc8903155538d63ae809d01360d4c71a8ecaa0230dc404c801b013a00ac8b78fb1a3fa0a924f1c3430ead258646588ab0c910dd69c7937f06ea3ec42dd809f013a47b47d489e312c21aa24f1c19126f9258606b802b046a026c4f1837912c240443618aa493c71c643ae809f013a259c4979393119622ac85586ab0c6a277c4f18685041222c2808c68d044e40429c7d03106e94df69c3937d1eb54e1e53a837913a94df604f8e490ba64e3c1bc8a870af2298a941c62d0e2948b600d802b0439476e3ce874ca0631db404c809d250528f68558a3ca04f027c04d85330c0a16e2812c75d11753efe04f89751c9225e27d8c0d701aa3e141d18fa9813e02749114f85a3da00a43d2809901363ec21bbc14727450dd606a8029272e4dfc0b2814723da4c741bb89d505ea0dd41b981e127223dde39693a486eb0354014939713aa4c740b28f7706f229d47d38a6527220dd47adc099013a0d2c7ad81a71f513dde04c8f8503c24e447df81a71eed3e1604d903103c24e42480c82b10450dde06a802902ca07841bb47998f3223ea1bbc02923da4c749bf809901361e941bb938f26f90dde014931d0f4a4e9c39682f50322051c9d08375813600a491687a501aa4c740b28167013e0264047837306f20dd41bb93870af2160c4808a630e7e1e0c2b28ea3204e3cd47c29025007603ac03c84cf23b54e0640f9380a74f026c52789af032204cc7c253a5862e466c3cec79d11c14e8e0c893a1869e1e64416539f8052006c0a1539d8e321d742de81911d960d3a9c9c09f013a1ac49c9539b85de455a477c5df06f223ba9ccc5e10b354e5e04f809b25dd4e5601c807924fe23929c9d0ab13bd4e46525857914c94e3e4e9857913b14e3645f88faa5e74bcc45e538b8dd2151a9c4c6c50dc54e1e04c809b26f94e1638c874b11ae4e0e45388bb0de6192a9bfd38301aa00a40b28757141a2714499872d0132026c0f091ed13fe4df42e4937ea70700a406a817d02c94e06470874ca6ff1c642c1857913da27dc1aa932507ea27ec1fd89f10eb6280c34986af24e13ec68118f67034e3ec29becfb7205340a40d38f70a6f70b1c0fb8236a6f30b049b85377977a2eac1ec8b9ca6eb1c7c40b88bb050e0c3a0fec1fd03fe1c529b9c09505561ef29b8c1ef046d4dbe26783c108464ae423e536d89a60f043328422a6d719942105369812e1344451536784a2420a2f6c6150bd94d960e6835f033d4d8e3978776a6c304149afc1c701cd4d76082935b8392039a9acc2bf051e4d5e0f88274a6ab03fc82253538e8618dc33e48f591ea23529a8d11d0e994d2e034934aa69f49bc88451e7a3ce106a9a6cf1b02da)))) (q (q (ReplayFast.packedGroup 6 0x1a9a252c6b3014e232c43284a492671d1c2b5492f8b7a17842cc491b87da0ffc01a490b836646542a54905803a4b8a413c057017111ce04f809d239d0dde38f93a684b73aec83b843920f109661139082843f18b410dc4290cfd06567c280a283273a2403d40a38146242c5068719138a25ac4a48375126606544ff89950326235c45d87591f5228420cac0a3121628344e2893301ae00ac11a892f12d60dd406a8099130627c40538f271ee63d3434686970626281c4f68f670a320e8c36586de832717142de89f71fa627ea052c7190b06172493940a3904e242c497821b06ee291c7e98a71130e241404f8099011e006c04e802b013642ac54989bf043e083c8018f4120aa41040c98195014a028c12c825b08e50dde7e98a71130e027c04c801b013a00ac2ed90ab0d522a4c25f86dd137e087c0c8820f1ffd086e413890b13b2261c48d892f06ea035c06a809f0132006c04e802b0136275425f85d514e206448558fa91526086c1d1823512ba08241bb8fdc93ab027c04e850f215627524efc73d238127564ae8a2914be261c016801b00562a4c207821b07b627524ecc92f104e242c04f809d215625745238a5f130e00b400d802b1526104410d83dd13ab082482949d3841219424d0c02b0469246e41389e9121724bc3ab48efa67e1862413c92f013e242c41388ef13b2246c4d089d30b9a4e4c38c875d03221d9c3f089df130717649be491b9fa627540c8891a9253083c186491b813e026400d809d0136405479a827d201e400a477c375125e242c41388ef1fa624a453285d712361acc9be8a3c92373f4c4d385d712364df47a1491b8e321d743b3881f24c2078448d49298e32035c04c809d0056026c2e1819105ea1d7480a8f351fae0a043b38833069e0c4c11a900c91df242c41387190eba027c04e88ef149e17348558a790d621d9c40f8983135d23be485892f1252027c04c809d013628d48558a3914aa28cc35880a70b9e3cd40c88a4b25ba16d44778a62946b242c49789290b9a28e417a872d0e321d7404f8099013a026c35486ab0d6e1c3c31485b7146a1acc0538f350d8a239c0c8938714ea44443bb4a39813e02748558099005a006c7bc49299216209c51c85d90ba216ec17a872d0eba1c64497809f0132006c04e802b21561aac314821b146a029c4948f40946b28f451991230a4a28d251cc5bb05ea1cb438c875d013e02745278a390baa299429290ab0d5629e431486b1224528e64978a39014e293c04f8099005a006c04e90ab14f210441ee8f688dff1bfc4e6c8790a8d260e107910692eb1acc51e482792161c643ae85c912ea260c9c989d30ece3f4c3f089d5032214ac41387250132027404d8f3b2036029c13d89cd2042176c86848278b92160c4e4882713bf273405381ae930725d42e4861312161c643ae892f05ea260c3588767117620cc46b8a6922122a649c88191273a236c1b989df14c52a6604f809b204e14cc53188ef0b7129a61ba892f121625d438c85c90eba260c35888e722221d9c41982f50e5a035c06a809f013a29a41a7819115320e8c295873f0ade1df43544a999fa6184c06c80d5013e0274481861114ea45243bb86b70d5929a67e9837314d20644481938694d324bc4ba85c913060dcc7e9861306ea036406a809f013a277c30891490d55277e48582f50d6238d431f837501ae026400d802b01361cfc3c086d5047a086c1bb4983813e0274855861301b2035404d8a551fa63ea45348611153206442f0902a92eb172448587190eba24bc04f809d0af2259c4ba872d2336235c46a88bb22221ac47d486a91532277c4bcc6b70eed25d62bc809901364e4c814904292e71b0c3704967813e0274855490b92ce260c4b985cd05ea1cb43ae897512f2078448549758e32027c04e85792336235c45d8f4712de25d446686290d5525d604f809b0a4614949208974930724bc06b802b1fa625d411a892512ce0dd406b80d5013e027404d81911fae403411383131306408c1d186cb0d51262646b881724c124be4648aab125e2624750490b92ca242c17a871912e61604098830b103a207c43c88e10a9244942928fbe93133e144b383b71ec20ecc17a8f5b12f23e944c489b912e526264bc85cd1f7e064417a875d0e321d9c41988db069e26241b98fa69f4b027c04c802d00363d1c3b7896f0e4a1c8c7bcc4c1097e14342074f5b8e5a26e44b985791eb53d8649282f50e5a1d7438c85bb1ec225cc7e985db12ea25bc0c88f4711761d9c46b88330e9a236c34689890dc21b2c4c14f47813e02747a34f619eb616042bc890b03c225e27adc96502663d5e1858f49903e23848cd4f478d5e42ac4bf4f438b9e170c51a4f378132006c04e802b043a0a92799c099013a0a8a792c64b1d6f22ac40d4ea1925e3e144b54a0385da04b4185494385da0c2a497c8c915560dd406b802b125e271411a894912661cb438c809f013a250c4ff85c9132a235c45d875b13f63f4c85589f7140615e4349820927092656396910922161d342bc89ed0d1a27dc503852b131f1d0c96b4949813e027435890ab1405250e04f8943273e27dc1d989491c9227ea4a4c949126609dc00d802b0ede17644f880a7042e2654103809f0132026c7968f470b2e18847a44949803600ac39191fd132a24a40998e18928724cc13b80990036) (q (ReplayFast.packedGroup 6 0x426c0d08ea4a137019c036812727e2426c73d8dff019a006405980b127e64f0c5248191254627ca9f9c06d00ce12dc25c8ef3088e3ba284dc06700da426c0d38ea4a7e301b403483550ae617c44648a4d949a160c52d53ed81b6008c9f653ef80ce01b40348e9701b6008c0de81b71dc63a949f6c357033d4fae3878558a7d3176c2ad53e780da01ac3a1867e9d8b0ab41598ec4a7cb0c440a753e38e8615d29f0c28301514f7e2f588970f994f7642693db90b611e23cdc79b0ea14f5e40f830ea17b4f5c76c844f21794f5e22184351dad0ec61d893d58bbe4d2a9e8c74d279b46bc18553cb8882113477450d5a796110c21f90d4a797432422a90c6a0bb01b4033894d22e6417421d8efca7634ec4874845921d54ec6227845121f14bfe21c8445088643c24a6c44312994176036806722e63c024a6c43f088a44021d8d2ff0762110c21f894d20ba4ec486a53c983da08829e2c6b1041e4ede18790cb9d6e19427a4cf491cd10ec697f806d1d0e25341d88623219548a61599228a19701b49d890caa76b06f495452ff929a41749d892fea76723d493453b183064ec297fc06d00ce3b6476f843b1db941761d8904b8c464d2a818cef7086a3bba7e3c52b15453d2601380190e4a1c8c2074eff8e82417277cc5bf20613a367a492609c573b8421b8ed687633be41d888c914fe4f2c53d868b1d19199e4648a7f0cce19943a593ab11aa38ac5414ef9a7722532769c445087243c2761c5db1d313a3e378830a9d1b0ec44648a7f27564a344d58a830e8e49a44eb8e8b91ae205c4a14e879d0e115422b90f89d0f43d422c90f6929b2534033806d1f8e3a1a4a6d3c91192019c0358e811d1e0ec44a68a7f1d22198c3488a7b209629da4a6c0670c463a3421d8e8a8763019c30993c5129a0ec4746495390a248948b09227001648da1d8c94d0c264f14036806707623bd24a6c61311924f1406f80db00da01ac03480670b0615dc9e68a5b153615cc9d5928d0c221d1c1aa89e507623af4113895887634f1446483b1129a160c2208577279a296c54d928d13761d1c4f28959061e089c40d87f304a925369e293b70862232406f80cd00d6019c77d8eff1d82253429084370cc6123c77684a71df24ecc54d92ff27aa100452b494da78a4ed21d8d3c5119201ac03393d107621b744a68ec31da608fc4ac85831e012536100844127ae090c4a989590d2225349ecc62d0cad4f5e03580671d810ec621893d101be0334290806d00d6019c9de86e107623aec77089538cc6254a9eac68b0d222a221d8c06707624f543b78e050882380a9eac0230032176c0a153d38e1e1c242b851bda37a3b0a4a9c24312a54f469db806d00ce45cc77e53cf8c5619229e6c5830aee296c9e5c7432519441621880df019a10e422190f122024414290848f094e4ecc87f53c5a78a4f040c191c0a78b4f149e4c44508863f429e3c817061d4ece1e084cf01be036c32e86810c22164c9d98422a78b01b47e3cfc908b23f1a9e1c5db26394f0603693c108b2110c86653c1a192111486c50bf887242fa9dcc0230032050a9dbc06d00ce4edc9dc8ed908ae4332995c52b0bb64caa825c74320954efe3948774a77b1d0c31a8682a777121c35253b9a772115c22a93b727750e961d2876ea77701b487c53b989ea23249dc85830aee16145218a5b123e176c0c1931ca7734edc033806d1de94ede21f843d08764ed60338f008d031cf434053b3a57211da9d8c023003204ea9d7c3c108ed4eb60db91f4a137036c84d53ab8e7e4a329d4c8d7274f205c18453a3a6fa3b629cfc06d00ce3b6421e8ee0a4170054003920aa73b00fc03c939387c64e4642287a293a71ac44e953878b7a14a29bec43f089642f299fc7a11096106a971c1310a994b7603680690ae14b5e75b8308a39f037c06d806d00d2473c308528d80da01a42958570a3ef275c53d82271289473e29985708fd71fac11751c181b603340f251bd847e3b4a44ed18d11391a06036806b0d961a02892c6c50dc13ab61238eac9c6b04b49304aab955638d2891cfaf1d0609247cd5069a002498282ec06b00d20e6c17d833ca0ab09141209048a09701b403590418c5a19fa81fc06b00d20e4c19950358b5212327d8c76b1f6140a68fc9027803e08d2811c7a710a210fc20d800900f1408635086a30cf51e5e3cb822aa0370dbc1b25017877a10d420d501583d2404e15d822a8f8f13ec3e3886ca01f012c07b8086a01713ac21750058dae18d433d4fff895e3f761e2848c9fab1d043c04fbfa37608d27d2c597032d0e160e082bd07093de60db91bc8f7b01840df87bc9ed316bc89c4f61856608ba7adc1bd02a13d0e2ea847f211d3cee07b80889e6b097c3ff883f0d793c9e20380590cb1141e313934b0a0d3a861b6928c9d133a24096813316553a26573812f194138d648b813312192aae097812d13392a6603582370056039a53ec8d7114e1922534c885035d298e053890a94970db43b74a418d961cf43bf4a3d8e561d2a51cc6b3093d28d62958a338e8e1c52508c04d0115283643b887b1156207c5204a078e8e15ba4fdc6ef0de24e8a4fbc74107261e0a4f6c1c7267927a6394874a93b30f6c43145418df2150432749d58c5e42ac53e86a4938b121c26049958c5a19524c0c867115925ae32b865500ba26024a4c62f04ce) (ReplayFast.packedGroup 6 0x2652a35c33728d3072c08d81a0a8cf466ca0dc8d7102e21cca0d5465a0021522a31c20107a61962a30c8a10c3950be3ac942ea8bf235c3a6545d91ae1d42747c8bb117a235c8c68e8f0e99507ea0f8548a5ef15dc97b9454a8b71ba42a55459902a0c22a2bd3c711ad5156292892e929b14dc38a48cf929a233aa29d41f0a95514629b8161265d513e2f093b2a89b4634444544b825e1d3aa24c0210439511e27386e2a88b1c843b75443a3061d42a20d27d233a441aa1fc2e7054d50f647a919a9d173a2c884543b85da04cc9e69108a873101410a865888d3143c1fb8468a86f23649345435a31a0c2aa19c7190e3a3292a18c1c301cd50be45d88d724d150b63ac88bb11ae27a24cbc3b1132d50ae2bb85791af950a646b874aa84f04cc1875425a31e0c3aa11c13328431534a0fd001061d28561d88a14a83b04540a1541b8a92506637e830aa54f1d749534a598e3a04cc52c54178eb21ca4939526fa4de1d42a0ac7290e5a31baa09c5770af2322aa08c5790af62baa531c5cd14c5242e2e6890a8f8f03cc3e344a58b9e1292933c73124cd3ca60dc8f28a78301249e04a4d8d0a2932811c0f32045503e299930284b31a3412c53e181ea0b722f6c4cb0bd923c60df88f0a16b073c85a4839857220e274bc4f11d2d03de04c80f6a763010c9f05029858240a297fd2ff27613e960dd8fa4938b17544e24a358e4a28d29b5c4d726d54d861619360a5fb16f497e48f7899e23da2f7c1c10bdd23b638c88eca28f16f48a3508b898e422a760c1cf1d813b169918ec4a81b03f405948e581d623928bec36d22f93d1e3598f469e77012c79d45ad839e16b27e2c0531f89398e1638e62a81719943cb54098126025493e540789da0b2c0735405a31e0c2aa01c759119550063868362a7ff083c14553fd824e0c3a9fdc1ef04694fe617d8334a7ef17c431353f5926647b29f9c209124d4fc61c98fd4a7df1a2410486b111614fb6160823a8fe31a2410486b104aa22c445387f0a783151409a51e7805e007410e47b98f72000c00791e6a76b07bc11c53ab81e21e5a9cfc7130671482e1de841ea3eb03f405b4797a4161e5a8e6c4ed03aa1df43084f6183da3d828e2c605258946ce02c81429d2f10fc74b51738e8a18b433d494d929a45ca467c94d1dfa233c7804e87990e04cc6b2494d929a3a1a882c3dd07b62e6a871cd8307b236a286fcdc307ba369a07bc06701ee438a862c0f721894376026811302ee04f286ac76d04d60a92858c52d0b6542be0e78144a15b170c8d9509b8e2a3d64848c6390069423639491cd0ee9422e1df849108ed42261d1836d06d1417631d84850d49412e010813a9f67044c18e8fb2a0271d0c33d4ff983de08f27fbc26d053d3fd616082369e93015c0584e9d888e125c02280ef09920ef480b884d244a211443683e10af613ea74dd22508353a563578648949b1cac3158a7d0e99281631586850e9a235c45388cd0ebe19223f1c91d0af2232448f46678cca404a1d8c0690762281433387e3088611147fc47e380d2019c0938e9d087610d474d8e9520962932108c7b10fc60842778c5db0ab13b9e2df85250a8d3b8e1b889b89da71dd4889919a9d9f049c9914ec18b5e0682715c2170cb1199e502905d209628143338ec108860ec40b4843f1c56232448f83b31d9e01ac84883b7216209144ac4ecf919210c422184391e92037c06685210ede01ac25983ad067e422486e831313c9199e5028ee327aa3b0421880df019a3b3c29084431da612cc222843f1c5601ac01380192126441453d8667081e0ecc97d4ee3940a3b042218445087e1d4446f88a11db7172430e4ecfa0ba2812762c06900da15cc06f80db1d89293621880df01b601b40348027003215cc526840b1d8b0d549d586109d83281482e83b11d82049c825843101be03342908a4da786232452685770afa29fa760ca0520ba019c701806b1d8238ac1d8843101be03348258521075a0ecc77391c10ede0c4c19f85db139e04cc4c54ea38e161c4c19e4e2b8762019c7158ea302d205ac76f4ea3940a01a40338e9308863fb2715c067278238ac9cf8edc9c5728140338ea3278238aa751c3b100ce01a49e08e93021a01ac75d8dfb140a3b1424784a709663b6c26783c127b61f140a48ecf1daa06dc75193ed0edd3b3e9e08067076201a475e8e929d8b0ec4093843101be033401380191d893af608692369d4b06fc91b4a05940a0ec4034806d1d4a019c09390d50312412c8e04ea5940a01b41db8ea5215a11648574ea58762281475e810d02d201b40358ea508b242348e287a10f8605241d690e09d4b05a41d68ea49d93129c893835508153b16290932308153af603680691fea11647fb4ea581e201b403580691fea422c86f8245055a4ed274bce970896114487b4e97a1ce115c8754e6788a2399a73dc5d5097d2816033806d07623b6403680671dea019c03680691d2e10c406d80cd004e00640b5909b0a7a15dc2a2857d1dd2102c50285d903ca0d0c53f4a0580ce01b46ff876f00ce01b40348e97021a01ac75e80db00464fbc91b87c524562814752819f27da0d1c1ac8ee31d920ae40f68262940b019c03680691d2e009c00c840b00d63af40668093034e39ec50284b501623bc477982970536131c7678ec501ea47d284dc06700da049c06d802327e2))) (q (ReplayFast.packedGroup 6 0x2f4aaf3c3ef0ab1579637e859aabc71ac4af1531191ae235444391112622166aa1ec7292879578e38d820f117a574e454918d061e0c2409386fb2ba61562af0c05d1d65577e1768731117d0a261698288abbb10a423255db8bc22cd2aecc0f509f91b2e3658a410dc247a436f55d78d0a1a4c5e75001a002152aaddd5bb102953ee10794faaa830834aa05517841e545aa7dd4fb17e95756377851aaba70f4c32755d18e5e14a2ae7c209155d573640b87ce8a23089c33545018a021442ad1d5b92b45572ea6e8207174557262b7857109d21842ae3c0530281571632a95c380ba085a889d19b22261ddaae0c5851ad156fe071852087a314d421283d0a82f1c64a0b55bd8a6a1c52addd1910b3556e644488751dcd56de48d865486830d043aa51c980ba472420555b5917623e43ba55b391ba22d4335461789e2177c30b55b18c5a569a10dc743043556be1678234ab5b0bb48ab55058b025412ad5c62d0cb156a619f9300ab4f10a480955078bbe1e0a6c3d5071b0d518e3149462ab4b0f5c7735185a30a466aad1c5250a3556860ad906ca7f30e1c9fc4dad803e00cc2054d879b5a171c2de8d869b5b36242e08daca5071c8c94153998a4a4e62acdd59b0d161a345ce559f84ae02841455599ab325622acec5790afa160458a559b9ace1a5c5df55998af615fc6bb55979b76160c6b555959b76161c59855939a0615dc66d559185da1cb418a558fa3da44caac6c72b1985504ea098c8b196e15dc6525413ab1a504c2c18c80ab1b32142be8c9eab1733bc2be8cd4ab132cf458d8577165d244e1d88912ab0f55f41b155858e521cb43958d0ea4df1c6493755838b8e16f4648558186ca0d9c04e957caaff026c04e8366aafb0c041818034a2af1c7c8ab54b1a96255e2abdc2cb0f0155e61c68782aaef1ca47ab53f98e8e4fe2a3fc5230dfa51faabac207061155ce167867ea8ff51fc2ac5571840248c2ab7c18b0b3d55b610394dca13755840d9473d8e7a426aab5c0350602426aab4c18b299950d6a1a86eb0dee3d5aab3d2692acb447c46b86fb274d4b5e37892d6aac7515c3a853fda7fa0d52ab0c71f0fba1f848c687670dee0c2aaafc6b114995576358951aaab7029ca025559841e08345ad555785821b82a8dc20f2a3555563a286390e29554e6e985bd1bbd5546107820d16c1553e2e485c31b99553664985c11951552e03a8172aa9317242e18ca8a86b1c64a1a534f8e324d3c68555478e4a176c52555458e3249caaa1c4f50c2d55061078b588e2f1c6438b553f88a6113422090e6aa7b1c441b1526ba4d6466aa9dc2fb14695016176812d280a06c2a9cc05b081952960938942a86b529445e86f1286954de394872b1b5154d631982130cad54ce1038bccaa63235c09687db035954be792830eaa5b172465b552b8b9e17246ce55298b92173c6cd55278e8a426aa92c5c90b9e367aa91cde10b8e3692a90c5c90b9e324aa8fc5cf192954762e9852d00ba01642ac5311a362062c988551b8e3e2552a8ccdb518724fbc5dd5517a31a5372a8ac20f29fd544e2e185c91b5954468c289e8939b1ac445d48ad939a22b2a87c5bf0b963652a86c5bf0b963242429c8c310a5542e02e840eaa130f7443155078b7e172c2e28d92aa0b04c4a3355038af23402a6cc5cd29b1535e2e694d6aa0304bc576547d8bb251f2a7fc207177953f646b812d278d4dfe9bf854c916f22dc42954b7a96e22b2a7dc20d16c540a61749028a4af18ac3959256a9f30bb439988b898d71cac63554f78af232d2982c65b0cae101498254f58b9236daa79c20d16ad53c61048b6ca9df04b459454ed9d6e0c3a942d2850dcd53ae3a28338a5071d1c941538b8e3a4e2aa74c20f27534ea488454e78eb21d9aa72c743085215aa4c0c50f0dbd128e25189810c9d52be39594aea9c713c4a70c6b70dc5537e10794dd85da0c22a6dd3d70ecd5366a648c4ea9af53246f054d5841e0c3a1e7c03300420f3aa69c7231495534605384a2a99f146436f495592aa1d9aa66c36d05f60e1c1b254cba2360a2a715c0a711d2219c25143cf879e0f1471554c98af2529aa63c513293153162e685c90b9e3622a61c055016553062e78d8ea97322b4457881f10f252e418654bf8af2519a51ec685147952f614f82a300aa02cc07e86e6a97714cc99754b98dfa152aa5bc8790a9946be8d7874aa96b04cc4fd9490a88f136ca2354b3841a22c2a58c70d22f952be342874ca95b207440f88790ece1bd42a554ab8d5e2932a54c7410f055066a0c854aa94f04cca3354a58e3e49ca374c6e90a99519e4fd9466a9470d6c38a54a188ca01442365401a8021e0aa4fd171293b0d8c0e681a0a937456432553a985da4ea2a4cc2e50dcd525e3a18714a7eb4fd42b95495a4c20c2c1768ccea9271a5c3458bd4a923515c8cd548fa91e35cc2c48b38a91f160c2c38b16a5bf027c2a98555078a4b7aa46c73f0e29522e1b89444a913045409d54878e321c6c65e4a278762289aa42c19124f9520e0818088a90300c40108140a8ff049c18545118a22039aa3ec5130c4d1d3e098874ea8f7056c2b9519da33a421a9cdc75d0e3e4e6aa3cc879115951de93091af24d151d61e783c50ca94996394857924ca5152a1bd43711f551ce29b8034a8e3055401a546f8e1e1c242b5519f9286467c3bb546d87ee) (q (ReplayFast.packedGroup 6 0x26ec53b899c81bb037c39f80db269618442ef87430e4e02d406e8a3714f629dc52b4a7ba696177c39f872700d2019c011801914fe050c0c483b314f529fe53b891694f7177c39387090e0229dc530893b0d1a50dc35b96c90edd29de2e2857924d528de06d80cd0747059c0f240dd81be1cfc06d934b0c221ce40668a5b2772079439c87470e7e1d0c54d934b0e021c34034806703120eb41d9813301ba0d942d2876e81bb279455380dd01b601b40358a09074649841bc88151f3e3eec888866526c5286e39f806d00d214cc3028574935717342a649778eba0bbc45c4945902e1d7417788b9117616eca3f48a5914a19b205ac945016a232453f40b5a54229ec395960928be26ac05a891d8d8a27f205ac9ab102e229c1d88a1b2542582453d80cd00da01ac033801912ee4fbc53b8469146e02d448e91f7014e3d4a4ebc6c5263126ae45392a114f6582454189ab14ee4fbc4bb934b0bbe275ca1b49fd85ca1b824ebc2e524c526ae9509609102e18bc32b820126961c8c54180df01b6177c308943727661adc98c85a32d96275c51989ab05f6441c4fe56cb8e460de452589fca54301b403586c327793bfe036806b00d21d14ac98711067938d61b792a0923b40fc77f833f13fa26ac71a891cad93168c35256c7a57a09b4a9e56c587f62652b3ec6772c4d408e2649022a7c30ac49f055138b9a544a07bc1d501ed3fde1b78ff6a76303b49d854878ba259f2545c5d315151cee38f948686831cec1a0516b857a45aa502c71b1409484e030921292a701844a956c3808e11041de86450a8a0f92b60c44b007e01e29d6c0932759273638d89cc8dd31c7437456bf885211b29c1c71b27055af62e088bcad7706442cd56b98d96277ab5bc13324c15ad602d840aad67041c92656b1a15a5abe8c79260a03304b47ab46d18da240628cac5c30a4a04bc2a4919521595ab6162935cad570e5c1ca80e69fdb3edc76f81691fd923d647a89e8ad53178446856a780a2022a341c6a71cc61a0ab52c099013e1302b51c09b013e16dab27d2ff1dda593c78056a194d63fa425d569f82c215c4b29856ead3b058419c569bac5658d2b4cc15b26065a5e389932cad2b10b43669012ab071b3c37241258e161c34092554dab065532b49c63107e61952b48c65b0cae18c4205568f8e8e15c2b46c7110e120cda33ac6750e295a2e292854aacef18bc4b59676ad13136c29055938e8a19faac5d58b2b2556f63a395bcad0f419c780824121255a1664f8ee7195156e6adc9454ad07085c0f791b6ad0328541d88579143536262c38d88acff1b24b3486e2acfb17c4962567ba0b23dcc13e909caa1b543464e85c1191d082e1059106acf31b0c353494d8e862532b3bd651255d59d604d809d06d1597604f965cace707541b256718b8a1872b37c6970d162f72b36d62b146714cc519566ba5e216d2b34c2bf058a1a9ab33c62f27b21b0c9ac86a6accb0afc13a55bf819e56fab17c62f0cae58bcb31c05d0ca9566eacd85790afa35d43468ba0acc31acc6cc55c58e2207ccae2565f8396046c0b25245805e4912b2ec3c5006958feb1f8d190afa34c2b1fc5792c7d50b638c942cacb70b94153564b8af22c02a38c06928e10f361e6848ca5ef16f497b558bab16160cb254595905623342ca834ea8671c7ca195659a39e4d2ab2bc15b236e4cb4b2ac2cd046d594e274842eaca318bc98c86ab03e258cab27c4371de959367f4900b0dc9592e6698cd50af2336ab24c68d184558b6373962d0dc1591e5d38bc10aee2f42b22cba717a213d45da56438e8a58ac38a5641998a50846e350559b061a345d44ecd9d9a3abc82a903884a7081c129563f8b063452b1ec207220d58ee0ea8572ac730c742b85637887a115c76c56358e8e2532b19c6ab0d9209d2b18cc1f0af2306ab17c62f0d564a2432b52738e325614939562b85fa58aa803c057200d58966128c4d0aee30fa766d6251d9958b62708520ac570bfc01a562989be148249ac3b11269589e1678236ab83570458885871ac557062c085791629444e39491129da71ca476955998b8e13d430e5589ab325624ae08db8ac4b092c11f8ebaac4748242b956219dc242a41229082ac3f246cb0bc7470a6e0bfc38a56158bbe50daacbd6172c2a565a8e6d1cd0c22074c83651b78e8e46dab0ecd37220e329ab0dc15b0665586649987470e260cd2953c71f254d564eac98cf4ac2f36146e385771bcd58562be85791af13b3683790551d99584e1828f588f7301943dc561180b60502b07c163265d209641288faac1b045c08c8714ac07580c83782491d99582e17782ed199958264a2868d14f5581e9c792689e5307b4794560597a2089c6f1558d8e9a49a4ac65603848e094475d526da4da0c22a1bd437277d47be1c491ee804f0064013806700da1044235560195c2162464055ffabfe15f42c08acaabff306c2c48aceabfb1d0c33e55fba1960c22afcc5711fe615aaafbc46d294247e2ab3c20f2acd57d620c8466abe7315c1078cc0abdf1d1433e4a4187ba57ba2fdc5fb148153ce10794f2a9e353c45f455f190b621aaaf7c3db1ab955ee1ec869513a50e761ce86d30f0117fe2ff87848a2b0e74abd83628a07145428180e68f3f177c3cf55ed85da15540939156a5af4b5c32550918e861c5431b9090abd7160455d55e98d26) (ReplayFast.packedGroup 6 0x4cc66049a18e061c0438284290ae219ec33f815b02b22682ab9c7210266322a7d6c6cf2d653cbe36786e093431b3c4d04a8d927e1c8c3908a8d0afa3cba546c93f0e461c845468f2f826632f2546c7230e4a1a345468fad1d0e01b449f85810d1a1c8c390872508525b6c5a08f2f2ea2077c2fe914e9f5b1da439187210e4a3eb421496db2ea2189a7d6c7230e4a3a1a546c7230e4a3a1c38287010ad615c40e987031f5a147426f8a8d2ae65d4639187210e4a1464b6d4a8d80d21c8c38187012942039c33f8a8ca94301a439280e71342056c48c4fad88da52847d6493f8e461c0c38087210e4a1c1449f975714aa36fc528868d0d2e36f46b297512ea95d5e38187010e421c9438286890d261a546e18a5b14be5d5c6b4493f8e461c0c38087210e4a1c1449d8bbd127e2f043488685173a2efcbabc4292eab15c433d856b03a613b436780e72ea71474373810108d95d4639187251aca10a46de4a8980922a22ba7c42d0ae5477607a91dcae9b1d1419e574b8e621d641bc91c6ae9318d43535747841a581aba2c5db288914463998510ae875594ba0d3ed0dc15cfe2e69156ae7b4904b9dd0af0b615cbe10792d6ace759cc2be972eae73218ca145573aae619eab9bc05301715c76b8e931cae6b083496b46d58daa4fc2b99c0ff03c95cc62ed84010aa55cbe2a98b28ad375a6c01a56ad89da5ab2b39c57d0a562ca28dec73f0c1e1e0a3cec3790e5a1a344b6879d24d141ce0e79672a07b14cc1e6496d844e25b275ad03d237a3ad281ed03d048a0904827503da07a092c8394ffb836e06ec7fd4fe5adee092c7f255678e521ac4ab3572d83ae0e4c7ea81dd0da15cae29597298e8e056c2b857278e4a174c3b753bf8bc24efab92c5d103415c8e6098be3041a2d42b90c52b26055c7e99185d72e3b016c2a9571b86f20bd41a6571984da0d9c1b1871102423b0435557178c6a59e2b8ac115023216cab89c5131dc95c4636191eaae1f027416596b2845b0ae4116540b89ae502a9c9c03f077e12549c990a981d601ea824d04920b242a411f9082a0934124126824320dd41268248247207157562f09111232257543ba570d87b23a52b85c71d0b9a22eab84c02101115c1e5eb8b77041e2d82b82c207041232f2108c21118d2081c6014211841a08245f0404380860a0c10893b09343268407356f7807a5bdab81c25100fd5c0601e8078adff08ec11b832523755bf6317966925915bee0fe8274adf313947ee4f7b83fa3dea4dcc5d713710e9e1d3876eadef092c03b56f58f4e22042c556f38782133c20e56f1807201e2b77c0a715a95b9e00e96e6addb0bd41a756eb839e067ab74c09501263cc28eec2b123ba4f82b73c0310819584e01980312c255b9615582dcadc7013c32a821cadc307dc1638234adbf4fec02780d123f15b760268140adb737746de85791bd1405633090150fde226434c4221801e0054110485390a61af2b6cc48724815596167823aa5af559437692d6aacb55943a6505b8e56416ab6bc1332dab1734a3356d381e23f9403d5247a48e2d52b68c4c709f95b3e2c39490a48f2324619868d0d261a5c6188c2f183210a43a1862d132a4f641ff92470cfd5b362eb85190c4d5b2e2e696c9825e1532b04c637085619fa9c2c71b270a1bb4375949aabdb1464237538da71a4682a8dc4e50919541e389870d0add2b46a838ad10af22b3a626cc3f189a15ec56a55078b0e160461c54ab9a7e0de4680547f8c6a19f2a2fd4470d8e1a929e6c48b0b614ee635b9292a75714dc2b852a186da0d9c0e196b2a537170c45d526b8e32173ca17521780ba5972754c0f101ea3aa28fbc6650cc243328fac2ad27551e66398879911a142c690484dd0ad540fe0e1809b020e485a7ddc05f2535249604e8099054224927cfc1bf1d793d4e26a9016826b1f143e081349d8b027416380e6954f133c1e0841a83ff09d40ff86a49543046c7604a9b895647d405980551fed2a560e2817d03c90ea61d4876e951f06fc0a84a89877a10d42a283e0950703f426d84ab016600842464a7f8c5e1a9a53dc33f207d290e36286a6947f174c8584a3b86e6541a51bc0f100f50f8e42383e2944718d495e4a1f8b8a52fa509c2ef2aed27868c781ac93b7171c45d49cb88e21a924dbc133128526c6177834e9333161c80c483d907a22524b6c2f50629037e0c588da81bb1ce406e896d13761ce43a389e505da02d439f8aa70eb2037c06d8a27234e4d2c7628a430c22049c2e38a8b07f62a3c357915692db037439f87430e8e1c2c05a80df01b626641d8896d154227845118759234e4d2c51f86110b8e2a2c2e983fb15121abcaf6496d8e161d0c39f80dd133226c44b6897b8bb6154a4b6c0dd0e8e1d0c39f899913620ec44bd89c7145602d406f80cd0a42284c2e3896d0eb20ec438486b32a36195450f49b187621cfc4bd8a2b0eb21d1c4e380b50e021c2c06f80cd1362148450985c7136e57b42a88ec4936f284c359896da93225b24d8c3d3076210042ed8a1f149a1ac48b7896c92f702d439f874701be036c8d3934b1d8a18440938a8b07a60fec4d882ed12f628ec9e694ae92f7174c380870b0b8e52ac54a87592bda1acc8b7897a9363272ca5589da9333037c06d89b72696184454583d3132e469c1fd8999295626c206ec7390e4e02d49a585df01ba))))) (q (q (q (ReplayFast.packedGroup 6 0x5f2e8848d0aaf93316c627857918815f1e1db901eaf8714cc2b757b780d60354bdb83cb0cee0b3c11d81632cfa007cbde84eb14d6033c0e497b90e0a40f4287901f237e5f0abe2c4cb1cf95f0e8fc846f095a4622626cad118995f068448b30af7f15a438a57bdac564cb2bddc15903115ee60b18a06959f2b3c096812f17d12b3e567813315893f2ebdc8fcb092a3c62bdcc49709223c5abdbd67d03f61aaabdac03303f6195c20857a9af52397abd9c72325b15ec60138e5eaf5f38fc0138e18af0b0254bc2539581d64e52bd6c05b02855eae02981428f6b0aec12487b49cfb03cc73e57a9804e3882bd3ce03004e37d2bd2c693173d5d5602b9754a8ff1b0ca3f57a3a3e6254cbd0c01308355e0eb109059210609047705621ac4209241218eaeac4340e41278ebaaa035b84b8b52f5ac065882891c1cf0b4a068a844c1332a0140de388869f21113e8e38a835b0d55166629292f50b313ad6308966b01cd3a468918eb51d2209147d14eb98242067a75ad783048e3a02755ceb51d7240dc755579f8a8a10d45884eb99d6a093412782431d715e7638f84a4af3759a4bccc6c90dc15e5e3ac875d1a3d5e5664292611a3130663578c18af2710fc2198eeeaf230144044578f889243d2bc6c96b0811168e25685a32df136362e685cf1b19525e295949692af259c4ab578b813e027404d836706d61db438985b6ae7f04ccb9f4957813a5c5c4ab5435825a50d24aec587282d255e4ab895caf131cbc5125787813e026425f566b81b2035404f809b2cd55e1615a9212af0709241288f9aaf030db4b3a577f80721a6c85488990f5540de1248251049e40dabbed225154d5dee00d977780563e1410b495d92ce2572756cf070c8a3c4a4aed77708e625748d68a9e92bb5ddc7568689235a2572756d1ad15253aae7568eaaaeef3ea406b80d5013a026cbad871121125ddabbcc0ef092613f2bbbc1952eeb027404d836d06cd5dce31a8714a8af1a4c106945724d14fae2ed840127d64c82bb8c5c90b9a34c2bb3c0310a724904b7585b0aebb1d94b9ac6932e695bd601a819d2b0159e6317803104da0c0c95e90ab22e2139c0ce848cace709b41b78ff7287f0a9407d80b285e71814851412985e604a418553638b9222ea82dd27f11c939ce7398ca49f63177c9874fad89021a92739c3dd19310c1e383876b0056027400d80992cea3ec40514027804e39841db83069ccb229c719d3a70df6193233ec6af25ad0c1e18381870cfa416c0b380271c0a38cc72b803b01e201e43d087c32eca0eb4732467da0b64d8c18380270e061c0439087250e0a10c41d894132ea215c42b784e9287e061c7028455089e39cc73581072eba44c47d686e1256619f2ab9c10d029950fe093876b031203fc79d8543011238ec00d80511cb21514a1f8506aa671594233551589921082a50c72d270253729b1c1e1060d4c46257920ea0b70c1c0be80271cc13dd65b88cb304122fb2502d5592a66312a4d0c6fb0611141e4d087230e4a141c5ab49a18e461c94a8a45f9adea01e22cdc45f0ae1150e391804f043a07c410c876b1e761fa4151453f909621f2283c20d18750c1e18380270a7e160496e858729421c8c3b587250b36445c9aa80ff011a150c2fc8e892ea2141c072943f0e4a04b4a7845f98e461c946da8bbb041a327a2cdc027060e05bc7024543a6aa390229fc12f2ae50c1e18387210e4a0d26597813315d50c1ea5080270e461c1c3b587210e4a0c1c5709411121a2b9c57285450a7e150c2be8f7515ba2bb4bb387290bbe17c457189a115d249a49d98a0511ae4c444438adb0692166a183c0272ee204cc96e94a10e4a2adc1068769060e0f4c82d8b2d13422c442c183d92ce62c7c28985f8a0b71c0c383876b0e4a1caca57905b2462235435882ef22222b3c58092bd04da1adc362836316620dcc9b143078e4a2adc1069679165a1cac18386fd246159e6a508725156e1c0c4d08b110b062ca47ba8b312e8e559c5808acf04da59e2429c85308415dc639187251d115d9e3b487010e0a15acbb38626a57f4afc553572f8d625cba7bac7691f4e20dc7ba82d12ea25acabb7c26d1d410c1e315872b0e9a281446b8307114e1932283c7690a0e039abb6c84b10855dae264913ba2762a9abb4c4b5241d5d9e22e8e6aaecb06f475e56c181e65b02bb1c60d248542c6ba892dd0e021c1485880e6aec31c8439294130e465894107942b9b7e50ac6ef57598afa5d62bafcd7328563592baec7032eb7027404f86aaa29f1b7c94292dd0e021c148a780e709d615aabacc5831b6917e696e87690c4e4a1437385f926b95d5e0288fe6aeab1c8c3928fe6aea7038c26f914eaea31c0438281c9038a15ba283c5f90a0d5afe6db8587165955ce3908725194a04b45974b3b8af2160459d54a18e4a246296ec7010e0a4b729f3d67506e92a3628486df09d611b249fd6ad0dbd009e49f8027151a15f449f872327ce04cc5b989a10d0a2dd29f3c13316d12a36013893f0e4204cc5bb40838a3a1b9a013c93f151a1a2434986952ae6009c04189a18e021c0c214867b0e0a15ac276857103a619fc36797532941020e3908b4702623302013c93f0d121a4c34a95730e42009cba886df0e064f9cb5f86cd01062682013c93f0d121a4c34a95730e461c8439285090a3a143c01389a12ea3) (q (ReplayFast.packedGroup 6 0x3c62280c11b1e0a5f7478480230052071c790850101d23ab40738f1909ba137c26d8f151e3a3c5c2cb936d202a17ba280cf2102363c140dc97dd1e12018c04997db2ee65fc49679227112648940aa85011e2a5f5c9b58f1308625a9cbf2450182363c140dc8031004600a40e385651e3a3c6c3b985ef0bda164c2cb8f191e2e3fa42809138aee71d0c08f811d1c0e5dcabf8c11d0236136426b8f1d22f63c52beec8b72fb919e633986790e291e4670386751e42135c32e80931e3e1114bf88790afdb00bc11b57dbafb65fb481482ff1c0e0af415a8f211e161a7cb1a57edafb60aa4beec02f046919d63388674afb73c241568f0d05726072becc77f0e121a923d2c3ad1e1d0c860e087a506423c42be2d299300923ae30a97c489a7133426b84d31e323c5478b809f11d528de1228a36a49b0b14926495392a6106ab84d1e11ec1588e22b8f1ea2d7092478f4ead81e6450a41cc6a11e1508b604a80972e123c2a0fcc4332149071e8a18f1f03f23c2412481c50386071c7818f051e220c4c756916b10721f2c8b0800723c21e9cb11865d04590aee12482bb03255c263508f16ac7703c48a1562380ee01f40798451088a3c6478991311e2945ae0e281c31e0644847825143805639da0fcc1c5005607e2814d8031e2107e67818e771d5a07e2461c4591e3d07e60e38f1103923c740e18f0501c207e411b8235205219741888f2122421f2c461916a83f3071c78881c31e0a450c0fc81f71e160dac1a581d715654536bec91f8a28700ac78f8e7704a26032814cf1b2ff259f478a80e1046a135481481631e0540ee0e8963aa05306d40708237046a59f432e83111e2a3c7c0a78441204f1f3442a8420a02b224c4284ead838a4d32460c00f1e16108c32e937a912b5b8404a8f0a907f0c4411a47e580da255c073933d05520b341618f0b1e123c340f6903b04561fbc41f914c8d8303cc7dd4699820a3c32150c1bd3021090e082922083d3131c1df8478829713244369225202d00ae0f4802b1e2a052c78f895700ce601c78c912f1e260ef478792cd2286007c00e88c504860a84b1386991e410a86119962284873c3c8a1801f1e3e00ac78a98071e3244bc9668ead030e052cb709029047256ac15041e99e1e3c7c9668f07049a0edc786402b8056052c45b87e480573c3c78f814b00ce03fc0158f1d0392255c27480e7059e4acc0c3808d08c21b92015cf03005607a432e814b204e3c447908773037a03fc78d8243112a17b478c824788c25c2489542439186052c0158f2109b2409c7888773057a1afa015c14b09d600acb3e41e99e4213640a590271e221dcc15e85df1e0606f478d824303d21374bed8f1883d313640a590271e221dcc15e8f1f12ae03fc03392b31d8a1b0446088930bda3c64230912f25aa07a2121c14b204e03fc07080e3005608dc11a84292a0e02340c3932c82973c2478f80ff2fba3c840a58f0d301245e404691f91e0e10c402882432029052ec04814b1e2a3c7c12380ff011a4d54218845f1e0e40567569014afbb3c2478f80ff30163c340a58f152fba6024046935508be07a6756865b0541052ec048f1f048e3c6cc038f19225e3c4c1de84410cc60ab49aa8f0703d2052a813cf0f059a0c7c8139142afbb13ac07f8067013a27b41658f1101ce488415c81c31e063c141898f790f964784bf681e9302608a281dc9570cc6198478a903b1e411ed679084cd01ea197415480e508525f747818061037a1fac78482c71e161ed49b947eb837a018418987eb244e484491d8011045d1fae005800d0fd55f7621597dca52b4a5407f8e76a52b19dc78a8f1f01d200f4222824f00f61ea408288131e1a0aac94a581f9c0e13242658f152f9a3c72c0ed7df1e1d3f9615582791fc9606e42598031ec61edc78a865d30335f8c21052059e1e481478358178206040437358158cc23c7ac09c2431e3d604604a82b5244d4cde7ac9336af6f198c78f41fb81fe4d1c73b9315049600f4c07402b805607bc07f81f7003e022478f81fb08be196475682a1256607dc00f80ff01121184bdb86de85433c2c7838f0d054209e41268b5cb01f03cc03d580d9e1a602e1db8f0eb00f03fc20a84f1300e11940469809830e3c3ac03c05122863c3ac02c0f509fd4c5621d8f1a916f0c8c78746998cbe3c4c7568437262a22dc34c4f35a7f63c1a15bc2b71e69600e18f8f0eb003117cbc853c9812a4f22bffc2471e3d5ff64078f1e883b199426b92252476107400a8666aff703d415d8245087e502abfcc1c91e395fde8ef97f592ae3c7a3dac8c30d79064e33081930f695fce78185651e39064e001800d03254aa6781934d25515fc63d28f0eafdf092c783480f901e4f84128824d1cee5fb678792cd1e0d203e32f843d0992203c9128420afd73c6c2208f1eafd33c3cbf3c17f2fcb39dcbf1c4431e351e963d2811b1e0a06e4bf0c3ad1e215f7e1d58f109f7b3c7c1218f071f7a3c3abeec2bd099a10bc2b2865d1e3a3c6c3b981c12fb71b042f6889311815f660bf8f0eafaf19941de84d708454c6e98d89b0a5a7039c36892d324855706ae08eed087e43b2ae0c43308723beaac4d5892b3b5704ace85890b062ca2bdbc1c72f6d5f5656997d38d662c8a61ac6b10d5e30d2be8c6af15995f3e2c085871b69419e128824b20cd5f362ae85632375) (ReplayFast.packedGroup 6 0xcbe1178f05000e3c542c985af11ee3c5a15dc22d05823c34b1d80631e060b3478881bd058e3c2c04a82ba845b08b40038f1500c63c0c085802f005639dc21f97ed0cba10844289161046a0c447ad9028845b052478e80230052482478c414d804600a40e380e91d5a039c26f8f18829300bc0a68f09045a0b3441f814d1e1208b416680631e0606fc0038f15045e3c1409181212fb6042c0178e07151e1f3442a81492422025404b800f1e163c5c211865d047a1a8c1978714829300bc0a4422d829a3c24017822d0a0258ec78682c10293052432e82368a033c4428080071e2a042c0318f03045a2a3c3e68855242a053478481bf045e3c1409080612fb600bc9089811001e3c2c21182c70cba4cb411e4501800e3c5408580631e0608b454787cd10aa48540a68f09037e0184bed8501242260444604501845e3c140918e072c763c3416096ff0cba0522116c14d1e120c4403180070bbe08bc7828123005e4f8c11c414d8fa63c340038f15045a3c84332814d00c63c0c08582bf05863c2c78883130a022a3a0a6c0631e061f5c0a681488faf001c78a822d1e4219943e98f0d00c63c0cbed85ed8fd66072116c7d31e1a018c78181bf2fb6042c16285ed045a053490847d38fa6450a110c6652ffe08823e9d63b00c63c0c0df80071e2a5f6c1228791af6e08869298221084508be031818b024a001c9d5414d9e1e0c4cbef4149800e3c540318f030216008c01481c701d23ab40738f1909be136c78e88f11e2d001e0a68f0900c63c0c0a48006829b00ac73b814d000e0c440318f0300c200bc88796e1046a3c7c7868f0b059a58ec1288f11037a4dcc40996e4829b05341178f10829b0534003831100c63c0c18995011e1108be1178e77098a053401181c7302e199e99e9716845f018c117934d0ccd08be2628007062200a401781c7045e034478f825104923c349598f08845f08d411746678cce030c408807e8ccf03140318f030216202a23ec0631e06008c01481c723d2042478892b306263c22117d16b1e110536003831100c63c0c787814d1e120c4cbf0414d805e08e20a4c3130f7d001e0318f032fb6042c00384c509d2138c26e8f1d1e2e3c640df80971d5a4842003c01d08fa001c78c8149290639da0a4c1491e1a58ec0318f1b269a05348b087a71e3e1164b814149800e3c64018847d085e008c0e38109256e5c5a003c03108fa10bc32e80632fb63ab478d802b1cee199c0a6934d08aa3c343e59161029247843d38f0900f2001c11746679e36018c0a69161269a11543d3841c88fb018c218847d22c21e9c0158e770cce3c240a48f0d269a107208fc11f1e251076b1d97031e3d052601781c702920b0420e4667805639dc23e91610f4e1f2c8f084312fb61e143338f0d01860522333c4312fb645ac333807a8f0b091451b8667800e08a223ec02b1cee05360318f0302164d340a6414980c63c0c03097db021600c423e82c505820b0c15f8f211e123c4478581bd012a3e1c9138ead1e32199c78f86611ec2478423087cb1cee4d340a44667885e19747ad85018f923d8223ec0230052071c08280e6883b134c7908677046d0aeebed810b005e4844188823884c739dc08fd1f11e3d018ebed810b1c0e046c08e811f1e0a024c23e87d704c63c8416282d105960b3c7868f111e163c24b1d834b00c60aec78a85651e3a405478b8fa509a21f4a15dc47d04c63c841678f0905760b2c78581ed2fb6007406882c51e1a1074bdb822a883b09148a68e76857711f41318f21059e3c2408d8f0505a23c441658f0b069607b4bed850084c711f415d8f0d057e0b047858f0904c61f9c20e865d24523ef48b58e76883b098c3f3847d05763c341608f0900c6046c78282c31e220afc785834b03da04741b587d701265f6cbf89287083a3c5433286671f7a3c3c73b807102fa2c2220ec47d05763c341608f0902363c141618f11057e3c2c1a5811d06d61adc8bd87851e3a3c7c3b986611a9d098e08d8f0508fa0aec78682c31e220afc785834b05823c240f697db04c50aee08f811d005e381c15d8f09083a3c5433c81610471107615d8f092c76107473b88931e1e046c782811d023e5f6c01783230f2208e2449c2511e3d107623e80d1003a453215dd7ff2c76107478e84d922861f5c15d88119e3e116478d42bb85763c7a20ed7f12c76450c3eb806302363c1404997db244e159478a97e308391f5e23e80e501a2046c78297db004600a405f81bb03723c7478891df00564d841668f211cee3c3478482450aca3c54bf1940a88fb11f43dfc7a51e2114063f38263a456098a23ec50108fa17b408d8f052fba3c2408e811f1126018c70385670e2a1a7c794447d8a0217b408d8f0501265f6c0dc97dd1e12018c08e811f11261efc42f88110fae042c7038f1d25563c5c2cb8fa506963c2c34f871508fa0f042b48f14a5573c1403186a11e533ca478548939c0e224c78e84d509a23c5478b90158d3a5efa449ce070aca3c5444984cf1e2d224e34e85670e29204628085ed02363c140dc97dd1e12018c04997db004600a40e392cf098a039c4498f1d102213242b28f149023140408d8f050372024cbed97dd1e12018c2f692cf0052008c0e384c501ce224c78e88111e324b240818f0d255639da449c4cb268d17b60118029038e03a475680e709c2))) (q (ReplayFast.packedGroup 6 0xb2c9f08f20898b1404785809d03263c640be82211e2a01b4c0681491e120ab40158e772c76017c0e383c3098a489c04b8f1709c64cf40738f1105963c843da81491e1260540d544c58a023c2c04e81931e32088478a806d301a071c26285ed085e4cf40738f1105961ed22f6c02b1cee017cc06963b02923c2415682211e2a138c78b824509d23c749b4923e8a03064c78c817d04423c54c0681491e120ab40158e77048a58ec02f80952792489c32e923908fa3c4c1e184c52016477479044c5805639dcc0681491e1210c4117447d807e112cc07419382fa088478a806d301a052478482ad005639dc122963b00be071c26e81931e3e255c07382cb1e16025423e9227279248e432e91f122623c4a23ec19304423c5403684dd038e3c7c4ab80e705a211f20c9cf1f03263c5c79082211e2a13740be980d02923c24156802b1cee0914b1d805f038e1f943c5847d9e220b1e0de81c12fe5064e790817d04423c54c0681491e120ab40158e77048a58ec1638f1108fa29ac2188f1f02a2064c2b281c11e3911f632e814904423c54c068f21058e3c440be8f09055a00ac73b82452c761fac78185651e363c740e08f1f08b2064a197c007038e059c0b2831d1e1d0b1e1108f1509ba05f40158e77301a05247848245038e08f63f28f1e82fb088478a806d301a052478482ad005639dc122963b038e13140be8151269a3c4499e8f0b047a3c64163832f1e4244c4789803f00ee1e8478f91fb0cc248a211ec23d1e3a60340a48f09055a58ec0158e77048a05f40a88f1104423c5403684cd098e3c8478b809f23bd0cbe0e382211e2a01b4262980d02923c24156963b005639dc122817d02a2199c78842c7847a3c74c0681491e120ab4b1d802b1cee09140be81511e22088478a806d2fed08f6c0681491e120ab4b1d802b1cee09140be81511e22088478a806d038e132c26c84d11e323c8478b82d1243105f61108f1500da00ac73b980d02923c241228007038e381c0be8165062215842b28f1b1e3a132c26c84d11e323c8478b8f1f2fea0f2c90c845905963c2c89e91fb0f4228dc8f880371e2658aca93913082fb05f47874221847a0314110423d805639dcc06963b02923c2415682452f6e0cbc78f4221844201a416384cf047a3c5a163d80d02923c24156802b1cee0914b1d8790847b08f478c802b1cee071c90c97e3301a052478482ad005639dc122963b28163c8478f82cb0cc63c2c91487ef23f621543d0841f001228da110d80d02923c24156963b058e3c8426b8220858f60340a48f09055a00ac73b82452c763c7c331844522a23c5c3508f0b245247ec3d0934d00fd08f6c0681491e120ab40158e77048a58ec21f84c92f6e1e5a0a4c23d058e3c2cc06963b005639dc78f825102923f647834149b01a08f41678f211e3e00ac73b825100d658ec00381ef0292485c78991f10f52204c91e414983de60340158e77047a0b1c16780e501ae01ac003814923e23c4c02e803507921ab211ec06b038e08f478c92191e2e140423e8f148a0308f478c806b038e1374280447d847a3c6403581c708fa3c7426f8501afea039a23ec23d1e3201ac78f980d005639dc0e3895701ce1384790865f05624544190c3211e1d08f6035980d05a6071c78f895701ce08f478f980d09e20b4c23e8f150cee1b9223ed80d101e1b5c7904321864206fc7814423887e603a20ed1bb046d0cbe2228796857f01448fc42478206091a11ecf0d2c7608dc0f781f71e0e3c2c1268fd8829f071c274814f0582041454c414f9e3611547038f0d0aca5f34781934d083a1e843e18239046e0c44166814f037a3c420a6c007029a2314781414d8f420afc78887c3037a4f9407480d1029a08f4c0f9346857f03449b88f0701d20c7c3db8fe51e150aee01e80e900f6092c34c422f848a0ab4b1d8007038e48e491d807f0f0a059c9a6831102c908b6b1d84fe82a33c0c0de92a8829b017c3db8ff91e163c1c04a82b5007a481a0a4c1c700d61ea4409895701ce4acc1678f0d1e4258ec128923c80c7042492640079c0e001c78a822f1e0a0484091806309ae135426784c91e423c7478b8f190b5e1a7438a877b2259018e0118029038e052478e815100c63c8427680e7268e001c78a822d1e124c54014802300c63c840a48f1d2d5a3c340a6802b1cee5edc8fa414d80c63c841168f0902923c74011802900565ab473b82451e19018e0a881491e3a0aec78680631e0608b4784814d2fb6001c78a86650bd90aee0038f15045a3c240a48f1d02a2008c014802b241239dcbfd8f1882a308b478480071e2a018c78197db057605441978f210cca1fac78882c305923c3478597ff2ffa48a478c87ef10aa4db4beb8f17224e3c4a0a8c0e5045a3c240a48f1d000e3c540318f03021602fc756963b1e323c3423e82c5057e05447908f0b0f961994b84432f845a3c240318f032fb6042c16882cb1e223c2c0de831325810aee1168f0902923c741178f0500c63c0cbed810b0b5e3c5c04b82bb065e3c841688f11037a4a92197c22f1e0a052478e85af1e2e164c1168f09000e3c54332936e857703940a48f1d00c63c0c08580bf1d5a58ec78c8f0d08fa05443e2885b065d08b60158e77057619740318f0300c208b41608f0d2c765f6c1638f0b012a0b3478881bd244e489400398191e29) (q (ReplayFast.packedGroup 6 0x4bc0998ae8946f2cb40968ca2944703e405b48f78b9a508a479c62f0cae195402e928891e31b149f840c3909a1e8c20d80c300f1093e127864500fa4e441f248c589b61232461c4d12689230645e86f30c9122de1b7826d2cf2527a44ac3712e4d224eb9d92ee90b74c34856483f822a070c0d0483981f220de02980b290270834349952e90231acc3578c44901f365c3598c4690171aac15284e71ffd1fae0198275059641723bdc20d0ef60c3a3f3c48724451c5e2bc87168fcb18f40a8408b809e022a3ebc75d2a891f4e136836f05491f2eb92876e8f7f083417792308f6b4abc02e92348f5332ac5b78beb27de32b23d2d7112e2e44e481047978d86288a3c8c6c91ca11e2e1ee8e948f0b100c778473d8de6447a378c52b263a5cac2a98139026e10acb15873c8d5b095c1a646678d32199c532872b1b9602d4b5c46998cce1ab441b46678d5a1ca437886ed1b9e199c6ea8cb117961a4c1068309103622ac326864b0d321abc6b889811b311dee75b864c8d4708345e5469987b61dec34c46378c6e10ac33d467980b2013c0c446678f161ca43c2872d19fe1cac6ec862d17961c8c53a8a730e4e19ec2148d710d2e199c86c86a31329199e394872b1bb210a46b8842b14ea1cb467f8a730afa199c6d9805d0a5658ac33c478b8e521cac9ec8dd88f0b1ca43958dd90c5a57f2333c57d0cce1dee2958db28ccf15f433346ad8d8a1ca439586c31bb11a8e18d82312c6a4cda34cc3d307b6199e5518db28ccb04b48ab45ed8062412a280c12f025a3272269cb3b2d7d131604f84e526b500260048f651e9609e47ae447d8a1a44fa20fcfeb1f6a05a476e432f83865cca192cfed064a3e040b78e92864b05b40b58e8486432c7c590857916490c4eb1386a685bb0b941dc42c7ab82112c77a42bb80d605f2156c2ed2031098e2959730847b173409990690a9908be3598e2a845b1acc05385cf299508ae1fa93e884531adc53f4221aada327a0fdc8192ad907deaf48de0838f09b43554193806a18f41398151890e1aaa0a7c0b101fa461a0a6c5cd0b9236e20a4c7110e120cd208fc0dd2cb100ae26581c111450046168935e801704540d040098012425c13e904e80130a0c13d9046800f015cb2e4003800605240828f0d055e3c441558f0b05623c841568f09018e00ac73b800730361e82003c149020a3c340038f1500060abc78882ad1e1207ec902400780060abc78882ab1e160ac479082ad1e12600c7b1400380120524074802b1cee000c003934700163c240a887be800f602c786802b1cee0914784980b1e1a000c0158e77000e5fba005c00b1e2a00ac73b84cb099a3c747908677029d002e0a484c9268d001e0f7814901a200ac73b8237000e224c7864007829203440e3810909a63c6479084c90cee3c52001c7a502921a64001802b1cee001c1258245029a3c1c0f78f08800f0524074802b1cee017c0048f031e2206f40039227247648540058f090626064c0088f5a8017000c0158e77001600f478381ef0292003606882348017000c0048f031e2206f40158e7700be0524074800711461e84068934727f60884783400780063c440048f03029203440668007012a025c0068f0b1e2e002c78381f1242e3c4c0a6811f0f4247ec0c993fb1e11064e1898228829b0524068802b1cee091411a8f08823f05240158e7708fa4d1a005c00300123c0c788802b1cee092c0058f09062624b2005c89500073c440a4814d1e12047c0c98f13268e001c04a8f0b03ee025c78b8149019a485c783800b00060c440048f0330163c3411087a10f863d6a110c02b1cee092c0a480e92c4601ea0c9c1490d320524074802b1cee064c3d488131e3e094416e41938056098a08fc0091e0606f40a480e9005639dc02f88a30f420884c058193023e3c32110d3470291064e0048f03037a00ac73b814901d2033406580071c0e602c7868f0f06360c940be8f07007a092cb118fba82fb07bc99b414d8292002478182231e2203a400381c70e8e23cc19e8f0505f6067a004c149020a3c6c0158e771186002478a85651e3a3c6c0158e771e1a0534784814901d208bc436817d1e32132c30a84fe82fb041c0a440099e1a053478482ad005639dc12280090f42212c8fd97eb2f6e08ac00a841e801300ac73b8f0d029a3c24122814901d2001c0e3800902ca059cbf4807e801300ac73b8f0d029a3c24122814901d2033406580071c0e0c443a380091e3a157c78d8443057601ec03f8f07007e0cbc8aa93371e250026156802b1cee09140a484d5268e4c54211878500123db43f7414d800e071c0a688b702c905360a480d11c0e056c0a68f150ac215a47df414d82b6059c786814901d203440158e77029a1e84b7b8f34829b056c0b38f0d029203a4068802b1cee212c78797e727f62a9c7838f1704965bdc0a6865d0842135c7909295107105261108f15098a052427483211e3905261638f11098a05f41108f1500da00ac73b980d02923c2412281c703263c0c0db81bf1e0a3c7404d91df047a3c820c9c1931e3205f41108f1502923c24c06802b1cee159478d8f1d08aa1854117886d04590b1e2628221058e3c52262c1931e3205f41108f1500da60340a48f09055a00ac73b82452c76071c2808f0b013a1314789803f089611f47dd87a9012e204c78b84e301ce) (ReplayFast.packedGroup 6 0x4086b70937b0e8a40828a4d1492bf93d4604e940686bb024c7a841cd839a0d7475c55e98c560834af457038c7618f49af4617a30e185c987538fa71e1d2ab7bc7251cb95bc61b68362add329ac3545483a9064522b72c57d0af2307a006c00d01115b3ea7d96bf96f25ae6104820d17e95abe38486a6a9831734a604de79b8e15ec6f35683a2c641c2913c0950556489ab2dd24d06154bce5c08b870af22dfa95cd2f325722a9ab2cc5d90a2658ee37384bf01f63d22a17d42f2a6a246ab1ac26d14fd52de2e583dd296e1e2a7a4c4bf1e9212eab11d6231b461acc62956238d621abc61952478d621abc92356098402441a8f1d5f90c56478aafdc4e71fb957e6343862b2e1957a6344864cabcf1cbc2f091a0a32b15ec8ca55e58eb61d7463a451b878658e21a7c82b110e0d3c37e851aabbf073c0d14fd990621f7c7ec485b8eba216aae6c4712e21552e09692612b9a1614aa555d9824e4c729f1c52b27c526264c4910aab831cb49e8460d8e7e0f0c306842ea7c7154cb9595c12e41487e9f188d693031b0c4c0520da762487c9064e8f8e323a3aae0c3c32ca556ee295931d2e564d7c1e18552ab6f15e477c55a581fe4b529b3d36703460734980558fac5600d431e8a34aaab1cac346874ca7cb03bc9f2554386e6240aa97c12d1609549e2f093feaa23139c24655098bfa5ee2a80c2330d9e57f2a17d42f0ca9535e84497c1025a329aa65c13f24e204eaa5ac0310042050aa56d3f1061d4e8600c802300ce4e82a4bc2572e2d524e33393d0a907594c9e954398ed64f6431683f32c1a439a9b6c19102664db2a17d2cb042a196aa11d5352b6d502e0c895bb24c14ffe0c885c314e947fe06b962b23fd332e62e813319954fc663e81331a6d4e860a18188a3ff1d1c8ff97bc964f03ac9d045018a022c9c0998ae2a7cb124c2638778a7c721cc77c5069a0d23be21a4c349025e04b46525229a4524c8a9f0c5c91a494f7e2e48d42a7935cd45cc53af8b9236ea9d1c7111e6915b6299856ca73f34842bc8d24a7331c4417f95b69b1316046c45391ac4e0cf29bbd349197d4dce6cf91f51b214dbe8fa8bbca6db5abc7ec456d8ada16c23ccc5df028e1e628e2c5330c0a471439f90630add037e06f9486857326dc69942b585720ad4835536b81ba4a322b6c533258a418c2b653698e1a15c29a4d4d71b8148a641d948685e71b1417947c9adda0d3483887c9245118363069348a33f0de48cf4a7394e616da9b3c12103494d8e1bc88d0a6bf04dc09c8034a0bb1abc82e5015820e40522ccc5bf0b314d6e21e9792a69b1c94a4b534789065d9a9a2c36f2e314cde3499746953703f454d5315899a576291ec75924791a0634089de9e73173479c530d848a4d9a979c4cf275d4b3e24881e883f313240fc46998c261a6231bc7430c6d46a614a91a8a583176caf352b381d65bc2955c2e51d7d42a601c90a8a5531d0cb044f9f82d63e7a762c06b1d894a9639f9762a52b0244b7452718a565c7a929c0fd2ed116563ae85948dff1c7437f51cd89da4732926c71d2959128e35784a2a47f1734a5a4a598b9a296291ec71f2bbd1b2e35893fe8d031a04365523b86e2596a902c5bf2731480e17e9554a3eb1734a6451f18d22524a8f0d3df1d79477607c920ea37f1c6438f8caea37711747e651ab81f202ca873c05923553bce09d813f00b62a2a774c70b273d0b1e16395c1088610ec21a8eea858f0b1c774844f088e3bca774d0e708aa3ba2163c2c721d145ee9d190c6859b0b3411d516b8786480a8a8c5c707ba15e4b9c514d8b0e510c8dc41d383a63e824b6c73312d9450e38c9362a23f0ba4041511b85ca3bd4b2d510582720ff42ab50f5a6f60d8a84bc6fb062941762e59508a09f10a43a1852b0ad5412e38c942ea08f15f4ad250298c56144280ac4e100213fe6395874c9ebb3d745514fed8e361a1c31586af22b25c327f5c18b290d3f9620089948c0318040f186d0858f0b1c87a4eb3aa3a3aca16ec37105b926ae09989aa9fb304cc2e681ac9f7f10242078057229525164a28a4c9f7b53ec458494587a652bc46b894511a93ece17d81210ff53e963a185709f0f38040b24f818c165f6236dc0e70c121b6cbec428d814e173c88d828c9edb1c6c38e8d649ecb1acc9b14f6387ee195249fc93f0dcd3d8692291b29ebb563c3134f5b8ae2044cafc4f4b85de0c3279ac33706720b3420e4f2992862f92547c62b0f151e0e38e92f287932a3c3c141d38a564c742a9805b081a00c41e483c30ad615c40e9817902ca3ecc51a4f21870e0bec9804f1f8e5a3c7638c92709e370e3454795789e330de460a4f1782b6472c33c962b2d051ab67e186a706e61ab278ac75d05ea2332789c6051e2314cc9874f0fac3646fcb134f0d899213f2784c71f11961d9c455881f1e113c2e358820f114e205c784c9a10c953c1e0a8870f2db13c1639496ce9e074e3c9724ef584324a2c10e4ead87021aaa749c5c72a8539de19f91b69ca31c4417f82fd2b6d38ae17795fa9c0f14b4243973d0ab1353e39194392cd913ce2c184f30bc654420a7c62f02a2196c4e28055052a053a59dd6ab237a1b42596c3f70cb52a66342872b24612a3e1dc96ad0f0129d68d888f91056221caf2834e94e7067c0d281cf0b6129965328bb126ee29941eb8ba294cb44149bb4a37946e)))) (q (q (ReplayFast.packedGroup 6 0x3ba21d1c74700da01ac034934b0ae2473c38995b281bb033448981e101ba033405a8a150b8a5a04a53899681bb4dac0f08913019b475408f8a1b23aa0e8c066833f01ba47042dd80b5251a11a44dd899d1316268c2bc910911ae237c43988a11dce0f4c0368067258d11a68ea91c1016a11a452d8a6d0fc6207443c88a10266296c29285bb00da019c2a5934b07a6177c23384f10c351f8e06683a3067e11a44f289b714b511a606683a3067e475405a87e3122e11a448691f51491245e8fa89ce88d301b4033872d22121d342bc869314a211a4518490da3aa470408f85bb016a52dc48691f513e5243646b888727aa037403680690ae2148cb5d47e3a382475424785dc87470e8c8ea80dd121a247c94689170fc65b5a1d1c0cd23aa037405a8167068a4a3406d83a3141226444ce9195134528268ea80dd02ce03341a283a301b64a348e085bb016a28244f98a5b0b0e2aac1778e8d2aee1cac5308a5707263bfa504c57b026252fc504906914d90e8e8ea8a1b239e3e6a06dc06b00d20bec1c3833c819b475406d80cd0746475406e91c10b7602d494693a1121a245ca64891ea38347048ea936aa38347548e092dd274a4e8603493a0a96f036c0118a1b03421cfc036806922fa1c4c2b851fd875a0cf27cdc06d00d252ea012c019004a085c1b88019004a47f43b74f8d8b0204bca5b4e839f363a0c1208f8cab670e4c19e557f8ba21dba989c5d3262554561b995e6a8e7132420d545b8b261232a18c75b2d79501e17695c0a7330bb43ad9156a6b718ac3bd52c7a58e119a05fc0bf00f14a9e7f192b2a3ab14648b951518d5e45428b9c06d00ce11b2890c5190dc5443631595b2a207175c31350fd8b86409287dd3bb0e1e4c3a879c27306d1439638a83612df53c6e1b6838d2afe3c6a77bcef721ca37a434a8d80a1cb1a3c3448d7c9def2e9c5eb868717b53a5e74b935b1ded438617a82ef18cd429e28285171d694286926830b0dee1bf4a2d50338e4a58342a790e6a04f1cfc3068570a04318cc0f78656a0270e848de4b3b96765aac7e14ffb892623927fac371054d3dd60268088940b28147ba4ee59dca43127edc191254d3f3e04d94309f931da43134f5f9f923dbc07a8f5e9f9303b407790a69f83374c2f08dde9efb138c81e4953814e000a06bd3d9081d0036033804f03de5ecc06b8089001a032c068937112a619cc7be83c32d353ebe21b978e9e5743c487c84332201254e02780d7011203449b886c3009e035c04480d126e207bc795800c801f5e8c00789528b5716ac27283cc9f570dbc1b14f898e8e15c49e9871301ed1ece38d871d1b7d05f6263849309f61ecc05441538bae156a07bd5bd2d35035e07b81ef02fa3e247be81ef009e019c9da823702a6087406b92cb2dc53e2607b81ef1f1211849e996e29f1303dc0f784652cfa1b947be93788a774d7c2ab43e58a8a01241f245398a7614e27c1c98f0a6a51ca29cc53900693df6027821d0c5a5b8a33ac5730a6618420bec04f23f203449b880f703de05f433896e282fb05f4b6f804f23f20344795937082fb013c8fc80d126e203dc0f786732dc503de33a804f23f203449b881ef1f06013c33a91f901a24dc407b806703de255cb6f8f7d0e8a5eccb0b817c9f0718b410e4f7d85fe5f3233ad12f03de19d47fa96270dc919d602781ef00ce03dc4ab867508be3cacbdb891b0ce25eccb0b4f2b83de45cc10e467588be19d40f780671e5519d607b895708be07bc02780671efa08d49da82cf0cea4b627bec21d02a6246a795d10d1f4903de02781ef043a3df420c80f71f12026c04c8fab1f063f6c0d38f2a9f57013c06591f9059e056c9fd4f899efa0b3c9fd81ef009e5ecc033891b2c4e19c4b0b4f7d809e5ecc0f780671efa5e4c11b80d7043a194cb0f4f7d83de4ed422f804f043a19d632990128247133427f40f78832117c897843103de03dcb7091d3046a5b7c8ea93b5059e059c09192cd2199048e32e80610cea13247be8421244a3e247d58faf02463f027c4d765259a42ea33acfcf21ca440cbb284d7204d03de20c845f225e10c402797b303de019c18880f71f9e440487b816b2ae608743e683f710aa2a9c87e809f2cba4e6433a40f783de013c07b82a1a6f6589c53f821c824703d415040f78862197407b81231efb1f3442a951482475e4c33883110832013cbd981ef00ce3de49aa8167043a55cc0918f8881ef5e4c33882330cba0c4420c845f0862013cbd981ef00ce43e47e480ff259a05ac10e83ed07ee3fec09190331efa06dc89087cd10de215487984c701ed3df604f84e7091a4e64a0340f7821a43e40b5806721e6428487d84ed01ee0724927902101de3df207bc0f72ef23df2850c16b2141048e1f6809b1236048cb214ffb87da05ac3a28147013a1a849cc891b2c8643cc19b8123098e477c8198ffb21f642862cb861523c14086a8a90a121c243cc26397848ceb408433a8a7eaf9b246c10e5793af265edabdfc04f04395ede02792d8af2745cc22f8994aee7072431355f58a3257d2bb3d1b32f5a1962bb1c4b9241d4af60e384e725795d1e02a821cae77147c37157398eb21d746a8573183da0acc12f571f8c7a09ac3534f9582da3e52b8cc36f2e1b09b415157098e3e173409994daa80f01ac01a8237046a14ec941467589ce589c7ee853b0ce9) (q (ReplayFast.packedGroup 6 0x2a62504c73f14114a862e48f1c928b18ac3958944a53b0f4c0939324928b1c644a25297832235b2946c3712ded29a63468d7a845329a42cf411f823e08a21e4c741067e0f2292ec20d174d493e0968e8e9de75c547794d558b86173c6aa524d8b923352921c5c91a31488e2e18d16a433173c2e48d56a42f081c1048c86a4132da41078b52a3ff331c60494e918e1322692b8c88a3fb078c36851ef871a240a2fac2e90be940ce89b949896770ba42ffd2a5167517d650a86d10bfd02d62fa80b4803300648194f5180323d427e7c0191f9d3e2600c8f889e37006478d40f7803203da29dc0190a753e0e00c8f82a3d30064b8151df803256ea8eac0192b1d439e00c90e6a39f00649af51c1803250e28cac019285d462e00c91fea2e70064a114f1780323c5a80ac0192029180600c8600879300641e4493f803224fa756c0191d591bc600c86f09ca3006472844c580321312848c0192121353e00c8d4e8f2300643c84b3b80322cea853c0192431001e00c8006a0d3006490b40638032018a008c019002140fe00c97bc9f4f00649694fa38032590a7cdc0192de93e0600c92ca9d6b006475a4f7b80325d4a793c0192e593c5600c96fc9dff0064b874e958032561a746c0192d65389e00c903e8da300643684e1b80325ab270bc0192541384e00c965c9be30064b364c19803247ba281c0190a052aae00c962a94fb0064abe4a7b80325602536c0192ad5298600c930494b7006496f491b8032246a4f6c01913d9295e00c92b694a300649ae4a4980324cf2520c01926c10b9e00c82e6947b00649274a3180324972515c0192411289e00c91de943700649704a1980324b2250ac0192315039e00c80e6806b006401a4531803214c2504c6c504da08a43bf46db8d621b6a4f9c133025e2b7236dc20f2e110e8e00c86c51f52121c3f383a313d63e0413382e7232e1b6a4f5c6c5090e1f9c9dd81ff0e120b2494843a38032039406980e3074527963588c18939f5adc64246efa7161bbcaa246058c0a27da4e3c693171526ee2e583dd22a21bb437788ad1d29268e82e94288b5716042d5499d841a18ac17694f928b1265e75b93ee932358fc68e491780323e1417286c513161b8c8b785170a0a12a4b5589170d49262e00c8fa90d8a1c0438182e525221dfc521945f0dc60754164929c92f7095ca2046838c6a1a0a4acc4712e2524ee12b86a6926b3c543208ee6823f0b240ff811f1ef508a6911822914851c2e36291250e161b7a495c0191f524a9459d82e9224924a634986851749247e00c86c50dbe44947d497d90d4a47a448bc70925211c2e00c87411faa47a43bf45aba0ba517208fc70b079a16ac92140b993c62c5a035c759023e01ac05c87230eb635c45178469122e14e62e98a4a88d3006431784870d5609cc2348539080a48d2234c019090e18bc35582732db20d9c2348359080a0fc4b7a4917823e1d643ad8d710a66047c3ac875b1ae2245c6af80b90c5e1c8c03589290b5242ac0e38271184e241c87280a70e721d643ad811f1ae2174448f4929817218bc4b5811f0eb21d6c6b889170ba21db46af8d6b017218bc391806b038e309c053890712520d94646830302665d9c00149298eb23e8c39c891fab2e385a48bc06b29a602e63ac811f00d61d6c6b880b90fc7174c251c725149502e608f87590eb635c42998759023e1d6c6b880b91ad635fc517806b261e5b640ce8367268a11a45d48219191a5eb4b5c81331c3511a600c96d903364c3c24385d52e26461c28b90a70f2209c4354436780325b640ce930f090e0d7c75686a923be145c0558e7a8173047c3ac8d6b1afe102423484a3023e1d646af83dd0eb635c4035876d06ce16a405c876184da54f40e34367823e1d643b6806b0ec21bdc3af8367191a09b40998c27249a24a2251c11f0eb235ac6af83dd094502e661380a71c2602e402987e31c4d128e0358df1149511a608f87590eb635c4299811f0eb21d6c6b884a30ba2232423444a3823e1d646b58d7f1abe0f743ad8d7100d61d84379891706de0d5c6138c8d0b6e029c10784710945245e204811f0eb235ac6bf8d5f07ba37c43b744698812047c3ac8d6b1afe357c1ee8df100d63614acb84691b0618d4b8b87432945244e2038f270ab1241e05c882700aa196a454cfbf230d1f8e0998c8c8f9735a45208d7c881b006429c93cd0069064e00c840d2db206740c944698ebe1bcc51e868514f90ec638a838180320e021d1c4890db508a631d951a823f1cfc94b806a81bb175452540db84ae08a205ad5790e020db4a58819d03361f2a035d7970eba1d6c1798d1680d3174caec406787de25ea012c2312bdd0066464801880470ef41f04019804a01ac00c895909e2008c8ea8934804702d408f8a7b26d624ac49d872d0af217149ea91848033009403480670046006406d890702760c9206dc46906890336454943080d745cc035406d8e264da2035c935004b033451380dd019a009450a85812dae265a012c0dd0762033403689c7004a02d42c3872d055a265a012c5d700da03740b3806b00ce0d14012978280db033406e80db00da01a4295968e81b70ec450a85810e8e036c4f583a30fc63e9c51589970e5224360988e8c8fc716041d88373072628ac394943d0bbe3e6c50c874f132d11a63a3806d00d601a42b8871323fa) (ReplayFast.packedGroup 6 0x58c8444ec59d8a066c3d2540b8e8a5c5c361947f13fa398a844c50912ae4d4c50a8f2ea08714cc303960e873331540538da483ef0e640fb908920854ffe06780d30c214f3607e962ca2370dc488d53a78e8a1e929d2c6c313f94e8636186dea71b0e441c79352a6d72b0c3498b44a6d31c942968714a6c30ff4237804d0aad4d4e284851d01cd4cf62d887690e290e665e186931b810cd619a83390732487296fc51924ba57da52dd71d14b54a5e2ed92970aaa154c1f791cea52f176c2978531239e100c2ad528d853e5d1c1514fbf8a16039a7d2c70f0aba19ea338c5131f7e5c4a195c6770ce23e940b1832b1466492a92ec1052487147c37351ff92ae47fa911c5810afa2b728ffc513238f24fca3e51498e5216f42f09184a21f1c3c2b09592a167439c2ac4e958a5a3a52833cb39121a34fa7d8c3eb00693e2617d838728d653327bbc75d13993d760b08f88851b1acc1464f298b86502a759c2312b250f261c983c89d2b1c947594d758b8e17146c54d678af22ef26b1c759238d355e1c880e69aab2aac07b4d5388525caa663c36f2d8d307629a9090827b045409e49cf8b9a27324e3cf012d0e419c88790b2932317342e78d52912f0bb4ab8485f98323a523ffd5cb1841037e495806b000a36146be8cdb1a3a1c6c06f8d770b921ffc1a78d6f112a4d7c61286b111cd0d3e1bc96a90bc206441a788f88fff00144958d851afa336c68e80df1aee35a4645837905ea1ffc6b7892b1b0a0de46b485330b9226dc42f881522223ec446840df9a3a24ac6c28d7d01be225c9148d6e912f170c0c888db10621f763ef9323024e06b206fcd690fba35bc64589b7102a20a406f47dd85ea1c6c398806b0322149446d882d106222fc445862b0fba496a42fcd7d00d63574357925d06ed1ffe38d873100d65aa42f0852511f24e34443862b28aa1f76ae68d808f9316fc292900124c111ee29996d8800b1c640358cc70fba00143e4847b0ffe217c44b889526be0d5440a81271286264447385c92f2926463588be4912f4da41bc871900d6549c9ae86af0d62355c9468c1e90bf0de46b995271ada321c9af8355102a52923ffc06b1a363464921858715fa31c4aae8c09112a0b941b88d170ffe0dcc1dc8b8b03065cd49e186af1a251ffe2f082ed0e5a1c64b549361276623e432193a688f7331c3ee8005032a11ec42f87ff24520c5c6aa8513127d1ffe38c806b0ffe22549af8355102a239c09386b11e511ffe3ff8379062e177cbd293b28fff0de43ff485f86f248a46b687ffa7fe177c18b447b9a3611ec914922288f7175c392847b11ae271c934447b80d611ea3e4d2e511ae235441587c906f25bb49af8191183a4a5a3e4d2e511be228446b806b1a361f2468c9243139a302444a84a11a2d1f263e4889523fd1f262eb92e511ae1c94035922308f727348b78c08862f175c2958f5d264500163ee8cc7000a11ec3e4975f03da0bd41bc872d0e321ffc6b195271ac2225c41188d711f20c5c18a94af11a21ddc0a3822310be359a3ffc2f506f21cb42bc87ff1046235c47c8317062a52bc4688777028e088c6ba885f8bbe45223ffc817139d1f2623d87ff0f924b7c2e785cd263e354a3e4c2f506f21cb438c87c910be35842e888971046235c47c8315295e23443bb82231ace177c35b93530ad9225e415902511b65c6c357818b04ae3c1c6a9485f86f21c6403593ff26ba177c357947d1aa51f2638c806b0b021f2440b902510be26dc357933c8f930bd41bc872d0e32208c46b88f9062e0c5493494af11a21ddc34985df0d6e1f24a3e89fd1066491c3b3485f9056236c0c881e116251ffe6b293a111b620b48c693a488f734544c8858103c22bf2002c7dd198e1cb497288d711aa20ac410936b06f20bd493391131eee0c542ef88db2e36051c0c58191112e4f3400281ed8b9a17246b1400583da095c111814709b2177c396806b0fae27343579731056e1ffc32e885f08f600145358572a79b20acb8d825711b61adc94b85332e2e5abcb748574912f4b9446b882b2e36236c0c8818b05ea2354410872d06f20c54933911309b23ddc0df85df0c264f3444b85d12589225e03592df139a5cc42f588970ffd4f3640b8d65274b26dc643536b998e1f7497288d7102e34544db8c708fbb331c396892b00d635fc9b587dd1af217249e687250d5e1ac46af8c27270f176c8b747dd9256347c99193872452049c6b885c3035a1f748c693a4a6d724ac3968d6b26d6565c8cd942311ad24d62928934a6d724ac6b58d7f26d616040f08b1ca6d735ac396942311ae4dac3a554298be25f0aa11c817136e32329eac7430f494f369b58f1ca74b250c64653a18316521c94b538783160644a438d70983b0de497288d71056320c78194e9210e08049828c1ca6d71a4c5d45369973e4cdc641530584ae4aaa663c92b19ba335c9828cc6921b1604486535f86f2444441488d10bbe4d7cb7653618bc24e1a9afc18b147d4d760c885c325c14d2eb7095fca67b504c98f8c7ea60b317c99b8b7aa5c3239c41488daa2931adc8a452df8b9a170c6b046d98dae1b6407350058dae401427191ea9f4f4a441ca83970d8a1c942ed9197074e3e9a96ed46906794b4e38d8960823f1b1408f9290a32f0ba48cb52cbab96335a964c36d13714b1e515893e920324041a652b785da))) (q (q (ReplayFast.packedGroup 6 0x2986388930083ef502c8ca4025804a07dc33bc519223e50d40f0936a83ef19dca4c81f7004a2984a1c945c8cef00940fb867714c21b9c2eb94838e464342a1ad28512ae42ce0ed80e68cef009428981f709e229842eb94390cee1d64a1a83d30cb6491485954358e3250d4a4184a52c922d4aa41cb9b28d71a346ad50b3ad261c8c4ab86550e1e1c24859545dad26175c295932324e24f8ca28ce01027550e6285851f12ae18b4a8080e7206714aca844a61804a29840fb872306e240caa1ac7190d2e1a2c5af84a51765487628f850b243929860fb802523fe2984019943494c307dc01291ff14c150d601082172d2129863178a60a8171c8c3179616a71b07543084313a6f60c4a87ac9570543246c7c08654804b43d401282a126d7142406984272bed4c9e11b96272aad0a863a3932703ee00944ab8e51255e0a84a4c91952a6a12cc9c6816106790a860fb8025264e4abc88f874712ae472c1508163142a5e64073433789a61a3419b936b0b0e2ada19bc5792bd50a864ab8e5105420cdc9c683ab0dcd4dae6db868d17754cf63ae8d36a1eb07dc9938025067e255c72890f482af0cfc1c8815706654c9e0fb8025274a26541ff93d90e8a085c810821e9c031d1cb4f4a618caa454c32b42bba9860a8a012c2bb004a380453052a9955628d2530c1f714c2405431786572b8a28d2530c02505762984700c3b722da1fb43734a61857640547008dad2b864abc0fb42a192ae298432a805d15560a8419e4a618e222982700d23503ed009601281f7067e405419f90f50e224c9a6aac08b2d4e196a150d02105412986319833d0967589c9bc86e0857712cc0fb8025057629846aa81631c0247361db86e69c03145c0f24d558e8e1c8c4ab910f0caa0fc42028aab239a3552530c957071e0e441d592a8857707dc3a3872312ae405499e816302c22984ae29235057638041c7867b075e1b9a530c9570cb60fc4530533d8e8e443c19b9327ab8a195a80ac9570c6f27f4a4c901505b90cde19c8637066d4aa633d86e6a5075a4c200932b0caa18cc8e744b383ee009425951cda0420cf2887c631290543d6b2b9021236d415616096fe8cf7145c28280e68cef59bc82a44b3896610141f8833f02b6255c555903f236e18de810965489670cfc32d865503ea1c44b2b4025804a07da195d49906e212cc97d4025932a4f6402e862d0e46255c012832b2d2614ac7d1432b8e8a1c8c2059327255218dc215832b0ad500964ab899527b201741f88aab0e4618b46f887450cf64a0cb0b80f7057600948e6910f0d9e0ce4ba6867701ce0eac87a52df9646029c569400d801a11aa8f8c9570e1543d628b86e68faf1ac43eb506784ae08b2797cb390af22caa4edc6af13b53b1617d90f52b412efe5e3868d1ba129a62bc90672db527de34286932bae15e45df495da6f64dc414f41f783ee3a84762892926f625744fb94cf14d213ac96f4a699d8a27dc494851903b63cba4fbc9f714d207dc75094cd1d8a24a416590190d3e0bec79784ed09ce13aca288747034214cc99e501989c214747e74a698dbe07dc7508ec526f624a428e895d03ca27de76281f7070e3a849bd82fb299a072c836495d85f60e1cad046018b9e362a0fbc1f71d8a255c49485190c0224fc881460183ee3b140f0895714d2257430089f692bb24a428c949923fe3c3c4ae91f126d640642c08dbd20cf1a345de50198b9e1ca43ac92e52a8a235c35988171876304cb5b8bee92bb1a143499439177e2afc2c0895c9e1f4064a05495d8d0a1a4c5ba8abf1766173ca1a41f783ee3b144948f0f14d214ac362895d2932225428e912d2f7207924aecec51252469c2958f0f14d21adc4ab895d281647c46ee85871da6419c2ef97b90dce1b1c50a4ddd9bba2f328f8cabd0d1a2d02833cec51252147429586b712ae3b4c2ef97b90f21257634286932bae4064a1c91f112ba2afa0fbca690d8a07da711d63d178d07de7628e2320ce526478789292f8e07da711d06712ae1b9c17485ff1d8a29a4a4c82191e1e401435b8719027e5174744940b03ee38847c78e2325ca3b4c50288d70b9217843ed88bb0366434414385d51889419e7628f0f1252255c278850f0a3a17fc80294c528ba502c39492e511be228430e8cb320ce36d2a2ec6850d26575c5df91f516e907de0fb9459a48e4dac359943d97de30eca17d1f518953c3e5348957285e3c3c1c8938d1e5e13ac276947a9e1f29a47628f0ea8731a1434986b116bd3c3e19f8f0ea85f3b144944a6994d23b144ab8929271a1b7aa11c5cb1b69502e5ec868d1bd54dae6d0868d176129a653486dea3e31a1434990898b9e2eca80cc6850d262f726eec68d1bb929a676289290a12255ca118ec513fa0384534874702c60cf438987070e225bec35341f7a98a40140fb94170eba1bac37b936b203231f20fbd4c5200a505c0fb500589a61a3434297cf157929a611b937b0c7a1a9a494d1f1125247c45348ba283ff07fc3544f2f92ae224e50a86e68d9b14b42e988928cf71b34216867a9d8b3b149d085050a2e3cbc0e4867782c60e443a297b92a0e15ccb4b833d0cee0edc3704f2f92ae285479780e69d8b1d149d0940b299a3a84802851f0a163b14a3f5005a8164e843a290892b7e255c80286c32847285437050899d4253341c382fb0e8a142428e8ec5067a) (ReplayFast.packedGroup 6 0x1b0c31a95a6985b1abc3588c2cae271acca18570f84ae062c78356f59b4a1acc62a55b58eb21d6c6ed553f9dce36564088d94a8570e049b4538b8bbe1adc87d50f78e1e4eea277c48109dd43be53587ad0d4943b60178a72a1d729acb7a86e9806643aa2a0c8cb0dd24e2c45585408fd718ec3f5964ea1d718ecb1950e9aebe5d64a154faf8eb256d2795c7590eb636ca6c5cd8b2a7e43dc877843b21d5362e7d78f2a9853362c35786b1185127964f28d590d6630827d7cfaf21da10f487450f7888e10d487b543fa87e0a7a7a3d70f2e2636fa6c5cc3b0d66362a4bac5cd0b8636c24b7c9751e8e25bab8ac5bb0edd5c4e1eb83db1b455c3e1ec83db1b1d5c0e35897d2adff18aca4d56fdaeb61e4486356fb8b8617246c9549b8e36526ab7ac42f201629ac07281feac6758cc352509f8062174c2458a7286cb597c84f8364ad131d6c3ae8d3aa5834b042ea966b006940ae0df902aac9f121435555ff8b022cfa9e5cb471b8615ec6f14de79bce2d2a847c489211d4df6ac2874ca5ff158419c48cf8f5a233a8e8d1d10add3bbeb8b8a6a9dd70f0c8b342d7919e0b5c224ceef0892116422684531dd540c6b2792ff279640c29a5c635183b253460e80349dfb29ac8059318826b043409a8ebc9d0318d49a6423f9cfe08fc7404eef88923bbc22784471df93bbe777845521dd48ceaff8c3f0afe2b528e8c0e321294406018840e9df707249254eed9dda2b042c18aba9ddb16242c28bd088933bb477d844908963c0277dcefb08a244028bdc6c326965c5a341c6c30d0543c63198658a19f173c4e6443f887e3aea85ed1d126f20ee27b7c5d722dd05b683f816d1fc13b7e85e8ede8cc31b047dd80eb1edd197e32f86610cc6433a32fd0790cbe421285fc6df217e1a9221fd079087e41f2863c6a70d52027c1c04eeda1e243b422b8eeca183016c20746379f0a18da85fc4a92d11216e38e885aa0634bfc8184edda18e430276bd17b1dae42fc76e50d782060232860cee121ae10fc8664edf9dbe430276bd37d08663b5a86dc0e52465432686790850cc6436a76fcedf08724322324c71d119622ac1ed86490df24e2aa14c74702b650a2b66cf812551170656f85c115c557d62e18db28ab7175c2ad8aa32d9a1574afa566f8b9e59bab76c5cf0b8630aab74c5cf0b86348ab72c5cf1a4d5b8e2e18cb0adbf17342e18c9cad8f173465356bd8b9a170c6d756bb92563232b59c6af2095460e2c195992306442ab57c13702723e02a81d50319e15ab63a688c191ae236445388c0926b21cc49a53eb84024faa78fc75d1e3d5aae79d82a6ad3f1be42a5569b8af259c2b4bc0f300f15a46570857915c95a3e10694dcaacb18b49a653eda7da559437155578b9249ba887c92b1ad53e96316910e92ef1c7c4bb4ef78e863e92002c749000926ee2bc89ba925324a477b412381ea048a39ec6eb0e794d1e0f7968ea06740ccaab513f8a2644fa3b0c36f0ec14b062ea93469ef7034c7bd4d7f925635fa3d9c7190f65481e29792c08de31c94378480b90161a9a460c71b1181385e02f92068f7f5dd470b41d38e72074a127c03d049d1c5e34987be845f173c11745c58b8a1c5a81bc2d1206d1cf63af873c855b1cb41564e078baa381ab47c01f2f693e6ebc58f9aac631754b9e54f98e3e53e2858c10721610dde3ae8376ac4b58c4b124f7b81b23dea78ac9671e295a1e0e18a3cad0304b457b566f8b863242b18d6312dca160c61c566d9eb2597602d8410a38f144c4c191c6966315f42c48b30a1234e5c848565b8b9e3692ad7c21f2b5e56c2973c29925cd54062e79500ac93207cab64af596e215e45b64af395ea15e42c38af2ac87049c9894c6398ce15e463154f58b9a53d2b1bc5cd0b9e323ab15c5cf1761589e2e78ce4ac3f173c59150a387f6196a307c60f2145583e65985791941543e396872b1a0d508e0cd91bd0b6a1c4c83951bd833616da7e1c37105751b468de86d11f85351ea878d8b0b8236ba300c5cd0c0131ae3968c6a95eb2bd42c08cee972b351c5c986851729351e349868d1a8d35d66ba94231b3557be6e08581168957ae6e28581169153de28c910312ae24fa797cdc50af237926eed4f7194529a6be78f2e93ef27dc3a48a692bae37729a7d417269d3416682857919ed57362e485cf19c557162e685c919dd570e2e785c9175d4ef636793bcab831be4327485f86da217aaddc5cd0b9e337aa1cc5cd2871087e3a1821eab6717242e68db4ab2717342e48bbaab1f0bb409983dd2cb5561e2f88316ab030554887557d8b9a04cc9bf5545aa8a58b2366c6cd06a955de0c89440aae30b4c958556b9d9e3a2aaabc5fd062d551607e82a2a18f58dc76e8445218d4f369e686e6aa7b03f4a615527a39e4c72a84c5cf0b86338275cc52b0ba616c42db93690c0e3ae2a80c5c31b2953a63948776a9a704fc00154c997124ea45bc54bf8dea151a848c53321210aee15d829e9eaf1cb417681310b023d5aa5dc2ed2e7d52de7458d0a965716242be8b2aa9630ee49b5c1d7142941069bd936a801b003482054a7815a12faa52c5cd0b92327a8f8d013254a0e7c88f80e69c0314dc7004025a3e20092369c33f2cad0e7e1cf86d31fa9528e2008654a8bb04c42c09490a873173c5d550f5806643d2a1ac65301ed43d6018802121e94dae11b82c1053d)) (q (ReplayFast.packedGroup 6 0x415c7db88d71d1228dc56788a70c8e083c9f797f896fb390472682411c092996a8497d2938f1b9c50a809b01465dd481b975a924b1804a1c975d2cdd24161b68a1518320ee2452c749255e08e445248c18136027c2da48a583c20d140f093f70fe304fc49490591f72430c7448acf04122992269cd75124908e646083d3255e30c411c8d8709a63c3c4fb8b7c89a756144e39351185a29a49e784d284734abc61888c10472102428c86770e920d141e99585255e24146cd8ca30fe2412c5268d8c8fe34abcac28749068a24146cd840907a657ac9e788af103e1fc4a7d94dd114a33aa3f8cc6f16f21fc464d4ca38c02328a6cdcc290b0233cebea97032fa108e69a38238986323041e99585255e30c40f08d8713ee4d446168925279e19446ee820d041e2d7a492d5030e9a235c40b960f124a55b48258bd8924b24946254c2d98521d342bc88d7140a30b440b950329ba32ca651d04b1a1637546e097f1197d30c646083d3255e07846c389c71e1e2df697288d7102e21cc6518c310d0a1a4c5be8b5f29be2dd2651cc29248e54fa4e3cd8710c756143a588d7114e205c43989c718624f3c4318cf31946537c61e4c319e564d3a4e3c74b11ae21cc6148ee71b2a1ac4bcb4905904e4abc482961107a61d2c46b88a71f6e415c7b88e89146e2b3c14393ce91834abc20493f707a6271c6cd840927ee5614a6288c11e1e5164a0b48c1a98a1d2c20483d3118257fc6188c34938f4abc20483d327ee271c6cdd58513ee4d446cd49c7a55e10249fb94c5138e3c3c3ac945924e5366ea6290f91852605c2bc8c2d1b3543e687c857920965f3287cca050ca2412c6f049c786da39d4b8a95850e964abc20493f70b2610c41e992dd3032271c208848b078643fc95c90f8938f007c02889c6b033575c5d591f516d54b76c0b88c191ae1c6496e904b11823702c0bc6af18521acc62591f517dd4fde28c85d127ed60560b08f3482fb03bc0be58138d6e272ac07c9670cb6502cb66453b8a5614eabfdc5d727c65feac06c49b036557ee31786ab2bf629fa96ec87325b9602e69b8ca7290a36cac04c54d1dce1402c03c74125214e8e38793a2b0073a84a66937b30052cfe2c18589167d5b3620383f32d993c8619f8f20b00751a41994c1d875e586a4fdc13113f515d660e80350e2610ac2ba57ffa7c6174cbfec52b0e8e056cae454518a564c74b8e9450aff74c8c938852b28a317b4a284fdb9fb62f2a28dc7231be10f1e1e3851aafbb04b457f55ffa8721d44bee88d710e657fabfcd04b16f141b61c394cd28d241b2bfbc2f506a55fd612b8a7ea83704cc4fdc9fb28361d2abf9d1dd24755fc62929001826640044db51af8e5a46bcab657ef88e24c62bf6c6c514fd5fae9c0956cafd3160c5f657e79eca2daabf2c37125f547f60ed91fcafc71b8cbb997e183c61e42beed04b24de5bb63ae8b98ace70dcc843505b9926160c63f4f2b8dea151c7954acd959a04b45f3480b86de09b44054b27a0b62c9a0efd67300ae1f4a0ecc1d903be1e42b74c207294157fe3b295bb0a8e1bf4abe8b6b0d662d32addcb570d662eaaa5fc4e11e914b76a5f88baa23b173ca684f8d8af257fa79fd2dd203509be137885e96632cc46b5858116392bee2be8ee6914b33dc2d58afa8fe318ac3f88ad71f1a31023f8c2270c56082405388a50fe23cfc20a806f104e119a4d1c9a30e964474be64bfb8d5e1ac45fd55098d5e1ac45aa53b38bc24532618d7df24d2235c41588a70e521d646188f1d2dd24ecca8495bb2b0e57329d9c7590e523c742dd926911ae20ac453837911b65c6c3ce93b30316095c2ef92c52dda274c1e98e992e2e3632b74d6e927c25f7429985f12b0e4fbca728d8c98631abc3588c0b17f65c6c3ce82572e2e30c2befd26911aa1ca43ac96e51e3a349cbed8c030d663392bedc3792fb53c7e61a965b1a963c7c68557dd8b9e302ab72d5012dca18049af9626afb749a446a882111ae20ac47693b309b21ca43ce82f52e360c5412b82252e2e0adc3598da09a4f349c3598c12afb3491cbe957d78e521d649348f1d11ae5f4c4e686af16a9533e36194ceafa72d743598bb0a3c306fc8f057cd9b8a3704be68bc2a7c3173c9f046838d0644e4b8857cda7de3102492c5791875002604e8957013200247558924af8f29ac80586a8af7b2ed40538b60af73120407352e780aa4b9ab25c5872c952df65be8b82a2a32e3c5c891511719229639982270d1222949f757b78b022c126cecd9d1b1e15ec59257b584ae11c485542c981a20b7c16482bb054612dc37157538b9e170c6cb4b7f8412526a5becb7f17022df4ba98b84af67240c3628395072e5e969a99292af47408411c57979856268c61b57958b8617345dc500983224022aebcbcd175e2eecaeb89a2af271d6c3ae8c0e93ab121c4ea514b9b720f746ce45038a06452abc7c5c91bbd5e2e2e78da68f973d1c3e5502f8e3640babc2cc3f014e363aa1fc26b287d599646286de9487247c08f96650e12290a211cdbf0af6377a01ec03d08454b6e31492daadeb1e443534c35986a5bd2bbcc03509163ab2a15cfd328555d7e376949a8cd718ac33550eda1da58ca9d7c5cd275d57d62e695f4aeb317342e18c36accb1b1489286df2cca00cc46257538d0a26ea08fc6c5023e1dfab9ec3d31c0d5cc63578766ae5b) (ReplayFast.packedGroup 6 0xe649578cbf16f21a4c1028c9b255e32fc0f08aed0b56252c6534b23840a2b361728ff688eb2e545d98b850d5e5d2a1ccc399040a11d4342869313f727f43618b7488eb081423a839893b34efca71914888eb11d44fd9521112a2764b598c93192218dc2f0833f229a2b7a23ac9d913f6548493488d70fb65acc647923b014218dc19f847515bd27664fd952124d2235c41582e525563fdc12b96b313b127ee4a5923b01420784b1b926911ae1f6c39496b3191e2b7c097944b03623fac64849d998c25c6c63948a58d6e3c8a1ccc205255e22941cc497f85ca4132452cb730d1a27f43618cba873308141cc92af114a252c6598895195618dc2f0833f229a2b9a4a5c7251edd22969578c951942172c93488d70fb648ec0508637067e3a240d947f19a025c6c69f461d8d6e1be42884475825e06ca1ccd2af192a08149578b7318d249ac95797db05ca3fdc63c4205a55e08141cc84750c3a30d4012972f2e6a2d8a30ed2af040a0e6423a8c35004a2de464d96b90c3a32e42e386b98e7a5d7c78e461da55e08141cc8475004a2de4b5c873d19362fd461a87190b9e4564458957b1986533c64644a3916219446d483db299e357a23ac399040a4abc23a861d0d720094ab384a3266e1fc460582fb070e515cad48acc8fe300943578c308d7300942eb95670e4a1ae45aa933722ee1dba35cc6af24d51876102839908ea1874012926911ae229c3ac86b916d6274c4e683d3151659ba35cd26911ae1d64867461d97ce1abc5a68025185911d61028399255e009423a861d2ace30b461486838266515a30ec239004a49a446b8759139a2f9c5f486af2e15134e6e08b452bde27ea1ccd2af040a134cb2d839918aa32fc5ec8207186a00945118e0b1e820cfc9278b4489a70814957861d0d06009493488d7110e205c39487590e32134c35c8bdd1e3a58ac452951e8d731d143b28a650d6618d4b888c9508e255d4b1e86fd05d6349c9b494cd2ade3652341c02524d2237c45086b92e5a30bc3a28c210fe21c942eb8a4b24521a0a452c2071d9e0c3a30ec205255e1874452802524d2235c40b87290eb2252c78e962b2a3e540410393fc929729943598c95040e58f41878d27025a0db41c38b232e4e0cfcc0148a5804a4abc269c4d324d2235c40b87290eb2180478e8c290d66325410394268c3b1ae44528c2f004a252c62585c717de49a446f88a111ae1f6c3ac871917ba25fc569812d0b0e603430e497f92fe0cfc392852b0e8e056cb9591051e6a268e2128aaa929725fc465c5d70e4a1dbc28c83b5876a5f8a452c6b9185e009493488df11423084bfd87f19896160cacc46b997de30eca178c2f1876172c5f7802524d654140f08cf2840b081430dc63522f513deb2488ae89a72ec45de85cb2fad11d6a1c97d686ff0f741ec910e863315f44ec4239aeba58da102d2af0e9208e418c8f0f125253dc269855b2b865f643ac820506fb1a145ba955d1709081638c87592b86232c43288bd231a22ec47c8bcd16e62e0c5ea8bb11296253c4a1812929ba049c023820506aa4c945e383d32bce4efc25294d106fa0dfc35c84f708e9156e5ae868516bd134e3ac92af0e321a4c346952918a2368435988bd231a134a18cd2af0ab60c642518b6317b25cbc5bc44a3ab865f5a18cc55b255e128c18c8c352b0a2e24b5c92571bca343c6618c591692161c8d743198946156c11c9585255e1fc439288a524d2235c40b87590e320c644d18d0718061acc30d4c039406300a683ccb317de3d9464a44a3ab0a4abc2518c3517125ae492b8cc32e5e31625c4ccbf1a165fac62a47f1a4d2235c40b87f0863316ec2e98318894749a446b88170ab6128c3f8c7f11861128e25192af2fbd128e11c855b255e2e242514ca3a0965cd4aa64c31a0965cd4a904bddaa5222ea5c4d26911ae205c3ac81672b0a1c642dd85d306321fc445d4319a4d2235c40b904b1b2a0c643598c950c3755b46724319a4d2237c45088d51042444446b88171896300c6288bef12fa30bcaf385e1277e089c1768129057a0dfc35c831923e613dc30d49258b063a4a2add2af124a156c5ec8bdd17122de4a7d92b69027029c64d455b84724abc4928c352646049c9648c312d72328c6838813278a18ac1e9855b21c5341e92b8cc2994731645fa862b102530c649292af1e3d249611c8925255e299493488d525925f5cb729089149a0f4c2e185cf15162eb2616d7352096173c5f349258472249493488d7102e1fc482597352b0e59ba4d1d26911ae205c82596272c3e280ca8f49258bae1c9495788a594965f7a269c6930d1a314465d956d1a0d08e6957823909a5218e081962c8fe31ac45fd86af1249134ea6284d31e1e27dc972941711ae5f6440b88a489a75314ac287f1185a4d44269886315ea412c7de8f2e90c7412c79796b911611fc6a6295850e96235c40b8863114a50b43f848a59852605c45286b117f62496b478be6914b5b5c64a4863ab0a1d2c46b95d7303229948a1875913462f623f8c8a72f9a1fc482e96b9116236a23f8d41b197d19de303857287170dcc1c5838922264d4ca7042398e924abc11c81e1068a1fc433b92af04720784452892510c61d241a292af1b36412caf795eb2d9e04fc82988b11f1e22bc2a297c1103e33dc5018ca690c74abc492813f0e920d14ac2874b10c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18fcb8d88db04ae062c0c88f072a821ea238bc729169e2f84a2b871702662fdcaa38bfc847318fc11c46ed87b62bea18cc1db2fc108e64aa82390d0a1a4c1028897176508e611c86ed0631225e36189fd04311bb6396889704090c6618c823912aa081467195cd0dda5c5cb8886c3043246a494991f52236337c010951d11891bb61008ce70e5647d435c9231295e337c5fd82eb05de235444a8cc9222233845048e352a2a33aa18cc31912aa08143488685043227f44bf86c31ab50c66102831907175c5cb8886c304320b9494982672e76076c853431984722554102820125ae081410094a1040a08046738bfb295e252c46b86ed278d08e64aa831912aa08e4a908c610e5a0814100873d0e9a235c4e68be7274a255411c9521040a080439e8c610e5a1d3446b89cd17ce0dc445388d52222237445a882b1336325c315864d05ca0e2c64d93892a7a5c641518c7304ae099c17a834d06e628ac976438b85ca324c5c2838b0af2323c44a8c9124c64efa1c5c2e5192e266c6308b6b176e1e7435b8c730716331a5c2c2e5192631fc82d83db13b2323c44a8c908473255411c83198d262daa11ccc6b170a25541028bef11ae533c5b58d8718fe08e418c8c8e98d72e144aa82050402495c64b4befa4d2326c1cc8218970b2554630820504022e1430d8c96970b1a14a57862b17de252c64788d711ba229c45a864d07b631fc28c8b6b16bb4a4c4fdc6b7176d25561cb89fb18d61a4c34886850b9e1abc10282010e3208645c28b5d0eb225524fdcc6b0d261a1410289fb0431361e4a5821898d7173c357820504021ae22fdcc6b0bf650526bace13038d352e10282010cf934de23882570d5520e6a1485f1107127a690f89e89a5b0f742a54d279256357a687c133061e191ca0c4d078736601a679c6351f45328e78794cf17512e165bd972d1709258646f858328c11bb60998cde8dd71c64b5686ed0dd62582625c5cf0d5e563a4e5c629139530d6a1696bf270930c61c38ec4967332cc59c8a031a0130be27893b8985b4dd40d94c2989d24e3229cc7250eb61d74658853918f9302e911960098074fbc5624bef8d621abc5f34bdd85da1d648ab46f79d1e1bac37b93d097ab5cbcbac49c78036039a276c4ed138d15562aa971d0aa65b9c09d446992ce11a233bc1590ced2ede3449028975b14b484f4b9580623802297c63b2c9d019e297806697131d749ae4b75a3822652114c5c304512d7e38d91e296471cc48cf4a4385ca3f0a50dc62d2b0126767d48fa6921b1c7c4ce440d91821032127c451049d20e62e98ef306a91e0629593f48d332b3c3588e888c17415419e4205840a0e5e48f91250d8a0b9417082e90dbe429c1cb878125da1c343808a1b0c1645f452146018c0a3cfa269c20d2941128e2be941a88eb09b49a2940087333e148fe89fc86ff0e34bba873f0bfe3c6c15bc1dd068908161bf83990d264abc1028b5d056e570c9578acd0d261a14012871913fa1adc361847487334abc102837f16ba4abc102837f159a0adc012839909462f345c98b83069e22545e344a3840a0dfc01284a287334abc102837f056e00941cc84a326de2f32251c2e5255648ecb7090c51d550ade1bf8205255e1d244bf89fd0d8624a2112c225056d0dfe1bf86012a4a134c1cc820505ca4aac7fb82570946225434c86af27925cd47ed4699976e34b46cc820d2aed128e9b984a3178647d45e944a38d5e5cd21bfc3990c022c8c102894b09a64aac12b869906fe2edc6968d91041a5adc75b84a286ff20e41bf820d178616ac0f08ac286ff0bbc7158a9906fe0f74a678dc490732e649f88d37041a0f749db46998d5e2edc6968d91041a0bbc099944127a2062c0c894870d31134e3008399040a4abc2698de12a460b94955923b1fee095c0508d4b23ea370444a8dd5032249f441887df035d134e30092af1b4a08141cc8371137237042e581e109a51fc60e392bd09191806486926911ae20ac1cc8205255e1d24955923b04ae1fc45c4834516be180441c8895175a1abc5ba93372fba515a41ccb9510711806300889524d2235c415881717aa498493e812d25012f565838d3f276634e25afc26516bd2e2616e916d01f227b25afd4cd22da5a1a3f8c205121a0e643f88b5f171222545d6d04b1946570a5afc7f1164608149558257121a49a446b882b102e0e643578839112a2d7c5bacb8d290a2eb25afc6af0732081499b86372d1e0cfc6644839a4d2235c40b872917ba20e4b5b915090734cdc106939f247d1fc6591890d24d2235c41592af0732081491d92ab04ae18dc19f88392fe64c943f891f51a665c6c6784b1f867e0e1c16e490da4d2235c40b8399040a4aac91d81e116be2dd45ea894b0e522c7c5ee858102622434a48820d17192f76690933717552c7e57f96b7163d2f565ba82050732252c5cac6af17135cd4a1c904a96eb08141cc92ab247607845af92af129618063008e8928ee2c1ca828d3296bf0b943a4826516be0d14a6691ab0386078c51e801d2386511c0d092a30be61c142d84b5f85ba076c51e83730a164ee44764b5da74a3c3a1ccc399255e32fc64d86af16f21a4c10287190b9e2d7465c8b5f15da161c3a888d7204a2c8c63e4b5f8d2626ec65385cf0d5e2d7c5668c7c96bf1c643ae90252aae3c7446b8583282a56346a98c8c96bb) (q (ReplayFast.packedGroup 6 0x150638d854099c7173461c4cdf8a56480c8ef4cc98eb25bb2651c71b07b615025eacbd5155a08345624c7398e63d2c10082a7053e028412b81b32586421a639c815103a20a43ef90870366095c05082a298d70bfcb4e4c6381a61204a5f81fe98c317b49034c5d81ce1e44a2381fe986b15fc9714c0782c24752456c75926791bce3ac949a8a83150437986f5115a193a600cdab07ba371a5fed6f50f2209c4bdc86a497f7173cb7d4bef8b9a2b825f0c5c315712f5610795ce8db31b643534bb7a18e1aac273801080475db40114bb39e764b545bfc10309852d7629a8034933b469c2ed93e292ab479c8d949358f225e9247ac1dd14851b5eba486ab0dae0f32469c01b005a103cb5248c58d8a4e24948877f03aa19ea454c61b1251225e0828fce8faf18d436c95a68f7f121c454463ba2aa00d21f4c48507d218ec1e847a99f1a5652366c53314111a0e341902b1fad1a0e0db81bb1fdd190e2ad90e68c835a442c08587193d17ee308924b1f59156e019944886431d246c4832089db592cbdb8d30897f08641024475890e1b321bec6b116fd0b8e0c8920485370dc429c429791a64e2c47a423983224bf20f6c5130d864a4a0ccc62b29f1054e4c185130bb2121c29c9187097e015c056829b052e1b8c7838ead03321e4206ed5d9280d028e2ef90fa800b028c3488957047218fc06e82e5293227f480f85050a2e1b240028c1904da1efa06ec92b01461a4411c863f02a60374aa391a70009037605186930d2208e431f80dd08ea2ea206ec75906fa028c4ab823901ba0b8c3ac86910e9207b427694132c4a5574ac544ed8d2207b4972941711ae237c3588643102e228434194dd17c903761b685d501ba121c382870328464c3c9dd979b0cf613b21bec0a30d2208e431f800506fa11d628793a11e1d0df605186910c7e00143ac837d05c708e428782e286fb028c348863f000a08e424385d50a1e58ea0a9c23901461a4431f85d906fa1c94525800507ea054c928847c86fb028c34986910c7e328c11c80a30eb24c7c11c851305c71a4c31f93a10ab65e541be40a385c61c94051938704710b8e05184750472245c11c8f8505ca17ec13697190a5e0b8c057885f0d8e141494945fb8472531c1b88f850a721904a8987a90e5a17ea3d4cd05283633da2fdd5130c821d3446b88170bf6506c4db8d048bf720ac40b961d3016080498245398baa121c8cc87050e0616c492093bb039e1b243c8867b294d11d629c80a2871b0e3423a453986e208e43208f8505ca245cb63941518de329ca638cb90af21d3446b88730a7231f413683672e3214bc1718cb1015e1bb442f8c8d0d8e1424371453990561c6c81282f5126a32c48cc87050e065b640a8818b04ae0d4a28ad549112d028e3eb80a3047214e4320895529f652821dac5130769028e11c87d70146145429cc73f133914563208cb9282a2fd429c85c90d623c72051c2392a8e028c32085fb0bea2fd435885392a8e3c74b7187a91c0e1b0c1e9955f1985078e1b685d90ede1c04383917d0a2a55e40f190b48faf19043eb88c5176619048f7972f16b92ecea5291ef1972329c2bc875111ae2ecc5fa875f13992ece65c8579186923168e382388faf23143eb80a30c8208e4b97899b16bb53646204955ae5e301a3ebc641118a028c11c94a512aa1cb43eb899b8d8a465c2ff47d7997231f45fa8ca70af21f5a4aacbe118c6317463386b10eba555a462c1e104724c7c46245f58a264e240ed83af0be923164cd88c52e5e2b3ca038ac72a0a2ff2462c5fb2bca3c743588ac517d2512c5f548978e3622ec9c195e5041e5e4a3d4c51303b6260c2ec91970dc63d2423f8a148ec34efcc09892e86cf121c0e387610e1e0d9a38bc26d1c6a4af41718c188d0730045fe8bff0af21282320c61b0f5208e493488d70eb21c6c38b83712dee225c32095131175190611c871706e2225cb7b82e50f5249a446b882b102e1d94320868329425a3c10092ab1fee095cb8d89b7171d1a0e172926911aa444411c8749118a1a0c67789d9277e562c35b850f25251a0e3a4941b0d064bca462cced23ea33e2320c23906e2225cb7b82e524d2235488888dd116a23144aa8b5d13b2190464f4b5d8e92504c57a8ddd0a1e2d72320d26911ae21cc37682e511aa444446e88b513b23b9c6428cb516e2190428793b90a21255631f8cad16de18ac3ce851118ea1adc136971f251923166318c6713b2319244bd1990e0a1c0c50447178f5249a446b875904721c6c38b88bb112e4b5c2e49558912f49a446b88a72a9252942968a092a8e4b6c7034717a4d2235c4158817114e08e435888c50e2e5284b478943112e04ccaa38b568e2f1c5c11c48c58d621ea493488df1142237445a823917c22fb45f88b4d12aa18ac28895470d6e2fa42bc88c509422faa462d0f70baa49a446b882b2db228240c5870311b6292c5f147a98472531c11c85d90a261ea436197172e22465c37184812ee6295a3d4c2390eb249a446b871b118a22ec453863f0b862ecc3d4954125ad2ece2439658970b14b4504d3bb261e1adcb0a499b97aa5b7a462c2391306144c46286c32e221b8c24081db1429231611c86b10e921c5c4aa95471189255693488d71056229c44b94a117e22d343ce8be2912f18fc44b9722918b176452581e1159e0d1409f8e20912f) (ReplayFast.packedGroup 6 0x1740f0917908da0b1427581db01ce25fc7fe483da09a11bc0f091788bdf16bca8d45a58e564434a57441f804a00121c2cd8717e50d8ea668ea104e20d8c3508385112e389c371438586c6533407184e309ca122420f436386da3a8413982fb2e220d8cbb78be7043253341c391ad068e0c445fe87030e121a7c0a4876f067a0cfca3485932e4e46642d2813f040a2bcc1a48f911f323e5c1c2883d0bdd2ff61b68ea105f65dbc5f3821904e25e04a6691ad0d4a1b1c5fe819b2e4e039c0ee8107147a04fc73d820515e60d2470c8a3297fb0db4750827305f65c441b1906c97cf5dbcb178ea10d425dbc1e7836d25f653342d48be701a6465c2464be786da4beca6685a92ede0f3c75086a117ce0becbc0838717fa038c24684a9076e1b8a5fec62f17fa09225f3c36d25f618bc17d9781299a0e1c97582e903861e4448286a509123632579d707158e5c14aa88bf2959f576c5a54ac797ae5c1462945039cf6140c9ff4a7ba33a4982405c62f04da196c405815103bd20963988315104a234252dc57b1e3d28de43988172e1624fe2e68d0e856f0adc16e48f3825a5ac244fc37912d9204e4798a7e8e2f0db413682e525565c6494691e70ab601540fa830122fe3ab495e871720691c9e01295668c171c6c38f8c868b4f32348838d1e8a371d34934872b1b05107ea3487f7265d092604f801928ea092424680d301c63692124c01904921b9a19bc215042600d2124c2490b52520a159c7090e22182cb4642498c5e195c31782490eda296c9624249a8ea006404f865500ba2b1c2738a5b2e4e4e844b58a150a360cdc0eb801928ea017453d92e7036a10c49bc9359252a45e4464834504923b5485c909920ea3d9c85b82b30072132c33042499daa41d412490ba866f027c56384e7142a5c9c4b5911f0e461dbc00c94752742169c49f97150d6e195402e83d31206526453d821722aa23243938f6125ce08040eb9179068a0714409841f113e2b3c19b8a3715e63c0c9d48cca95e713b47fb879d15e50cdea4883371f712b3e1928952913f227c63d837918d9227e32092e5282e235c3598873191e5b2456f441f868a2b3c44f8c4d0006107c5b194172922126c5f34b639e323012409d4d710262d8c5fa8c4128ba227a409d4d70006204c5b187a929212d8e6f39640964737c40b24ac780321b7a52dc60709ca027c50a493f80321b7c34e84e70caa3f7449f93f712d524fe36f84e7250a1b9c04f8105127e3f3c51f40198c5e48d400c85190a3e5e34bcd9033214d28c65608ab3271e2aba0afd3590dc10066518851d0c5e48d422e92af09b600640af81f114fe1b2404f8a39a44215ca0afc45d013e41a4bcd935302be15ca518d23509b61c8c31792af1fba5e342968019147e218438695bf146200bc0f896f1033d28c6317923509b63f74bc6852d003228fc2e98a5a93132d2c1bc8b0a90c31c548aa812120d10066317809f213e0064bcd8a308033136c91a8fdd0c5e42d4bc683551abe0f1404f92af00321c9c38681271206232484f8f150b5e017410085a307a6177c3918df110c21b8435b86a125f60dac1b88a3913122fcc7698bf494732624bf48bf293130c3c40a91110eea316c5b18c171312313a44fcad7158e2b145918ac890c3049c10086e110c21adc44f830f102a44443ba8dab1b3e33ac2c18e8a913f326c64c8c930b063b4a430c127040213c423886e10d6e430c1879521147221844329111113e1dd466289251971430e40d881510ca444451c87752a49357e91a83c50c5e42d4bc6809f255e006439381271206232484f82010b460f4c2ef847100d6430c35b92fb06e2433c38f830f102a44443ba8d5f045e309a867c06b191631fc5f28719045d430e78a86e0a16b427c317809f2f364d4a84fc4db246a181c7ee508986e252f2830c0f92985417661d94ff1941339e6739208a0af009435c45098a12369248fd057123d3fa68058fe90dbd416e2248fe92061415e3509664a0ab07c413a93592f31414e98b8711038d40de17781911e963f64238835304ae42aa7a5c13303223d2ca26925aa0571c7ca6d5029840240a27fbcff70b0e16045dd5029965a08127fbcab70af22aea2b1c5630aba45527f7cf0d2be2422a7f5c8d711aa221c888876081db03b49134f0d898e124488a443388663c3226ac7c310961354bd08ea49fb712a43b742a584ce0a927dec01d22013ede2e68ab69f5b034490045318a62155a76cc05f00ca3b627d3d381061d3e8e83c84d521013e3601288ec9f130dcc16e4f3f87fe0fb479f891a86c74decb2a8362880b0854202865a9ee31d1c555981500693cfe0b08c6b231608da795c5d529153c7e25091a51df131ae3a38c6a9e37121cb174f0f892e06ca54ec5cd0b86173c6df8dd3153a368a4a9cad5164a04fc1a480b712a53bce92292769d8b4c1cb5793289ab7356c0a64eb78baa121c5394e8fa6ae5bd2512ca25263139363ac875b1ba9384e0f783129c17195432b805d01ed37066e08cbe9c030fc42028aaa9b8304cc6e04ddd841a2f6a6e2d4b90ca136a63e5840920c136963c886de9b432f7c3448dee93b71c6c4ed4d9b8266370a6ccc5c917a136461c38d8db0061d147c44d8982662f026c3c133187d356eaa78a9d2a5534163a297171cc651fa67bc7590eba305a673c20d04122f92671c5c919c5))) (q (ReplayFast.packedGroup 6 0x20c441988bf111623fc314925b08e225e4352439990ea0e6408c487583c6370c2a68dd703220fc46868de3069e37bc6608fd92a8626c20f1c54d1bae04646f483712dee369c35781e31981153608c854d112a370a2a6ccc1023237a454f829b1b4e1abc2e5854c83c71c6c1f88d0d03c650c22a5c2572111078e8c6968f17b5046608c854b1b4e551c6a683f11a1a23d46f48c5703c6378c43a88e291eb04642a582631b4d238e54f871b0d62238c4cd8dee91c717241a788e726be375a2a5ccc10a9621d63ac875d1bde47bc6a6454b8e3e315c35981e31bc6172440c8c5707e2152c68647d3825a426a08cccc10fa637a43918d9b07e234346e181e31bc6172462b862f10ea369c48386b3014e000cbb38117023252345ee8dee90eb18bc0f18de30b920fc46868a9f1ec6266c6c08def0e6211a46eb88750bc24bdc47d8471144911a631785d5090e14cc23490ec8fa7366c1f88d0d05da370c38e81e31bc6172462b86b12be6238c1868da7103e1d9c3ac875b1bde3c4c6eb41e38fa637a4af98c570d620fc46868cc105da23d46d388e303c6561c6eb41e398ae33041f88d0d11ea369c053978b03c635340c8940512f523d60f18d4d0fa637a4af983f11a1a330417688f5263e375c2e18191138e0c343eec7dd1039271e096897b83c22d1a47ac1e31a9a1d743e98de92be6315c35883f11a1a3304176871f1b86366c4bd41e38fa637a4af98c570d620fc46868cc105da1c7c1b688f51b4e078cb7b8def1b86366c3ac897b8b9a48ba47ac36d0fa637a4af98c570d620fc46868cc105da26e4471c5cf091e370c6cd90df119f0c34a5c881d0c9e21ee43c969e90eb1494176918d10ea48f418694632d151f4e0f087d31bae1c8c6608b47025a21ec2ec8a4b2d62353243dc3f11a1a33045a38a03231a1f4c6eb871f18ae5c4c6d347d39982315c1f88d0d290e4c7c0c581e11b4e5e2caad8b468f931acc38f88bc8f5b1784a2a98131f5d152eab68bda87e30d8c6a68cc10e3e0fc46d387ad18ae1accbc5875d10321eb462b83631a9a3304177854a8f5b0d8c6a68cc105de0fc454f87ad067e3c9c0f088f503ae0b7412b8373069a20b48c692611b362254bfe47ad86c6353466083f12f16369c5a3812d24c220743ef88a1035a062c0c88dd7112a370ca438de3279659c4787823c87e30d8c6a68cc107e20dc43d68dd72dee4db46e147ad87e22a7c14d454d9bba0dda1f8c3631a9a33041f88de918ae57cc358854d04ae51040c5819108f6375a2a6c3631a9a15346eb87e51e0e0544243818b20c61c4438486a911c60dcc9c8454d86c63534297c5c306ed0fc61b18d4d153e1c8c3178cc10a9a585c1f8865b029e080419b8dd70a5e06444bd43f1953e0f4c20083f11b86366c6a787c91bad15361b187eb18ae2f6c6a68cc1040e15343b687ad04ae51040c581911bae121c97747ad97b6315c660963d102a4644103862f153e42ac0a884711bae170c0c88f4b0b3e370c29187d28a9b2f6c1b18d4d18ae3304b1e88152322081c3f5862f0e462a7c2a687ad04ae42ac0a884711bae06447a5859f1b86148c2ed87d392264c8492291d48f5b2f6c1b18d4d040e1c8ca2081912332375a2a6c5c90b86378cabf8dd68a9755d45ed440b8a56301c50342c59d1200141a440cd8e661cbc688402d881600b4a3e80cd040a0b1491a86c30ab6402a205d25d250a00b4a3e80cd040a48d4916854a805b51f40668205058a440c02e840b005a0f0c942925d0a971b1c51c44499ac204cc64140cd9192033216bc8cf089103362a58201058a189c2e885bb220651f416b863f0f9615340668d970f5a363a066c54d220651f416282d70c7e1f2ca19854b0402189c2e885bb10f604cc3578d691b6203343e9490b826633d243dc6af141a21ec69686f92972193a43dcd6929da1f4eafc86c31b85153616b82c50c4e17442dd910328fa32bc64c8ca519161f4c2928d2d10ee22ac36195f919810b5e2a582c50c4e1744881947d0a9a32f46578c99194a322c29283d70fa6298c16b8bf28fa7440c4df81d906911536881854b04020b1431385d10b7651f43e9854d069204cc52f81d88a9b152c10082c50c4e16ec881947d138e51f48818627058a15342a582010b7621ec6ae890b027e0c3c40e87df0366028424b8fcb1f6a0eb4124490b9452076243dd47d2206189c2e882c50a9a2ff42a583d7148e242c43d8ef90afe07645924bfd9b62365c1eb8d6e8a9b152c16286270ba216ec8818bfd1b6235bc099890b10f615342bf81e116692ff6881854b058a189ca3e8bfd03c20d225fec2010b76242c43d968b138f35a4187881d0fbe06ccbc282d7842a569416b490b84024f5a3e9c7cb1ba636fc3d6c5250266514a2a5c2c50c4e17442dd910328fa1eb446487cb0fa6368c65e8dd31b7e1494099854b14c621ec62987e1215a2b346a447d391921f4c4df83188fa751f48818627058a1eb446489c70f9617443e98695041a36a23e9cbc1179204cc3e4852512162e5c05087d32f79271e6458d7d174e01ac6ae8d690d5e0834b84483d826637123d6c2c527b2196c32b87ad28dd0b160f0883d17fa4134162846f020a076c4e391f897fb13ac232483d907a034c27595f6907b4134a3e91dd107a081416281051192076c0738a57076e25fc4ab967b130d20f68268105107a) (q (ReplayFast.packedGroup 6 0x132c03d87110e1a1c4c52f80e91c8a01bc02f80390d824f943bc8ecd20f6125c4309076818f01ec388870d0e260344722827704f6047201ec10720fa00f483b80c701fe3aecb6087a110961f0c42081f920f215947f080fb20e241d480697651f3a044641f85930b5e422c83d40c781fe00f483b810720fa3aec063907901a6033c0688a3d1e9a125c0be40c78aca05b201ec10720fa00f406380c5099241e42b2907f1fc203fc03d87110e1a1c4c52f80e901a6033c06880cb1c8a3aec51e8a511e9a41bc97a80391f2a5b4c088827704f6403408ed0e520d500f683f803d00f603fc75d811d02da05bc19491ed1f39047601e8ebb01f701ec52f80d3019e034451e8f4d25661e843e180fb1fc241c40e6900c81f701ec194811d03ba3fca01ec07b0e221c343898a5f020e41f406980d10196391483a80f91e9a03fc5288ebb20de0abc83f80fb037206f48068fe10aca41e40f392b30f42212ca398aa7077641ec2f78861091e00f20f3c16702de597c7ce82fb107503ee75d803920de024452f80e9261a3eea03dc24301fe3aec83f807b020e41f407d907703ce05b474e89f283cf03ec83b81e70196034c03d80d114a241bc07f8ebb20fe297c083907d25664e543d087ab04f62104437906b1d4e421435092cf20f503ee0f380cb01a601ec0688a5120de03fc75d907f14be041c83e826125664e543d5827b10de41ac75390850d4203ec16ac4c720f509860f380cb01a601ec0688a5101fe3aec83f810720fa39140b6816f1f3a044c2b385650abe3d64873803d20f1079e06580d300f60344528906f01fe3aec048805f0bbe297c083907d01d2390c24784930932126c24b907b20ee0f14b7c85ef201a079c84284cd0562098495987a110b2228c35f86bd03725742130c0ff1d7641fc0658e4502ce05b40b78f9d00b60b54089838083cf123c03d810720fa124c83d849720ee0f142f7900d0b46032c06980d114a241bc07f8ebb14be1a8483582ab04f6079c13081230ff10b5606780cb00b6044c59141e79c8a0d2c1d4907482fb041c83e80e9086621b491281f8807b41bc81c803d24fe4ec2091d23911fd03ee52f810720fa03a49a088fe80f701ec083907d01db420430a907e80f7041c83e90810996297c03d907901f23d3407f81051d7641bc01c80ed20f6124c531817d05aa1f1a076c0ff1d76041483780fb020e41f42658a5f01d203b427d886b0f5e271c47240ed820a41bc07f8ebb01220194083907d0996297c07480d3019e032c722848f092e1a8434e907720d60f147ee82ab01da1fe491587fd24724a1c3de92b3007a06ec7f0816700ba403408d8b2281db09ec155806504be4cd40f38015207241a474d80ed037606fc806811b1fc103ee8428b2701220194083907d0996297c07480d3019e391416982b1024621b4435886924721ebc451802b06ba03fc01e81bf20ea403475d8a631fc200e4959907b023625e40b3848f092e059483b8331207a4554834403d9d763b3401e903880f7420403d80fb20f62c9c15882ab1362421207dc10720fa132c07d886d153f48e454f8b27820a41ba54fca5f01f23d3447f8a4781fe3aea47fd30d215103ee52f810720fa03a427d84931e9a03ecc02906e80f701ec121c0f91e9901ee083907d2102132c52f80e9012201ec7f08061037e291a03dc10720fa42042658a5f01d2034c06880cb01fe090c75d906f007223fcbe2807a91ff23fc75d4a639d7600e402f906f0122041c83e84cb14be03a4068849302fa13ec3e3827704f621a4766906b06ba00ac9ab900d06be41d2523c8a30f7621a42c984fb091e124c5234a5f820e41f483f845388a6420a523d13920f510f621e9082944b11448414a0d9d7641e42229082940f116484149f38aca41e24ead395138f09ec4d8c6a120d525ee350907a92f302a413d936520d523fe986906e91f738bc3b748f58cf639ea471c0252e5d21d6b9a8b908e3b0e7c073414d8b7621d447195b3000a0534a22871d294a564c43a88e32b665714b47881b11564fbc30d94f491b75c6cb8788da91c7531439195130b76292c97d89d5255d22fe10092ae90eb238cad985bb10ea51140a688bf2949238e2dd887525f522febae959290eb22fc1b8836d294a5dc4ac982ef19c653d4aba881f11c2555443a48bf86e20db4a5288bf0daa4eba45fd77119c646b40a680252c0e081cac94875a35a053238ec37119c515364f98b11025a32020b4c169164d0fc6b5b8815232220a492d97b524f9078e2968eb683071c74850411983c635340c18119153e08961728371293227f42708c1901fa5c320c1c11907e20b741a2811905ba075c0c1818717b604641728cc103c635341b883f1293227f4ba18eff1d2252f4aa38d9a83fb0674bbc41e399820fc468681fd1bde0de4398811903c62f6c39182f506e209dc2a68dd72afe5c9c6f18dc3136e20548888821105223443bb83152e36178c112454d87e2343408c81e303fa37bc391834f26da378c7b78dc283fb04640f1872306e20fc46868a9f198215346e196f72e4e375c0c8854b105a46345018943220e2d1c09382011d8a4c94955873f0a56101c1f9902703fa51c22a5c2e50a9649f22a6ccc126da0bcc6eb4399a6a652620f1c54d1bae37a438d83f11a1a0bd43ae819103c6370c29283991bde1cc41bc88db105a) (ReplayFast.packedGroup 6 0x231ca9941cdad0607e20e5c03d091e125c41b8f4c83773d3497a8117a4ea5e0a082c04320fe1d5c08b9077039a3aec2278105142e28a42bc8a1c820b045c83b907f039a3aec227810500861d5c874803f2b120054a0981bb062231ac0ad91b72c363ecc1c797ab23660ebc7f09507201a28ac7af8ecd1da106ee0028ba7041a255481c410580861d5c83f9413024e010c3ab907f1c8e06ec0829625007a3d848ec9039050e3d32082c11720ee41fc0e68ebb089e00fc02187572b120054172906f02ea03c47f08fa500f204143d08fdf201906eeac4814d22ae56b417591b72b1506a67ba8eba822f045c02197ac82fb5074806416da5665eac7a64123802a12d42538f4d018e41ea08bc11720f2010c00a8113022a46047f0900d20e2458483f81cb0f4e00542219023256641f425a8f4c822f016c0218e451fce5eb408b81230c5a2532091c3c31df9041608a97668087049c00a853d020a41f483f812302da3f840dd81e71d7603cc0218c850b1621f444087c30f4e41c49599701284a06a2021c04320f205f41e185510a9e041483e81e71d7603cc83f812302da3f840dd8015007a391430a908109d20724b29916703d2403483891610f4e4accb808f4d207202642b1952703c907a602d809b022a29b4857417d83ce3aec082907d02da3f8400a907715165b043d087c302f9079e09181cd807a3dd20ddc03d088e115483b8ebb00b602220b6d07f020a41f4229907f020a41f40219079024600542b290810c2a05d458a4043a0fe041483e803d008605b430a9081039205d40f240438086041483e81231fc206ec0e5d1651d7506ee00a902322c205f6838883f2019010e83f810520fa10ec26484150246005401e8fd300863f842b986070c06039c15491651d7603cc3dc93ad037a403483a8389215d010e0218a8a82db41fc082907d0876048c29e8015162a162c0bb888120463aea022d0711fc1008e0fc8045092e008a091c43120fe041483e853d002a00f484189570246469c41b8f4d02da10948e7817d11021e9c959819f83023aea0bec0151c8a162c2c68615040a158c840416d830211b2091c105234e048c1fd908320fe41f429e803d2bee00f49078f4d08620054722845f1d764acc3d388810b1a162c01280050c2a4b7c84083712269048e83f907d002a41dc2378a8b08ca44e483d84911642185484081c92e65041601e810502463f34b1487808247048c0b6907b086241dc1df853d002a3a647e28f4d008a12541f088431092212c3d58aa7256641e42308eba82db041401e84db0a42048c5459139083211aa091c105007a153c8dd81230862420c0b6912709b605bc3038a3f039644ca0b7c95720f200f407387910552421432f84d710a505b609184631d76041401e91bb20f241fc02d907b002a031ca068f4c82d714fc2c64123820a00f48dd907920fe016c00a95bf1f5a429c83d940d1e9a031c0448eba820b041483c8ec3094e5c44898411da0e24032082d07f002a3b0c25a83f5094e3d3483d91651d76031e22180a98782133c99f92b2802b00f40b380151d7605b40e281e5002a3aec0b6907f02de3e740b381132995005600a907d018e188c840907f02ce44a483b80a908c2420c83c8f53109a211420c93551f3a5b0c81c40c7818e10647ce40fb859641aa063d07f02d645147f0407ba2de492200ac01502ce445c00a8ebb00f63e740b6805322e901ee03d8eba802b0054063816d1d75005600a907702ce00f415f40f9892644ea063cf4d038a059c06390951f3a597c06040c79e9a031c7ce8c6b27f21fec06040c7802a41dc021c05b22e900ae9168642802b059c01e80150862112c0468eba802b3d3424b83d309e20054021802b075e031a015c3af20ea03a475d805f092e03bc27e886901f2076c07480ef012213c450a80fb210a0af4451802b037a06e48408fe1201a17cca3440fb9c3600b207cc1671d76213c0e2816c818f41d404d809d013e5dd4806906b097a0d2c4f84043802a3aec8378f4d0086125c3d8885d10da239498a827b210a41ac35081e920f5010e83781231d7500567a68497008a031c00d804f009a40e47ce90830c8a03e483790492762010c3d8801507c503e624b804501d203e442383e70a8a41fa054c167015103e624b80ef02ce21b427d81a70c260cbc80640c782ce031a074c4cd0996421470d9080818f00f48fc40a9811a00f606980cf01a228f40828f4d20de00f47ce80a9018e03060d3900c81532a7c3d880cf01a2034c51e8f4d01fe3aec01c80f9020e41f407480c11ff602a483b907b091e3f7203dc16f20fd00f607f810501f200f4840883f201a06ec97a807b01f607cc06780d101a628f47a6809101fe3aec01c810520de041c83e803d2102132c52f90a90cc21e8c15782b105561ebc83a908520d60d6c13a86a104ee3fec83d40fb819e03440698a3d1e9a024407f8ebb00720414837810720fa00f484084cb14be3b3481c90a90cc20a0c3d182b105561ebc842906b1ff625ea07cc03d00f61c4c083907d01f640342d9876d0baa03e47a681a71f3a03fc082906f023a016402d8ecd20720a9c83b8283092e2d5208ec07b01f6403407c8f4d034e3e7408b803d147e050a07dc243164e01ec09080cf033e0d848358095039a41d415a803d21020704169827b148e041c83e803d2102)))) (q (q (ReplayFast.packedGroup 6 0x4030912706aa0132030c61320fe00047ce803b002a41dc22785450bf1013628c978d0812194cbc14045a57e01e2021c03d262100fe04880011f3a005401e810d037e47cc1548fce80330f1402884631d91004e37387e90cad002eb6092991e190006009800100323f1c0058fe10226004c83b907f21ba3aec22780428033002c7f0801320ee41fc0008613002a1e9c4408fc721ba3aec227858f0026002c7f08001003241e47e38565022646cca3e82048017004c83b801500160454806804501f23aec01f8fe301510116009907720fe1134841400b802641dc83f803d001610c422781a88017002c806907f0002184c00a803d20e21f348b088830f4e162c29e8105008700540b6400b80c2004c83b800b210206fc41f8a8b027e060475d804320fa132c02240439076004c41f8a8b027e060475d83470b26006483c803d09ba3f3c0a182a90002184c00a805300b23d3481c8091256603ac3d087bb0fea136412e80fb2109002e0098001039e3b042d6800b20f62a8c2c9813f002641dc00086130c46060483e8fef1d750066000801900263f1a00cc0191e9a010c09e8fe08087051c01e80191e9a476420a801320ee000400a8e450ae617c42fe83710016187c80681cd20f9006600c80010026028489f4019807a20dc7a6801920fa1054000804d1fc2010c3118fa2809b006483e907f002641dc21a8001002a437475d92b30f42212c7a986232101010e83f801320ee10d40008613002a42944289161110241c42c7900d040a04548d94019a0fe004c83b84350002184c26481cb01de052c27d40138002184c00a803d00b60064bb185510ba23d3402690790086019c83d91270b4641f47d180ef107e45043418fe100264ad2021c04d20f241fc21d8443008641f2026c0190aa20134bd64067807a041401e80192ec63d3401cd07f002a031a00cc01920fa00e483c907f225e3aec221801920fa44bc75d92531e9a016c00a92b30f421e9c3e1888100ce14f40a18113022a04747f04067a0fe000430980150b15006601c907920fe005401e843b003221b491c807f20f6019c7a692b3020b0cec75d4067895e20da00cc03920f2019c00c907f0876132427880010c2603e475d80f309f6123c23696b481f300f419d4019a0fe10ec26483c5290241ec03f886d033e000430980f30032090c27d407fa0fe10ecbbe4067a0f241fc21d84c90002184c01e807f078a019c83d920f1e9a03bc07c407f8a9e14f483c907f087613240008613002a162c43e887f109621b4553907b27ea17c4272951b1ffe123c7a680ef09f500e601c8ebb08be459201cc001007241f4289804d2f5a153c898874300b645ac97d811116e900e603f8f4d007241fc0008613002a0414247849320f644e473e84cb0be24202082c01520fe115495987ab10de03ac000861309f61334263908520f6027c4ea80e920dd01fe83f801524a641f40828ebb01e6115400c886d24725c0403f903924ea4bd2082c05b007a117c044404d8002184c00a803d0216044c08a8fe1201a06dc0268f4d106e494c83e8105246e1f3443780192f223aea00cd25320fa00f441b907f0002184c07984550031041600a843108be3aec84180f3003221b491c807f022e580a026c1131fc204548068015009a10c422f92a71d7501360898fe1022a40340db810b20fe005491b91610f4e459475d8a07256501160008613002a079a021d12f1d75006624784af05aa13ea000c04d000200f400c84ab106d006600c84191d7500667a68019022a40340828431002a4acc3d087c30226011200cc06f008600648d997828033000400c9077020a010c8d9908308623d3481c86450a1e0814bbf404d809a048c7a6413d82265eaa026d083007a010c02688c70032041475d907720f60efc218801501d612549ce8645207201648a0412380a6010c8a0804da0f6006483b81050862420c0918053009a01647a68ebb20725e0c322939282473f8483d8123002a0414218800108c241e4553885122c241c48068043030204f2091cfe1003241dc08284310086005475d803f01521e843e1907102f902a675d801500fa4acc0dd4019800204142188043002a016c231845d1d7641e400c80a920f5006675d907920fe048c84183c509b6104400c903b02dd02a692980a91e9904464ab9082800307a4840811120ee41f4021803d03f23f8400084cd098e421483d86c9098907e602d91408003044483b805b008607e483c8001036e05f2121c4931e9907e60f490810392044483b805b20fa041400a803d0786117c27490831d76255c07980e705524eb48068115107609bc01a4001a0fe41f40828431002a000400987a108325a5c75d401390961f0c20d8013246d07a683e84cb20fe18542ef811120ee016c082804322823f8412181f903d23aea0fcc43103f1090e0df80150f86223c83885eb201a164c41f41f981e6132c30a92b483d3117c2b941e7ad821eac43781cb2229044683e81112102132c83f8615002a00f40f38fe103d206fc806883f0386164c0f285eb0302224475d92392d8107a6088908120fe41f40f38fe10c2a0f4c08284310086005483887cd22c2220c3d3858f2d823aec0c090832bba48d480241e7807a05d40e281e48223106401e810507a6079c7f0907d002a3aecb6087a10f862104088811c83cf) (q (ReplayFast.packedGroup 6 0xe60008f9d1fc2003c83d9079099e0054247803920ee12547a690c51d76096c02490a5007f214442a91610f5602fc75e4039808641f42479079007a00fc7a680391d76118c2b9804b8c4658a201cc00f007241ea01fc03f0087123c007907b092612447a691dd20ed010622c907e807f494c83e401981c241f475d80f300be00f400c9075037a560c0748a57302241aa00cc2d114821b92007c00f1e9a00fc0258019210241fc0008f9d002a00f405984ab095e41f483b84470c2a15142c580011f3a21f43e18f9f008100fe00c9081001e3d3483f84711d76013401f80f120fa41bc255806125ce41e422180011f3a0054929820520ee15140b58f5280830b647f040198086003c7a684af0956010400c900d00ce00047ce903920fe41dc2a293e92106196c3228d330322461c6d740678086003c7a680670962391414e406780023e740078f4d008612bc83b84ab20fa4fa42478019201a043c01e80b100023e7483f85450092111c00a804b00aa3aec81c96c10f4621143e083e729e64f02021c00f1e9a00f405b80011f3a010c83b8049003240340878093001e3d3483f8015007a09dc033804b00aa3aec81c805f089e1314154826720d607ac12f87f924721e3cb608079077a41f4030907880cf003c7a6803d0165010e00780431e9901060078f4d007a019c3ea923900824c4483b4041839200f4262804109ca00640078f4d013e005403b8ebb2d8241f450a8a9a80ef027c0259249218a09942418a7d22e1019e01e84c50082164c1a380011f3a0064806810f032e06e41c49074808300f4262800f1e9a00f402080b30042546a020c0011f3a00640078f4d150609c4835907f09ca3ffc83b8545013e4fa424280410e2229f4b34804b015e015483790391d9a09e45ab404184e200f41b58a2705861b8a00cc00f1e9a027c01e8019210213942d781cf01ce3b040d1802f003a04840588e3504ca0dbc51382c312924a3200cc00f1e9a11c400c907d007e012c83f86150996027c0008f9d002a00f4862848f095e41dc0248545088e010427d886d244a4854423887f1ea63e7c1f083e70b2241e47f083bb000a138c831856915560cd2020c01920fa41fc0078f4d08e200fc86284af20ee111c0008f9d0092123c92486150996062c00a80bd017603d48378077052249d47f0906b207207ac8f08527045100fe75d80f3009900660078f4d08e239142558019210200fc2d490c51d76013407890d120dd00fe0078a831e9900662d78a82801f00047ce80c100323aec00a907f007e41e422192b30f4e22043d188450f42212c23880f9210200047ce85af001e449c83b8545077a405c905858d07ca135c34285a4801f11c400c80f9210216bc75d907f007e41e422181c909ca03ac83e87f7154245a40078fe0807f11c400c80f92102072401e84c509ca027c1e5803f201a16bc0d081a3003a09c442f403f8002069c7ce401980023e7401e8e4500320f2c01f84612256019c0608635013e070c71380410db209c40d2403f8032008c27180a100023e7401e8e4520fa069c80681c300ee3f3c7f0807f007e42047b485af08fa457c308839d2bbd00fe07784cb007d01fe1e584e322ce010476097c303410106535809f005e0074090934a804700f4c004019a0fe000483c802320ee006483e843b00fd008e83c907f018a021c7f080011f3a151421a80230082420a043d07f00023e7400a803d02f6021c0289077264a5e7a062d07920fe00047ce8015086201fc278801920ee420c2a280411fc205ec06290811ea6214444081a70b1a4034012965e818b188c8a24041a0f20ef40008f9d0a8a01940208091002a00f47218e47021a03ec84081c9020a405c90580c50cbe3af409a87931ea21f143e682f120d6211444181eb07ca2a642c641058a8a01044268851108a22041f0858b0b8e12748d140fb9f3e458c7a9407fa0f241fc0008f9d002a41f407781a7201a01dc7f0800f01f6420430a807e81f716bc27285ad22d1003e2648015007a3914309807f210216bc26286212bbe0aa400781bd0ede0d5c83a407f8992135495a407783862a848a2811b2e4a189a033ce45007a019c25383cb09c6459c53580a10a6601dc03f97c281f33aec075804c80ff00047ce907f20ee15149e1913f0e6e2654ac490e9260600146b4844f02f63aea03bc0011f3a16bc06040678796138c8b38a6b227214847be86351dde521c2f885d10e2a0d842b64061a0fe00047ce803d1c8a12ac89c835500c211742309077210648d475d854501e241bc97390392c4219145de4061895644e427185212afe0dc4511404da0fe41ec0008f9d1d7600ec00a804d11d641f2026c5df20fe00047ce8ebb0076005401e84db009a0184290843100f21e843d3884b0f8621644408f9f1fc2019c8dd90791f46420c0b78421036a074432f87b920ea1a8415a406789b600f4290843120fe00047ce9077246a15147a9907922720d54841809f002a00f491082a90d92421426c86bd0cba27dc2c6406189b600047ce803b002a00f4722848f095612a42538f4d20ee113c03c87a1034e20d43e1900d1f3e3f3c7f082a921a20ea4831906f20ea0d1c4ea81c107061dcc842404d8a26184c83f80011f3a3aec01d8015009a01dc3d3888100c24cec83b40618002449c1aa85192f1a18bc204404d9d76) (ReplayFast.packedGroup 6 0x16c4987896a81370d24a694087868a019203fc62f038e084c10a9679091600d203ec3d3246901ee2928fea80f3080482b40778e4a3f1c938852b234e0fbc67997fa80cf014ca44406380c61b9c28b890f0bfd0196113800080c7243c59d40619d322b8202fc5e7214901369f78aae808f44bc00940458e1e194c2ac40438bb2511201ec8c9007a010c6da403d9b7200f461c8bbb008a1a349d28db6808b36e49578201007e33bca508c9e808736e401f800480830b741a281dd0bfd00fe6dc803f1a6253340c582fb1d420e1c01e8c39163e2ca464f80411b761b543a0937b0c010106012814d2a6249a201fcdb9004a23c46dd926911ae327c4158817007a30e4177910724c208049558257069a0dcc16e833f29dd00f60a68bbb007a36d43588209007e36e482b8004807f327c5dd803d1b6a1ac401f8dbb0eb205348d6803b19dd00f64648bbb007e36ec6dc803d004a49a446b8817193e58f41b18d30807b09dc01e899527b201749449716807b2eec6dc8cef1b6e00f4aaa403fa3de23c43628d3119de0bd45dd803f0c5e327cb1e881510521ab201fc8f1177633bc13b8a4f0d0236dc64f84f72a3100f646b8817044100ee38f81fa80732b4c5738207157900de2ec8204801700e410f92af001623243918431062231ac0008967008200ec01290f50232198c01f803d16ee01147aa8e791ed644f402191fb006a1e8401b805900fa4ca400181311781011601c800b0076009400083110c7e10c40228ec7227a1fbc44c869a808b00ec012863f08625dfa021c74703e64bfc8aa403b808200e40008311001610c4770803d007e3dcc01d909c8083002c01c92af12ce31ac3a3872300aa3e048b991cb042e2aac8aa83390ac211b4803846a807f00e410f92af12ce07c479f9234807b00f40b1815b0072002c97a896718d639441d78f86807b00e44b387471ca20ce201dc80d215100e6957800b086207bc01c865d085256bc1888ed90076026c04e8099013e255c7b98ee1213a434c866902d01d65bcc2678851244a45847bc8ff1065a42ec0dc981080771c8c01c862d255e07bcad796171236265201cd2af03de12ca011c1330305002e957804f2eee002c0278f81054219547b181f108be447c8fc96fd0cee57ea00cc72b01990056014802f1eb9003e8fb90c8801748d4231949924890006000848f007241dc005801908ba41f4007803f20f5000600a80231d76006421880011f3a00ec005803920ee117483e80f300f21eac437800f2da241ea01cc019086200047ce80231d7600ec01c87a3015100e60008f9d20fe151400a80231d76003c83d83bf003200ec2189083049e40e401e884507c2123c24a94c31e9900660118ebb003241dc512801920ee008c005800f20f600047ce801520fe4c942a28b11031215a401c84951e9a123c3aa8d6920c2081201cc015000200649928f9d20ee41fc2a28b11004606240aa97bb001e41ec01c908109a20efc75d803b07c2210c42084771186164c0d0900c8073006483b80231d76002c0008f9d002a15942ae818920fe155c2a2844f162100660118ebb001600f4841801920fa44c401c8fe12ed23d3402080011f3a0434841895700463aec0078015007a4acc3d087c3246e5d940df90752102289c8f54039801644c426e908312ae0f0c0008f9d00463aec01d800f20f6025c00a803d038a1594020922121021d5c15484d1007241d40e0804300c641bc97a80f11c2d010e83a90810016459c84295fd0f0e1dcc31681491b0a00146bf4039a106255c01e80c90c6a57f200cd08300023e740118ebb0076002c007907b002a131c079845700f21eac43780191fc2159407684fe803300540118ebb2106115c0008f9d007603cc03c87a10f8648e4278895700160f0c01e8ebd20e206fc806908109d2594c00c8fce8047002c011907f007241f4007907b00023e7483b8049077e111c248854507c2210c42092ce807344bc0058461001e00047ce80391fc205ec8a2900f1c923d34a3480c0807300047ce907f20ee1514007907b077e0124005846109ba00f48418957089a3cec7a6849507c2210c3e18f9f034e420480681c90096241489184c0801700e483c800f20f600047ce8015008641f400591451d7610fc01d80f30089002e021907d20f2003c83d8e450c26002c0238f4d01de124c21e976a808f431403d84b91dc9002e021907d001e41ec83c84cf1d7610fc0054043807241e4007907b00023e7400a80430c26188c312907f2102011c026817b1d76031c2218f4d154e494c428907711024ce2026c00f20f600047ce965f263a392480685970a01011e02186230072011c00086251f3a4c74b0c8919071e4872023c15b0071010e01c800f20f641e41e080011f3a005401e91451d7600ec83f80c708863d3455380c324a62144422907711022a242a2848f0b1a530c102400b801e41ec0008f9d002a00ec079800b00f241dc3d5886f09f6123c01fc49323ba3d3201cd079001e41ec1e084cf007200fc9ed87c4807f003c83d90791fc200e40218aa708620f04267803f00023e740868065012e005401e8ebd2ae63a948389765036a0c44840900d20ea4b5481c804708f221743c781eb20d627b492c835f0c12068a021c00f20f60f0426793dc807f3f8483c800f20f600047ce80151d7600ec506803f154d))) (q (q (ReplayFast.packedGroup 6 0x154c09b8f8107e60cdc8e78c1103e62e44359948d0d2e412c6a24143827a098c2e993d502861d246a08c7700822e420a1c13d255e0804295872313fe00943a3815b2e563e9451a91552c2e31dc17596cd061214ec40f842b11c23fe46a0413d93fe34fc09e81431a8600140b58b0502da58fc94b87250bb6007c01782fd27c6056cb9597210de242441188c292e9905b669f81431a863464348875111ae05ec69f816d18ed05ee63b813d024e04cc9e1803c82df235c0b6c15f278d05ae0a18d431a32162469f80050d2204f463b816d18220dc44788d4524d2235c43996f702d505b6ab38f0b1a8a235c36a874b0e5635020a1c143027905ae01e814d07b630d20a1cd3f235a050a09ecd191a7e349463b813d199a2e440a3c3d90d5e1a5410690cb2d1d04f609e8d431a3234fc69283d90d5e31dc5c88695041a1944457881f061e04b41a08b04827b349463b8d3f0d5e21d2020cd430d1a333402096e9182101066a18ccd044e1cb434691db2b220dcc4ff80410279050e5c88ccd18ee186c6a0814702860b9480f415f841a2e420a5c37105ca5514a4c4149951e34fa0a3cccd0e66089cb05820d1532350c0a48823028e0c520a4c8172d1d051e68c868f199a089c1b98c772c1608340a182dd06862c1403a926d04a9050e63b8c11132e5a3a09ecd43000a34fc6a2926911ae205c666813598ee048e45f94dc823739c421c8e6a816b174405a91c48223553c332410f9686019e1068ac080c701340318061872e01365768067021e01345738ae1246a04f40548ae5065648d41e9962f1e3611c4adc8ae2809b2b840888add027a01841ed804d15d61c842ec91ff263e2b8c5578ee710ee1dbc455837113a62b12087c8c900ce2b8456f8aed15d6013457380a915ca044456e84f5155e442c46f88a12d35019e576806715be0444087406795da2324575811100cd043e247810f15ca02a42eb8ae7009a074c575410f95da04f40918add091e046c57387190e921ca4957820125d2123c08d8ae70eb23a4c08785e1158a2b8c11681432fe9019e0268ae70c5e2b7409a80a915ca1ca439184010bb63184990919b00ce2654b508bb311aa2b8c8889149277e13c435b8ed723121b8a087ce930bc2043a0a1c6b715d604d40268ae701522b9429986c315d21a2c8da908d11be177c450930f2b322b7a087c89515c501860268aeb0e721c84088806115d24e8436186350eaa145c37090bf23110186572813d02222b743ac80610b7617542ed8ae315c217841ed98092b462abcadc88770316064423888ab15b6414c60140618d0e18ac0268aeb0e421dbc1b88ac50d62043c969864907a6018209ec11115ba048c09ac04d0b062b9c0548ae482232324575804d15ce02a408893090c8104464648aeb009a2b9c088930915c104464648aeb009a2b9c97280a915ca1c8c487862f246a5cb403d810507da2ba45718df10221046e56f85c70c7e1d6408d8ae7009a1cdc575412391922baa026c7490246013408a8aec824700144788aed024604d45714123800a045c4788aed15b61d740918005004a18fc4788aed24d2237c450929309e25c7c1728371121e041c8a3928d15ca099c0ed8fbe826b0dc40028025121e225429c8ae115be172cb594123800a009493488d52222235c48786b706322b944ed93bf15be0a6c5714067938a14b498980672db104762ec92a282373fb4574404d95d60014012926911ae229c562811b009a2ba208dcac50c7e0014012926911ae0d8c56d8f770c6a1d1408d8adf0b82172c5708e950409046e5f78b850b862b8a08bc36300090456478800482232b6432e8aeb000a2b9c95793b5010e2aba087c5c90b862b9498f8ae2821b0c741a2410b8a9a3a42082d6630cad03ee1eb88f681f3242c63640f58c621962054c0a9255a02a42ec948281e7173c078c6b3117903b6b778b2481d706441f840a98c5e02a4075862f01da59a407885d1290e423c44b40f192ce03cc06980e30a163692076c0a90c5e517c076924301e203cea3a848c81e318bc4b387232afe521c0cd83592de903b6054862f01d7071cb1740a98c5e1954317865701d618bc07685f1245214cc05440ed81d21b1c317979b019a03ac87789670e4657ec9ac82930dce147c30f8a3881d718bc957904d0caa4fdc9ac95fa81d3057c53f40cdacce25ca007c00f000103261088b65169e083c5c140b7ad9e2f6462a8207197d02ae05b80aa818f2bcc71d403997aa00e2062cc192de1030e57990588157175424393971e0e1f943f386ab0d5207f40cd870f0d921e4433d85b10156140a060c76b0e0e0da205bc487016d02ee2e6941a816f175405b876f06b24bba05bc5d50e0a46f42d880b7017639ea05fc0271c7d02de38285d50b6246f405b80bb8a0a145c52b8f510dc102de05b85d5253e3d2205bc5d506de02ec05b942325f63cdc17280bf054e0a7c05682651ea219ec37140bf816e17541b7876f25f63cdca1180bb017e099414a88f4817f0b94383836f1e6e0a8c7d580ad144e1b8c2828c18817b4a5c63040b781760dbc2ea85af08fe02f43b7836f0e0e0b94839901b06d229240568517016d02f605d848308fe16bc04f836f005e00741818f9b20e60da452482e7015a0a9c2ea92fb23cd02ee2ea88c106cd02de1b782a3054e130c1349068816718d449d40a98ba2) (ReplayFast.packedGroup 6 0x8141008005125600945d4960706c62e2a0d0cba716d206840128b7b000a186c05c80a9246a4abc20082012b364ea20d0c1a112562ea20d0cb69174e49a446b8817034202e40548ba123ea2e74aa3819f171506865d38b6924d22354888972f16a60dc417292ad174224dcb7b8539173a2e7c2bc89d8833f22fc88341979b0a35e48fa8d6a830347d468a416d817205b44648af1015233545bd8cdd19b60d1431b812d17f2081c782416d817233740548cd513c6336c394924d23ea334c30d89c92506334466d80a916f601ac66c816d0d1a2fe43598f1c8173067c6108c87032e46b466b95cb034e06847b6806b103a463443c88bd032e060468d836d034235940cf89e50156010c7438d6d1ae602e477c4197833e069c0d08f6d1afe01ac6be8729032e207c4709269233643a48ff89e50ecd065e643819719ae067c3ff41a9804a49a20d3c1a10b9a35920d0c1811a360db44dc819f1842321c0c08d1b2a8e27946ac860b00d635cc2e38767103e065c965419f9442060468d819b85ca0dbc136819b06024a320cdc2251c69065e0c083631a35060e8f381a08303321c0c18181220e205441091ad1afe335c5d1889f0c3635ea0c0c1811afe46b466b837904020b9491d92ab17463cec12b96e1210e3b344168343231a280c58b4183868e35fc6be80df004a581ca3b8201024e08149e18e868303308490b8ba2817315ec05c40e981d24aba0bed6051a05020e0c1808302df05f40c0408385ca020c80f816e830727f4a4c84e10c6e0b947c2817d0302020c8ca923507f61b2480c9221068a04fc0928752830327f4a4c84e10fd905f6195923482df52644fe84e11f0a290c16581d701cd05b64fe82e51f0a3b14941962d056e089436291d682970534251803c811303f4464808902ce017c095c3450c6d0436113816e80bf232465b810d025632cc1b1805e825703f44d781f7119202240b38b71196e0094642858900ea3554780410d919232dc012808902ce03f44d787450daa32e4095872327b218b410a821313fa18dc35b94370bbe585c07b810d0ae904ae464816c811303f4172897315ca03f41728089203e03f417289fd293242240eb8efe8113232465a8b7115ca03f41728089025658b40a582b706e6319c07e825704da0104870890112d904ae07e833f0c6d022607e837115ca5bdc0c08cb325f617544649413007a053465b8cb516e21a340448c6702fa089c84940899952149407e88c9196e1cac5b8868d15ca0b944d789ad06223c9c58f81d7067e4d9c0ad874b1972010420282dd11ae23544f4819103ba0dcc1c78887222204ac53a8fd7203a16840448f8d0cf617a475486bb242506064648cb701fa0dc40028c3100bd05f69da87b7255505be16e82cd000105ae95283710d8a4a4430782c905ce231207ec0fd119232da07ec16f02fa32cc002874117da1ac40b58cb50d0a1cac4d786c51a0e0e7c7ea81ff0efe01041d084e50eba3c7452680e72a4255241e980fc82fb05bc0bdd7ed23de4abc481839526ad05be65c875902d632d43958bed02de32cc34286b1149a3c741e9814d2a4255240558e0682df05bc91a416b82f632cc002816b02f726bc340899502df0f4c5f68cb90eb21c64317816f19264abc100815e82df0f4c65c87290e920fdc200941308d24be4b42415f845a34dc117405f91e21d2465a815f0c5605bc020875d0e56009438c89af135226b465c958d11ae237443988b502f61ac45f6837105365bdc654803d0a4a1bb41ea83df119a321417b82f90a1e1e34949884d0d6e50dc02f866882f71d240af83d302de010438c90fd204a32a4703814c82df324c3578cb7004a23c49358cb882db32dc0b5c0250daa32e493488d71966045c0b59711274a086410284870a2905ae35893a517d9057e65b80250e3226bc32e872b0c56057c3af86b10d5e1d345f68c9311ae0dc414d88a710e65bdc654864d007a5a1432082010a4a0cfc95588cd0e8e056c9bd82eb0671057e5268cb681fb461c07e89c4829318bcb2883cf091a039406980e31d1d050ebf682572ce6240a09ec07f10150236807808d2d4e2dfa020c135172201044648d43028634fc09e96c5007904f60208b911192350c0a18d3f132a18b409a946d027a14f4ad793470435050e09e8ccd18ee1a4c2694041972204f463b8d411192010209ec16b027a5cb409a413d804a3504395874d11ae229c09e803d18ee04d40a1820102922cb40af8d3e829334949578148828700943a688d7102e04f401e942718ed04f663b91ad1a8604f40a18d3f02de00944ff94af24d235043408d44828704d48d68d43004a31dcb6290a31a8208043958fa6827b31dc09a89ff027a34fc762952e827b46b46a18025024e31dc09a822b1a96349209ac8c91a8604d4b1f8d19027a3504345814d028600f209ec1351192350cb1f816d007a04f44ca83d311ee31da0b6c201255e04f20a1d41b18ed04d609e88bf18ee23246a18d1917221a5c0a1816d1a821cac3a588d7102e0c3ca97813502da27fc0eb8f272ffd05b64648d431a322e4434b81430ea2235c40b8c77027a18b49578201026a1d1418482eb26d23f943d241359192350c68c8b910d2e050c09e8ccd0e5a1d2c46b88170269050e0a1816b9192350a0a1c13d0e4634644ff8589160a098c2958d25255e4f840a1931d2e3a)) (q (ReplayFast.packedGroup 6 0x14dc4c780d7027e1c942a8810b02c21d1c9d5801d05fe00bc014410b8a6e058417f87471e6900a61d2833d2cfa1b9200ec53702c200c400e8029005e585c7b883ab0565042606b853700620074014940b21825b9c39285db19e6514206bc031005200bc8e7810b23023ef406b801d005200bc084410b803a00a4017810b048631ac8f386530455090e0b08029005e00747c182ff2caa56a2085c33f0215087e11b967d05821b9206bc031003a035c5ca410b85fe0584018801d005e00a48e787472756595c21480d682131c8c70094348207042c0d040d5843e035495282f31fba275a06ac96720264a9450a8967073e1a0408180d50dcd040e11b937121e1035606a89670542090c08481030e821c8c15583932952568419e855f02c2195432d90310c62439c0d0932502150aae38886548543259c34092a501aa1834985842e843f259c1cf90130cf64a9444940d592ce47c2006c76722ae207c177830f172e081c60a400b8e8e1c8c214800d043e18b4ad8801503b6002c48d831b063e0c8c06a8a330ae6277c9254293852636c214ec62b0d120df2149cb350af63732148c42727562d742b842879c421dba13ac1ef2e8d09c63ac803a84c30ddc0b5424f84c2093a137c78b0df207da134c40f00ae0a9a058cebf016109961d9913484c317b409f842f2ca614ac8e8424f849e04fa12fc5cb041a097635783dd119d096e88b9045054d09660998c68848b1d9496b423f9d0608fc12582451f15093e2958f5a845f1d9c817881f134102f6883804081330264bd580bd106d02161768085128508ae32a87232c2e1d1c70583c7006905ae4648115961605ac583811501d21b0c584868d00f1045612781bb045e237c45088d704562bfc0b58b07022a2c343ac8b0b0e3202a40208583124a3d942f08ac91606225403180bb1601093e11788dd116a235c439816b160e2c2c1158aff0e4604545868911015201042e3862f26125cb491a8105160213b458483d307da01ec2a38b030df237c457780e90d6e144403c422f822a2c349348b0a845705ac5838b0b0c5e08ac7b181bb0d2e01e2115c16b160e18bc1158b01022a2c345859269045e010403d86cd160508be0b580a9160d08ae0b58263160d05ae08a8b0d161608bc93488d70eb2018cab38ac906e228dc58087251cba352c57f41159616018c1158b07022a05aa121d2a520261c720b5c22f2e5e2b241b8873f122219f457f816b13161dba117c6850d222c24b9681ba845b00943a6422b9616018c11580a90082098c8fa8b00845723c4391873f246a584c179891f2fd908a61758a34844b463409142218c565a3c10686891e490856106830f0ef621ec40e41bb8442018c0dd8b1b042a02e4478802506c62c7457e88bf2c0d08860dd834515e201e458d8215017218bc957979b0c364fec12c8b188377085405c862f0e4601ac0dd979b246a46b40318af100f2186c11d8b1902de089c565962f000200ec3598b0f094e12b48c486e6842b23241108acb00c624ac58e8b1b042a559a110c06312562c741108b1b022e2bf499b807884430dc4031863f122a51142dd871700f22bf410683770d5e2c3cba281f916224db458942158d2601e20b7c0a902dd06ee05485c916290456106807880ff229c1068e3280f32324021c0431f6e01fc0318abd00861d945608115158601e455f8945022e2aca08ac043022a02d42e48aba822b2f840214079958201fc55e841f1582010c3b2806300fe2af496b8201040a010c5608079156e18d45c28be080f3010c29e85cb0b7e053455a931f1571010e4648ac100fe2af40218ab50d5e001403c82048087018c08a8ac100862b0c39a8215155a0dc479596f715722adc0dd838d156508560218ac3042a47bc559421580c601fc55e820f0d620dda021c759022a2b04031807f157a1c6c0218aad0d621d9c40f91ad29be2ac2021c11515823cac55c837100fe2424a228043157646b4558834f0e2e2aca08ac06300fe2af40028025022a2b0c3ac92692ace235c5568a3706e25bdc55b411580fe045455e407f8152232410a807f1dda084e98481a080ff2b04031807f156222fc9d4407f9582085403f8ac300c6088446b8817042600943a0822507364a42112c8bf1461084e396872b15622afc31692af2a76084a110d19b0ea21cb40128ab080ff4abc56092e511ae018c1008f031566205c10a8abb12121724a0b830f29ba049c558932b156a1acc03f8aac842b2b0455b8abb23ea018a109d609156508468c48edc83ff04e409b8bad155650aa09ec96702790316bc080c4802b007400a41fd9f52266a0fdc12f14b507e67c2829a83ef172c69641cd8e1207320f9d75b2de907ae359911c83d343d42ad41e7815627aa025c1070095076e31c8eb283a716fcb4541cf8b7e216a0e6c7032745072e2e69000838f0c846ce41c1af9e108a0dfce992b1106f62189232801b0034ad541bb826614940c88f2914764c6a0dbc33f21b106d609681a78b9206b20d0c8c9028501fe17d807f116d050e0d08ba716d2081410081a7017206d45c59107102a444441481b7004a2dec396814317520de4b8d80db0eed06de5b49107103e2384b0394a10e9a2ea45bd872b0daa2e920dac1a701722e9c0d0820504022e6c38c806b246a18bc1e9805d02be2d4c10996791ae9069e5d381a116d2) (ReplayFast.packedGroup 6 0x2e44ee872d04121a5c4a740918182024c04a80910156143c2fb81ff000a253c4d98a012882081ca4c897c83ff02442fb80ab024603040498095035204bc302895f1382283c1069440825f030409181a90c0a2a5a048c123018204bc0ff8025035208ac10f894f01224aba115c0b512bd087e0608025027624e44a389231376225449e41ff825e030400281ff129d08263a680c083ff03040548927128e47d4984893c83632704a208a0e8123024c04b80910e46447ca618f7f1ee63cf412485a9074906be3409555035504be06081232aaa5cb40d5412391ae048c0d7882b025e1c9444a85d30362292c15041b1905620040488095043e1b2c35893f3051504be41587db036207fc09789f52812267a097c0c1000a20ac3ed8093012a08244c9812f0b9a3ddc1a8833f1f12258a104c7db012608220ffc117018106c6049809113663ce452941af91ae221c0608093012e06bc1158363000a06c453341af91ae20ac44382a50402205c0498097055e0d8c47882a103fe26e40d789f9141e4bf402042af818200144ee94dd13650a96443882b01820abc11582a1000a23c415242a193665024500422b910e20ac049809704560ac4a0482a0854b030415281ff818200944158801012202541b8821f0d961ac44e081ff20950ac6443882b13ea502411542af8182045c1b680c10126025c533925b14a60a96b7b8204848702a431793091ec61772091c24317ce235c054808306da221c40b87db055e02acb7b822b02460a92157c62f0e46292c0498091012a241cb1783cf055e006c2d48f30855f58bc9578273248a41a491a42a58126024479c89d08487235c44387db0126025c0488243055e02a4020899305620dc44788a0f25fa27e4b9382a48563264c9578969110e205c4008093012e024404a820105160c243b286b30dfa27bc2cf9651090e27e2157c8d7048602a40d7c8d71056502402f87db012602442e481ae855702a404142a59e7227d2150d25b13f108ae04980970455090e4158093012a090c4c697f71325090e4159409102e048c4e1422b933e496c4d2421f8182045c4b4940912c507fe2e189a483eb1c6cb9841b1a4b6294a0cec1d51d69030646480c0825f173404980911e7204bc0d840c1937a03044c281f5012202540ce836d1416502441788050d96087a0cec0c1130a06740fa8093012e02443b7957f0bae29bc52e925b110a3ce20cec091012a1c9439189bd14ba2a4412188070d9503060fa8091012a0dc44a58a5d048620c40ff8a0b04da08acabf80c11c1e26f40ce97ab02663872115c093012e0244537925b111a1f841154243812602443ef822b9e7226f210fc0a9152108260488f3883ff50244de41f5919207d44958aa883eb07fc0fa88c9137a29bc049809725fa1784444888d1116463441988fd2812282c1b189e70e625aa43ba83730d6e331c4c2956d12b504be097806283ff23244de8a810b92082455487590126024438f821f130a08ac3b388e914b21f84404886714ba06c40ff96428457261435986b1148a11a4548421f84122aa43ac821f112a297210fc09301223ce452c87d91052502450580ab148a1abc09e8a908413024c04881f5119226f49478a0b281220bc418880510ca1f7c2e48f3903622974093931303fe1c942e9916f130907fe1e98097012202543658a9103d6100452241f591922a020c9c8e3000904ee00280250d625cbc0c9820902761bac1e98025040204ec1028ec315ea49bc3ad875d16de02ac5b341df9142185a0c9c005004a5cbc35886b9027717240444137832a0c64371412b8e4a562472f4125871e355a084c05b2a72064c243963081af259c19b943f0069027e2b98eeb0add02764648053000e04aa04cd28b054d014e0299325234e2a2c02b930906e23cdc8f4853b07a20b9494686a10dc1015e019863d00ad014e1f5852b220a469c1b8872523ba014c98e90d1026e3ccc15182a703e200d2029c1dd03ae469c8ee83eb07f614ac88283710ba6154404c8ecb00a5026610e81f500af09ac00d405386e20a940ef90d501ce068c01a842702aa04942b8401d80b6007409d402b8bae1552003c10905fa0bfc00380530056027c01a83cb2e5604ea015c1090e220bf417f800700a614ac355809d006a00ac1e19729027500ae08482ff0e22001c295872500ae19543a3802a80af015c08487110d56027402982fd05fe00d43a3800705f607fcb908fc70d4a1b149ff80992475015e08482ff000e04ec029c00700b2014a003c3712e4e001c084821f0e2214ac3c29139264a0ff4b8890ee800f087c003805d2649001e10f800700ae4c9200dc6a72a221aaa003c52b043e1e140848205000e08ac1b882a5054e4c94b95801b05f61d1c29583fd00a2035c499857102c60c7450c8edc800f042417d821f00360bfc17e87110e8e0dc42e98eb920864c4c847951d000e0b9c153422b8e8e14acb1c8fa0843f042417e82ff06e2087c76580350456481c991923b05ca4f3210fc1090e225d6c10f422b87d64c9210fc10905fa0bfc10f96cd0439087e08482fd0a61042eb038d22821328d4172862f0c7a0dc4946869f0dc1035e6b781bb191623cc68e405380a648ea014c53702c2263c014838f005e08dc1d68c6a80531d1c29b8161131e4eac22e82ff005e087c19e401d821205843a393ab08ba))))) (q (q (q (ReplayFast.packedGroup 6 0x320460585ab18fe144c2a689e91906054c24380ab0dd21efa121c167004a090c0d488d70a9a4f1a121c167125635ac59881312ac501761218201004a0174081802504ca09d649594fd0a3509960038be484c32f942d396071811040eb9786b11911017612181670c7e153409f805d04c20b941b88ef504ea022c0814261840224ac03580250a36235c9e38c81139e2f9202ec2010c7e017402a913f132209844f2905684c3013c00f813f264e0b9408142438c7e0e2a119c233277908ae1ee820d0d5e097c37d86fd0c9e51e40fb421f8eb24b8210dc533084e180c2b542139bda377c1a78d4884131d642529571051907fe3588f0883d31dc40f3c92b003506c64558123179106be7c297b283571b1407441939b5e060e8fa8133292505ae3a688d7102e441c0d88d2e82bb47d45dc40238306533200dc01b1192376a00dccb10036312401181931ba9008e00d8c4902d635c491a930907a60fdc6d996610045006e0ae802502d635c40028dd5255e48d431781e907ee2f2c00d868d2dc2086c6ec415d82ba37540d78db323ea06aa0d8c13323ea0c3c3339380835f05ac04e8d7082bb1a8c0ae94a11b66001c67f416b82d62f2c4648ddb0d2e1d4446b8817035e3754658820d220e045c69e41af979623246ed869702d61d4446b8817035e4abc10094dd196106be95788c91bb605ac10081b1166e32c40d78dd90e5604b4a4841b1979623246ed869702d61d4446b8817196208048838d3d19fe0cfc6c841af99fe18b45e588c91bb61a5c0b5875111ae205c95782011962441c69e81af2a7636ca0d7cbcb1192376c34b816b017632c20b5cbcb1192376c2be86970b0636cc6e793231f8e32c409383d302d600149e28007189106ae0548dce82d702a46ea40238a7a57d4011415d919214f46d98cb1026657d46ed8005143e009433386f70e9a04be3af8a3711ad045608a827d0506393a08ace3704f638e2087c349004a0b12076c0992f7d03066c48b76816b37b405a8dde810f05341bb406781520862015c0ed1686019c0158b3d01822c942e3808702d6018c3578376810f018c0438ad501822c940768b4300562cf42e3871f23de0d8c5a58af90eb2545c078408781822c940768b430d5e019c0158b3d0b8e018c043826081db030449080ed021e0436317979b0732526431b919513fa1c8c8b792af020a043488f8e13068a0e440ae82491d46406413285b90485043e06080ed223e4c244a9410dae2e4e9494440ed8c5e03b408c80fb8d8603349ec89732bfa0d8c8e940ed80562cf40608b250376010c317806700c6043c0868b4b01da0dc41729719054605ac12b80fb288103b60318759164a171c56a80ed0d66026c01d837715f254ec08a410f8376019c0608b250056018c483808702d6441c40a88290a9603ee0c88b35112a2cbcac480fa821b197436288f103562be2033c201255e019a060c0630182043c45f80c18056018c38f8043021a2b54097811523de02ac1b1954716962cd4ada8af9165e053439882ed29ba00ec2928815103a1ac445c8879168618a406083491df104be0868ad50086018c883881b102a207c4559191025e079c243971102324fbc2348b42825f1d741a3806315aa00ac59e871f166a16f40fe8acf025e2cbc3b386b116860644317859d264211c4b28412f80562cf41718b4a821b00ac59e806312420dc429c89172dee2cd45a58b2f010e05ac883881523220b8a043c0430f2e0d8c08c8af9068a0432015c063124202a45a1802b0bb2144c0438043025e0d8c0b59107103622ac402813715aa0b94bf141378d624fbc08c97170d86095c14486e2825f021c490802b0bea144c2ec80a915f2531c1a282191c76292c4c48137074e4142043c0a900cf2d0c0338062805702a45a18b2500562cd42e8808702321abc0318043041a048c457881f220e04541b6836314962be41a28e3b217a0192043c6af0152018cb8b94cf008606ec10683d90d2a38ac08a826d06c6292c10c83451c7500ae0548b43164a1abc031859300560d8c021816b041a441c40d88ab02464e9c08c402ba5762d2c3ac80a900c62be439882ed025e0464015851927da021c021402b964a2d0c0dd8b5f0a4614940158b2e8357010c1a2974100c904be57c8b2501522d0c03194cf0086051c0dd41238d1252ca060cf630152562204bc1272055025664c80a717e5024e2538a6b1dbd02462e485e50c31023e39485e514ed002e04781230182024c04a800b000a045c0d488f10361002e00581230182024430d81ab2aaa253a047c00b018208040478005012e2a5c0fe8204812f002c04780c1000a048c934861b03561a344a7408f824603040d48091011e270436a812e8123030409181a9004a002c54b86d503fd023e10680c1024606a4478895e80174abc10081230182023c04881af0402024409180c1015255540d5862d04122a148858a2d2b4e086c367800b27f5024605480910246030404b8941128e087c4af92e524ca160c109893c843f03043a48093012a0354493837f288224c2104c0c10352087a0ffc74d0e5606aa097d4af0355024609180c10126025404881ff0352181451689c112be442c54280a9025e0834a208117141d07fe048812303fe02a41048123043f0304aaa861b0355082606081a1125a251c396933283ff030400280910246) (q (ReplayFast.packedGroup 6 0xb9439180390b0239d2091c2e50e4603c401c872520ba160439480250432037c38087071cbe0eac19e816316fa1c8c17284bf12a22dcc50a874f1e862f1a000c7210e46086439283451bf638ec0008af3019200e41208005177a3d5c5b940f181be0b9439187210e4a03c410c812300ba24a45be8e4115e600145de82bf16e5048e0788307151a4daa078c7071cee037e160823b046e007c01783b70e0e1c94bd48141075e4c0205cc6af1ac501ae40b82eb2ae9017646480f10172037c00280df01e2005446c80b912561c64035805d02460dc40c088bd02da1abcb5d81972dee349a0c0c5bb1dc605320b6c0df0e52048c07880b900ba005446a9111000e04f406f80f101720174012959d027e15347e8413d85ca3e1419f81d705ba0dcc1c781dd234204943c885df28be1b7c387867b1f9a4cc2091c0df01e224ac05c8123022e005446b8817004a04f202ec05d03c206ea09ecce704c1048e00a88d911ae009405c87190d623c2c03580f32e160b0c63f8c81190602ac23a40f181be1c640358123002a235c46c8817027a02a40b681a1040e58f41878181243203c45f38d12830309dc0d580df002a235c40b81a12c7a4abc92280a9041202ac0f181808413037c00a88d7102e0684aba86fd2c7a18bc1048d1f026a3fac68b42098266037c00a88d7102e0684aba86fd0c5e0824a9d81971fd61122104d53b007906060c0813482db02a413b801511ae221c38c806b01123d9463f8be7255e02a404481ab191a59446388471090e08e4641413d82da06ac05480df0246005446b8817004a18bc09e8c1f23ea306c95782012a76098209ec0df0246005446b88170c5e259c39195350cae080418482eb1c15048e091813d02db04345f2413d81be4abc10081230c7e06ac0b694a1021a068430d82b48247037c0d5812304ee18fc0b680a90c5e04f40a19413011232046468f1b221201ec64141438c5e195c10080a929424ea430d959a827b18bc32a80df024609dcbc6962e824718fc0d5816d015218bc38c806b255e080432a94a307a648640918225294203c40d0861b28d5048e646820918fd037e06f83631916037c0a1813d1452048c6b487250e2e4a8a091c13d024635bc0d0814319b602e406f806b0a4a24343cb81188287309409e80b91916336c35881a10442186c08c413d99b6037c0918d6f00d602a46bb85bd021a309464582ed02f6361439885e1034200ecaba86b3102a357488891912a8e1dd46b486b72fde515206fc13d184a050c08680de828704f46128123191634746b7936d000e35a209ecd1d0286336c06f81ab015235dc091813d1add050e64581231ade050c05480d51aee36140d082072c7a064406dc8152baa036ca2041439916048c6b780b90d62083c297413d869e3612091cc8b02463094035813d015235dc2e482f719b60bb40a180ab1aba1acc8ab973f024e0d546b4414385ee336c09e80a91aee17240918c250e3e01ac17c8d5d0d6620641768c252aea050a17cc2f719b604f417c8815128626dca6e812727d635a217ccd1d05ee336c41483a311b6361217bc13d015235dc2e4871f0246309406a81a1040e0bdc68e83770d6611a46ae42f78246309403580ab1d42419c6ae413d8246309405c820f0d6201ac36d8d690a5a174caf195d3027a17242e788031a3a35dc6ae91070a26206c4558137034104f61b18123184a02e4107806b19b6037c0558d5d0b9e537440f81f48247322c086812305ee357468e82ef00d602e4357973f112a35a2091c2f71aba04f405c86af0f2e046403585cf082622ac091814285ef28a414d42e7ad6e010216cc14b01110ae615c8cca85ab0c0487941db8afa076a166d7592dbe5cbcb5e42c98bb2234c286978683571b140bd96350355030e10c80c285871d6c94d42bf8afa02ea15ed4430c310abe50282ae84d3542c13442b796564c8ca4742b58d1a1a5c61142b3a46a129cb1742b1802a4df2157c0bd01110aae7ed86e282df441ca56410d855646b41728f850c6e0cfc0b7901f02190a962c185771b610a8679d923a82db05b462f42439f0a5264adf8242851b0dc4391820524761dbc25c865a8517227450141ff841e07fa144d1570dfa1e0a13ed2d52f221962009c65701521fa4431801284eb1764bf24265802a235c01287191176412c3ad801a845b469c25f41db8b0600f200ac0250ea249a400a81db04ca08b40f0897f16610996003822d84ea00520edd2bb002b23c4012875124d209f41448007002a076c1328b3f0376161c6bc4015851209f40128751045a1cac9348431002a37942c38b491b062a94762428984fa001c0128751045a1cac93482330b060a2400a8c59027637aa144c0b90276309a119cde10276313a0edca870b0628ba00ac52b0e4a413c214898f03b608cc00a8163051203647e98610851314ac9a993611f62577213ec0250ea208b439592690e92565c3d48f2f02b610a44c7947b0a663bec77b427b8e925b6c09d8c3c84eb471c05484be84cb0cfc78b92ae8487526474689fc83531c948aa95e12326155a005c00b0f11054e0059286802f002c00b41038016484202ec10300ba339ca63820482070094081815300ba09d423980770409040e0a9805d125601ac0128c8d0352235c13289cd02065c4410284870b86320a0a9c1670c7e24ac0128243191a) (ReplayFast.packedGroup 6 0x311c67e954f0d622f240f495b50075019602d88c9011633f406f80ff1fca0464bd196f717920ecc03240ff81be23240548dcd1b6217dc02e82a519fa0bb403e957c81bf2324054954f19fa0434623880f02f656d401d8bc88117016c46491bf1256006c04582050402043405480df01fe52849d493090c36017434585831b9503fe0548cf917fe03c467040df800202a408682050bba292c0ca81488117016c49585f7003618bca51805d0152076c97288d710e602a402e81db246a050c1e989ab19d9016e00088c9195e0014655810d17d646fc63280df193a02a4044892b00361d6439680ff0bee04542e2862f0af21d2c46e88b50fe6235c439805d2a922dbc30d8cad2f461e741138c7506da292c02d81230cb6080410b927b04aa0154142808b1e9d048e1e984ad0a8e1874352411ba46a12b4b17411580ba1a5c5b740ff800202a408689a7040a1774525814881bf02a4044810d17d624ac00d80df192203c6078930900b903c63ac84f500fa129206fc92b0036551c7f28c75195a1e745b740bf87a6057a045c58324d2235441088dd116a1ca42258439230a19bc3368773212d01be6ca88110d6230aa02dc63d005e09cc18082d502a25272028c3dd205d009e0548d98801304348e440018282002402d92cd00de009c73a806f01be016c00087230ed61c843928051017e395471f808b049a2f045bb8af302620a7c015833f2dc102fe013806e80a3014400484610375022e7258e750e061c043908e6f0cfe065a037c72500de04fc000876b01160a9c06f87230e4203c2045c06f222e0022037c05101be016c00480010ed21c8c380876b0e421c140bf81851c32387c47d824d17ae19142cd8e2480a30024000876b00de5aac028406f8a860022028c0091e76002402d806f030a05fc06f8051011602fc06f87230e422bca045c0011c32387c141800280a3017400487230e021c84392870518a630fc1c283db1c4a01447f3857080df037c02d800900021c8c3b587210e4a022c80782a7069201bc07840df81be39d402d8009030e1c8409140df81fe016c004818701be3f2408a90d681bf03fc02d8009259a061c00087010ed61c1406f97510ad60a9c14f84eb059628f208ac0090e021c148f28fc881ff016c00492cd030e03fc35b80010ed6177c0e48f51053e045476980df0c461b9a08ac0010ed6016c00492cd01fe07247a8829f030e1c9408d812b25a20452095c92b15ae1604620411b8236002420c8e2c8237016c00492cd01fe07247a885df030e046c35b80271da5046e000876b053e1c9449580271caa38fc729827915ae31040988bf480df00243928185027d016e02d811b0012000438087052f5205dc037411b8012000438087250e0a5ea4b6e811300df15c423086e680b7398402e805b1cb6110472f405b80ba016c72c844d1cbd016e00487230e4a5d5a004c00900b6046c00087690dce1b847bd904d0a3a04aa004c05b023600043b487050dce1b8428e80092d46181c3c8400980021b9c08d912d00b60004373851d00de1c8c368922d0011050600086e080df0004370806f0d864dea037c11b059e1adc2ef80010ed6050414f806f12ae4b1a037ce410e461c84579892b00dd04ae3be82d1033901bea1b80b680b7016c0b1812b00ba0754221845500de144c736405b825601740ea805b0375058e00086e70e0204ac382811b00ba075422181630ae2016e22c805a82c7009c39287212b12159471481791cb504ae701811b00021c8c392812b02c6395473484092eaa0f0c2b2848f1c2a4304a858e311c5a05d40b48e3e82c7058c02e406f80ba1c8c392840900dd04ae737805d088a39d208dc7010e0a15ac09581bd0376046c289805d0e461c94204816c823706f4095805d023605b60c0816c8237074409581bd037600043b487230ed61c9420484b50786123c46990c12a1609a40ba97af0236385490682a921610746095805d037a000472a84591cad05d6128824b1c8104ae38087050ade06ec28c851d152a06ec0de81ef025605d428c8001020e1dac1dc81d103c904ae39187210e4a01740ba812b0a2610240f18e5e82eb1da43b581752f620a1a0f7c7010e0a15ba0b4c28302d1078e2278e58837b1c0438281bd0add075600086e10d8638143918721125106f60dd81d51c0600046fc876b0e421c940138df50226571c9a18df3054e37dc1418c4d037a146402e41d59bf605e4bd341bb80021b9a0d0c25919e1050600087230ed607bc0a04115800204547088e0904f2383a08dc05d0e4a076cbb0405b8ed21dac02e81810236016c01388fa832f198c08c4141a51a086208dc7230e4a11747f3406f80de050408d418188b2113c735416d9cd2058e2288e74828305047338dfe828310dc2228dfc824700941a2410f87ba1502080c0e301a61422063c3b7075e4cb2000c3b70002398401282e50e461c8410c80c68003186c00040df8e461c94534813b15a10006381975b01be000408087010e0a453c123856b1ef62852078caf31c31037e00087690e461dac3908725038a0edc06f921b050e043c73040df81c61c043b58705296207542b740018e060ba4000975b0bfd0006390872305ca08640008af3076e38ea000c2e501be03c400087230432009472082e501be03c400087230e4a02dc09181410a0e53c20a0c0f1004a))) (q (ReplayFast.packedGroup 6 0x3fe02e80ff00ca035407b810b112a006a085c58325ca23548889149185e4efa07fc05d00ca035407b85db000a2f3468080dd8d2e037207bc00501ee2f3434b82d881ef00040ed892b000a4d241b880ef2332006a077d2e511be228425040d580020dc43b780370402252c03280050e92017406a8cf11152528206ac57d247d019602e8001000a31a406a892b197e2dcc34b80ef097e1764525806518f103be4958005197e49a446b887300020dc4abf801b000a531c4a58c95208e328206ac001125632fc5b9869724d2235488880890b0603541b882e513b2006c3b785d52306325206ac92b197e2dcc34b92690112160c46f88a1097e019463c80b381560266250801a80cb1e740328cba811f32844a18cf081171d2402e8697004a1a2c30d8bcf015224a2032d26911ae20ac79180652e3501be651805c80b70f6c02e4023800a258400a401b80de023c02d80b30116005446c892b003646fc3ac8023188603cc6c980990e4e372446b8817004a17dc5e2805d2c7a052caa38040811f026401180b30116016c495801b01520d8c047801511ae205c3938e231a710266011806f00b602cc04580151256006c3ac88d9237e02245f580f3192200042ec876f134e0ed2011c09901aa008c000811c8047016c06a8099299a02cc0458205038602a401140d58166022c495801b00b6009407780d501ee0814100867d0215035607780d5013202cc045892b0036016c0128d39024651da07bd4c7013103be04c810d05ca32ac95680b3011624ac02d966f19221abc13240d58166022c04c8275040a0804495801b0e52016c012894b02d50266037808900b602cc04580151256006c3ac88d7021a372451b8007007d023e6228c0f266e2d62037c09900b60d8c30980b3011624ac047820517f64044132814900dd023e06a8099011e016c1b180b3011624ac00d80250fd6176c06f80f70e4e03bc69c40f78166022c495801b00b6009460780efabb251da06fc96701fd035604c808f00b60d8c059808b1256006c394802502d6057410380de8133023c02d83630166022c495801b0e520094003816b04020a3406a820d02b9023e000805b06c6184c059808b002a235c439892b00361d64aa48c75022232ac4ed813b19222fac1b8800722de0b9464e85790132007c057923b0546016412b808f0dfa0bac2a48501274a1b4a047c0b30116016c495801b193a023c2bc82e50c26552400a88df11421f4446b882b06220d4c1a6818f06e60dec975833f00c61404b4d861902e203bc001409980b602cc0458cab02762fac0038c9d2a92269c00a88d52222235c439892b00361ca404c8aab07d2017409e83db301102660008cab02762fac172916f06e2269c3a3801511ba22d4495801b0e52009404c8635070232b40b0911b00020b948b780ad096e1b8c35b86c70cd60494111833c81330004b0b80f704d602642588eac82230004059808b0c2655244d3805b06c61d1c00a88d710e624ac00d875911b246fc317940b021a2fac0798c910bee1fac02e858301fe32743da8aab0762148c2a383d30ca903fea05862f0a56176c48991d481bf47d461b40d58166022c02d80251a720bbc0c940b3a35a016a045cbc9011603544a58001011604346e98caf016634ec06a837103c200ac09682ef1b62097c88c8d9681ab016c47880d51ba6553c6e68caf016634ec177968901160dc402d831100360b9406f802b025a044493086af103a365c3e887df114231ccb7b81ad036606e41bd8db10526063cb38861902e203be26580ef0205037e045805b195e02cc69d82e52a9e0dc419f82dd03ae0dcc06f97fd1b61037e0998c7281ab043404540b3811632bc02d8001299a062c0868b1f2546374c01585bb1792083409689e1061d022e02d836314e2016c69d80b31ba60354054954f1b9a022c08c8c47195e18bc5e482072c7a0ddc40d880f0fe617dc3f5805d1dfa552c347802b01260b4c17082e904a6088c0ab85fb142a19ec3c884ee8127075c317833f00ba077413e8c5d0f2259fc04993188167022c08c8c47195e1ac410791070362206a045c05b06c63412032c6b70165016e032805b119246fc04580df19fa374c4ba8db105da03fc6e6812b188e045402e81e70eb2312c51b8d971166143c4c09293179227ec08c412b82661ac4107830d103e539c0f34115854a0f6cabe40ff919236c40998cfd05da25d407f8115188e1ac4107830d107a206c1ed83dd115601746cb88b11302046208ac8c9026633f44db881b103a22ac43c826f298e365a07fc0ff00ba1a545e440ff9b6204cc4bf8c470d62083c186881b103a22ac43c80ff23fe365a07fc3dd2b8207da06fc08b00ca016c49580051c9a33ec6d785cd05da04cca3391f52e7e060c2be8dc923fe01744bf806e8117019402d808b000a33ec08a8dc901be186c5df40df9256006ca50926901fe080446b8205255620acaa3825701bd045602d808b00ca001467d8115280e048e09681e116650456a7b861b00ba1a2c6e840ff988a24ac00d87291c9a528493492a111ae01bc13f882b2a8e037eb8d8d388117019402d88c919fa374c045800106e2374c5388bc92d1e207c4a5954f0ede1c5cb7b968903ea365a045c8c919fa29c4623820f01162f24a6e881b1156201406f88cb00b9037e10781471b2e144c09b408b9192) (q (ReplayFast.packedGroup 6 0x14cca728cbb0a66177c4958cbf136a2dcc3ce8c79261e066c25f40b583ba075c046800501ba00140ee81d7011a02d403291f50fae2ef449593491b7a1a343ce94a11a66066c82e40b5a3ea2952046c00500ca3404044803d01ee29e4099808d280d028e051801a811b1f5c4fb40859256076c02e898f085219d203ac3d700b9015e65e80751b7e04cc2e68057016a060203ac0850036225403a8c52810b32f406180b51a9200ac096805705de047c6f687590b86455a03ac277197a08645638bd7018602d46a4802b025a49848c680850bae015c38f811f1bda1d6445e80f3153a368c02e812300ea023473f40c383c2021202bccbd010a078402b4085816a352465e82ef1bbe021401580c32f1e04b4479830b0036061c40e88951b461f7c43c88a11b7e07040d992e3092e3b6a061ccbd010a00ac05a8d492f1e04b49cd81872c4502160618d09023e02d4109801b0a6635246f683790e62021465e810b0ba60d5409381828217017408f8cbd016a35246f68dbf21d204cc11e81830baa3d1a061c085067e042c49486370185042e085808500ba377c05a8d49197a2a4c299978f028e36fc87496b7047a20741e981df1e8d051e2e9816882170cfc3a38cbd016a352400d936726da06446df852b000e06a45639002810b02140ad810b0852263c9e98533028d042e042833f02b607340858147803632f405a8d4915264db46df852b2e5644144d18a348217056c19f81cd0e8e2a4c10d813d05fa077409283130665021608f80b51a9232f46f68d090e620de4109801b021604645eb8227010a049c09983551b7d042e05a8d49023e37b46848379197a0bbc29994e50f32263a05ac0b5023e02ac08540b5823e37b43ac801b028e00ac65e85c302ea377c0fd81951b7e02d404e800700ba3424145817a82eb051c0158cbd025a006c2e1811f1bda1d6402b8192828f006c1b6811f028e05dc07f81750bb9051e1b680ff1526066c65e85d70bb236fc09985c31e423424176811f1bda1d64b119156823f23c448e873f05e607f41bf811e8217051cbc78ded0eb22a4c65e810b005606540cd9622832b04b40c9d5ad2ac23424ab481ac821732f40a3978f1bda1d643f18dbf0266042c79081928217042cb114193ab5a34220a3c36d02b9048e01591a700ba2f5c508807512962b1c10c8eaf068a048c98f801a82470d8c2c98d4924aa064474f40b5aa8e588a02bcb4300ae175c05a8123023a3522091c01b025a1d9493081910fb902d602b8613168604b405a81471a92498440a935f1072342202bcb43025a36fc02b85d1028e35249308815103a20a43ef9487031649f479c81230502314a0a3c5d1028e02acb1140578036064c6a480570137176408e40579686006c0c98d491b7e04b46d1962300ae0dbc1368acd04020c3c40e887903a6127404d82992519064e9b68dbe830f0bbc096830b103a1f7c6ef88f3036a006c0c5847a83074c6c930818b102a1e7c2d94181a73635220bfc75911dd05de0bf8ded2aa61d646298f212a8e32f4684962302ed05fe00d80071a12042c109417b8b0a1282085c37115261c5c07f402d8c42042c016929282eb47bc6f695471b7e1ecc1b18d090e6232f44db82ed02ea20520bbc03b17ad05d63ac919122220db4055954702a2006c7e08dbf1bbe1dd429294550d6e272c45c416d802a00220b5c1851421000600082aa82d3000466f4163800210720b0c0012cd9047e000811e82bb0004abf4151800244620a3c0012545050e000961682830004ade413d800228ca09bc0011be104c6000960c825700048c44123800245ba08ec0011495045600090d0822300048aa410b800244da07fc0010edd03560008714819340acad680c881a300040aa85690c75023e8e990212dc208d410b80d11f85022e2be879b15f5011e2ea801a80130194086861b0002019491a80090c5e017487782b30dce011c08d82108013019404592af001248d4032408b80ca022c957800102f602a431792352c5e528c0828249251257ec2e983a71496475cb16408b821a019602e806501aa022c0028b2b1256042446b88171d125b54047408b81aa0194002805d0116162415b8af7024e501c345861b1681022e04580051256019407f8ecf296d03fe04580d500ca4b9446b956b102e001400085d714965a04a4a408b800a019406a808b0036523c495810911ae205c59c892b000a042446f88a1094203fa084d2e52f9503960728c6281ab0354085808b8a5a3f4c04585d5263a3b0c1f781088217017408581e103b5042e06a800501160194495874902161cb408880ab022a207c47088a90e950456a4a82b924ce3702088c5df00ca042c39680d5000a022c49580ab02221d2c46b88171d1643ec15c88a51b8104463a488a8821700140328cf103425b5206eccf10342287a06ac05d1256001403280d503c24d240ed80f701de006a06ac1e10116176c032805d263a049c00d80051256551c06a858300823784a55819126350356aa38127000a24ac7458d0b1426333a045c4bf00ca001402e80d501ba0814100810b0b06340404594a082170814100892b000a042c9d48d0a82170814100800525ca235c40b923f29ba34046728cf109ea22548a4801a81ff342c1568b4481ef0014680943b00790376495800501aa019402e80f70bb603fc68580dd17b1) (ReplayFast.packedGroup 6 0x2dcc4958b79006e184c0a6892b19922db42bc804925ca235c44382e3003604345a686b308d22daa02fcf110035012603e86ee808702f402f40378092010c01b801511ae205c03d805f033e010203dc0a9008501260218037002a235c40b80a900be012401e8133117e0c3a024c043006e0bec3178a34808700dc0028b73179a010c2ec8049023a2e4a024c01511ae205c00296b724c23b3c5de4043800a2f345b98037002a235c40b820504020864187910702662e4c5de836f137100de01b80050086020c5e64043815225fc0324037800a1d2402180a900ca2dcc5c184bf03c2469c01b40439256001438c8089179a2d6c5c08bd30eb208940798baf007f17dc0044037977a3d5c021402387a60202005d1a71779001600280c3000a002c102803706e2005446b8817001618fc100802300f61abc01f815d009100fe00a88d7102e0804012802300f61cf43a489db007d01ee0058c8f022e441c6904023840218fc00f80370016009400a88d700460f74172811706e203fc4538817274a01ec458807f125654dc46f88a100c21604a25801b0ba2017c9588eda80ff04bc00a407b9a52441c64b4023914e399432686510c561abc9d28c96801700dc1b8803702a2002c789807e8017054401b863f016e006c0568295051e3bd402780050c7e002c05b922d00f600dc8f3801511ae00941008e65018e028c40b9107026a09142ad805d07b6221c3a480232c9a5c440038471015d008e051805d000a00940058245002a235c73283d3004502b6051805d006e001431f800b016e479c00a88d7004a080473283d3018e205c8838151026a09142ad97172f8e02b406792d500473a5c01140adae2e156cbe3922d01ba4a34151971f015a1e4206ec05d0fd20b7c33d82c6818f0dbc17d80ab04da527a061c007006d02de01b837105ca48ec07f84b70dcd02be01f83090dfa0bac2cf892f03164c5c0b740a38a1e526401b407f8baa59ac14d400b800a00dca63805f06e2005446a911105ca07e4b7b801b0016018c4ec83730c820cfc16e400b80be24ac00a88d710e618fc65395b70016535a03dc39f0e822312031c01511aa44440128f8d2362513c35b80a2806f0014495863f006e1ac409d84bf130601dc98f80ae806f18fc00284bf002a235c40b811700c65c8c01b96b724c253cc09393c2806f045c31f8005097e018cb91801511ae20ac03d8be908ea006c0c880372e2e18d412b822906a500de00280370c7e12fc08b807b17d211d400d91a700c6005446f88a111ae205c875805d0c7e5cacbfd8bd502f60aba03dc1170c7e001425f80632e4600dc3ac801511ae21cc012970b00f6191c02e86ed0afa006cb6582970a6600e41b98a09067e298203dc63f000a12fc2878117006e005446b8887102e01ec00d85d5090e00a68c38533005229ca03dc72905c6512c15781e10071018e08b863f000a12fc10c8037002a235c4438817114e009403f8be300c61c3c314864b0c9a1d941e9807b17d20f6c02e850f230e006c292819105c6167c4ac82ae80f7381c03d8ef080c7045c03f8be30c7e001425f8219006e00940318b85016e01ee00d92552011018e03f81170c7e001425f8037002a235c40b88a7004a2fa406183d307b601742878981230e2fc400d88b100f60abc0f0869900c5030e002801511ae21cc45380250ca219343b286f90c56151c5f8857d1302017205bc11712ca1fac00293e908064aa203fc1170c7e001425f801511ae205c0129107278e2d4403f83d3024e04cc9f48c0c806f001400a88d7102e24ac31f8037022e305c05b910717e900de09d8005004a005446b8f0b0d622004453892b0c7e086405b84bf006e22c4328851319860f4c261959f2e2d02d623880b18b62006a031c75b10e63be451b858100c502be01282cd04c90216740899c81031d640af406d92aa0812024c92b0036005446c8719286209946a3950d0b7e5d745d5401f83c2002e00f800b016a02340ad81d7009201b4a758ee92a0e263c2ef80c300b901b60eb800b016a023401281b704620c9c0ad874703b6021402e80d92e9e10b426f82910102119c0c483f902c101260ad80252b525a6403690d909d2021200fc33f0119002e005808d02b60cfc0ee8049003e0bf48db80c726f64b640588ff48093023419f800b02b6012433c833f06e208140579041183a0a9a024c08d067e012417f96568093075c0468f21009224ac0ad8747006a14d410e820525825722024c00b06e23cda005c0b5029a24ac046801511ae1f6c3a484bf0016177ca07801b0eb60124a1e93770bc2017c01f81331859012600a88d710e604ec02485e117ea310409995b68093053400a88d710e6205c01287490091002e05a814d1256023400a88df1142235c4438873102e229c01287490186042c005804980be00fc119893f2095002e09d848f029a1d2430c80dd04f65f245f4897129e62d5c54c95e9266e04a418786fd05e2012400583bf181a02ac497801a8217053400a88df1142235c40b8749287a03dc06e8ca1177a58f41b18d3281ef017c01f8a05284d03762bc86188187053401281db057a052c02f40b5925602340ad8747000e5c8429581c92b923f4c0a38e95133a0812046c1e1011a014e0328053045902360328005125607740eb808d016a32846348cbf0e5a29dc2ef85e10036)))) (q (q (ReplayFast.packedGroup 6 0x1fa4076400b80120014005801511ae237c43988a11256008c00b8205000e0dc43a38ca100da00a4299815d0222022410e857900aa007c6508c9500c23a2476d96cb092e000a014c009001624ac0118005002e001c650800119761cac00d944b003e018200bc005197e26d40038371053632840a88017003500962f0805e801700140058023125632fa011c10d0011002e004810d00460814bbd80090002002c0028cbb18d21e740cd8c7880470024000800b000a24ac011803f197626d46348cbf06ce1e7463c40238012006c086800500ca469c4958ca1298e32fc00bc04901110026000800b000a005c012821919760814011800918d2469c4958ca1197e1e7463c809b0156014c07e4023804a08641028017002a237c450802900ba008c00d931f1e2203f42ef85832371008e0028017004a26d4014870b197e017400a88df1142008c07e85830941008e0028017004a26d4000802900ba086410280230a2601dcb2c8ca114d6022c1e98d8a8053000400b8005004a32ec3958219040a469c4958ca10052006ca25801f009900a628784870baa02ac0144025a55e009401c8363004a472c01180170356000405482b111aa444446b888701fa594423884870036010c63e819101be496c6534043aca2121c00d93bf0d6e204a01cd1cb007201ec012862f12ce010ca9d8148808700948e5862f12ce547409b4039804a18bc4b385f70caa39440829289027a57ea012c0170c5e00047098023035602a415888d701fa002c38c803f020a58bc944824914fe0dcc35b88ed18de330c64d8bf5044e0112011c0170002002c0028719004a1a3465d8bf1255e18bc0d5803f246a08046618023192d005e0058017043200e4021820700c600143a4813f1d120c3c7c7881f068a238400a4063802e007a021c039002e0004005800518a230ec34680bb0b02007c5694039802e08641028001000a469c032816d11ae205c021806318264984883812d133a00e2031c2192a8e0812021c017043208148d3816d11ae205c03280050016081cb1e9575061e0bacaa3812d010a2c1a00bc0630016005c103862f035602a4034803f002a235c40b830900861bf41758469146a006c7f5816e80d308144b380630292594492281ab0016005c31780690012195412483ff23ae4a245db4069802a04f403588d680c7259c5f3803f0012447c080962f1832092200bc017040a0804495862f12ce1d24054806300d2002432a911f02020f4c1ff962f04924a241b98c1914fe1adc0398815222253a4be488f7188101cea6e910717ed01a600a836311ae205c883830f02663032031c017040a00040059309056a01a200bc03f06c61fac06f892b007e0d8c67b801511b217dc02e80a900f2123c0028719029a22f43ca86b5029a076c00a88df1142237442b88d7102e0004005814b057e04a461e89711882303427980630122581c105837b0406005c0a9841709f201cc22d407ba2a648d2034c201000206ac15888d7102e0c24175862f261228d400440538092006a022c48f120e3d940538e0c80030004022972d00c9000602982e500d25c4402986c306e20002029c05305f63412034c045274a12fa029c06900a618d409e801b269a1d1406a8523002a0114b8b826d1256235488888d7110e205c00293770ec200f4173808880a7014c0f6806980a618d4022934d027a1d1406a852300d201ec03ec5d90d86045492f407b802a235c40b874901ed01a631a801b1256005402280050c263fac9bb40538c6a04f40a0874501aa014c3f886d7040a4d64b8894470799014e25f80458c6a03ea01bd05b00b9002e4958053006e2de4005862f008a0024a9d807e80a7002c01b8053261201fc5bc40538356002a01bc00b021a00da024c57901dd00de3948759001600dc38c804900a64abc100807d00ba00242c1801511ae237c03d88a123ea5244add8069013101f60248053001600dc3ac8719261256ec2bc91f525ca235c03dd7e71699014e0058053001601e493488df114200dc0228583016501e6012803e809300dc39487590016012405280538c5e3d8c02e404980164abc10080370b921ca43ac8719282e029491a862f0af201741e983fb16ae057c5d5400b806e00140058bb10b8e24ac5ec804900f22994a0b85870af22af40298bbc80f300144a8819b008901261b1804480170014005892b17b1002e005804925c9002e01b80050b0615e4005805c8093011401b80052a8e359c46f88a1008a02cc01b4045806e0014024804526de0124002804517260bbc01b892b17b21ca44cc8abd00f200540294079800a01140248b9311ae205c88392610402049c9e18204808b012403e8009002a235c40b819f008a24ac5cc4045809201f403c8009002a235c40b92af04020c3c09383090dfa00dc0cf87190eb201145c68f65021a2d42022c5db080201149898feb003501e603c804900f601fc45f8f0280ff24ac01b91f5178501f603c8049261224ac03d807d004a4abc1008f03299101f63a888d7102e40a4883407b809200dc8fa8b8e80f300dc2c1858700ba01e403d89671d8901ee01b858300ba15e438c892b115a48d4957862f07a60fdc1008bab02be04345ab4049809201f48d3800900f604343f580de80fb00dc03d80490e322dac4958b79021a03c45a6407b800a2dca024cb67000a) (q (ReplayFast.packedGroup 6 0x500c16d88650bbe178405a849e809b24ac05980010d62083caf185c7009a04ee7158d05125104de04988e722222344294807f0e5e3414085413582660112097c00b00460a74018412980c2088403941258112504403d4035806a09cc86386ab09ce516a091c2890dea507a057c0af0239043685680a70365040e0618102814f0124053804c818f04cc02140bd83c23b3c46480a4816301ec03682070029000e002800320560252042c71b045d00ce01980292f3a008a032c083010a01943ac81fe802302f44b3892b23ae0042017c0c3008e58cc06380b1005e5baa05ec6c7017a4c62082c123018b259c31781050caa0fb453e8657021a58bc94480bd223e0312091c10d0c5e195408286572c5e085c0618dad023f02dc08e41078eb2239c8c887ad28aa1cbc23897110215006e0c5801a820702ac05840cf808e030c067405d88960172080c44f00b903ce2bf805c81e3113402e40ef88b20172071c57700b9037e2c985dc81bb164c30840d98b26068a06ac5930349006e2d9801a819f16d400d40c78b6e006a061c487003502f6244801a8173181c00d40b78ba6006a057c5d1003502ae299801a814703640804093801600c435980830d62000449580431e36046c08e801b0102024400580310d621acc000808301521fac0448025069e01fc04982e301be01ea049c0cd02161cbc2fb805d0016222c44388fd11361dd40bd86b7005629fc98c91970126398c240815714ad00962ef8024814305a49f140999286020a03bd5e30001001604c80770b7602840618fd324e217c4002840b062d028603b931f0b86006a04cc0af00ee4c7c05b407780ee028c04c814d0802053a03bc099014602ac0008099029a028c3b280bd01de03748d3805d0d2a0834b9e8e2a80e30f6402e4057821240ba02ac2d700b9013e0888304806f002c084402189ea017200bc07300ca010c115805280170dc40058f8505ca52644fe92ad297a142c28f82cb2165002e17286e7002e002c7d68242802f002c00b837105ca043401086e7009e48ec2ad80ff09525c4401b404f86e212dc07f4021805a002c1b882e5021a09a4010911b24a61b9a00bc371021a005c150402d800e0dc44dc82e50dce041c172800b06e200b4495804f2a8e58b2027d0db23ae5bdc290402d86e25bdc16e800b068a0774172962c8017002c88f805504ce013c071826d274a0dc407f82e500ae0b747e7802d03ae07240e2802b00e21b8c4ae834504b61a8475185b9003603548d3813f014a08fc01188f3007101c6005923b06e203fc25b90c5223e0154133804f03ae00ac05093a50b76043400082e512ba3aac01980230d5e1f4a02bc9fd274a042c88f805504ce013c0d780e31f0a049400c87b706e6002c91d837101fe16ec08680010e360b9435b9499096e43147558073017200ca005c1af1f0a0b9400583192241013e7c289348017027402a826d01660b9480f8201021a00049d2810b0c560dc407f85bb0016020c06786af205d002e0868001274a0dc407f85bb0402048c1728055052a407c038810b04ae09b400580b3009e0164315843104ee015c0638077202a1a2419f801f189600ca063c16707ba04cc001811f272a0cfc74240778c9a04cca5c40718086019407980f100a61abc41e400b800200ac052800b00e21a2402180f126b501c6052802b016618ac005868900e20224063935a80e30294015949b0d5e023402681c7010628dca20818d14f60dec0c787cf11360de40b98171237201c42f18102801701dc019800b0029048e02a8295021a446a005c6af0015047e187902b102a1abc414808b2e36013202ad11f06e203fc7c282e5021a0a8c14f82bb00aa12c48f38eac81ab02742ee4057821a000402b86af01aa01e40868001002a08849d2810a81ab04340008015041a015c35783711f0a0f2458f833f03c202cc80a80d51e11015e04e82e5203e0232000c00100ad009e000802682330004b2340958002025207cc00101f1030600080c080570004015400d8002003208bc00102f904560008384821f00045b1410b80020462084c00115e503f6000964481f70004bc240f780025ef2079c0011b4103c60008c0081df00046cc40ed8002361a06ec0012a5903560008d5a819f000473940c78002452a061c0012ea502f600093de817700043e540b7800225d2059c0012e7102be00094c0815b0004b1140a580020d22051c0012a9d0266000952a812300044df408d8002363a045c00119d102160008c328107000464c4081800231ea03fc00118d901ee0008ca480f3000467a407780022f42039c00117bd01b60008c3e80d7000462d40698002261a032c0011b55018e0008d5080c3000468840538002371a026c0011a5501260008c14808b000469a40438002331201fc001180900e60008b96806700045da403180022fca014c00116c1008e0008b76803f00045c3401580022f02005c5c70af6043a004c373207d0016019803108190006011801f0012001400a8065013a24ac000950f06e23cdc005819b292a207c47081090e9a25fc4fb401f80120054032809d0e92023416240158012002c0028015000e235c40b8029040a0804187801f1d1100a6004800706e23cdc0058005003e3a2400a88df1142235c439800712560dc4002829b02a2006c9a48a691df2128401e40179e76) (ReplayFast.packedGroup 6 0x20740e388790012074cb2880e9015602e412493030021003e005801d0032005400780010d621d94036962500b6005c049811526fd007600c83471256005400780010d620b2428994c700da01ac3f5867101860074079802b03b21b7a00ec5250002016c3b2875f00fa042c315872f002e1bfa00cc00f00021ac40058009009100560058014802f0bbc04940159256005400780012e5a042c00c862b0d620024024806b021e00fc01482f50ec6089c4b688251046177c2ca805e802b003c00086b106c624ac287972d0016042c0358109005218ac3978689001e00043588029009201b4049811500261dec40a83d312ee1494019400f801600240078015001217dc04980a9002e011402081350bc2038c2cc8ef908e221c4b88931922225e240854017802a002404980a901d600f4058819101b6004a00ac009012624ac035805300c6003c81b820700e5003e317800e8027441c09a830e801f02ac01740098012026c00480a900020d8c0078007017a02bc3ad80150116023404c8525102a0664009810a802b02a40008007002a01b401f852507ba072a00ac75b015a00040028007041e005437d82ed00a201e200ac001041e02f4002800704ba0c3407d881d0fbe06ca004c02d000e0024056811d01be0412004c36d01fe00b4003800f06c60db400e800501be002401a800f005a001c06f80150012001438f80c50099002649580070eb2007c00b8008802b001c002800f12560d8c1b6801d002a52ec3ac806b003e01ccacb820702450056036805304e20052016c00f000e0d8c1b6801d005a012a026c10929b5012e1b680ff008e012c002939880971d6c002803581da00ec060402d86da03fc0078007005a00d4076402d86da03fc003802d00da00d6358811b000100b61b680ff008e001c0078363003a250c292875b000e206c40a881d0fe621e40e98ef9006a17dc0008199005900d61e9805b2c4a038c08c80f1020200041038255132a045a00ec00501f200fc03c804b011603fc0238525006a1ac400085f72b16519400e4035925601843ac871f006a22f2025c92b00c21d6401f87c9006b463400e4033808e030c25d402dae5a042a00ec01d061d0096099808c803f031c029400f800a003c009c3630c35003e085892b00861d64003807b012650cc0978001020a02a43178107011100260828000800f001c464801f001e22a4464800b001e0864464800f0016042400984f120b200242ed802182561b9a009c0091192176c010800f00023b0c98e83d3094e049c495800b2a8e5c4408580250c561ac4049877b00510026464800f005a24ac0098001003e0014004807100c90026002892b000200243ad811f0165009646480b3000a003c0048000804323240079065005a0422009c00f119200b4056400fa46a101cb49892b001e4cac991801f1192001c98e80b7004a00cc32980130e865a5401081c901b9008600f800f26465a4c98e80b7006614ac088932b0ade15ac06880cb0041004e007931d003e4cac9919693080e02dc00388c9004a00cc32980131fd200d40c485730096473201ac01f001e4c8cb498407263a02dc00388c92656009401986530eda05540ac804d28b6259c01a80d72ca10136b498653080e034c8ae81f103e500ce49593d90cae3fa43198a1b1f4a51bc8ae815901b9009605b875b07a6002c01293d92d4e0d14ba197830065009632980130056002c1a28325248a07140b2400f91924abc007800b1de5008693c962c801f02a449592af00423a6432983d304c6016400f88c9000e14ac005811d011e004c0598033001e1b9cb1692f52b7e034c8eb8179028a0924978809e801f232400f826300423a64957811d0ca6004c02c8007011e0fcc012812b02163fa400786dd00a900ce07e80328043007c003876d0aa20084026865901ea1c4438486330c5a013c1ba91cf049d013e00383652cea14ea026c021022615443b6800700b2195438893e71f01008600f8fa500410096003852b0e865594098804e8043154432a401fa6125cb4464892b0216001c8d3809d015a00040848005003e04a43ac8085253a032200fc109000218ac8d380ad1256008c02186890de5007601f8207003d0026084915a800f00740048747000e14acc078111042d007600484072469002646480070e8e14ac0d48009016e14ac00e874700420d8c89180d520c60364997812102860cf4070867302c500861c3839101b1007600485db000e007441397372649007600381090012176c00380ad000202dc3ad85bb003a00c4815929d01090076000801d299a02040538f4100420cfc0154021825a04348c794d4803b02b40c88f2d06ee0252004d31d00123a641a0801c801300940028009263a00747e38025037e00ac08e892b016600140038001024e14ac02689cd2bc600843e7889b01123b6c02e8172809b0014093803100925ac49cd80ad01ca040c06190af01724bc2004c11d125602cc000931d000e14ac74c972102b65cac09c833f0bbe0f0c00495e300d20282004c92b01661cec0488043001204da012c11d125602cc000931d1d3200746a9810b0c560f4c00391a7015a001402b4021800a0004358892b0e76013403b804302fe00940104077925602cc03b404d80021ac40448041041e04ea010c92b01660004358873b009a010c04185c70042))) (q (q (ReplayFast.packedGroup 4 0x25407b80ef0429004e011801d00320804a19892b001e004c012c00b0011008e00c800b00ce053200ec0050016002400c800b003a008c00c80250216008c49580430eb20064100800f000224a4b7f402580f6002c018892b008650cc00780a92ca218bc0448471020e500c0618865010601d40f540239256010c3ac800b006200641009433043217dc3179235017e020a00ed0552e2d00664958023004a0534021875900164abc00c803100020a7408580292e5a0072014c00b255e0422012c023029a0064a19800b1256003c012820700d61d6408a800900190096011800b001200947c78027829a003c1bb8134804b38f40a6800f012d008e0548037017a3e3c0f0813e8033002c0078023001200e400c802701824e6a00cc00b001200e4011800f0212021c005800f017a0014011892b00e61d6400c401b8bbe006a009c0b30ece207c009401d80f6003ca09806e803304248154017801202ca00ad4970215004610f8b890316033a007c00b0012002c00886b3001e02b4049806d00925adc40a9111255e003c00580ad019a594400a86b701d10056007892b00160044359806b02161cbc056877706e60922008c00b0012003c00580ad2cee003c00580ad0152024c012808d0c5e25bc3b292af0caa447c100979b01460f4c073830f2842) (ReplayFast.packedGroup 3 0x22ec0e787df114223e402380ab001a01fc19f8125034e006c8dc400da6c6177c0084003801600040a68013286624ac0078009002e0034052801f00060cfc04080f9018240943b3837905ea208c419896d002a0d32006c92b0016005c000814d2866003c47480050fbe02540d940059256002c00b800900020534a19800f0019000e060800b022a000410380268003009405480130002001400194b5027e59740c295ec800724ac05e80a90026002c0848001000a02cc0078a230005001628c80048003004c0008513000b17640104001800a02a400580130432042400080bd017610247c9973702d63d14758905f01f6)) (q (ReplayFast.packedGroup 1 0x1d6407c80c1002201ecb8588f9001a002404040118eb20534007803a800b000c0058001029a004ca19892b001e002400280170102010c03d808911d2) (ReplayFast.packedGroup 0 0x4648007001600040a68013286624ac0078003000a029408a801f067e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42230 : (runProg 6 (evenMask 217) (s42230,get4 s42230 0) p42230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h28 h30 h64 h78 h80 h84 h90 h96 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u32 := (R u96 Z1606 96)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s42230 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3528,Z7309,(R u1 Z3 1)⟩,⟨Z864,Z4399,Z864,Z864⟩,⟨Z1755,Z5215,Z1755,Z1755⟩,⟨Z2437,Z6006,Z2437,Z2437⟩⟩,⟨⟨Z182,Z3729,(R Z7594 u28 28),Z182⟩,⟨Z1086,Z4667,Z1086,Z1086⟩,⟨(R u117 Z1900 117),(R Z5353 u90 90),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2664 u116 116),Z6735,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z3934,(R (R Z7844 u108 108) u116 116),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),Z4816,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2057,Z5488,Z2057,Z2057⟩,⟨(R u121 Z2949 121),(R (R Z6879 u108 108) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u80 Z583 80),Z4235,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨(R Z1574 u32 32),(R Z5095 u84 84),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2258,Z5700,Z2258,Z2258⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7043 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3572,(R Z7349 u108 108),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z4492,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1790 u43 43),Z5252,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u80 Z2484 80),(R Z6130 u28 28),(R u80 Z2484 80),(R u80 Z2484 80)⟩⟩,⟨⟨Z247,Z3762,(R Z7671 u116 116),Z247⟩,⟨(R Z1125 u118 118),Z4706,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1946,(R Z5376 u90 90),Z1946,Z1946⟩,⟨(R u117 Z2761 117),Z6767,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4044,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,Z4852,Z1373,Z1373⟩,⟨Z2078,Z5532,Z2078,Z2078⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6900,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4276 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1598,(R Z5131 u84 84),Z1598,Z1598⟩,⟨Z2321,Z5738,Z2321,Z2321⟩,⟨Z3351,Z7101,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R Z7502 u28 28),(R u1 Z40 1)⟩,⟨Z973,Z4535,Z973,Z973⟩,⟨Z1826,Z5276,Z1826,Z1826⟩,⟨Z2566,(R Z6394 u116 116),Z2566,Z2566⟩⟩,⟨⟨(R u7 Z305 7),Z3822,(R (R Z7744 u28 28) u108 108),(R u7 Z305 7)⟩,⟨(R u71 Z1161 71),(R Z4766 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z1975 u118 118),(R Z5410 u90 90),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R Z2850 u56 56),(R Z6814 u108 108),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4159 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1430,Z4889,Z1430,Z1430⟩,⟨Z2145,Z5567,Z2145,Z2145⟩,⟨(R u121 Z3057 121),(R Z6949 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4311 u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5155 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2356 62),Z5778,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3413,(R Z7143 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3671,(R Z7544 u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1047 u53 53),Z4586,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1851,(R Z5316 u90 90),Z1851,Z1851⟩,⟨Z2620,(R (R Z6562 u28 28) u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z330 71),Z3864,(R Z7780 u116 116),(R u71 Z330 71)⟩,⟨(R u120 (R u96 Z1217 96) 120),(R Z4789 u90 90),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R u71 Z2013 71),Z5456,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R Z6846 u28 28) u116 116),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4188 u84 84),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1490,(R Z5071 u84 84),Z1490,Z1490⟩,⟨(R u107 Z2230 107),Z5664,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u62 Z3182 62),Z6983,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),Z4350,(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1734,(R Z5193 u90 90),Z1734,Z1734⟩,⟨Z2404,Z5842,Z2404,Z2404⟩,⟨Z3458,(R Z7217 u28 28),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3534,(R Z7318 u116 116),(R u1 Z7 1)⟩,⟨Z877,Z4414,Z877,Z877⟩,⟨Z1759,Z5223,Z1759,Z1759⟩,⟨Z2441,Z6046,Z2441,Z2441⟩⟩,⟨⟨(R Z190 u84 84),Z3737,(R Z7608 u108 108),(R Z190 u84 84)⟩,⟨(R Z1098 u30 30),Z4674,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u117 Z1911 117),(R Z5358 u90 90),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2670,Z6742,Z2670,Z2670⟩⟩,⟨⟨(R u71 Z370 71),(R Z3980 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4821,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u120 Z2062 120),Z5497,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u121 Z2955 121),Z6888,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z596 u108 108),Z4252,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u96 Z1581 96),(R Z5101 u84 84),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2262,Z5710,Z2262,Z2262⟩,⟨Z3317,(R Z7066 u116 116),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3589,(R (R Z7358 u28 28) u108 108),(R u65 Z28 65)⟩,⟨Z938,Z4508,Z938,Z938⟩,⟨(R u107 Z1799 107),Z5258,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2507,Z6142,Z2507,Z2507⟩⟩,⟨⟨Z270,Z3778,(R (R Z7695 u28 28) u116 116),Z270⟩,⟨Z1129,Z4731,Z1129,Z1129⟩,⟨Z1952,(R Z5390 u90 90),Z1952,Z1952⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6774,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u14 Z446 14),(R (R Z4128 u84 84) u90 90),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1379,Z4861,Z1379,Z1379⟩,⟨(R u57 Z2102 57),Z5537,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3019 57),Z6911,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R (R u14 Z673 14) u16 16) u30 30),(R Z4285 u90 90),(R (R (R u14 Z673 14) u16 16) u30 30),(R (R (R u14 Z673 14) u16 16) u30 30)⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z5137 u84 84),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨Z2330,Z5746,Z2330,Z2330⟩,⟨Z3357,(R Z7114 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R Z7512 u28 28),(R u1 Z44 1)⟩,⟨Z980,Z4558,Z980,Z980⟩,⟨Z1830,Z5291,Z1830,Z1830⟩,⟨Z2581,Z6426,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z317 7),Z3830,(R (R Z7750 u28 28) u108 108),(R u7 Z317 7)⟩,⟨(R u71 Z1169 71),Z4770,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1984 7),Z5420,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6822,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨Z514,(R Z4164 u84 84),Z514,Z514⟩,⟨Z1459,Z4897,Z1459,Z1459⟩,⟨Z2159,Z5575,Z2159,Z2159⟩,⟨Z3071,Z6956,Z3071,Z3071⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4324,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1695 65),(R Z5170 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u14 Z2364 14) 62),Z5817,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3427,(R Z7156 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3689,Z7567,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1054,Z4628,Z1054,Z1054⟩,⟨(R Z1867 u116 116),(R Z5321 u90 90),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2634,(R Z6614 u108 108),Z2634,Z2634⟩⟩,⟨⟨Z334,Z3874,(R Z7799 u108 108),Z334⟩,⟨(R u120 (R u96 Z1228 96) 120),(R Z4794 u90 90),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R u71 Z2021 71),Z5462,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2936 57),Z6856,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z548,Z4199,Z548,Z548⟩,⟨(R Z1498 u125 125),(R (R Z5076 u84 84) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u107 Z2235 107),Z5670,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 Z3205 126),(R Z6993 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z814 1),Z4364,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1739,(R Z5198 u90 90),Z1739,Z1739⟩,⟨Z2417,Z5855,Z2417,Z2417⟩,⟨Z3501,(R Z7251 u28 28),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3548,(R Z7330 u116 116),(R u1 Z15 1)⟩,⟨Z887,Z4420,Z887,Z887⟩,⟨Z1763,Z5228,Z1763,Z1763⟩,⟨Z2451,Z6058,Z2451,Z2451⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3753,(R Z7623 u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1105,Z4687,Z1105,Z1105⟩,⟨Z1925,(R Z5365 u90 90),Z1925,Z1925⟩,⟨Z2680,(R Z6746 u116 116),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z398 1),Z3996,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1341,Z4839,Z1341,Z1341⟩,⟨Z2069,Z5508,Z2069,Z2069⟩,⟨(R u121 Z2962 121),Z6892,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u14 Z609 14),(R Z4258 u90 90),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u96 Z1585 96),(R Z5108 u84 84),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2268,Z5716,Z2268,Z2268⟩,⟨Z3322,Z7086,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3595,(R Z7366 u108 108),(R u65 Z32 65)⟩,⟨Z958,Z4514,Z958,Z958⟩,⟨Z1818,Z5263,Z1818,Z1818⟩,⟨(R u121 Z2541 121),(R Z6218 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z294 u78 78),Z3784,(R Z7723 u108 108),(R Z294 u78 78)⟩,⟨(R u7 Z1139 7),(R Z4753 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1959,(R Z5396 u90 90),Z1959,Z1959⟩,⟨(R u62 Z2790 62),Z6798,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z456,(R Z4135 u84 84),Z456,Z456⟩,⟨Z1386,Z4867,Z1386,Z1386⟩,⟨(R u121 Z2119 121),Z5544,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3031 57),Z6920,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z4290 u90 90),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u96 Z1643 96),(R Z5142 u84 84),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2342 u125 125),Z5766,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,(R Z7128 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,(R Z7522 u28 28),(R u65 Z65 65)⟩,⟨Z989,Z4566,Z989,Z989⟩,⟨Z1834,Z5298,Z1834,Z1834⟩,⟨Z2586,Z6470,Z2586,Z2586⟩⟩,⟨⟨(R u71 Z321 71),Z3840,(R Z7754 u28 28),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z4777,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),Z5443,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 Z2859 120),Z6833,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4168 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1471 u30 30),(R Z5059 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2180,Z5586,Z2180,Z2180⟩,⟨(R (R Z3097 u28 28) u64 64),Z6965,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z748 71),Z4331,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z5176 u84 84),Z1706,Z1706⟩,⟨(R u126 Z2377 126),Z5823,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3437,(R (R Z7168 u108 108) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z158,Z3707,Z7582,Z158⟩,⟨(R u117 Z1064 117),Z4644,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,(R Z5328 u90 90),Z1871,Z1871⟩,⟨Z2652,(R Z6646 u116 116),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z340 7),Z3878,(R (R Z7813 u108 108) u116 116),(R u7 Z340 7)⟩,⟨(R u57 Z1244 57),Z4801,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2030,Z5467,Z2030,Z2030⟩,⟨(R u57 Z2941 57),Z6863,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4213,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R u126 (R u96 Z1541 96) 126),(R (R Z5081 u84 84) u90 90),(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R (R u107 Z2239 107) u108 108),Z5686,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨Z3211,(R (R Z6997 u28 28) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z843 65),Z4380,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1744,(R Z5203 u90 90),Z1744,Z1744⟩,⟨(R u107 Z2428 107),Z5923,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3509,(R (R Z7255 u28 28) u116 116),Z3509,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3566,Z7337,(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z4482,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1777,Z5247,Z1777,Z1777⟩,⟨(R (R Z2477 u16 16) u64 64),Z6114,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3757,(R Z7643 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,Z4692,Z1114,Z1114⟩,⟨Z1939,(R Z5371 u90 90),Z1939,Z1939⟩,⟨(R Z2689 u56 56),Z6758,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u65 Z422 65),Z4012,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),Z4844,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u120 Z2073 120),Z5525,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6896,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z638,(R Z4270 u90 90),Z638,Z638⟩,⟨Z1590,(R Z5114 u84 84),Z1590,Z1590⟩,⟨Z2316,Z5731,Z2316,Z2316⟩,⟨Z3333,Z7094,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3609,(R Z7491 u28 28),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),Z4528,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1822,Z5270,Z1822,Z1822⟩,⟨(R u121 Z2548 121),Z6358,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z298 u78 78),Z3800,(R Z7738 u28 28),(R Z298 u78 78)⟩,⟨(R u7 Z1146 7),(R Z4760 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1968,(R Z5402 u90 90),Z1968,Z1968⟩,⟨Z2842,Z6807,Z2842,Z2842⟩⟩,⟨⟨Z481,(R Z4147 u84 84),Z481,Z481⟩,⟨Z1391,Z4883,Z1391,Z1391⟩,⟨(R u121 Z2126 121),Z5560,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6926,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4295 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u96 Z1654 96) u128 128),(R Z5149 u84 84),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2347 u125 125),Z5772,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3385,(R (R Z7135 u28 28) u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R (R Z7529 u28 28) u116 116),(R u65 Z69 65)⟩,⟨Z1025,Z4571,Z1025,Z1025⟩,⟨Z1838,Z5306,Z1838,Z1838⟩,⟨(R Z2611 u118 118),(R Z6538 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z326 71),Z3860,(R (R (R Z7764 u28 28) u108 108) u116 116),(R u71 Z326 71)⟩,⟨(R Z1205 u56 56),(R Z4784 u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u7 Z1997 7),Z5449,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2864 117),(R Z6841 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4182 u84 84),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1481,(R Z5065 u84 84),Z1481,Z1481⟩,⟨Z2187,Z5657,Z2187,Z2187⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6976,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u80 Z791 80),Z4344,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨Z1724,(R Z5182 u84 84),Z1724,Z1724⟩,⟨(R u126 Z2388 126),Z5831,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3451,Z7182,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z163,Z3713,(R Z7590 u28 28),Z163⟩,⟨Z1077,Z4652,Z1077,Z1077⟩,⟨(R Z1894 u53 53),(R Z5334 u90 90),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2659,(R Z6721 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z3882,(R (R Z7828 u108 108) u116 116),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u57 Z1254 57),Z4811,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2048,Z5481,Z2048,Z2048⟩,⟨(R u57 Z2945 57),(R Z6870 u108 108),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z575,Z4228,Z575,Z575⟩,⟨Z1566,(R (R Z5087 u84 84) u90 90),Z1566,Z1566⟩,⟨Z2254,Z5692,Z2254,Z2254⟩,⟨(R Z3234 u64 64),(R Z7007 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z851 65),Z4391,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1751,Z5210,Z1751,Z1751⟩,⟨(R u107 Z2432 107),Z5986,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3521,(R (R Z7288 u108 108) u116 116),Z3521,Z3521⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3530,(R Z7310 u28 28),(R u1 Z4 1)⟩,⟨Z866,Z4400,Z866,Z866⟩,⟨Z1756,Z5216,Z1756,Z1756⟩,⟨(R u107 Z2438 107),(R Z6014 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩⟩,⟨⟨Z185,Z3732,(R (R Z7595 u28 28) u116 116),Z185⟩,⟨Z1088,Z4670,Z1088,Z1088⟩,⟨Z1902,(R Z5355 u90 90),Z1902,Z1902⟩,⟨Z2665,Z6737,Z2665,Z2665⟩⟩,⟨⟨(R u71 Z367 71),Z3955,(R Z7848 u116 116),(R u71 Z367 71)⟩,⟨(R u121 Z1280 121),Z4818,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2058,Z5492,Z2058,Z2058⟩,⟨(R u121 Z2951 121),Z6884,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u80 Z584 80),Z4236,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R Z1577 u32 32),(R Z5096 u84 84),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2259,Z5701,Z2259,Z2259⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7051 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3574,(R Z7353 u28 28),(R u65 Z25 65)⟩,⟨Z917,Z4494,Z917,Z917⟩,⟨(R Z1791 u43 43),Z5253,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u80 Z2489 80),(R Z6131 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z263,Z3763,(R Z7674 u108 108),Z263⟩,⟨(R Z1126 u118 118),Z4707,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1949,(R Z5377 u90 90),Z1949,Z1949⟩,⟨(R u117 Z2764 117),(R Z6769 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4123 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1375,Z4853,Z1375,Z1375⟩,⟨Z2083,Z5534,Z2083,Z2083⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6901,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4282 u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1605,(R Z5132 u84 84),Z1605,Z1605⟩,⟨Z2323,Z5741,Z2323,Z2323⟩,⟨Z3352,(R Z7105 u116 116),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,Z7503,(R u1 Z41 1)⟩,⟨Z974,Z4546,Z974,Z974⟩,⟨Z1827,Z5285,Z1827,Z1827⟩,⟨Z2573,(R Z6409 u28 28),Z2573,Z2573⟩⟩,⟨⟨(R u7 Z306 7),Z3823,(R (R Z7746 u28 28) u116 116),(R u7 Z306 7)⟩,⟨(R u71 Z1163 71),(R Z4767 u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1976 u118 118),(R Z5411 u90 90),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z6816 u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4160 u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u96 Z1439 96),Z4892,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2149,Z5570,Z2149,Z2149⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6950,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4315,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1689 65),(R Z5156 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u14 Z2358 14) 62),Z5781,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3422,Z7146,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3672,(R Z7555 u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1049 u53 53),Z4588,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1857,(R Z5317 u90 90),Z1857,Z1857⟩,⟨Z2623,Z6578,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z331 71),Z3866,(R Z7783 u108 108),(R u71 Z331 71)⟩,⟨(R u96 Z1222 96),(R Z4791 u90 90),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u71 Z2016 71),Z5457,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6849,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4191 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1495 u125 125),(R Z5072 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2232 107),Z5665,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u62 Z3188 62),Z6986,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),Z4352,(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1735,(R Z5194 u90 90),Z1735,Z1735⟩,⟨Z2409,Z5845,Z2409,Z2409⟩,⟨Z3491,Z7221,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3545,Z7320,(R u1 Z12 1)⟩,⟨Z878,Z4415,Z878,Z878⟩,⟨Z1760,Z5224,Z1760,Z1760⟩,⟨Z2443,Z6047,Z2443,Z2443⟩⟩,⟨⟨(R Z191 u84 84),Z3739,(R Z7614 u108 108),(R Z191 u84 84)⟩,⟨(R Z1101 u30 30),Z4675,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1914 117),(R Z5361 u90 90),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2674,Z6743,Z2674,Z2674⟩⟩,⟨⟨Z387,Z3984,Z387,Z387⟩,⟨(R (R Z1311 u28 28) u30 30),Z4824,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u120 Z2064 120),Z5498,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z2956 121),Z6889,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z599,(R Z4254 u90 90),Z599,Z599⟩,⟨(R u96 Z1582 96),(R Z5103 u84 84),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2264 u43 43),Z5711,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3318,Z7082,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R Z7359 u28 28),(R u65 Z29 65)⟩,⟨Z940,Z4510,Z940,Z940⟩,⟨(R u107 Z1805 107),Z5260,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u57 Z2509 57),Z6146,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z286,Z3780,Z7699,Z286⟩,⟨(R u7 Z1132 7),Z4732,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1954,(R Z5391 u90 90),Z1954,Z1954⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6793,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u14 Z447 14),(R Z4130 u84 84),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1381,Z4862,Z1381,Z1381⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5540,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3020 57),(R Z6915 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R u14 Z674 14) u16 16),(R Z4286 u90 90),(R (R u14 Z674 14) u16 16),(R (R u14 Z674 14) u16 16)⟩,⟨(R u96 Z1637 96),(R Z5138 u84 84),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2332,Z5752,Z2332,Z2332⟩,⟨Z3359,(R Z7116 u116 116),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3642,Z7513,(R u65 Z62 65)⟩,⟨Z982,Z4560,Z982,Z982⟩,⟨Z1831,Z5292,Z1831,Z1831⟩,⟨Z2582,(R Z6434 u108 108),Z2582,Z2582⟩⟩,⟨⟨(R u71 Z318 71),Z3833,(R Z7751 u28 28),(R u71 Z318 71)⟩,⟨(R u71 Z1171 71),Z4772,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1986 7),Z5421,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 Z2856 120),Z6823,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4165 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1461,Z4903,Z1461,Z1461⟩,⟨Z2161,Z5576,Z2161,Z2161⟩,⟨(R Z3092 u64 64),(R Z6957 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z742 71),Z4326,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R Z5171 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2365 62),Z5818,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3428,Z7158,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3690,(R Z7568 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u117 Z1056 117),Z4631,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1868 u108 108) u116 116),(R Z5322 u90 90),(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨Z2635,(R Z6622 u116 116),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z335 7),Z3875,(R Z7801 u116 116),(R u7 Z335 7)⟩,⟨Z1235,(R Z4797 u90 90),Z1235,Z1235⟩,⟨(R u71 Z2022 71),Z5463,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2938 57),Z6858,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z550,Z4200,Z550,Z550⟩,⟨(R Z1499 u125 125),(R (R Z5077 u84 84) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R u107 Z2236 107) u108 108),Z5671,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u126 Z3206 126),(R Z6994 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z817 1),Z4374,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1740,(R Z5200 u90 90),Z1740,Z1740⟩,⟨(R Z2423 u43 43),Z5856,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3503,(R Z7252 u28 28),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3550,Z7332,(R u1 Z16 1)⟩,⟨Z897,Z4470,Z897,Z897⟩,⟨Z1764,Z5229,Z1764,Z1764⟩,⟨Z2454,Z6071,Z2454,Z2454⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3754,(R (R Z7628 u108 108) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1107,Z4688,Z1107,Z1107⟩,⟨Z1928,(R Z5366 u90 90),Z1928,Z1928⟩,⟨Z2681,(R Z6754 u28 28),Z2681,Z2681⟩⟩,⟨⟨(R u65 Z415 65),Z4002,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,Z4841,Z1358,Z1358⟩,⟨(R u120 Z2070 120),Z5521,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2963 121),Z6893,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z615,(R Z4259 u90 90),Z615,Z615⟩,⟨(R u96 Z1586 96),(R Z5109 u84 84),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2295,Z5725,Z2295,Z2295⟩,⟨Z3323,Z7087,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3596,(R Z7381 u116 116),(R u65 Z33 65)⟩,⟨Z961,Z4516,Z961,Z961⟩,⟨Z1819,Z5266,Z1819,Z1819⟩,⟨(R u121 Z2542 121),(R Z6226 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z295 u78 78),Z3786,(R (R Z7728 u108 108) u116 116),(R Z295 u78 78)⟩,⟨(R u7 Z1141 7),(R Z4754 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1961,(R Z5397 u90 90),Z1961,Z1961⟩,⟨(R u62 Z2792 62),Z6800,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u14 Z459 14),(R Z4136 u84 84),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1388,Z4877,Z1388,Z1388⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5545,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z3033 57),Z6921,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R Z4291 u90 90),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u96 (R u80 Z1644 80) 96),(R Z5143 u84 84),(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R Z2344 u125 125),Z5767,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3380,(R Z7131 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3649,(R Z7523 u28 28),(R u65 Z66 65)⟩,⟨(R Z992 u28 28),Z4567,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1835,Z5301,Z1835,Z1835⟩,⟨Z2596,(R Z6478 u108 108),Z2596,Z2596⟩⟩,⟨⟨(R u71 Z322 71),Z3854,(R (R Z7757 u28 28) u116 116),(R u71 Z322 71)⟩,⟨Z1182,Z4778,Z1182,Z1182⟩,⟨(R u7 Z1993 7),Z5444,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2860 120),(R Z6837 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z522,(R Z4170 u84 84),Z522,Z522⟩,⟨(R Z1472 u30 30),(R Z5061 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2183 u108 108),Z5653,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u128 128),(R Z6969 u116 116),(R (R (R Z3118 u108 108) u116 116) u128 128),(R (R (R Z3118 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z749 71),Z4332,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5177 u84 84),Z1712,Z1712⟩,⟨(R u126 Z2380 126),Z5826,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3443,Z7174,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z160,Z3708,(R Z7586 u116 116),Z160⟩,⟨(R u117 Z1067 117),Z4646,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1873,(R Z5329 u90 90),Z1873,Z1873⟩,⟨Z2655,(R Z6682 u116 116),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z341 7),Z3879,(R Z7821 u116 116),(R u7 Z341 7)⟩,⟨(R u57 Z1245 57),Z4803,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2035,Z5468,Z2035,Z2035⟩,⟨(R u57 Z2942 57),Z6864,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),Z4216,(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1553,(R (R Z5082 u84 84) u90 90),Z1553,Z1553⟩,⟨(R (R u107 Z2240 107) u108 108),Z5687,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨Z3231,(R (R Z6999 u28 28) u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z845 65),Z4382,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1746,(R Z5206 u90 90),Z1746,Z1746⟩,⟨Z2429,Z5954,Z2429,Z2429⟩,⟨Z3512,Z7259,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3568,(R Z7339 u108 108),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),Z4486,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1787 u43 43),Z5248,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R Z2478 u16 16) u64 64),Z6115,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3759,(R Z7646 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1116,Z4702,Z1116,Z1116⟩,⟨Z1940,(R Z5372 u90 90),Z1940,Z1940⟩,⟨(R Z2692 u56 56),Z6759,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u65 Z424 65),Z4020,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1369,Z4847,Z1369,Z1369⟩,⟨Z2074,Z5526,Z2074,Z2074⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6897 u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z641,(R Z4272 u90 90),Z641,Z641⟩,⟨Z1592,(R Z5127 u84 84),Z1592,Z1592⟩,⟨Z2318,Z5732,Z2318,Z2318⟩,⟨Z3337,Z7096,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3610,Z7495,(R u1 Z37 1)⟩,⟨(R Z968 u84 84),Z4530,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1823,Z5271,Z1823,Z1823⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6362 u28 28),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 Z302 7),Z3811,(R (R Z7739 u28 28) u116 116),(R u7 Z302 7)⟩,⟨(R u7 Z1148 7),(R Z4761 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z1971 u118 118),(R Z5403 u90 90),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨Z2843,(R Z6808 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4150 u84 84),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1392,Z4884,Z1392,Z1392⟩,⟨(R u121 Z2128 121),Z5564,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3048 121),(R Z6928 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4306 u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5150 u84 84),Z1659,Z1659⟩,⟨Z2348,Z5773,Z2348,Z2348⟩,⟨Z3386,Z7138,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3663,Z7533,(R u65 Z70 65)⟩,⟨Z1028,Z4582,Z1028,Z1028⟩,⟨Z1843,Z5312,Z1843,Z1843⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6542 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z327 71),Z3861,(R (R Z7768 u28 28) u116 116),(R u71 Z327 71)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z4785 u90 90),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u71 Z2007 71),Z5452,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2865 117),(R Z6842 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4183 u84 84),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1484,(R Z5066 u84 84),Z1484,Z1484⟩,⟨(R Z2188 u108 108),Z5658,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6978 u108 108),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u96 (R u80 Z794 80) 96),Z4346,(R u96 (R u80 Z794 80) 96),(R u96 (R u80 Z794 80) 96)⟩,⟨Z1726,(R Z5185 u84 84),Z1726,Z1726⟩,⟨(R u126 Z2391 126),Z5837,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3452,(R Z7186 u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z164,Z3715,(R Z7591 u28 28),Z164⟩,⟨Z1079,Z4654,Z1079,Z1079⟩,⟨(R Z1895 u53 53),(R Z5338 u90 90),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2660 u116 116),Z6724,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3883,(R Z7830 u116 116),(R u71 Z363 71)⟩,⟨(R u121 Z1274 121),Z4812,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2052,Z5482,Z2052,Z2052⟩,⟨(R u57 Z2946 57),(R Z6874 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 Z577 80),Z4230,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1568,(R Z5090 u84 84),Z1568,Z1568⟩,⟨Z2255,Z5693,Z2255,Z2255⟩,⟨Z3254,Z7016,Z3254,Z3254⟩⟩,⟨⟨(R u65 Z853 65),Z4392,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1752,Z5211,Z1752,Z1752⟩,⟨(R u107 Z2433 107),(R Z5990 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3522,(R Z7290 u116 116),Z3522,Z3522⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,Z7311,(R u1 Z5 1)⟩,⟨Z869,Z4403,Z869,Z869⟩,⟨Z1757,Z5220,Z1757,Z1757⟩,⟨(R u107 Z2439 107),(R Z6022 u116 116),(R u107 Z2439 107),(R u107 Z2439 107)⟩⟩,⟨⟨(R Z188 u84 84),Z3733,(R Z7596 u28 28),(R Z188 u84 84)⟩,⟨Z1092,Z4671,Z1092,Z1092⟩,⟨(R u117 Z1903 117),(R Z5356 u90 90),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2668,(R Z6738 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z3966,(R (R Z7849 u108 108) u116 116),(R u80 (R u71 Z368 71) 80)⟩,⟨(R Z1282 u90 90),Z4819,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u120 Z2059 120),Z5493,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u121 Z2952 121),Z6885,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z586,Z4247,Z586,Z586⟩,⟨Z1579,(R Z5097 u84 84),Z1579,Z1579⟩,⟨Z2260,Z5707,Z2260,Z2260⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7058 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,(R Z7355 u28 28),(R u65 Z26 65)⟩,⟨Z919,Z4495,Z919,Z919⟩,⟨(R u107 Z1793 107),Z5256,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u80 Z2495 80),Z6138,(R u80 Z2495 80),(R u80 Z2495 80)⟩⟩,⟨⟨Z266,Z3775,(R Z7691 u28 28),Z266⟩,⟨(R Z1127 u118 118),Z4708,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1950,(R Z5380 u90 90),Z1950,Z1950⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6772,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨Z436,(R Z4124 u84 84),Z436,Z436⟩,⟨Z1376,Z4857,Z1376,Z1376⟩,⟨(R u57 Z2089 57),Z5535,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6903,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4283 u90 90),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u96 Z1633 96),(R Z5133 u84 84),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2325,Z5742,Z2325,Z2325⟩,⟨Z3353,Z7109,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,Z7506,(R u1 Z42 1)⟩,⟨Z976,Z4547,Z976,Z976⟩,⟨Z1828,Z5286,Z1828,Z1828⟩,⟨Z2576,(R Z6410 u28 28),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z315 7),Z3824,(R Z7748 u28 28),(R u7 Z315 7)⟩,⟨(R u71 Z1165 71),(R Z4768 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1977,(R Z5417 u90 90),Z1977,Z1977⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6818,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4162 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1444 u84 84) u90 90),Z4893,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨Z2151,Z5571,Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z6951,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4316,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1692 65),(R Z5165 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2360 62),Z5782,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3424,Z7152,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3675,(R Z7559 u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1051,Z4624,Z1051,Z1051⟩,⟨(R (R Z1865 u108 108) u116 116),(R Z5319 u90 90),(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨Z2632,(R Z6594 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z332 71),Z3868,(R Z7789 u116 116),(R u71 Z332 71)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R Z4792 u90 90),(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R u71 Z2018 71),Z5458,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6850,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z540,(R Z4192 u90 90),Z540,Z540⟩,⟨(R Z1496 u125 125),(R (R Z5073 u84 84) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2233 107),Z5666,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 Z3191 62),(R Z6990 u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u80 (R Z806 u78 78) 80),Z4362,(R u80 (R Z806 u78 78) 80),(R u80 (R Z806 u78 78) 80)⟩,⟨Z1736,(R Z5196 u90 90),Z1736,Z1736⟩,⟨Z2411,Z5846,Z2411,Z2411⟩,⟨Z3498,Z7232,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3546,(R Z7322 u28 28),(R u1 Z13 1)⟩,⟨Z879,Z4416,Z879,Z879⟩,⟨Z1761,Z5225,Z1761,Z1761⟩,⟨(R u107 Z2444 107),Z6051,(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R Z192 u84 84),Z3741,(R Z7616 u116 116),(R Z192 u84 84)⟩,⟨(R Z1102 u30 30),Z4676,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1919,(R Z5362 u90 90),Z1919,Z1919⟩,⟨Z2675,(R Z6744 u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z389 1),(R Z3986 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1312 u28 28),Z4825,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2067,Z5501,Z2067,Z2067⟩,⟨(R u121 Z2957 121),Z6890,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u14 Z602 14),(R Z4255 u90 90),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u96 Z1583 96),(R Z5104 u84 84),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R Z2266 u43 43),Z5712,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3319,Z7084,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R (R Z7360 u28 28) u116 116),(R u65 Z30 65)⟩,⟨Z942,Z4511,Z942,Z942⟩,⟨(R u107 Z1808 107),Z5261,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2535 121),(R Z6154 u108 108),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z289,Z3782,(R Z7714 u108 108),Z289⟩,⟨(R u7 Z1135 7),(R Z4751 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1955,(R Z5392 u90 90),Z1955,Z1955⟩,⟨(R (R u117 Z2771 117) u125 125),Z6795,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4131 u84 84),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1384,Z4863,Z1384,Z1384⟩,⟨(R u121 Z2115 121),Z5541,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3022 57),Z6918,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z4287 u90 90),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5140 u84 84),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨Z2334,Z5761,Z2334,Z2334⟩,⟨Z3372,Z7122,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3644,Z7516,(R u65 Z63 65)⟩,⟨Z983,Z4562,Z983,Z983⟩,⟨Z1832,Z5296,Z1832,Z1832⟩,⟨Z2584,(R Z6442 u116 116),Z2584,Z2584⟩⟩,⟨⟨(R u71 Z319 71),Z3835,(R (R Z7752 u28 28) u116 116),(R u71 Z319 71)⟩,⟨(R u71 Z1172 71),Z4773,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1987 7),Z5424,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 Z2857 120),(R Z6829 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R Z517 u43 43),(R Z4166 u84 84),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1469 u30 30),(R (R Z5057 u84 84) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2162,Z5579,Z2162,Z2162⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6961 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z745 71),Z4328,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R Z5172 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 (R u14 Z2367 14) 62),Z5821,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3430,(R Z7159 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3691,Z7572,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u117 Z1058 117),Z4642,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z5325 u90 90),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨Z2637,Z6634,Z2637,Z2637⟩⟩,⟨⟨(R u7 Z337 7),Z3876,(R Z7808 u108 108),(R u7 Z337 7)⟩,⟨(R u57 Z1239 57),(R Z4798 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2023 71),Z5465,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2939 57),(R Z6859 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z555,Z4206,Z555,Z555⟩,⟨(R u126 (R u96 Z1530 96) 126),(R (R Z5078 u84 84) u90 90),(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R u107 Z2237 107) u108 108),Z5681,(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u126 Z3209 126),(R Z6995 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z823 1),Z4376,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,(R Z5201 u90 90),Z1741,Z1741⟩,⟨(R Z2426 u43 43),Z5862,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3505,(R (R Z7253 u28 28) u108 108),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3563,(R Z7333 u28 28),(R u1 Z17 1)⟩,⟨Z909,Z4474,Z909,Z909⟩,⟨Z1765,Z5233,Z1765,Z1765⟩,⟨Z2459,(R Z6086 u108 108),Z2459,Z2459⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3755,Z7637,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1108,Z4690,Z1108,Z1108⟩,⟨Z1931,(R Z5367 u90 90),Z1931,Z1931⟩,⟨Z2682,Z6756,Z2682,Z2682⟩⟩,⟨⟨(R u65 Z418 65),Z4004,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),Z4842,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2071,Z5522,Z2071,Z2071⟩,⟨(R (R u121 Z2964 121) u125 125),Z6894,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z618,(R Z4260 u90 90),Z618,Z618⟩,⟨(R u96 Z1588 96),(R Z5110 u84 84),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2308,Z5726,Z2308,Z2308⟩,⟨Z3325,Z7089,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3606,Z7489,(R u65 Z34 65)⟩,⟨(R Z964 u84 84),Z4524,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1820,Z5267,Z1820,Z1820⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6245,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z296,Z3789,(R Z7735 u28 28),Z296⟩,⟨(R u7 Z1143 7),(R Z4757 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1963,(R Z5398 u90 90),Z1963,Z1963⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z6804 u116 116),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨Z464,(R Z4142 u84 84),Z464,Z464⟩,⟨Z1389,Z4881,Z1389,Z1389⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5549,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3045 121),(R Z6922 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z705,(R Z4292 u90 90),Z705,Z705⟩,⟨(R u96 (R u80 Z1646 80) 96),(R Z5146 u84 84),(R u96 (R u80 Z1646 80) 96),(R u96 (R u80 Z1646 80) 96)⟩,⟨(R Z2345 u125 125),Z5768,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3382,(R Z7132 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R Z7525 u28 28),(R u65 Z67 65)⟩,⟨(R Z994 u28 28),Z4568,(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1836,Z5302,Z1836,Z1836⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6518 u108 108),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z324 71),Z3858,(R (R Z7759 u28 28) u108 108),(R u71 Z324 71)⟩,⟨Z1183,Z4782,Z1183,Z1183⟩,⟨(R u7 Z1995 7),Z5447,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2862 117),(R Z6839 u28 28),(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4171 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1475,(R Z5062 u84 84),Z1475,Z1475⟩,⟨(R Z2185 u108 108),Z5655,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z6972 u28 28),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4340,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1720,(R Z5178 u84 84),Z1720,Z1720⟩,⟨(R u126 Z2382 126),Z5827,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3445,Z7176,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z161,Z3710,(R Z7588 u28 28),Z161⟩,⟨Z1070,Z4648,Z1070,Z1070⟩,⟨Z1876,(R Z5332 u90 90),Z1876,Z1876⟩,⟨Z2657,(R (R Z6694 u108 108) u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z344 7),Z3880,(R Z7823 u108 108),(R u7 Z344 7)⟩,⟨(R u57 Z1248 57),Z4806,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2041,Z5471,Z2041,Z2041⟩,⟨(R u57 Z2943 57),(R Z6865 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u80 Z573 80),Z4224,(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1564,(R (R Z5083 u84 84) u90 90),Z1564,Z1564⟩,⟨(R u107 Z2241 107),Z5688,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3232 u64 64),Z7003,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z847 65),Z4383,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1749,(R Z5207 u90 90),Z1749,Z1749⟩,⟨Z2430,Z5958,Z2430,Z2430⟩,⟨Z3517,(R Z7274 u108 108),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3569,(R Z7343 u28 28),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z4488,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1788,Z5250,Z1788,Z1788⟩,⟨(R (R Z2480 u16 16) u64 64),Z6122,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3760,(R (R Z7650 u28 28) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1119,Z4703,Z1119,Z1119⟩,⟨Z1943,(R Z5374 u90 90),Z1943,Z1943⟩,⟨(R u117 Z2757 117),(R Z6760 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4022,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1370,Z4848,Z1370,Z1370⟩,⟨(R u120 Z2075 120),Z5530,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6898,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z644,(R Z4274 u90 90),Z644,Z644⟩,⟨Z1594,(R Z5128 u84 84),Z1594,Z1594⟩,⟨Z2319,Z5736,Z2319,Z2319⟩,⟨Z3339,(R Z7097 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3611,(R Z7499 u116 116),(R u1 Z38 1)⟩,⟨Z969,Z4532,Z969,Z969⟩,⟨Z1824,Z5272,Z1824,Z1824⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6363 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 Z303 7),Z3816,(R Z7741 u28 28),(R u7 Z303 7)⟩,⟨(R u7 Z1149 7),(R Z4762 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z1973 u118 118),(R Z5406 u90 90),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2848 u53 53) u56 56),Z6811,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4151 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1393,Z4887,Z1393,Z1393⟩,⟨Z2136,Z5565,Z2136,Z2136⟩,⟨(R u121 Z3055 121),(R Z6930 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4307 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z5151 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2351 62),Z5774,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3388,Z7139,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R Z7537 u116 116),(R u65 Z71 65)⟩,⟨Z1044,Z4583,Z1044,Z1044⟩,⟨Z1845,(R Z5313 u90 90),Z1845,Z1845⟩,⟨Z2613,(R Z6546 u28 28),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z328 71),Z3862,(R Z7772 u108 108),(R u71 Z328 71)⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4787 u90 90),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u71 Z2010 71),Z5453,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u120 Z2914 120),(R Z6843 u28 28),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z531,(R Z4184 u84 84),Z531,Z531⟩,⟨Z1485,(R Z5067 u84 84),Z1485,Z1485⟩,⟨(R u107 Z2226 107),Z5661,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6980 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u96 (R u80 Z801 80) 96),Z4347,(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1729,(R Z5186 u84 84),Z1729,Z1729⟩,⟨(R Z2396 u78 78),Z5838,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3454,Z7203,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z165,Z3725,(R Z7592 u28 28),Z165⟩,⟨Z1082,Z4655,Z1082,Z1082⟩,⟨(R Z1897 u53 53),(R Z5339 u90 90),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R Z2661 u116 116),Z6725,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z364 71),Z3885,(R Z7835 u116 116),(R u71 Z364 71)⟩,⟨(R u121 Z1276 121),Z4814,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2053 u56 56),Z5486,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2947 57),(R Z6876 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u80 Z578 80),Z4231,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1571,(R Z5091 u84 84),Z1571,Z1571⟩,⟨Z2256,Z5696,Z2256,Z2256⟩,⟨Z3257,(R Z7020 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u65 Z854 65),Z4394,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1753,Z5212,Z1753,Z1753⟩,⟨(R u107 Z2434 107),Z5998,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3524,Z7307,Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3533,Z7314,(R u1 Z6 1)⟩,⟨Z875,Z4404,Z875,Z875⟩,⟨Z1758,Z5221,Z1758,Z1758⟩,⟨(R u107 Z2440 107),Z6030,(R u107 Z2440 107),(R u107 Z2440 107)⟩⟩,⟨⟨Z189,Z3735,Z7599,Z189⟩,⟨Z1095,Z4672,Z1095,Z1095⟩,⟨(R u117 Z1905 117),(R Z5357 u90 90),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2669,Z6741,Z2669,Z2669⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z3978 u84 84),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1296,Z4820,Z1296,Z1296⟩,⟨Z2061,Z5494,Z2061,Z2061⟩,⟨(R u121 Z2953 121),Z6887,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u80 Z589 80),Z4248,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨(R u96 Z1580 96),(R Z5100 u84 84),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2261,Z5709,Z2261,Z2261⟩,⟨(R Z3263 u125 125),Z7062,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R Z7356 u28 28),(R u65 Z27 65)⟩,⟨Z926,Z4506,Z926,Z926⟩,⟨(R u107 Z1796 107),Z5257,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6139,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩⟩,⟨⟨(R u14 Z267 14),Z3776,(R Z7692 u28 28),(R u14 Z267 14)⟩,⟨(R Z1128 u118 118),Z4730,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1951,(R Z5381 u90 90),Z1951,Z1951⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6773,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨Z440,(R (R Z4127 u84 84) u90 90),Z440,Z440⟩,⟨Z1378,Z4860,Z1378,Z1378⟩,⟨(R u57 Z2100 57),Z5536,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3018,(R Z6907 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u14 Z657 14),(R Z4284 u90 90),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 Z1634 96),(R Z5136 u84 84),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2326,Z5745,Z2326,Z2326⟩,⟨Z3355,Z7112,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R Z7510 u116 116),(R u1 Z43 1)⟩,⟨Z977,Z4548,Z977,Z977⟩,⟨Z1829,Z5290,Z1829,Z1829⟩,⟨Z2579,(R Z6411 u28 28),Z2579,Z2579⟩⟩,⟨⟨(R u7 Z316 7),Z3825,(R Z7749 u28 28),(R u7 Z316 7)⟩,⟨(R u71 Z1167 71),Z4769,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1981 7),Z5419,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6819 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z493,(R Z4163 u84 84),Z493,Z493⟩,⟨Z1447,Z4896,Z1447,Z1447⟩,⟨Z2157,Z5572,Z2157,Z2157⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6953,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4322,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1694 65),(R Z5166 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2362 62),Z5788,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3425,(R Z7154 u108 108),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3677,(R (R Z7562 u108 108) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u117 Z1053 117),Z4627,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1866 u108 108),(R Z5320 u90 90),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2633,Z6602,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z333 71),Z3873,Z7798,(R u71 Z333 71)⟩,⟨(R u120 Z1224 120),(R Z4793 u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u71 Z2019 71),Z5459,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z6852 u108 108),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨Z546,Z4196,Z546,Z546⟩,⟨(R Z1497 u125 125),(R (R Z5074 u84 84) u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u107 Z2234 107),Z5667,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6992 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z811,Z4363,Z811,Z811⟩,⟨Z1738,(R Z5197 u90 90),Z1738,Z1738⟩,⟨Z2415,Z5852,Z2415,Z2415⟩,⟨Z3500,Z7242,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3547,Z7326,(R u1 Z14 1)⟩,⟨Z882,Z4419,Z882,Z882⟩,⟨Z1762,Z5227,Z1762,Z1762⟩,⟨(R u107 Z2446 107),Z6054,(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨Z194,Z3750,(R Z7619 u108 108),Z194⟩,⟨Z1103,Z4686,Z1103,Z1103⟩,⟨Z1924,(R Z5363 u90 90),Z1924,Z1924⟩,⟨Z2676,Z6745,Z2676,Z2676⟩⟩,⟨⟨(R u1 Z392 1),(R Z3988 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4838,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u120 Z2068 120),Z5502,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2961 121),(R Z6891 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u14 Z605 14),(R Z4256 u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u96 Z1584 96),(R Z5105 u84 84),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R Z2267 u43 43),Z5715,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3321,(R Z7085 u28 28),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3594,Z7364,(R u65 Z31 65)⟩,⟨Z943,Z4512,Z943,Z943⟩,⟨Z1814,Z5262,Z1814,Z1814⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6162 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z292,Z3783,(R Z7716 u116 116),Z292⟩,⟨(R u7 Z1137 7),(R (R Z4752 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1957,(R Z5395 u90 90),Z1957,Z1957⟩,⟨(R u62 Z2789 62),(R Z6796 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u14 Z453 14),(R Z4132 u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1385,Z4866,Z1385,Z1385⟩,⟨(R u121 Z2117 121),Z5543,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3029 57),Z6919,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z4288 u90 90),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u96 (R u80 Z1640 80) 96),(R Z5141 u84 84),(R u96 (R u80 Z1640 80) 96),(R u96 (R u80 Z1640 80) 96)⟩,⟨Z2336,Z5762,Z2336,Z2336⟩,⟨Z3373,(R Z7126 u116 116),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3645,(R Z7520 u116 116),(R u65 Z64 65)⟩,⟨Z986,Z4564,Z986,Z986⟩,⟨Z1833,Z5297,Z1833,Z1833⟩,⟨Z2585,Z6450,Z2585,Z2585⟩⟩,⟨⟨(R u71 Z320 71),Z3837,(R Z7753 u28 28),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z4774,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),Z5425,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 Z2858 120),Z6832,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4167 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1470 u30 30),(R Z5058 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2171,Z5580,Z2171,Z2171⟩,⟨(R (R Z3094 u28 28) u64 64),Z6963,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z746 71),Z4330,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5173 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z5822,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3433,(R Z7165 u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z141,Z3696,(R Z7578 u28 28),Z141⟩,⟨Z1060,Z4643,Z1060,Z1060⟩,⟨(R (R Z1870 u108 108) u116 116),(R Z5326 u90 90),(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨Z2638,(R Z6638 u108 108),Z2638,Z2638⟩⟩,⟨⟨(R u7 Z338 7),Z3877,(R Z7810 u116 116),(R u7 Z338 7)⟩,⟨(R u57 Z1242 57),Z4799,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2024,Z5466,Z2024,Z2024⟩,⟨(R u57 Z2940 57),(R Z6861 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z561,Z4212,Z561,Z561⟩,⟨(R u126 Z1535 126),(R (R Z5080 u84 84) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R u107 Z2238 107) u108 108),Z5685,(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z6996 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4379,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1743,(R Z5202 u90 90),Z1743,Z1743⟩,⟨(R Z2427 u43 43),Z5868,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3506,(R Z7254 u28 28),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3564,Z7334,(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4476,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1768,Z5234,Z1768,Z1768⟩,⟨(R Z2475 u64 64),(R Z6087 u108 108),(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3756,(R Z7641 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1110,Z4691,Z1110,Z1110⟩,⟨Z1937,(R Z5368 u90 90),Z1937,Z1937⟩,⟨Z2686,Z6757,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z421 65),Z4010,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),Z4843,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u120 Z2072 120),Z5524,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z2965,Z6895,Z2965,Z2965⟩⟩,⟨⟨Z625,(R Z4266 u90 90),Z625,Z625⟩,⟨(R u96 Z1589 96),(R Z5113 u84 84),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2310,Z5730,Z2310,Z2310⟩,⟨Z3326,Z7092,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z35,Z3608,Z7490,Z35⟩,⟨(R Z966 u84 84),Z4526,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1821,Z5269,Z1821,Z1821⟩,⟨(R u121 Z2547 121),Z6354,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z297 u78 78),Z3799,(R Z7736 u28 28),(R Z297 u78 78)⟩,⟨(R u7 Z1145 7),(R Z4758 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1965,(R Z5401 u90 90),Z1965,Z1965⟩,⟨Z2825,Z6806,Z2825,Z2825⟩⟩,⟨⟨Z470,(R Z4144 u84 84),Z470,Z470⟩,⟨Z1390,Z4882,Z1390,Z1390⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5550,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3046 121),Z6923,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4294 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u96 (R u80 Z1649 80) 96),(R Z5147 u84 84),(R u96 (R u80 Z1649 80) 96),(R u96 (R u80 Z1649 80) 96)⟩,⟨(R Z2346 u125 125),Z5769,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3384,(R (R Z7133 u28 28) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R (R Z7527 u28 28) u108 108),(R u65 Z68 65)⟩,⟨Z1023,Z4570,Z1023,Z1023⟩,⟨Z1837,Z5305,Z1837,Z1837⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6526 u116 116),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u71 Z325 71),Z3859,(R (R Z7761 u28 28) u116 116),(R u71 Z325 71)⟩,⟨(R Z1203 u32 32),Z4783,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u7 Z1996 7),Z5448,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2863 117),(R Z6840 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z525,(R Z4172 u84 84),Z525,Z525⟩,⟨Z1476,(R Z5063 u84 84),Z1476,Z1476⟩,⟨(R Z2186 u108 108),Z5656,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u128 128),Z6973,(R (R (R Z3123 u108 108) u116 116) u128 128),(R (R (R Z3123 u108 108) u116 116) u128 128)⟩⟩,⟨⟨(R u96 (R u80 Z790 80) 96),Z4342,(R u96 (R u80 Z790 80) 96),(R u96 (R u80 Z790 80) 96)⟩,⟨Z1723,(R Z5181 u84 84),Z1723,Z1723⟩,⟨(R u126 Z2386 126),Z5830,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3446,(R Z7178 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z162,Z3712,(R Z7589 u28 28),Z162⟩,⟨Z1076,Z4650,Z1076,Z1076⟩,⟨Z1893,(R Z5333 u90 90),Z1893,Z1893⟩,⟨Z2658,Z6713,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z361 71),Z3881,(R Z7825 u116 116),(R u71 Z361 71)⟩,⟨(R u57 Z1253 57),Z4807,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2045,Z5472,Z2045,Z2045⟩,⟨(R u57 Z2944 57),(R Z6867 u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z574,Z4226,Z574,Z574⟩,⟨Z1565,(R (R Z5086 u84 84) u90 90),Z1565,Z1565⟩,⟨Z2253,Z5691,Z2253,Z2253⟩,⟨(R Z3233 u64 64),(R Z7005 u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z849 65),Z4384,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1750,Z5208,Z1750,Z1750⟩,⟨Z2431,Z5974,Z2431,Z2431⟩,⟨Z3519,(R Z7276 u116 116),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3570,Z7347,(R u65 Z22 65)⟩,⟨(R Z915 u90 90),Z4490,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1789 u43 43),Z5251,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2482,Z6126,Z2482,Z2482⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3761,Z7654,(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1124 u118 118),Z4704,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1945,(R Z5375 u90 90),Z1945,Z1945⟩,⟨(R u117 Z2758 117),Z6765,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4042,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z4849,Z1372,Z1372⟩,⟨(R u120 Z2076 120),Z5531,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6899 u116 116),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4275 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1597,(R Z5130 u84 84),Z1597,Z1597⟩,⟨Z2320,Z5737,Z2320,Z2320⟩,⟨Z3341,Z7098,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,Z7501,(R u1 Z39 1)⟩,⟨Z971,Z4534,Z971,Z971⟩,⟨Z1825,Z5275,Z1825,Z1825⟩,⟨Z2560,(R Z6386 u108 108),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z304 7),Z3818,(R Z7743 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),(R Z4763 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z1974 u118 118),(R Z5407 u90 90),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6812,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4152 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u96 Z1426 96),Z4888,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2140,Z5566,Z2140,Z2140⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6946,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4308 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5152 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2354 62),Z5777,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3390,(R Z7141 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3670,(R Z7542 u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1046 u53 53),Z4584,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1848,(R Z5315 u90 90),Z1848,Z1848⟩,⟨Z2619,(R (R Z6554 u28 28) u108 108),Z2619,Z2619⟩⟩,⟨⟨(R u71 Z329 71),Z3863,(R Z7778 u108 108),(R u71 Z329 71)⟩,⟨(R u120 Z1212 120),(R Z4788 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u71 Z2012 71),Z5454,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R Z6844 u28 28) u108 108),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u107 Z532 107),(R Z4187 u84 84),(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1487,(R Z5068 u84 84),Z1487,Z1487⟩,⟨(R u107 Z2228 107),Z5662,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u62 Z3181 62),(R Z6982 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u80 Z802 80),Z4348,(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1732,(R Z5192 u84 84),Z1732,Z1732⟩,⟨Z2401,Z5841,Z2401,Z2401⟩,⟨Z3456,Z7209,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z166,Z3727,(R (R Z7593 u28 28) u108 108),Z166⟩,⟨Z1083,Z4666,Z1083,Z1083⟩,⟨Z1899,(R Z5352 u90 90),Z1899,Z1899⟩,⟨(R Z2663 u116 116),Z6734,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z3886,(R (R Z7838 u108 108) u116 116),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u121 Z1277 121),Z4815,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2055 u56 56),Z5487,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2948 57),(R Z6878 u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z580,Z4232,Z580,Z580⟩,⟨Z1572,(R Z5092 u84 84),Z1572,Z1572⟩,⟨Z2257,Z5697,Z2257,Z2257⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7025 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z856 65),Z4396,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1754,Z5214,Z1754,Z1754⟩,⟨Z2435,Z6002,Z2435,Z2435⟩,⟨Z3525,Z7308,Z3525,Z3525⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42230 ok42230)
