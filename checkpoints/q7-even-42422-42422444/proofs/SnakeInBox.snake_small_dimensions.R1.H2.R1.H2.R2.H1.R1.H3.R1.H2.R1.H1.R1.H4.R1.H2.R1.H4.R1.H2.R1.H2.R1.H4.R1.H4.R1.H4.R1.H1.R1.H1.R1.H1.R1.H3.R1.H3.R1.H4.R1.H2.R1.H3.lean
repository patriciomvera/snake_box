import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s9388 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 94568469331996) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 14564253893) (lf 864785690750533676) (lf 14564253893) (lf 14564253893)) (node (lf 139653010940122) (lf 1053958868151468084) (lf 139653010940122) (lf 139653010940122)) (lf 8121147495)) (node (node (lf 12416360585) (lf 1144008871808172039) (lf 12416360585) (lf 12416360585)) (node (lf 131956429430988) (lf 8043699245025388494892) (lf 131956429430988) (lf 131956429430988)) (node (lf 15973802182) (lf 1144040757645852724) (lf 15973802182) (lf 15973802182)) (lf 3260675)) (node (node (lf 123708011454621) (lf 136353804124246) (lf 123708011454621) (lf 123708011454621)) (node (lf 1777753) (lf 9371927868729675431980) (lf 1777753) (lf 1777753)) (node (lf 1630363545429098538) (lf 936830091722833940) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3490139)) (node (node (lf 434205) (lf 119852807651368) (lf 434205) (lf 434205)) (node (lf 1818843) (lf 981890277923356724) (lf 1818843) (lf 1818843)) (lf 69826572574827) (lf 3359091))) (node (node (node (lf 9740061023700435124228) (lf 426024) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 44535388921925) (lf 1144008871808253996) (lf 44535388921925) (lf 44535388921925)) (node (lf 1585320401457315920) (lf 1026938369496236084) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 8523800663)) (node (node (lf 1286173) (lf 15033172020) (lf 1286173) (lf 1286173)) (node (lf 48933972369429) (lf 7896161321232462676012) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121016421) (lf 1144050653250650164) (lf 8121016421) (lf 8121016421)) (lf 3277083)) (node (node (lf 3288703019) (lf 136354743648356) (lf 3288703019) (lf 3288703019)) (node (lf 66526963769429) (lf 9150593961442522431532) (lf 66526963769429) (lf 66526963769429)) (node (lf 1949931) (lf 122052099522586) (lf 1949931) (lf 1949931)) (lf 3490145)) (node (node (lf 12953526449) (lf 94561624293420) (lf 12953526449) (lf 12953526449)) (node (lf 15101304989) (lf 1053947873035026484) (lf 15101304989) (lf 15101304989)) (lf 140203907735783) (lf 3375481))) (node (node (node (lf 1220629) (lf 16107044904) (lf 1220629) (lf 1220629)) (node (lf 1062970472298815684) (lf 8043645201829859950636) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 7181492323) (lf 1026940568519524404) (lf 7181492323) (lf 7181492323)) (lf 2040024)) (node (node (lf 120957017759892) (lf 16643981364) (lf 120957017759892) (lf 120957017759892)) (node (lf 1531272257522515988) (lf 9150539918246993887276) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121016361) (lf 8412724221582542372950) (lf 8121016361) (lf 8121016361)) (lf 3424597)) (node (node (lf 132504104607917) (lf 136355548954736) (lf 132504104607917) (lf 132504104607917)) (node (lf 16711950553) (lf 9371972904725949218860) (lf 16711950553) (lf 16711950553)) (node (lf 16175177957) (lf 107764488159300) (lf 16175177957) (lf 16175177957)) (lf 3424613)) (node (node (lf 14295867589) (lf 981879282806980652) (lf 14295867589) (lf 14295867589)) (node (lf 1826911) (lf 954875276826345524) (lf 1826911) (lf 1826911)) (lf 139654084813030) (lf 3506553))) (node (node (node (lf 14228357269) (lf 119858310889516) (lf 14228357269) (lf 14228357269)) (node (lf 129757137707204) (lf 8633941012189639344172) (lf 129757137707204) (lf 129757137707204)) (node (lf 1603336999258325028) (lf 1117015860944044084) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 1720444884563640414)) (node (node (lf 2080595991) (lf 126456722931776) (lf 2080595991) (lf 2080595991)) (node (lf 118761551593620) (lf 9371909854331165917228) (lf 118761551593620) (lf 118761551593620)) (node (lf 8121098281) (lf 118753161986060) (lf 8121098281) (lf 8121098281)) (lf 3490135)) (node (node (lf 532533) (lf 963864884028997672) (lf 532533) (lf 532533)) (node (lf 1558295504352788506) (lf 136347495350324) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 15906676909) (lf 3506539)) (node (node (lf 1630279) (lf 1053936877918650412) (lf 1630279) (lf 1630279)) (node (lf 69825498701911) (lf 1144026463994478644) (lf 69825498701911) (lf 69825498701911)) (lf 974947) (lf 3383707)))) (node (node (node (node (lf 872488965) (lf 10469408796) (lf 872488965) (lf 872488965)) (node (lf 13356277897) (lf 918828887084285996) (lf 13356277897) (lf 13356277897)) (node (lf 139653010940118) (lf 1080980466318344244) (lf 139653010940118) (lf 139653010940118)) (lf 8121147479)) (node (node (lf 972878684649324680) (lf 13690830900) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 5839167571) (lf 8265060173910305767468) (lf 5839167571) (lf 5839167571)) (node (lf 1949927) (lf 1117021358502264884) (lf 1949927) (lf 1949927)) (lf 3482023)) (node (node (lf 1351717) (lf 136354072559706) (lf 1351717) (lf 1351717)) (node (lf 53332287348821) (lf 8412724198492798189612) (lf 53332287348821) (lf 53332287348821)) (node (lf 15973843179) (lf 999880487445544980) (lf 15973843179) (lf 15973843179)) (lf 3408225)) (node (node (lf 368669) (lf 123151745187880) (lf 368669) (lf 368669)) (node (lf 14832853205) (lf 1008911876090232884) (lf 14832853205) (lf 14832853205)) (lf 69826438324327) (lf 3391859))) (node (node (node (lf 42334217805837) (lf 12885426216) (lf 42334217805837) (lf 42334217805837)) (node (lf 44535388872717) (lf 7527136367765052981292) (lf 44535388872717) (lf 44535388872717)) (node (lf 1585320401457315872) (lf 1080981565829988404) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 8523800631)) (node (node (lf 15944730714125) (lf 15301640244) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734814781461) (lf 8043735273822407524396) (lf 46734814781461) (lf 46734814781461)) (node (lf 6913040425) (lf 1144042956669141046) (lf 6913040425) (lf 6913040425)) (lf 3490125)) (node (node (lf 3020251149) (lf 131956831289446) (lf 3020251149) (lf 3020251149)) (node (lf 14564384981) (lf 9371954890327439704108) (lf 14564384981) (lf 14564384981)) (node (lf 16175177963) (lf 936836688792600608) (lf 16175177963) (lf 16175177963)) (lf 3514795)) (node (node (lf 1613893) (lf 918828887084269612) (lf 1613893) (lf 1613893)) (node (lf 14832804045) (lf 1080969471201902644) (lf 14832804045) (lf 14832804045)) (lf 140203773485287) (lf 3408249))) (node (node (node (lf 46732801122323) (lf 16643981352) (lf 46732801122323) (lf 46732801122323)) (node (lf 120960239378628) (lf 8265006130714777223212) (lf 120960239378628) (lf 120960239378628)) (node (lf 7181459523) (lf 1080983764853276724) (lf 7181459523) (lf 7181459523)) (lf 2039992)) (node (node (lf 14765260957) (lf 17046683700) (lf 14765260957) (lf 14765260957)) (node (lf 1531272257522401300) (lf 9371900847131911159852) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 8121098341) (lf 8191327221019652587528) (lf 8121098341) (lf 8121098341)) (lf 3490133)) (node (node (lf 16107700401) (lf 139654620758136) (lf 16107700401) (lf 16107700401)) (node (lf 2040025) (lf 9150638997438796218412) (lf 2040025) (lf 2040025)) (node (lf 16175177933) (lf 8191291225207982391364) (lf 16175177933) (lf 16175177933)) (lf 3391851)) (node (node (lf 15369609413) (lf 1008900880973856812) (lf 15369609413) (lf 15369609413)) (node (lf 53332690034775) (lf 981896874993221684) (lf 53332690034775) (lf 53332690034775)) (lf 1657386792661942320) (lf 3187075))) (node (node (node (lf 10256632915856606773254) (lf 123156845821996) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1712209) (lf 8855301941074556616748) (lf 1712209) (lf 1712209)) (node (lf 15839568068) (lf 1053967664244621364) (lf 15839568068) (lf 15839568068)) (lf 210015244697694)) (node (node (lf 1318945) (lf 136352327729216) (lf 1318945) (lf 1318945)) (node (lf 990910679573102740) (lf 8412697176895033917484) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 61030076801099) (lf 122052099522572) (lf 61030076801099) (lf 61030076801099)) (lf 3391835)) (node (node (lf 532525) (lf 981879282806915112) (lf 532525) (lf 532525)) (node (lf 14899970267) (lf 918839882200645684) (lf 14899970267) (lf 14899970267)) (lf 15906480301) (lf 3285391)) (node (node (lf 15503909063) (lf 1080958476085526572) (lf 15503909063) (lf 15503909063)) (node (lf 69825364451415) (lf 963886874261880884) (lf 69825364451415) (lf 69825364451415)) (lf 811091) (lf 3408255)))) (node (node (node (node (lf 73735) (lf 136349911810076) (lf 73735) (lf 73735)) (node (lf 118761216049288) (lf 963864884029079596) (lf 118761216049288) (lf 118761216049288)) (node (lf 53332690018385) (lf 1117009263874179124) (lf 53332690018385) (lf 53332690018385)) (lf 8121147447)) (node (node (lf 972878685320429704) (lf 14227767348) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 6107603027) (lf 8633995055385167888428) (lf 6107603027) (lf 6107603027)) (node (lf 1892550) (lf 1117024657037197364) (lf 1892550) (lf 1892550)) (lf 3178761)) (node (node (lf 1409189) (lf 136354475212896) (lf 1409189) (lf 1409189)) (node (lf 66526426882133) (lf 8486511174787770613804) (lf 66526426882133) (lf 66526426882133)) (node (lf 15973843179) (lf 122052099260442) (lf 15973843179) (lf 15973843179)) (lf 3440993)) (node (node (lf 2089153) (lf 128649974415400) (lf 2089153) (lf 2089153)) (node (lf 14832853197) (lf 1026926274868150324) (lf 14832853197) (lf 14832853197)) (lf 132507192090855) (lf 3424627))) (node (node (node (lf 1140957193) (lf 15301640232) (lf 1140957193) (lf 1140957193)) (node (lf 1495239061920104516) (lf 7822284272944942678060) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1585320401054597152) (lf 1117010363385823284) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 7986667575)) (node (node (lf 1946378253) (lf 15435874356) (lf 1946378253) (lf 1946378253)) (node (lf 48933972254741) (lf 8412670155297269645356) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121098343) (lf 8412679184486756958292) (lf 8121098343) (lf 8121098343)) (lf 3375445)) (node (node (lf 15839133869) (lf 136354877866086) (lf 15839133869) (lf 15839133869)) (node (lf 1777879) (lf 8634103141776224976940) (lf 1777879) (lf 1777879)) (node (lf 15906726117) (lf 101166076215332) (lf 15906726117) (lf 15906726117)) (lf 3375461)) (node (node (lf 55531042086981) (lf 954857684640104492) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832803997) (lf 1116998268757737524) (lf 14832803997) (lf 14832803997)) (lf 131957436268774) (lf 3424633))) (node (node (node (lf 46732801187861) (lf 11543150636) (lf 46732801187861) (lf 46732801187861)) (node (lf 129756332400836) (lf 8412580083304722071596) (lf 129756332400836) (lf 129756332400836)) (node (lf 7181459491) (lf 1117012562409111604) (lf 7181459491) (lf 7181459491)) (lf 1941725)) (node (node (lf 14765236372) (lf 16643981366) (lf 14765236372) (lf 14765236372)) (node (lf 121510330671253) (lf 8265105209906579554348) (lf 121510330671253) (lf 121510330671253)) (node (lf 7584129065) (lf 122052099260428) (lf 7584129065) (lf 7584129065)) (lf 3359063)) (node (node (lf 3557072917) (lf 94561624227880) (lf 3557072917) (lf 3557072917)) (node (lf 1558297154224275530) (lf 9371999926323713490988) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 16175177901) (lf 972891874627551306) (lf 16175177901) (lf 16175177901)) (lf 3441003)) (node (node (lf 15369674949) (lf 1026915279751774252) (lf 15369674949) (lf 15369674949)) (node (lf 69825498701915) (lf 1080976068271767604) (lf 69825498701915) (lf 69825498701915)) (lf 132507191877809) (lf 3416479))) (node (node (node (lf 1753239) (lf 125355869110316) (lf 1753239) (lf 1753239)) (node (lf 62128917192781) (lf 9150449846254446313516) (lf 62128917192781) (lf 62128917192781)) (node (lf 15839568036) (lf 1117018059967332404) (lf 15839568036) (lf 15839568036)) (lf 210015244632158)) (node (node (lf 12953329821) (lf 136353133035596) (lf 12953329821) (lf 12953329821)) (node (lf 103367511432038939215151174) (lf 8634058105779951190060) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 58830516477995) (lf 999917870841004044) (lf 58830516477995) (lf 58830516477995)) (lf 3440987)) (node (node (lf 532509) (lf 105557411659816) (lf 532509) (lf 532509)) (node (lf 14899970267) (lf 954868679756480564) (lf 14899970267) (lf 14899970267)) (lf 1957999) (lf 3457393)) (node (node (lf 15436792007) (lf 1116987273641361452) (lf 15436792007) (lf 15436792007)) (node (lf 140202699612375) (lf 981901273039798324) (lf 140202699612375) (lf 140202699612375)) (lf 203417570787410) (lf 3441023)))) (node (node (node (node (lf 188423) (lf 11543085096) (lf 188423) (lf 188423)) (node (lf 58829979623499) (lf 1080958476085542956) (lf 58829979623499) (lf 58829979623499)) (node (lf 53332690018337) (lf 981902372551442484) (lf 53332690018337) (lf 53332690018337)) (lf 8523800679)) (node (node (lf 1270031589472165906) (lf 14630469684) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 6107619411) (lf 9371864818334892130348) (lf 6107619411) (lf 6107619411)) (node (lf 7584145509) (lf 1144046255204073524) (lf 7584145509) (lf 7584145509)) (lf 3162391)) (node (node (lf 1867941) (lf 131956697071716) (lf 1867941) (lf 1867941)) (node (lf 66526963769431) (lf 8634085127377715462188) (lf 66526963769431) (lf 66526963769431)) (node (lf 1933547) (lf 114354578604058) (lf 1933547) (lf 1933547)) (lf 3473761)) (node (node (lf 2080960) (lf 139646432870440) (lf 2080960) (lf 2080960)) (node (lf 14832853149) (lf 1035933474257109044) (lf 14832853149) (lf 14832853149)) (lf 140203907735787) (lf 3506547))) (node (node (node (lf 1812127763) (lf 15435874344) (lf 1812127763) (lf 1812127763)) (node (lf 1495237412451287052) (lf 7896071249239915102252) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7181475939) (lf 1144031961552699444) (lf 7181475939) (lf 7181475939)) (lf 206716307161176)) (node (node (lf 121506840682645) (lf 15704342580) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531272257522516036) (lf 8634031084182186917932) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 7584145449) (lf 8412697199984778100822) (lf 7584145449) (lf 7584145449)) (lf 3391829)) (node (node (lf 15839109284) (lf 136355146301546) (lf 15839109284) (lf 15839109284)) (node (lf 1777877) (lf 9150611975841031946284) (lf 1777877) (lf 1777877)) (node (lf 15906726093) (lf 122052099522602) (lf 15906726093) (lf 15906726093)) (lf 3391845)) (node (node (lf 46734412128261) (lf 963864884029063212) (lf 46734412128261) (lf 46734412128261)) (node (lf 14832738461) (lf 1144019866924613684) (lf 14832738461) (lf 14832738461)) (lf 139654084813034) (lf 3449251))) (node (node (node (lf 14295474325) (lf 116559775957036) (lf 14295474325) (lf 14295474325)) (node (lf 129757137731789) (lf 8486367059599694495788) (lf 129757137731789) (lf 129757137731789)) (node (lf 6778560549) (lf 1026943867054456884) (lf 6778560549) (lf 6778560549)) (lf 1933532)) (node (node (lf 120957017759892) (lf 125357211287616) (lf 120957017759892) (lf 120957017759892)) (node (lf 120960776315028) (lf 8412679162496524402732) (lf 120960776315028) (lf 120960776315028)) (node (lf 8120999977) (lf 114354578604044) (lf 8120999977) (lf 8120999977)) (lf 3424599)) (node (node (lf 16711688377) (lf 954857684640038952) (lf 16711688377) (lf 16711688377)) (node (lf 1558297154224275482) (lf 117653515976756) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 15906676941) (lf 999913472794427466) (lf 15906676941) (lf 15906676941)) (lf 3457387)) (node (node (lf 125358554316997) (lf 1035922479140732972) (lf 125358554316997) (lf 125358554316997)) (node (lf 53332690034719) (lf 1117004865827602484) (lf 53332690034719) (lf 53332690034719)) (lf 132507124990160) (lf 3359103))) (node (node (node (lf 10805747849) (lf 136350985551916) (lf 10805747849) (lf 10805747849)) (node (lf 16174948557) (lf 9371810775139363586092) (lf 16174948557) (lf 16174948557)) (node (lf 7986864231) (lf 1144039658134208564) (lf 7986864231) (lf 7986864231)) (lf 17114710238)) (node (node (lf 15100813469) (lf 136353669906516) (lf 15100813469) (lf 15100813469)) (node (lf 103366625961301253300994070) (lf 8855419034664868462636) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1630363545429098570) (lf 999880487445282836) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3473755)) (node (node (lf 434221) (lf 116553870114856) (lf 434221) (lf 434221)) (node (lf 1802459) (lf 963875879145439284) (lf 1802459) (lf 1802459)) (lf 62129856929895) (lf 3482023)) (node (node (lf 14027382981) (lf 1144008871808237612) (lf 14027382981) (lf 14027382981)) (node (lf 123160269373654) (lf 1026937269984591924) (lf 123160269373654) (lf 123160269373654)) (lf 8523817079) (lf 3506559)))))
set_option maxRecDepth 524288 in
private def p9388 : Prog := (q (q (ReplayFast.packedGroup 6 0x45606982b08227037c0e78113022a0164064820f05ae043c02d826904de0d6c051836a822b044c069827f04cd044e0e7811301920454004825d00be0a3c14c828b0306028c0878368822b0dcc02f81330535044e0698330821b021c16340f78586017c18b40df8526098a037c06500dd036e14e831081b30b4402f831e81af0c1c17e82f301860992004c0ef001103160cb81408177017c10782eb021e021c0c480a706b202c60e581bc813703d40b0819c8113017c170406f8206036a01dc071017500e60bd813e805300a40fa4037800200dc14a82e4806f016c13a4029837a06c40ee400181a60002009c151008a0472000c001001f039c06f40018002089c000823105d2000400980650452076c107826d014a03241358087001e00a40de81bb0362070c05881dd04f60044035809d021a00ec08d8195006d00a6043800f01920d6413d815f03720a94175400f8192003c0de81b103ba01ac0be400f82a2029406a80f10236046403581dd037206b40c0800e80270ba40008229045e004c06480290072021c0d98327013a0734187815f054a0c8201cc0c9014a0be417a80f502c206fc0fd81ff035e070405881e7021600440ca82ec805305441118087013608ca009c1db04490006000805f043d0006000805f043100061748029042e0314064805f00b200040098039037a06940c28065050100e602c805f01920294013808700ca0d64140828f030a063c0f581e3054a044414b402780b2017c03282988027016402f80650515000602f80c9014a0664044808706ea08841448185034a063c0f581af03c602bc0588113022a06f403780130002035c06a803901ee009a044c05f01920b9c16a81a5031e07140f5808903c1035e02f80a501ae036416a4089819203d40448374818b0314032829281f701ec09040c5814a0aec02f82a30596021c0bf828d058a03ec0de81a5018a0a9a07dc08701aa03ec153c2b5054b01ec092421783b6017c10b4199814a032402f8283054e0a940c2837501ea06940c781fd03d6066409d81e281af03240bf80d68367021c1ba40d78366029406b40fd81fa036a16dc27f05c5073e0e7826c85630ac4182426d84da016c16e426b85b609aa16bc18503060b5a175c26f00b60b7a13dc27b00b60baa0e6c0f3039a0d620edc075017703b400b80cf0175064e00b81da82af055c0c9429380be016414942ed807600c2174c15706bd0b9e0bf8185065503e607a80f885c7099c176416782a6059a169c13704a90ac602f82b0858f031c1b84277826e097a107c2e904f106e6173805b04ed026e0bf820f01ea03240dc81bb03fe070c0cc809b02110aee02f82c6853f017c169428d814a04440c3828d0396075213fc05904fd098e13182e282c7058c0c3819883a3078c0e8429d80be0aea13fc05f053909ce02c805f0521099e02d827c84c7016c13941a7834e016402f829e834f09fc02d82ee815704dc13140a9826e099a02ac06d021e0154055836f0152069a16dc05b05b50cc614e830180be0bb214ac05f05290ba602d82e88323027c0bb40d181a20642157c2af00be0c02197c0c501920cc2146c11102c604fa0e7c05900be0a32094c2ed05ca04a4173409b82ba026a055c18f03d6073c0d780ab015d0996036836083af0c6c09b826481f303e419741cd8376075a0afc181039a057a1bac17f019206cc107419380e6046a02bc0570325083e052820e81a7034c0c841a98352063a007c111001d0dce09982ea83df06ac0f7430d8192030c186425d826e09721b8c1b306b107360e6818e86df01b40f9436d80c2018c13e41e1814a07821b5c00f03d106fe0bf819882fb054408d417b82fa06fa08cc169033d02ae0bd80ab0231083e07a80d482bf057c088813e825f09340978212825b04e4096820e86d301b40b8c01b035602ba019c03d006505260a38149029605c2074c047009d01460288368806b03b400b8034808303a4020803281c7038c06f436982aa01320fcc0fd01c107de09b81330421035e07a80d6807f03a401f803282f3072c0fe40bd82f205ec05e41a9835207a20fac0a501ad07ce0878118832f05e40cc402f805e065a044c089021107be05180c30161079e08d806b015d07960f5836883c306bc05741df80ea02e20ebc1c3021107460f5818e81b7039c06d41cd839a07520d9c1bd034b07340c7417582ea05b20adc15b013105360a6814682cf03ac0cb414f829e051a0a2c14b02ce0512004c153032d001e05e81b30035001600281a5000d00160028008839707bc0f241b783de06da0e4c1ef03a107060e581c88373072c0e041b3839606e20d5c1cb036506860e581aa82fb077c0eb400f83f2003a00dc1e702f9003e0f0817c800306840004007801e001c00d41ed81be0402048c09f0121078e0fa81e302f9077605280ae83b700f401841bb83ea06ea0e6c1ef03d906be0fa81ae835307e40fb836a834f05f40ee81cc8073076c0d4401b8072006a0d2c1a703e606920eec1f903c1074e0fa81d28347068c0ee436b82fe066a1b4c17f031d0d9e01d80170061032e06580ed016f005c05b4365852a09d602c82748137026c0bb41e583ca05f20d8c1ef03610d8e05e81ad036b07e40da4361814602ba1afc0ef032d073e0fa81ce81b3021c06c435d83f207da1adc185031d0d6607980a701a9) (ReplayFast.packedGroup 6 0x30c0798361006e0464124833300520cf40d6818d04a204d4001800d036a001405f4007814a034c008824f008209140448079007209040ab80c301e60924087800680730044044807b013e05b40cf401f849e091411e819f02ba012403e824d019a07e40888243014a021c01c813f03aa07640d881a10096023400f806d02ea0924032805505b5012e0828339011602ba00fc08d06aa01ac08380ad010a0d2c00f8340809308f4122811904a2028404e804901c2090a024c08706ae01ec07982408057034c0078011049e08fc04480f1005601f412681f90222090c0528049047a021c01c80d5023e02c2024c0d3047e003c015808900fa07e412180a5009205ec02d404981a6022403e81f904860044127824d022203c40ae816d007208f404f803d008d00e6043803901a900f6039801a805703c4069800f0022093c11f8041048a0224015803d02ba05a4128807900f6055c120823d0186027408481c3038a071c0d781d3036e068c1b080bd02e601ac0a080490236056410f403d81e2091403c803504a201ec0ab8241047a030c051809d021207140db80bd000d00d60be815100fe05da015c0f101a6003c008824f047e0104122808900f20924087807b0482030c0518007846a0634003401181a605340a2824904a2049c01e824c801f0104069800f002207b400ac195028d0046122825301c2090c07a814d049208fc0a48011029e0944050823d00ee02740368352801f034c0208089002a003c07880e0801f034c12780890082005400780e7040a08fc01580a3048201ec031805d043e015c11d402b84a60384081807b00de093200ac24f048a094c121810101ea02440b78015047a021c1a7833b0096087c0288066802b08fc05280f502a602540158205047e08c400c8235002a062c01a813d068500ae1028345066a00ac00c833e812b03bc04b807f0131024611f824504a6090c07a80a500de048c126406f830e04440bc81628083034403780410121022606980888127082c02c82088113084c044809100de01040008051024a016a048c20500c208c2044c14d049204ac09a824d00220942037c23100b208ea02bc05100ae016e097825080ab05640264047849201160958212807b05ac091403786c2028c1b14027808e009c022403582f2066a018c075004f056408d40118296004200dc095032a024a008c1650285003e0f680dc80130d3408b835080030024007800101ed003e0008009001e0b3402f831a801f004406580010252002406f80d9001e00c406d80fd01ea029401e40118002006c094800900de009c03280ed0022036c06c803502fe03e40c780a703d607a40dd81d303c60d7401b8358804f0024000801b00de04a403280d901f2009c06d80fd006a028c01ec17f031e0dd40f581e903a6078c1ae8037827a04ec062403582260ada018c0c901f9009e19780c70659006e01b80098036002402f821a8037006c069800902bd006e0558009803603b40048011818202da004c009002200d4007802705ce00c2013c009004e004201ac0110012034c14f40118012034c00883228037002404d801b01920aba00dc09b0012037c173801b001e00c602f82bd05aa03d40d4401b8012026c008c00103ad002600880cb006204a400480c900be04dc12b400981be00c40078129021e017c00d82d3021e05fc09b811d0266095c05282ab057e015400482a08063004406581290062037c0078129021e02a40bf813704c2097c05281e303c900c60648276802304a402d806f00ca0044018805f031200d4087803d02fe04cc09b8089050e0a140b380a70506072c04381bd06b1022608e80a704b100f615c80a701f500c60088129021e017c0b0813704aa09640c2825680370454159401180b6064402d806f0252034c0c182d7021e0224099801b01de0024008401b85ae043c08580a503a1004616b83030616029401e8031003600440f74089821e0bf4183813301460c4c00d80090356035a02dc05b001e04a4087827300be00d4086405b8122003c094805b04e209bc06380b280b70244007812900b60222048c091001e04a4087827300be0584086409181be003c094810f01a6060c13681a7026609ec0c08089017609ac07782d70112029404881708253026c094819181da064a01ac03502c1043608680a7023a0164140410d80b20a3a085c2fb021a0bc2059c0ed04de09a4079835b03e207041b3810a80b70b5c02d82df058e021c01d826a80ab063c0f581af00da01540594189826e017c12d4185814604720c1c0c7061a0bea0b0c0c701920aa208ac2c1014a03ea048c06b012103ee08e82888123054c048409b81f6034c0af809b01a6087a04dc11501be034c0b0805f01a60c8c16c810f0316003c18a80a501ea072c0de81fd01aa026c043832500120bda0bdc1530321058602f83288253034c16d40df80ca037a089c05f061103f6156805f05fd037e06f800106ca000406f805b00be0b9207dc0d300020b3c02f831c81bf019406f811301fa05840bd80fb019201940c0805905320a44094828083030324138827904d204a6052810f023903ee02d805f022605ec03280d3000204cc13d812902d203ea044c05b011105ee069806502f609fc13e417b81a6016c032830082c301940e7415f8592017c18c411380ca044a08ec18503a1)) (q (ReplayFast.packedGroup 4 0x5a401a8120800f000c00381370012081c02f800a801300140aa80e8800f08ac002800700a2017c10e400580060014006814d0003002401f8000801b00340ac8053009900360ac800d001e004408d8081024900460ac804d00d2046c092808300f600740118025005e0062007c003025a0844098824a801b003400b80310011003606781de801300340308008801b0034101400b8006002c115400d80c60852005c1370411002602f8200800f08ac02c8236800b00141068139048d00160fb80038082034c122800301c6090c002823d000e03b4102800b049e021c004824101fe03cc19d802d06910026069808900f60934005824f001201fc00381950236011a005c015000d002600180cf01a6001c0768205032a001411e8041048a038c1218087001202e403580750492043c005813f02ba05dc128809d068e00b419b400b83aa07640e481a103e6023c021800b009e087a004c003019e034c0038195016a0214010811b004e0024124400781a608c40308059040a00cc11d40058006001407580d3011201fc01d815b06da0812002c0710035000e0698041011208fc00780110056007c001824301ca0372001c0d3047e001c00180d3011200f403d8249008a0932001c007003601ac052804101a609140448079048201f4040803d0106) (ReplayFast.packedGroup 1 0x5000e0004001800b04720024033400b80ce002402c822c800700140288013000d0006003814d000a000c02880008007000c09880928013)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9388 : (runProg 5 (evenMask 217) (s9388,get4 s9388 0) p9388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h69 h76 h84 h90 h93 h100 h103 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u95 := (R (R (R u93 (R (R Z1497 u77 77) u85 85) 93) u94 94) u125 125)
  have u89 := (R (R (R u93 (R (R Z1498 u77 77) u85 85) 93) u94 94) u125 125)
  have u31 := (R u95 Z1553 95)
  have u122 := (R u121 (R u89 Z2953 89) 121)
  have u123 := (R u121 (R u89 Z2957 89) 121)
  have u113 := (R u121 (R u89 Z2962 89) 121)
  have u105 := (R u121 (R u89 Z2963 89) 121)
  have u25 := (R u89 Z1235 89)
  have u91 := (R u121 (R u93 (R u89 Z1274 89) 93) 121)
  have u83 := (R (R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87) u91 91)
  have good : Claims4 f s9388 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u69 Z4056 69),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u100 Z1846 100),(R Z5209 u91 91),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2451 u79 79) u103 103),(R Z5378 u90 90),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 Z586 76),Z4249,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R Z2080 u72 72) u103 103),Z5260,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨(R (R (R Z2660 u113 113) u116 116) u123 123),(R Z5411 u90 90),(R (R (R Z2660 u113 113) u116 116) u123 123),(R (R (R Z2660 u113 113) u116 116) u123 123)⟩,Z3323⟩,⟨⟨Z800,(R u69 Z4616 69),Z800,Z800⟩,⟨Z2242,Z5291,Z2242,Z2242⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7158 u101 101),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3739⟩,⟨⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5080 u84 84) u90 90),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R (R Z2347 u77 77) u101 101) u105 105) u125 125),(R Z5344 u90 90),(R (R (R (R Z2347 u77 77) u101 101) u105 105) u125 125),(R (R (R (R Z2347 u77 77) u101 101) u105 105) u125 125)⟩,Z2827,Z3833⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R u69 Z4128 69) u84 84) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1925,(R Z5221 u91 91),Z1925,Z1925⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5384 u90 90),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,(R u57 Z3030 57)⟩,⟨⟨Z652,(R (R u69 Z4288 69) u90 90),Z652,Z652⟩,⟨Z2140,Z5268,Z2140,Z2140⟩,⟨(R u52 Z2668 52),(R Z5417 u90 90),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3446⟩,⟨⟨(R u30 Z1078 30),(R u69 Z4688 69),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2254,Z5296,Z2254,Z2254⟩,⟨(R (R (R (R Z2771 u85 85) u101 101) u113 113) u125 125),(R (R Z7385 u77 77) u101 101),(R (R (R (R Z2771 u85 85) u101 101) u113 113) u125 125),(R (R (R (R Z2771 u85 85) u101 101) u113 113) u125 125)⟩,Z3762⟩,⟨⟨(R u95 Z1637 95),(R (R Z5193 u90 90) u91 91),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u126 Z2390 126),(R Z5348 u90 90),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z2856,Z3858⟩⟩,⟨⟨⟨Z440,(R (R u69 Z4180 69) u84 84),Z440,Z440⟩,⟨(R Z1971 u101 101),Z5239,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨(R u57 Z2518 57),(R Z5391 u90 90),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R (R Z701 u77 77) u94 94),(R (R u69 Z4308 69) u90 90),(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5275,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u52 Z2675 52),Z5796,(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3710⟩,⟨⟨Z1223,(R u69 Z4724 69),Z1223,Z1223⟩,⟨(R u100 Z2285 100),Z5302,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z2809 126),(R (R Z7742 u28 28) u101 101),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3778⟩,⟨⟨(R u100 Z1749 100),(R Z5200 u90 90),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2401,(R Z5363 u90 90),Z2401,Z2401⟩,(R (R Z2876 u87 87) u103 103),Z3863⟩⟩,⟨⟨⟨(R (R (R Z491 u66 66) u73 73) u90 90),(R u69 Z4224 69),(R (R (R Z491 u66 66) u73 73) u90 90),(R (R (R Z491 u66 66) u73 73) u90 90)⟩,⟨(R (R Z1975 u70 70) u101 101),Z5243,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5401 u90 90),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z716 7),(R u69 Z4452 69),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z2186 u105 105) u122 122),Z5284,(R (R Z2186 u105 105) u122 122),(R (R Z2186 u105 105) u122 122)⟩,⟨(R u52 Z2684 52),(R (R Z7023 u70 70) u101 101),(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3722⟩,⟨⟨(R u62 (R u30 Z1513 30) 62),(R Z5064 u84 84),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z5325 u90 90) u91 91),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R u126 Z2816 126),Z3808⟩,⟨⟨Z1765,(R Z5204 u90 90),Z1765,Z1765⟩,⟨Z2407,(R Z5372 u90 90),Z2407,Z2407⟩,(R u57 Z2939 57),Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R u69 Z4060 69) u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u100 Z1848 100),(R Z5211 u91 91),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2452 u79 79) u103 103),(R Z5379 u90 90),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z596 76),(R (R u69 Z4272 69) u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u57 Z2086 57),Z5261,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z2661 u83 83) u113 113) u116 116) u123 123),(R Z5413 u90 90),(R (R (R (R Z2661 u83 83) u113 113) u116 116) u123 123),(R (R (R (R Z2661 u83 83) u113 113) u116 116) u123 123)⟩,Z3335⟩,⟨⟨Z864,(R u69 Z4644 69),Z864,Z864⟩,⟨Z2243,Z5292,Z2243,Z2243⟩,⟨(R (R (R Z2767 u85 85) u113 113) u125 125),(R Z7160 u101 101),(R (R (R Z2767 u85 85) u113 113) u125 125),(R (R (R Z2767 u85 85) u113 113) u125 125)⟩,Z3759⟩,⟨⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5081 u84 84) u90 90),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u126 Z2380 126),(R Z5345 u90 90),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z2836,Z3835⟩⟩,⟨⟨⟨Z267,(R (R u69 Z4140 69) u84 84),Z267,Z267⟩,⟨Z1937,Z5236,Z1937,Z1937⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z5387 u90 90),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,(R u57 Z3031 57)⟩,⟨⟨Z657,(R (R u69 Z4292 69) u90 90),Z657,Z657⟩,⟨Z2145,Z5269,Z2145,Z2145⟩,⟨(R u52 Z2670 52),(R Z5505 u91 91),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3677⟩,⟨⟨(R u30 Z1084 30),(R u69 Z4700 69),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u76 Z2272 76),Z5297,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R u126 Z2800 126),(R Z7474 u101 101),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3763⟩,⟨⟨Z1712,(R Z5197 u90 90),Z1712,Z1712⟩,⟨(R u126 Z2391 126),(R Z5349 u90 90),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z2862,Z3859⟩⟩,⟨⟨⟨Z450,(R (R u69 Z4184 69) u84 84),Z450,Z450⟩,⟨(R (R Z1972 u70 70) u101 101),Z5240,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨(R u57 Z2524 57),(R Z5394 u90 90),(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128)⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),(R (R u69 Z4312 69) u90 90),(R (R (R Z702 u70 70) u77 77) u94 94),(R (R (R Z702 u70 70) u77 77) u94 94)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5276,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u52 Z2677 52),Z6878,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3713⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R u69 Z4732 69),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z5308,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨(R u126 Z2812 126),Z7809,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3803⟩,⟨⟨(R u100 Z1750 100),(R Z5201 u90 90),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2402,(R Z5365 u90 90),Z2402,Z2402⟩,(R (R Z2902 u54 54) u64 64),Z3866⟩⟩,⟨⟨⟨(R Z514 u12 12),(R u69 Z4228 69),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z2030,Z5244,Z2030,Z2030⟩,⟨(R (R (R Z2607 u113 113) u116 116) u122 122),(R Z5404 u90 90),(R (R (R Z2607 u113 113) u116 116) u122 122),(R (R (R Z2607 u113 113) u116 116) u122 122)⟩,(R (R (R Z3234 u31 31) u61 61) u64 64)⟩,⟨⟨Z758,(R u69 Z4464 69),Z758,Z758⟩,⟨(R Z2188 u122 122),Z5286,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z2731,(R (R Z7024 u70 70) u101 101),Z2731,Z2731⟩,Z3735⟩,⟨⟨(R u62 (R u30 Z1515 30) 62),(R Z5065 u84 84),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2344 u77 77) u105 105) u125 125),(R Z5341 u90 90),(R (R (R Z2344 u77 77) u105 105) u125 125),(R (R (R Z2344 u77 77) u105 105) u125 125)⟩,(R u126 Z2818 126),Z3823⟩,⟨⟨(R u100 Z1799 100),(R Z5205 u90 90),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2413,(R Z5373 u90 90),Z2413,Z2413⟩,(R u57 Z2945 57),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u69 Z4116 69),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5213 u91 91),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2459,(R Z5380 u90 90),Z2459,Z2459⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 Z597 76),(R (R u69 Z4276 69) u90 90),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u57 Z2089 57),Z5264,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z2663 u83 83) u113 113) u116 116) u123 123),(R Z5415 u90 90),(R (R (R (R Z2663 u83 83) u113 113) u116 116) u123 123),(R (R (R (R Z2663 u83 83) u113 113) u116 116) u123 123)⟩,Z3351⟩,⟨⟨(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90),(R u69 Z4668 69),(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90),(R (R (R (R Z911 u66 66) u81 81) u84 84) u90 90)⟩,⟨Z2245,Z5293,Z2245,Z2245⟩,⟨(R (R (R Z2769 u85 85) u101 101) u125 125),(R (R Z7340 u77 77) u85 85),(R (R (R Z2769 u85 85) u101 101) u125 125),(R (R (R Z2769 u85 85) u101 101) u125 125)⟩,Z3760⟩,⟨⟨(R u95 (R u93 Z1583 93) 95),(R (R Z5084 u84 84) u90 90),(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨(R u126 Z2382 126),(R Z5346 u90 90),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z2852,Z3837⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R u69 Z4168 69) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5237,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z5388 u90 90),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u30 Z660 30),(R (R u69 Z4296 69) u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z2151,Z5271,Z2151,Z2151⟩,⟨(R u52 Z2671 52),Z5755,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3707⟩,⟨⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R u69 Z4704 69),(R (R (R Z1126 u70 70) u85 85) u94 94),(R (R (R Z1126 u70 70) u85 85) u94 94)⟩,⟨(R u100 (R u76 Z2277 76) 100),Z5299,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,⟨(R u126 Z2803 126),(R (R Z7525 u28 28) u101 101),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3775⟩,⟨⟨Z1729,(R Z5198 u90 90),Z1729,Z1729⟩,⟨(R u126 Z2393 126),(R Z5350 u90 90),(R u126 Z2393 126),(R u126 Z2393 126)⟩,(R (R Z2874 u87 87) u103 103),Z3860⟩⟩,⟨⟨⟨Z459,(R (R u69 Z4192 69) u90 90),Z459,Z459⟩,⟨(R (R Z1973 u70 70) u101 101),Z5241,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨(R u57 Z2525 57),(R Z5395 u90 90),(R u57 Z2525 57),(R u57 Z2525 57)⟩,(R u126 Z3207 126)⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),(R (R u69 Z4364 69) u91 91),(R (R (R Z703 u70 70) u77 77) u94 94),(R (R (R Z703 u70 70) u77 77) u94 94)⟩,⟨Z2180,Z5278,Z2180,Z2180⟩,⟨(R u52 Z2679 52),(R (R Z6979 u70 70) u85 85),(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3716⟩,⟨⟨(R u30 Z1305 30),(R (R Z5058 u84 84) u91 91),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5309,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z2813 126),(R Z7833 u101 101),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3805⟩,⟨⟨(R u100 Z1752 100),(R Z5202 u90 90),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2404,(R Z5370 u90 90),Z2404,Z2404⟩,Z2914,Z3875⟩⟩,⟨⟨⟨(R (R (R (R Z545 u67 67) u73 73) u79 79) u91 91),(R u69 Z4232 69),(R (R (R (R Z545 u67 67) u73 73) u79 79) u91 91),(R (R (R (R Z545 u67 67) u73 73) u79 79) u91 91)⟩,⟨Z2044,Z5245,Z2044,Z2044⟩,⟨(R (R (R Z2608 u113 113) u116 116) u122 122),(R Z5406 u90 90),(R (R (R Z2608 u113 113) u116 116) u122 122),(R (R (R Z2608 u113 113) u116 116) u122 122)⟩,(R (R (R Z3235 u31 31) u61 61) u64 64)⟩,⟨⟨(R u76 Z796 76),(R u69 Z4548 69),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z2210,Z5288,Z2210,Z2210⟩,⟨Z2738,(R Z7031 u70 70),Z2738,Z2738⟩,Z3737⟩,⟨⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5075 u84 84) u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R (R Z2345 u77 77) u101 101) u125 125),(R Z5342 u90 90),(R (R (R Z2345 u77 77) u101 101) u125 125),(R (R (R Z2345 u77 77) u101 101) u125 125)⟩,Z2825,Z3829⟩,⟨⟨(R (R (R Z1817 u67 67) u97 97) u103 103),(R Z5206 u90 90),(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨Z2439,(R Z5374 u90 90),Z2439,Z2439⟩,(R (R (R u57 (R Z2948 u25 25) 57) u58 58) u61 61),Z3883⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R u69 Z4124 69) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1879,(R Z5219 u91 91),Z1879,Z1879⟩,⟨Z2461,(R Z5382 u90 90),Z2461,Z2461⟩,(R u57 Z3029 57)⟩,⟨⟨(R (R Z620 u5 5) u29 29),(R (R u69 Z4284 69) u90 90),(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R u57 Z2095 57),Z5267,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u52 Z2667 52),(R Z5416 u90 90),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3422⟩,⟨⟨(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90),(R u69 Z4684 69),(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90),(R (R (R (R Z914 u66 66) u81 81) u84 84) u90 90)⟩,⟨Z2248,Z5294,Z2248,Z2248⟩,⟨(R (R (R (R Z2770 u85 85) u101 101) u113 113) u125 125),(R (R Z7383 u77 77) u101 101),(R (R (R (R Z2770 u85 85) u101 101) u113 113) u125 125),(R (R (R (R Z2770 u85 85) u101 101) u113 113) u125 125)⟩,Z3761⟩,⟨⟨(R u95 (R (R (R Z1604 u79 79) u87 87) u91 91) 95),(R (R Z5087 u84 84) u90 90),(R u95 (R (R (R Z1604 u79 79) u87 87) u91 91) 95),(R u95 (R (R (R Z1604 u79 79) u87 87) u91 91) 95)⟩,⟨(R u126 Z2384 126),(R Z5347 u90 90),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z2853,Z3840⟩⟩,⟨⟨⟨(R u1 Z398 1),(R (R u69 Z4172 69) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5238,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2512 57),(R Z5389 u90 90),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z691,(R (R u69 Z4300 69) u90 90),Z691,Z691⟩,⟨(R (R Z2157 u46 46) u58 58),Z5273,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u52 Z2673 52),Z5790,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3708⟩,⟨⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R u69 Z4716 69),(R (R (R Z1127 u70 70) u85 85) u94 94),(R (R (R Z1127 u70 70) u85 85) u94 94)⟩,⟨(R u100 (R u76 Z2283 76) 100),Z5301,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨(R u126 Z2806 126),(R (R Z7675 u85 85) u101 101),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3776⟩,⟨⟨Z1730,(R Z5199 u90 90),Z1730,Z1730⟩,⟨(R u126 Z2394 126),(R Z5351 u90 90),(R u126 Z2394 126),(R u126 Z2394 126)⟩,(R (R Z2875 u87 87) u103 103),Z3861⟩⟩,⟨⟨⟨(R u76 Z479 76),(R u69 Z4216 69),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1974 u70 70) u101 101),Z5242,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨(R u52 Z2576 52),(R Z5397 u90 90),(R u52 Z2576 52),(R u52 Z2576 52)⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R (R Z704 u70 70) u94 94),(R u69 Z4448 69),(R (R Z704 u70 70) u94 94),(R (R Z704 u70 70) u94 94)⟩,⟨(R (R Z2185 u105 105) u122 122),Z5279,(R (R Z2185 u105 105) u122 122),(R (R Z2185 u105 105) u122 122)⟩,⟨(R u52 Z2681 52),(R (R Z7022 u70 70) u101 101),(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3719⟩,⟨⟨(R u76 Z1439 76),(R Z5063 u84 84),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5318 u90 90) u91 91),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z2815 126),(R Z7834 u101 101),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3806⟩,⟨⟨(R (R Z1763 u66 66) u97 97),(R Z5203 u90 90),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨Z2405,(R Z5371 u90 90),Z2405,Z2405⟩,(R (R Z2925 u116 116) u128 128),Z3880⟩⟩,⟨⟨⟨(R u76 Z583 76),(R u69 Z4248 69),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u100 Z2068 100),Z5246,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u52 Z2618 52),(R Z5407 u90 90),(R u52 Z2618 52),(R u52 Z2618 52)⟩,(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u76 Z797 76),(R u69 Z4584 69),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z2211,Z5289,Z2211,Z2211⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7115 u85 85),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3738⟩,⟨⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5078 u84 84) u90 90),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R (R (R Z2346 u77 77) u101 101) u105 105) u125 125),(R Z5343 u90 90),(R (R (R (R Z2346 u77 77) u101 101) u105 105) u125 125),(R (R (R (R Z2346 u77 77) u101 101) u105 105) u125 125)⟩,Z2826,Z3830⟩,⟨⟨(R u100 Z1845 100),(R Z5207 u90 90),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2449 u79 79) u103 103),(R Z5376 u90 90),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,(R u57 Z3019 57),Z3885⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9388 ok9388)
