import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s26170 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94560953106456) (lf 155653) (lf 155653)) (node (lf 26941055082509) (lf 8043699256020504772672) (lf 26941055082509) (lf 26941055082509)) (node (lf 1513254010252525584) (lf 8191327228716233981974) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 991349)) (node (node (lf 614411) (lf 94568469331996) (lf 614411) (lf 614411)) (node (lf 12752076954) (lf 8486529206778466173004) (lf 12752076954) (lf 12752076954)) (node (lf 48934106603545) (lf 999917870841004068) (lf 48934106603545) (lf 48934106603545)) (lf 3293463)) (node (node (lf 1745043) (lf 12214255656) (lf 1745043) (lf 1745043)) (node (lf 117111747289221) (lf 7969669054559328321544) (lf 117111747289221) (lf 117111747289221)) (lf 6913040483) (lf 3277151)) (node (node (lf 10671579287) (lf 7822338316140471222316) (lf 10671579287) (lf 10671579287)) (node (lf 972891882211803272) (lf 1071931485487693832) (lf 972891882211803272) (lf 972891882211803272)) (lf 13355938164155175485482) (lf 117656804573224))) (node (node (node (lf 1597579) (lf 1116987273641295896) (lf 1597579) (lf 1597579)) (node (lf 11879702699) (lf 8486484164185122619456) (lf 11879702699) (lf 11879702699)) (node (lf 14430134467) (lf 6494001599448057430048) (lf 14430134467) (lf 14430134467)) (lf 16577781975)) (node (node (lf 112711552966797) (lf 105563585773596) (lf 112711552966797) (lf 112711552966797)) (node (lf 864796144030826654) (lf 128657088397396) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 136354006221000) (lf 7969930279830390702118) (lf 136354006221000) (lf 136354006221000)) (lf 3309863)) (node (node (lf 18143619768329) (lf 954875276826345512) (lf 18143619768329) (lf 18143619768329)) (node (lf 98531217821735768159698950) (lf 720650714149552136) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 59930162274341) (lf 3457387)) (node (node (lf 88521290514576) (lf 8412697176895033917484) (lf 88521290514576) (lf 88521290514576)) (node (lf 8634058123378647646346) (lf 76972793561100) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 7315497005) (lf 12886040640))) (node (node (node (lf 13221601413) (lf 1117002666804314136) (lf 13221601413) (lf 13221601413)) (node (lf 11215841098488869093392) (lf 8412670170690432434248) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14564368581) (lf 7969885240535582031904) (lf 14564368581) (lf 14564368581)) (lf 2105581)) (node (node (lf 1433735) (lf 8634031075386093895708) (lf 1433735) (lf 1433735)) (node (lf 5033730115) (lf 9150621006130030886998) (lf 5033730115) (lf 5033730115)) (node (lf 999920078253867210) (lf 909831585313407038) (lf 999920078253867210) (lf 999920078253867210)) (lf 3440961)) (node (node (lf 14698143899) (lf 1053962166686400552) (lf 14698143899) (lf 14698143899)) (node (lf 48933166964805) (lf 747672311913824264) (lf 48933166964805) (lf 48933166964805)) (lf 108203214782563847118798918) (lf 3391869)) (node (node (lf 88859811084653856798556166) (lf 8412580088802280210486) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 130305886871693) (lf 6493974572352735019030) (lf 130305886871693) (lf 130305886871693)) (lf 16040943823) (lf 1026937269984591883))) (node (node (node (lf 40134926016521) (lf 1053968763756265496) (lf 40134926016521) (lf 40134926016521)) (node (lf 11437512784544503480342) (lf 116561923440716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610110881943) (lf 999890383049900068) (lf 122610110881943) (lf 122610110881943)) (lf 3547567)) (node (node (lf 11879456909) (lf 819749693805658152) (lf 11879456909) (lf 11879456909)) (node (lf 55531042054213) (lf 9150639028225121796196) (lf 55531042054213) (lf 55531042054213)) (node (lf 14832803997) (lf 972886378143219782) (lf 14832803997) (lf 14832803997)) (lf 3178833)) (node (node (lf 10805813389) (lf 7527136367765052981292) (lf 10805813389) (lf 10805813389)) (node (lf 48933703852041) (lf 7969876220142187741192) (lf 48933703852041) (lf 48933703852041)) (lf 9076870067985174806694) (lf 100059182202891)) (node (node (lf 57727649128457) (lf 8412679167994082541622) (lf 57727649128457) (lf 57727649128457)) (node (lf 7449731147) (lf 6494019608349008805910) (lf 7449731147) (lf 7449731147)) (lf 1153052362329948336) (lf 15704342539)))) (node (node (node (node (lf 286739) (lf 125351036780568) (lf 286739) (lf 286739)) (node (lf 90673421238059478307602444) (lf 8043735284817523802176) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027432081) (lf 1071939182069088278) (lf 14027432081) (lf 14027432081)) (lf 991351)) (node (node (lf 1663115) (lf 9150359765465805717532) (lf 1663115) (lf 1663115)) (node (lf 4094009373) (lf 9150639015030982262860) (lf 4094009373) (lf 4094009373)) (node (lf 66526426865737) (lf 130849266532388) (lf 66526426865737) (lf 66526426865737)) (lf 3195163)) (node (node (lf 1745029) (lf 12885426216) (lf 1745029) (lf 1745029)) (node (lf 7822338331541218279556) (lf 5903651732698609958920) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15772459235) (lf 3391845)) (node (node (lf 14966579351) (lf 8486421102795223040044) (lf 14966579351) (lf 14966579351)) (node (lf 99739700883462732043010058) (lf 7231799293808627335180) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 129207851638955) (lf 126452897726504))) (node (node (node (lf 7158066364012550996100) (lf 900825483422728216) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 126456722931776) (lf 11745452199) (lf 11745452199)) (node (lf 8043744303020015894674) (lf 8191102054232423186464) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2039929)) (node (node (lf 7527046286980976582794) (lf 9150449837458353291292) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1441187619047702576) (lf 8634112170965712289876) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 12765570287955625001034) (lf 1071947978162110502) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3457325)) (node (node (lf 1261056276323049494) (lf 1035940071326973992) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 118211393167559) (lf 792708304429416456) (lf 118211393167559) (lf 118211393167559)) (lf 107598678076773038304034852) (lf 3391859)) (node (node (lf 2617548835) (lf 125355869110316) (lf 2617548835) (lf 2617548835)) (node (lf 44535388921869) (lf 7969786150348663422988) (lf 44535388921869) (lf 44535388921869)) (lf 15906726061) (lf 1026930675263766600))) (node (node (node (lf 188423) (lf 1026937269984591896) (lf 188423) (lf 188423)) (node (lf 12953460909) (lf 119860189937736) (lf 12953460909) (lf 12953460909)) (node (lf 52232775721031) (lf 8191264183819008819232) (lf 52232775721031) (lf 52232775721031)) (lf 7449862207)) (node (node (lf 1695919) (lf 119857237147676) (lf 1695919) (lf 1695919)) (node (lf 14161584323) (lf 136354072559706) (lf 14161584323) (lf 14161584323)) (node (lf 999919527894007962) (lf 7969885260326791331908) (lf 999919527894007962) (lf 999919527894007962)) (lf 3547567)) (node (node (lf 18143888236557) (lf 16643981352) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729796874311) (lf 7305703361494888349704) (lf 57729796874311) (lf 57729796874311)) (lf 131407143526599) (lf 3506557)) (node (node (lf 1035923583015338118) (lf 7822320307239519846454) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301325) (lf 720658410730946582) (lf 121510062301325) (lf 121510062301325)) (lf 131407411994831) (lf 14630469639))) (node (node (node (lf 79791760605864921497911300) (lf 918820090991149084) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12282290327) (lf 117661435084876) (lf 12282290327) (lf 12282290327)) (node (lf 118211661586583) (lf 93465468026916) (lf 118211661586583) (lf 118211661586583)) (lf 3293449)) (node (node (lf 11879587985) (lf 954857684640038952) (lf 11879587985) (lf 11879587985)) (node (lf 117111478853827) (lf 630578717038575624) (lf 117111478853827) (lf 117111478853827)) (node (lf 6376087639) (lf 972888577166475338) (lf 6376087639) (lf 6376087639)) (lf 3424597)) (node (node (lf 1302559) (lf 105564659515436) (lf 1302559) (lf 1302559)) (node (lf 119310502125765) (lf 7969885227341442498568) (lf 119310502125765) (lf 119310502125765)) (lf 66527500755017) (lf 196619)) (node (node (lf 11745468587) (lf 8486484158687564480566) (lf 11745468587) (lf 11745468587)) (node (lf 14027448523) (lf 855766399552307222) (lf 14027448523) (lf 14027448523)) (lf 958515) (lf 1117019160485757030)))) (node (node (node (node (lf 1204357) (lf 864785690750451736) (lf 1204357) (lf 1204357)) (node (lf 129754184655018) (lf 9150539929242110165056) (lf 129754184655018) (lf 129754184655018)) (node (lf 5839167571) (lf 8191264180520473935898) (lf 5839167571) (lf 5839167571)) (lf 974951)) (node (node (lf 81000833945388945089052676) (lf 100066027552796) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4362592287) (lf 9150548947436481200212) (lf 4362592287) (lf 4362592287)) (node (lf 119311441764553) (lf 7305766428382346068006) (lf 119311441764553) (lf 119311441764553)) (lf 3440925)) (node (node (lf 84022336846697872777953286) (lf 918844280247222312) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 8412670172896167501956) (lf 6125039683181291503624) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15504007363) (lf 3539301)) (node (node (lf 35736342749209) (lf 8043735273822407524396) (lf 35736342749209) (lf 35736342749209)) (node (lf 129206375243971) (lf 675616916899020812) (lf 129206375243971) (lf 129206375243971)) (lf 1062978719843958954) (lf 11543830572))) (node (node (node (lf 4630585349) (lf 12885426200) (lf 4630585349) (lf 4630585349)) (node (lf 16040452263) (lf 8634103152771341254720) (lf 16040452263) (lf 16040452263)) (node (lf 12544308436063486623812) (lf 7969849211738563002400) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1693419988130267224)) (node (node (lf 1187975) (lf 8486403079600620503068) (lf 1187975) (lf 1187975)) (node (lf 12953575601) (lf 9150566962934502342742) (lf 12953575601) (lf 12953575601)) (node (lf 12765570287405265141786) (lf 7674737344151785357360) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3244337)) (node (node (lf 85232590831888008332066826) (lf 14227767336) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 127008023109831) (lf 999873890375467016) (lf 127008023109831) (lf 127008023109831)) (lf 129757741859012) (lf 3424633)) (node (node (lf 124256223805603) (lf 8486529189186280128556) (lf 124256223805603) (lf 124256223805603)) (node (lf 100344827939107644646129676) (lf 882782499758440460) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906676941) (lf 13690830859))) (node (node (node (lf 1237127) (lf 1026940568519524376) (lf 1237127) (lf 1237127)) (node (lf 3691405347) (lf 128656283091016) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 8191327234213792120864) (lf 47834326425623) (lf 47834326425623)) (lf 2105593)) (node (node (lf 3288473613) (lf 9150566931048665137180) (lf 3288473613) (lf 3288473613)) (node (lf 15235342531) (lf 8634112174264247173210) (lf 15235342531) (lf 15235342531)) (node (lf 6241869853) (lf 8191327254005001420868) (lf 6241869853) (lf 6241869853)) (lf 3227975)) (node (node (lf 85837127663781805736280076) (lf 1117021358502264872) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57729259986953) (lf 7231979435594699227144) (lf 57729259986953) (lf 57729259986953)) (lf 135805726941351) (lf 3408255)) (node (node (lf 22542605918217) (lf 112162400469046) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707800064226900869260) (lf 792716001010810902) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17248936145) (lf 1026940568519524363))) (node (node (node (lf 900799099506311300) (lf 1035913683047612444) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1581239) (lf 119860458373196) (lf 1581239) (lf 1581239)) (node (lf 8191327264458147414166) (lf 1071953475719790628) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3326221)) (node (node (lf 1812127763) (lf 1035922479140667432) (lf 1812127763) (lf 1812127763)) (node (lf 125908377182403) (lf 5682272789415183171592) (lf 125908377182403) (lf 125908377182403)) (node (lf 122610245099727) (lf 1071975465952804952) (lf 122610245099727) (lf 122610245099727)) (lf 3359063)) (node (node (lf 2080595991) (lf 9150449846254446313516) (lf 2080595991) (lf 2080595991)) (node (lf 114912455598217) (lf 7969903241739952013320) (lf 114912455598217) (lf 114912455598217)) (lf 66527500738601) (lf 10470088732)) (node (node (lf 11745452195) (lf 136351656640566) (lf 11745452195) (lf 11745452195)) (node (lf 13893198023) (lf 882787997316579350) (lf 13893198023) (lf 13893198023)) (lf 811091) (lf 864776894657298456)))) (node (node (node (node (lf 1335431) (lf 981879282806915096) (lf 1335431) (lf 1335431)) (node (lf 3288719399) (lf 8486466149786613104704) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 792721498568949792) (lf 14698586323) (lf 14698586323)) (lf 7986667575)) (node (node (lf 112710479126669) (lf 7527136358968959959068) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953575583) (lf 8634058127770183745620) (lf 12953575583) (lf 12953575583)) (node (lf 1117012018962530504) (lf 7674737338654227218470) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3244321)) (node (node (lf 819742003734659206) (lf 1026930672914726952) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 56630687899719) (lf 7305631303900850290696) (lf 56630687899719) (lf 56630687899719)) (lf 8634112179769926238370) (lf 3457383)) (node (node (lf 87045020344130017658339344) (lf 9150539918246993887276) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 129207314768067) (lf 7969714092754625363980) (lf 129207314768067) (lf 129207314768067)) (lf 7315742797) (lf 12214919222))) (node (node (node (lf 9463472261) (lf 1116998268757737496) (lf 9463472261) (lf 9463472261)) (node (lf 35737416622125) (lf 8486421118188385828936) (lf 35737416622125) (lf 35737416622125)) (node (lf 14832804051) (lf 8191237162221244547104) (lf 14832804051) (lf 14832804051)) (lf 893021)) (node (node (lf 1302667) (lf 8633995046589074866204) (lf 1302667) (lf 1302667)) (node (lf 17248559281) (lf 136353804124246) (lf 17248559281) (lf 17248559281)) (node (lf 122610245066955) (lf 999895881279586352) (lf 122610245066955) (lf 122610245066955)) (lf 3522871)) (node (node (lf 10537361555) (lf 1026938369496236072) (lf 10537361555) (lf 10537361555)) (node (lf 8486466157489772093574) (lf 7231871349203642138632) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 61029942616103) (lf 3539321)) (node (node (lf 10773348921001831055364) (lf 9150638997438796218412) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724082829) (lf 7453178242589612261398) (lf 114912724082829) (lf 114912724082829)) (lf 7449960551) (lf 963886877550231636))) (node (node (node (lf 22541666164741) (lf 15704342552) (lf 22541666164741) (lf 22541666164741)) (node (lf 34638307581975) (lf 9150611991234194735176) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311441748167) (lf 1071944679627227168) (lf 119311441748167) (lf 119311441748167)) (lf 3318163)) (node (node (lf 3288604689) (lf 136349911810076) (lf 3288604689) (lf 3288604689)) (node (lf 1613893) (lf 128658296356966) (lf 1613893) (lf 1613893)) (node (lf 14832853205) (lf 7969930297422576746566) (lf 14832853205) (lf 14832853205)) (lf 3342667)) (node (node (lf 88521223397517) (lf 100067101294636) (lf 88521223397517) (lf 88521223397517)) (node (lf 57730333745221) (lf 855758702970912776) (lf 57730333745221) (lf 57730333745221)) (lf 1108016365720846502) (lf 3539327)) (node (node (lf 57727112241161) (lf 8412670160794827784246) (lf 57727112241161) (lf 57727112241161)) (node (lf 5436465227) (lf 7231871356900223533078) (lf 5436465227) (lf 5436465227)) (lf 17248690353) (lf 15436144742))) (node (node (node (lf 1138699) (lf 7527046286976412385308) (lf 1138699) (lf 1138699)) (node (lf 16644571318) (lf 125358016593996) (lf 16644571318) (lf 16644571318)) (node (lf 9076798001593970114710) (lf 936857579513495588) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3260687)) (node (node (lf 10403111059) (lf 900819985864507432) (lf 10403111059) (lf 10403111059)) (node (lf 125908377215173) (lf 6493929528659879837704) (lf 125908377215173) (lf 125908377215173)) (lf 122610177982622) (lf 3391835)) (node (node (lf 10805829787) (lf 8412616112101741101100) (lf 10805829787) (lf 10805829787)) (node (lf 7969930299079227113608) (lf 8191327221019652587528) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13355938164705535475786) (lf 109960223064104)) (node (node (lf 1417261) (lf 8412616123096857378880) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 8191246163922941165590) (lf 16040714439) (lf 16040714439)) (lf 2023651) (lf 981870486713761816))))) (node (node (node (node (node (lf 286725) (lf 109955994943512) (lf 286725) (lf 286725)) (node (lf 90673421238059478307651620) (lf 112163071557696) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448525) (lf 972859989864153110) (lf 14027448525) (lf 14027448525)) (lf 958565)) (node (node (lf 1155211) (lf 8412490002516081475612) (lf 1155211) (lf 1155211)) (node (lf 1392794) (lf 8634103159368411021388) (lf 1392794) (lf 1392794)) (node (lf 66526426882121) (lf 118754235842596) (lf 66526426882121) (lf 66526426882121)) (lf 3424537)) (node (node (lf 1286277) (lf 1116992771199516712) (lf 1286277) (lf 1286277)) (node (lf 125907840311429) (lf 8191029983444245594120) (lf 125907840311429) (lf 125907840311429)) (lf 7181475939) (lf 3318163)) (node (node (lf 12819095707) (lf 8043699245025388494892) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 675616912335618060) (lf 1663051) (lf 1663051)) (lf 131407411962059) (lf 119852807553035))) (node (node (node (lf 1335443) (lf 900819985864507416) (lf 1335443) (lf 1335443)) (node (lf 11879702695) (lf 8634058116775067467840) (lf 11879702695) (lf 11879702695)) (node (lf 14430134419) (lf 7231871362397781671968) (lf 14430134419) (lf 14430134419)) (lf 16577781943)) (node (node (lf 6346382602072256233604) (lf 8412580074508629049372) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1581121) (lf 136353669906516) (lf 1581121) (lf 1581121)) (node (lf 136354006204616) (lf 8191327237512327004198) (lf 136354006204616) (lf 136354006204616)) (lf 3424553)) (node (node (lf 48930482233367) (lf 981896874993221672) (lf 48930482233367) (lf 48930482233367)) (node (lf 113812943986883) (lf 8781370829800298774536) (lf 113812943986883) (lf 113812943986883)) (lf 107598678076773038304280644) (lf 3285391)) (node (node (lf 105563922088092) (lf 8486484153190006341676) (lf 105563922088092) (lf 105563922088092)) (node (lf 8634058124478159274122) (lf 7453250294686092181516) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1941739) (lf 918844284206678088))) (node (node (node (lf 1613957) (lf 13690830872) (lf 1613957) (lf 1613957)) (node (lf 11215908654132681342992) (lf 8486457146985404858440) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832804037) (lf 8191246169420499304480) (lf 14832804037) (lf 14832804037)) (lf 2105565)) (node (node (lf 1695879) (lf 117658213859356) (lf 1695879) (lf 1695879)) (node (lf 5033746499) (lf 125358956118106) (lf 5033746499) (lf 5033746499)) (node (lf 999920078253867162) (lf 972881980096708670) (lf 999920078253867162) (lf 999920078253867162)) (lf 3473729)) (node (node (lf 14698111123) (lf 15301640232) (lf 14698111123) (lf 14698111123)) (node (lf 57729259987013) (lf 8781397851398063046664) (lf 57729259987013) (lf 57729259987013)) (lf 108203214782563847118798886) (lf 3416479)) (node (node (lf 127005875298467) (lf 8486367065097252634678) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301381) (lf 7010483406417541988374) (lf 121510062301381) (lf 121510062301381)) (lf 16040943791) (lf 14362402902))) (node (node (node (lf 40134926082057) (lf 774704900767809564) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819292327) (lf 8412670172889455689804) (lf 12819292327) (lf 12819292327)) (node (lf 135804250415303) (lf 91266444738596) (lf 135804250415303) (lf 135804250415303)) (lf 3383707)) (node (node (lf 14026940557) (lf 864785690750451752) (lf 14026940557) (lf 14026940557)) (node (lf 55531042086981) (lf 9150639029324633423974) (lf 55531042086981) (lf 55531042086981)) (node (lf 14832738461) (lf 999907975907491910) (lf 14832738461) (lf 14832738461)) (lf 3342673)) (node (node (lf 14832378013) (lf 7822284272944942678060) (lf 14832378013) (lf 14832378013)) (node (lf 57729796874249) (lf 882780300735184904) (lf 57729796874249) (lf 57729796874249)) (lf 66527500755045) (lf 109960223064088)) (node (node (lf 10920940892388331929636) (lf 9150548930943806783542) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989319) (lf 7969786155846221561878) (lf 6375989319) (lf 6375989319)) (lf 140753461969072) (lf 16644104312)))) (node (node (node (node (lf 548899) (lf 126450682626072) (lf 548899) (lf 548899)) (node (lf 97318390292621) (lf 116561118134336) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399313) (lf 7453205266386399789082) (lf 14027399313) (lf 14027399313)) (lf 8121147495)) (node (node (lf 1155085) (lf 7379517370382741323804) (lf 1155085) (lf 1155085)) (node (lf 1564735) (lf 117661971955796) (lf 1564735) (lf 1564735)) (node (lf 48933972287513) (lf 7305703377987562766374) (lf 48933972287513) (lf 48933972287513)) (lf 3277083)) (node (node (lf 116558702723204) (lf 1026926274868150312) (lf 116558702723204) (lf 116558702723204)) (node (lf 8412634141899923931268) (lf 7453178234893030866952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15369789635) (lf 3424613)) (node (node (lf 14966841503) (lf 8633995055385167888428) (lf 14966841503) (lf 14966841503)) (node (lf 120410416455883) (lf 7674521151578461880332) (lf 120410416455883) (lf 120410416455883)) (lf 1071986469458690250) (lf 918828887084204043))) (node (node (node (lf 1089541) (lf 954868679756480536) (lf 1089541) (lf 1089541)) (node (lf 12819226795) (lf 128655746220096) (lf 12819226795) (lf 12819226795)) (node (lf 1744981) (lf 747685506053357600) (lf 1744981) (lf 1744981)) (lf 13872496543863466164312)) (node (node (lf 7527046286980775231620) (lf 7527172387765978988572) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1441187619047702560) (lf 9150621005030519259220) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 12765570287955625000986) (lf 7969786166841337839658) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3522861)) (node (node (lf 1261056275853262856) (lf 1053954470104891432) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 127007486189767) (lf 882780298319003656) (lf 127007486189767) (lf 127007486189767)) (lf 129757741859012) (lf 3252619)) (node (node (lf 11476983971) (lf 126455380754476) (lf 11476983971) (lf 11476983971)) (node (lf 51132458688581) (lf 792710507210866700) (lf 51132458688581) (lf 51132458688581)) (lf 1941733) (lf 1035937874518523976))) (node (node (node (lf 319495) (lf 14362001432) (lf 319495) (lf 319495)) (node (lf 11879686289) (lf 9150566955237920948296) (lf 11879686289) (lf 11879686289)) (node (lf 52232775720983) (lf 909815092638990368) (lf 52232775720983) (lf 52232775720983)) (lf 210014640652382)) (node (node (lf 7600842271574581133446) (lf 8412697168098940895260) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 15235326147) (lf 8486529214475047567450) (lf 15235326147) (lf 15235326147)) (node (lf 1810525) (lf 891820485338775620) (lf 1810525) (lf 1810525)) (lf 3227973)) (node (node (lf 33537319477261) (lf 1035953265466703912) (lf 33537319477261) (lf 33537319477261)) (node (lf 44535120453641) (lf 7969786148149640167432) (lf 44535120453641) (lf 44535120453641)) (lf 131407143526567) (lf 3539325)) (node (node (lf 1035927981061849222) (lf 109963377180726) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793800333) (lf 8781370837496880168982) (lf 121509793800333) (lf 121509793800333)) (lf 1076488969238724782) (lf 14630838362))) (node (node (node (lf 110510650499205) (lf 954848888546983964) (lf 110510650499205) (lf 110510650499205)) (node (lf 16577388711) (lf 8412679180088710447180) (lf 16577388711) (lf 16577388711)) (node (lf 135804653068487) (lf 891809487940616228) (lf 135804653068487) (lf 135804653068487)) (lf 3178765)) (node (node (lf 14027071633) (lf 963864884028997672) (lf 14027071633) (lf 14027071633)) (node (lf 125907571876035) (lf 6272523563778688778248) (lf 125907571876035) (lf 125907571876035)) (node (lf 6376054863) (lf 8191327260602071187536) (lf 6376054863) (lf 6376054863)) (lf 3473749)) (node (node (lf 2214846491) (lf 8412580083304722071596) (lf 2214846491) (lf 2214846491)) (node (lf 110514274869385) (lf 8191246156226359771144) (lf 110514274869385) (lf 110514274869385)) (lf 66527500754985) (lf 1138712)) (node (node (lf 11611234467) (lf 125356540198966) (lf 11611234467) (lf 11611234467)) (node (lf 14027448519) (lf 7305793441184017317910) (lf 14027448519) (lf 14027448519)) (lf 974947) (lf 1117021359777448042)))) (node (node (node (node (lf 1335429) (lf 900814488306286616) (lf 1335429) (lf 1335429)) (node (lf 1062946280693907596) (lf 8043744292016778559552) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 6107603027) (lf 7969930273233320935450) (lf 6107603027) (lf 6107603027)) (lf 974935)) (node (node (lf 81000834017446539126980612) (lf 8412535038512355262492) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228309039) (lf 119860995244116) (lf 4228309039) (lf 4228309039)) (node (lf 136903762043093) (lf 855775195645329446) (lf 136903762043093) (lf 136903762043093)) (lf 3490077)) (node (node (lf 84023517438318590189256710) (lf 954873077803057192) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1630279) (lf 6493974564656153624584) (lf 1630279) (lf 1630279)) (lf 15504007331) (lf 3359079)) (node (node (lf 35736342732825) (lf 116559775957036) (lf 35736342732825) (lf 35736342732825)) (node (lf 129207314784459) (lf 5903651734897633214476) (lf 129207314784459) (lf 129207314784459)) (lf 1071985919098699946) (lf 11543085067))) (node (node (node (lf 2483134469) (lf 1026926274868150296) (lf 2483134469) (lf 2483134469)) (node (lf 16040583343) (lf 8043699260418551283784) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509879364) (lf 7305793446681575456800) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16712130777)) (node (node (lf 1302673) (lf 112160655638556) (lf 1302673) (lf 1302673)) (node (lf 12953575585) (lf 125358687682646) (lf 12953575585) (lf 12953575585)) (node (lf 122610379350171) (lf 7969885249331675054128) (lf 122610379350171) (lf 122610379350171)) (lf 3309873)) (node (node (lf 10404368998033204142090) (lf 1026937269984591912) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 7896134315035445444742) (lf 74773770305544) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 15839568068) (lf 3449251)) (node (node (lf 24741763391493) (lf 8634103141776224976940) (lf 24741763391493) (lf 24741763391493)) (node (lf 100344827939109294114897932) (lf 7969885229540465754124) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 15906676909) (lf 13691347020))) (node (node (node (lf 1368199) (lf 1053962166686400536) (lf 1368199) (lf 1368199)) (node (lf 3691405331) (lf 136352864600136) (lf 3691405331) (lf 3691405331)) (node (lf 52232641372183) (lf 972865487422292000) (lf 52232641372183) (lf 52232641372183)) (lf 2105537)) (node (node (lf 2214731785) (lf 125354795368476) (lf 2214731785) (lf 2214731785)) (node (lf 14161633475) (lf 126459138850916) (lf 14161633475) (lf 14161633475)) (node (lf 6241820749) (lf 972885278631592004) (lf 6241820749) (lf 6241820749)) (lf 3293511)) (node (node (lf 10478164998020038606860) (lf 7084369473998944649260) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 48933703852101) (lf 7305766411889671651336) (lf 48933703852101) (lf 48933703852101)) (lf 131407143297191) (lf 3441023)) (node (node (lf 57727112241189) (lf 9150503894947532996662) (lf 57727112241189) (lf 57727112241189)) (node (lf 8707854109071898132620) (lf 972859988789985302) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17248936113) (lf 15301927012))) (node (node (node (lf 109960357789828) (lf 1053928081825529884) (lf 109960357789828) (lf 109960357789828)) (node (lf 2039991) (lf 8412697194487219961932) (lf 2039991) (lf 2039991)) (node (lf 9076798002144061571222) (lf 972881979022753828) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3162383)) (node (node (lf 1237139) (lf 1053936877918584872) (lf 1237139) (lf 1237139)) (node (lf 117111747322053) (lf 5903633718300100444168) (lf 117111747322053) (lf 117111747322053)) (lf 122610245099679) (lf 3424599)) (node (node (lf 4228112407) (lf 7527172396562072010796) (lf 4228112407) (lf 4228112407)) (node (lf 119310502109321) (lf 7969930263337716285448) (lf 119310502109321) (lf 119310502109321)) (lf 57731139051561) (lf 10469212171)) (node (node (lf 15772016811) (lf 9150611981338590085174) (lf 15772016811) (lf 15772016811)) (node (lf 14966972619) (lf 8781532967083465801750) (lf 14966972619) (lf 14966972619)) (lf 811059) (lf 900805692213133336)))) (node (node (node (node (lf 1597575) (lf 11543085080) (lf 1597575) (lf 1597575)) (node (lf 7449485359) (lf 9150548936441364922432) (lf 7449485359) (lf 7449485359)) (node (lf 14295916739) (lf 972865486348124192) (lf 14295916739) (lf 14295916739)) (lf 16712130791)) (node (node (lf 112711552868493) (lf 7822284264148849655836) (lf 112711552868493) (lf 112711552868493)) (node (lf 106115691372703) (lf 9150566961834990714964) (lf 106115691372703) (lf 106115691372703)) (node (lf 119311374647496) (lf 7969885243834116915238) (lf 119311374647496) (lf 119311374647496)) (lf 3195173)) (node (node (lf 963857191810515078) (lf 1035937872303685672) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 56630687948871) (lf 7674566185375712411656) (lf 56630687948871) (lf 56630687948871)) (lf 1876069) (lf 3359083)) (node (node (lf 10625612834976808796176) (lf 117659287601196) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8043708269824413548682) (lf 720652913172807692) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 7315742765) (lf 12214255627))) (node (node (node (lf 1122437) (lf 13422362648) (lf 1122437) (lf 1122437)) (node (lf 35737416605737) (lf 8633995070778330677320) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295916741) (lf 882793494874718240) (lf 14295916741) (lf 14295916741)) (lf 892989)) (node (node (lf 1433739) (lf 116558702215196) (lf 1433739) (lf 1433739)) (node (lf 17248559265) (lf 8486529212276024311894) (lf 17248559265) (lf 17248559265)) (node (lf 122610245066907) (lf 1071953475720249392) (lf 122610245066907) (lf 122610245066907)) (lf 3350935)) (node (node (lf 120407060603027) (lf 1117010363385823272) (lf 120407060603027) (lf 120407060603027)) (node (lf 8486466157489704943750) (lf 7305658325498614562824) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 57731273252903) (lf 3187075)) (node (node (lf 1368103) (lf 7379562420672666271798) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 7969687076654419230742) (lf 121509793849541) (lf 121509793849541)) (lf 7449927727) (lf 981901273039798283))) (node (node (node (lf 40133852209157) (lf 16643981336) (lf 40133852209157) (lf 40133852209157)) (node (lf 11437260579116744491030) (lf 8634112164368642523208) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311441748119) (lf 792724797103849508) (lf 119311441748119) (lf 119311441748119)) (lf 3326211)) (node (node (lf 5436088337) (lf 8486529180390187106332) (lf 5436088337) (lf 5436088337)) (node (lf 55531042021443) (lf 136354877866086) (lf 55531042021443) (lf 55531042021443)) (node (lf 14832853197) (lf 936857581124190278) (lf 14832853197) (lf 14832853197)) (lf 3391821)) (node (node (lf 10537361549) (lf 8412535047308448284716) (lf 10537361549) (lf 10537361549)) (node (lf 48933166948361) (lf 7305793433487435923464) (lf 48933166948361) (lf 48933166948361)) (lf 1071983720075411622) (lf 1105931)) (node (node (lf 26940786647049) (lf 9150539923744552026166) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 7969741119849947774998) (lf 6376005711) (lf 6376005711)) (lf 140753462198480) (lf 15435874315))) (node (node (node (lf 106507) (lf 7822194192156302082076) (lf 106507) (lf 106507)) (node (lf 12819194011) (lf 126457528238156) (lf 12819194011) (lf 12819194011)) (node (lf 1777753) (lf 972886377069330468) (lf 1777753) (lf 1777753)) (lf 3293455)) (node (node (lf 14161240211) (lf 954863182198259752) (lf 14161240211) (lf 14161240211)) (node (lf 117111478853765) (lf 7010438362724686807048) (lf 117111478853765) (lf 117111478853765)) (lf 122610177917086) (lf 3440987)) (node (node (lf 10805829783) (lf 8486403088396713525292) (lf 10805829783) (lf 10805829783)) (node (lf 936859236700815496) (lf 972852293282758664) (lf 936859236700815496) (lf 936859236700815496)) (lf 13355938164705535475754) (lf 109955994943499)) (node (node (lf 26941055131685) (lf 8486403099391829803072) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 891795196571336726) (lf 16040845519) (lf 16040845519)) (lf 2023635) (lf 10469212184))))) (node (node (node (node (node (lf 286731) (lf 112155286634520) (lf 286731) (lf 286731)) (node (lf 90673421238059478307651596) (lf 9150503900445091135552) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448521) (lf 8781623039076013375510) (lf 14027448521) (lf 14027448521)) (lf 958549)) (node (node (lf 1269899) (lf 8486276978811053899804) (lf 1269899) (lf 1269899)) (node (lf 4362575917) (lf 9150611993433217990732) (lf 4362575917) (lf 4362575917)) (node (lf 48934106505241) (lf 1071975465952673828) (lf 48934106505241) (lf 48934106505241)) (lf 3490073)) (node (node (lf 14295474309) (lf 900825483422728232) (lf 14295474309) (lf 14295474309)) (node (lf 125908377182341) (lf 675614717875765256) (lf 125908377182341) (lf 125908377182341)) (lf 7181492323) (lf 3514795)) (node (node (lf 14966579355) (lf 112161729380396) (lf 14966579355) (lf 14966579355)) (node (lf 58829174317131) (lf 6272568601973985820684) (lf 58829174317131) (lf 58829174317131)) (lf 131407411962027) (lf 1105960))) (node (node (node (lf 1597587) (lf 981884780365135896) (lf 1597587) (lf 1597587)) (node (lf 12819243183) (lf 9150566950839874437184) (lf 12819243183) (lf 12819243183)) (node (lf 14698569923) (lf 7674593220167616217120) (lf 14698569923) (lf 14698569923)) (lf 16577650871)) (node (node (lf 7526974222789667537028) (lf 8486367050803601473564) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35738356260913) (lf 8486529211176512684116) (lf 35738356260913) (lf 35738356260913)) (node (lf 1794139) (lf 972868785957175334) (lf 1794139) (lf 1794139)) (lf 3522857)) (node (node (lf 48929945346057) (lf 13690830888) (lf 48929945346057) (lf 48929945346057)) (node (lf 118210990497987) (lf 747672307484622856) (lf 118210990497987) (lf 118210990497987)) (lf 107598678076773038304280612) (lf 3309935)) (node (node (lf 105563922088080) (lf 8634058105779951190060) (lf 105563922088080) (lf 105563922088080)) (node (lf 1679437) (lf 7969759128750899150860) (lf 1679437) (lf 1679437)) (lf 15906726117) (lf 954873081225707592))) (node (node (node (lf 1105927) (lf 981901273039798296) (lf 1105927) (lf 1105927)) (node (lf 11879702701) (lf 117661166649416) (lf 11879702701) (lf 11879702701)) (node (lf 990910679573217476) (lf 891800694129475616) (lf 990910679573217476) (lf 990910679573217476)) (lf 1941725)) (node (node (lf 1433759) (lf 8412679153700431380508) (lf 1433759) (lf 1433759)) (node (lf 13356277955) (lf 126458467762266) (lf 13356277955) (lf 13356277955)) (node (lf 999920078253801626) (lf 999903577860980798) (lf 999920078253801626) (lf 999920078253801626)) (lf 3506497)) (node (node (lf 8043492070650799079562) (lf 15435874344) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 40136939708425) (lf 6494019600652427411464) (lf 40136939708425) (lf 40136939708425)) (lf 108203214755541699262988326) (lf 3441021)) (node (node (lf 127005875364007) (lf 9150449851752004452406) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323589) (lf 7231844335302459260950) (lf 130306155323589) (lf 130306155323589)) (lf 16040911055) (lf 14362001419))) (node (node (node (lf 79790579942186610048679940) (lf 864776894657396764) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12819292311) (lf 8486457149184428113996) (lf 12819292311) (lf 12819292311)) (node (lf 119311441649815) (lf 1071947978161569828) (lf 119311441649815) (lf 119311441649815)) (lf 3178761)) (node (node (lf 11879456905) (lf 900814488306286632) (lf 11879456905) (lf 11879456905)) (node (lf 97926090784102505085681668) (lf 720652914045222924) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 995415378645057692) (lf 1071965570348154950) (lf 995415378645057692) (lf 995415378645057692)) (lf 3375445)) (node (node (lf 14832345229) (lf 7896071249239915102252) (lf 14832345229) (lf 14832345229)) (node (lf 57730333745161) (lf 8781532959386884407304) (lf 57730333745161) (lf 57730333745161)) (lf 57731273498697) (lf 117653515730951)) (node (node (lf 10920940892388331929608) (lf 119858981978166) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 7449731143) (lf 792716004769005590) (lf 7449731143) (lf 7449731143)) (lf 140753327751344) (lf 16643981323)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128649974317080) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 130304007577771) (lf 8412670166292385923136) (lf 130304007577771) (lf 130304007577771)) (node (lf 941365585509941392) (lf 882790196339834906) (lf 941365585509941392) (lf 941365585509941392)) (lf 8121147479)) (node (node (lf 42334217805837) (lf 7822239228152575868956) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362592311) (lf 8412679184486756958292) (lf 4362592311) (lf 4362592311)) (node (lf 66526426865689) (lf 7969786164642314584102) (lf 66526426865689) (lf 66526426865689)) (lf 3375389)) (node (node (lf 1237015) (lf 1053947873035026472) (lf 1237015) (lf 1237015)) (node (lf 8412670170696942895236) (lf 7969687068957837836296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15369789603) (lf 3457381)) (node (node (lf 1318945) (lf 9150503889449974857772) (lf 1318945) (lf 1318945)) (node (lf 129206509478091) (lf 7969669056758351577100) (lf 129206509478091) (lf 129206509478091)) (lf 1071986469458690218) (lf 954857684640038923))) (node (node (node (lf 872488965) (lf 963875879145439256) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 136352327729216) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726248130400632900) (lf 7969786161343779700768) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1693419988264583272)) (node (node (lf 81605370723245044590002182) (lf 8043681221830785957916) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1441187619047604256) (lf 9150639019429028773972) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 12765570287955624935450) (lf 792726999885283370) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3178801)) (node (node (lf 1261056276323049480) (lf 1117004865827602472) (lf 1261056276323049480) (lf 1261056276323049480)) (node (lf 127008023060679) (lf 891787497707962376) (lf 127008023060679) (lf 127008023060679)) (lf 15839568098) (lf 3375481)) (node (node (lf 15235080355) (lf 128654404042796) (lf 15235080355) (lf 15235080355)) (node (lf 42336231399437) (lf 855760901994168332) (lf 42336231399437) (lf 42336231399437)) (lf 1941709) (lf 981896874993221643))) (node (node (node (lf 581639) (lf 1035945568885194776) (lf 581639) (lf 581639)) (node (lf 12953460881) (lf 125357748158536) (lf 12953460881) (lf 12953460881)) (node (lf 48934106488855) (lf 7969930276531855818784) (lf 48934106488855) (lf 48934106488855)) (lf 210014640652350)) (node (node (lf 1140957193) (lf 8486484144393913319452) (lf 1140957193) (lf 1140957193)) (node (lf 13624729795) (lf 8634103167064992415834) (lf 13624729795) (lf 13624729795)) (node (lf 6241869909) (lf 7969930296323065118788) (lf 6241869909) (lf 6241869909)) (lf 3162439)) (node (node (lf 51129505521677) (lf 1117018059967332392) (lf 51129505521677) (lf 51129505521677)) (node (lf 57730333745223) (lf 792708308187611144) (lf 57730333745223) (lf 57730333745223)) (lf 127008828350631) (lf 3359103)) (node (node (lf 1035927981531652230) (lf 8486403093894271664182) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854109071898132676) (lf 747680004066017302) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040960209) (lf 14630469643))) (node (node (node (lf 79174032212100) (lf 981870486713860124) (lf 79174032212100) (lf 79174032212100)) (node (lf 16577388695) (lf 8486466156383682871372) (lf 16577388695) (lf 16577388695)) (node (lf 122609976533143) (lf 972874282441244708) (lf 122609976533143) (lf 122609976533143)) (lf 3195149)) (node (node (lf 14027202705) (lf 11543085096) (lf 14027202705) (lf 14027202705)) (node (lf 117111747289283) (lf 6493884492663606050824) (lf 117111747289283) (lf 117111747289283)) (node (lf 6376054815) (lf 972891875701358672) (lf 6376054815) (lf 6376054815)) (lf 3490133)) (node (node (lf 2214846487) (lf 8486367059599694495788) (lf 2214846487) (lf 2214846487)) (node (lf 119311039013063) (lf 891787499989942280) (lf 119311039013063) (lf 119311039013063)) (lf 57731273269289) (lf 954848888546885643)) (node (node (lf 129204227498147) (lf 126456051843126) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966989007) (lf 7674728322658879438870) (lf 14966989007) (lf 14966989007)) (lf 974931) (lf 85764591550488)))) (node (node (node (node (lf 1597573) (lf 954857684640038936) (lf 1597573) (lf 1597573)) (node (lf 129753983303820) (lf 117660629778496) (lf 129753983303820) (lf 129753983303820)) (node (lf 6107619411) (lf 972862188887408666) (lf 6107619411) (lf 6107619411)) (lf 974903)) (node (node (lf 112709673787525) (lf 9150404801462079504412) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953575607) (lf 8412697198885266473044) (lf 12953575607) (lf 12953575607)) (node (lf 136903762043081) (lf 7969876236634862157862) (lf 136903762043081) (lf 136903762043081)) (lf 3522845)) (node (node (lf 118209782145171) (lf 963880277192015912) (lf 118209782145171) (lf 118209782145171)) (node (lf 56629748359235) (lf 7010483398720960593928) (lf 56629748359235) (lf 56629748359235)) (lf 15772442819) (lf 3408231)) (node (node (lf 35736342732817) (lf 8412670155297269645356) (lf 35736342732817) (lf 35736342732817)) (node (lf 129206509461699) (lf 7453178237092054122508) (lf 129206509461699) (lf 129206509461699)) (lf 1941613) (lf 1026915279751708683))) (node (node (node (lf 4630618117) (lf 1035933474257109016) (lf 4630618117) (lf 4630618117)) (node (lf 8781505959783715651750) (lf 112163608428616) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12544308438262711230532) (lf 7674728328156437577760) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 17249018073)) (node (node (lf 1433745) (lf 8412634117704157593628) (lf 1433745) (lf 1433745)) (node (lf 17248559295) (lf 126458199326806) (lf 17248559295) (lf 17248559295)) (node (lf 121510733439131) (lf 891809490222497840) (lf 121510733439131) (lf 121510733439131)) (lf 3359031)) (node (node (lf 10671595675) (lf 1117009263874179112) (lf 10671595675) (lf 10671595675)) (node (lf 8486430125394151096454) (lf 1071931485487136776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1892455) (lf 3473785)) (node (node (lf 55528357437477) (lf 9150611975841031946284) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082885) (lf 891789699013197836) (lf 114912724082885) (lf 114912724082885)) (lf 15906480301) (lf 1026932874287022156))) (node (node (node (lf 1630343) (lf 15301640216) (lf 1630343) (lf 1630343)) (node (lf 1499191) (lf 8486529204579442917448) (lf 1499191) (lf 1499191)) (node (lf 103367511432038939215151126) (lf 8781623044573571514400) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3195139)) (node (node (lf 3288473609) (lf 126454307012636) (lf 3288473609) (lf 3288473609)) (node (lf 15235375299) (lf 128658162139236) (lf 15235375299) (lf 15235375299)) (node (lf 6241820701) (lf 8781623064364780814404) (lf 6241820701) (lf 6241820701)) (lf 3195211)) (node (node (lf 10478164998020239958028) (lf 7379517379178834346028) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 57729796874309) (lf 7969849198544423469064) (lf 57729796874309) (lf 57729796874309)) (lf 135805189808295) (lf 3473791)) (node (node (lf 26940786663433) (lf 8043735279319965663286) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 82470351699990) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040730801) (lf 15301640203))) (node (node (node (lf 109960827576454) (lf 1116978477548240924) (lf 109960827576454) (lf 109960827576454)) (node (lf 16711688375) (lf 8486484170782192386124) (lf 16711688375) (lf 16711688375)) (node (lf 9076770979996205891734) (lf 972885277557686308) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3211535)) (node (node (lf 1269907) (lf 1116987273641295912) (lf 1269907) (lf 1269907)) (node (lf 125907840344261) (lf 675614713312362504) (lf 125907840344261) (lf 125907840344261)) (lf 122610177982670) (lf 3490135)) (node (node (lf 6375596055) (lf 7822320301741961707564) (lf 6375596055) (lf 6375596055)) (node (lf 119311039013001) (lf 8191291192222633558024) (lf 119311039013001) (lf 119311039013001)) (lf 66527500509225) (lf 10470121500)) (node (node (lf 15771984035) (lf 7822320312737077985344) (lf 15771984035) (lf 15771984035)) (node (lf 16040714443) (lf 7674737329858134196246) (lf 16040714443) (lf 16040714443)) (lf 679987) (lf 918820090991050776)))) (node (node (node (node (lf 1204363) (lf 1026915279751708696) (lf 1204363) (lf 1204363)) (node (lf 4228243495) (lf 119859653066816) (lf 4228243495) (lf 4228243495)) (node (lf 14295916691) (lf 999887084515000352) (lf 14295916691) (lf 14295916691)) (lf 16712130775)) (node (node (lf 112710479093893) (lf 7896071240443822080028) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819292335) (lf 125358553464916) (lf 12819292335) (lf 12819292335)) (node (lf 136354006221012) (lf 8191246172719034187814) (lf 136354006221012) (lf 136354006221012)) (lf 3309861)) (node (node (lf 963870385950048390) (lf 1053952271081603112) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 98530627489893313900199942) (lf 7969714090555602108424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 59930430971973) (lf 3391851)) (node (node (lf 106113677910173) (lf 9150548925446248644652) (lf 106113677910173) (lf 106113677910173)) (node (lf 8634004080183119200394) (lf 972854491231846412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7315693645) (lf 12886007872))) (node (node (node (lf 13221568645) (lf 1035937872303685656) (lf 13221568645) (lf 13221568645)) (node (lf 35737416605713) (lf 9150503904843137646664) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510599237829) (lf 8781532972581023940640) (lf 121510599237829) (lf 121510599237829)) (lf 761917)) (node (node (lf 1695883) (lf 8412670146501176623132) (lf 1695883) (lf 1695883)) (node (lf 1153027620231053472) (lf 8634103164865969160278) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 122610245001371) (lf 7969876249829001691198) (lf 122610245001371) (lf 122610245001371)) (lf 3375425)) (node (node (lf 14698127515) (lf 14630469672) (lf 14698127515) (lf 14698127515)) (node (lf 1646665) (lf 7969741112153366380552) (lf 1646665) (lf 1646665)) (lf 61029808136231) (lf 3219847)) (node (node (lf 56628540153895) (lf 7527136373262611120182) (lf 56628540153895) (lf 56628540153895)) (node (lf 130305886871749) (lf 720658406167543830) (lf 130305886871749) (lf 130305886871749)) (lf 13503516619794991923246) (lf 14228185172))) (node (node (node (lf 22541666230281) (lf 1035953265466703896) (lf 22541666230281) (lf 22541666230281)) (node (lf 11437512784544503578662) (lf 9150620998433449492552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610110881991) (lf 891803990382395428) (lf 122610110881991) (lf 122610110881991)) (lf 3449251)) (node (node (lf 9731940489) (lf 8634103132980131954716) (lf 9731940489) (lf 9731940489)) (node (lf 46734412161093) (lf 136355146301546) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832853149) (lf 8781587036667273412678) (lf 14832853149) (lf 14832853149)) (lf 3457357)) (node (node (lf 14832345243) (lf 9150404810258172526636) (lf 14832345243) (lf 14832345243)) (node (lf 57729259970569) (lf 7453367386077380771848) (lf 57729259970569) (lf 57729259970569)) (lf 1108012517094375590) (lf 9060024344)) (node (node (lf 57727649128485) (lf 8043744286519220420662) (lf 57727649128485) (lf 57727649128485)) (node (lf 5302214727) (lf 8191102048734865047574) (lf 5302214727) (lf 5302214727)) (lf 140753462198448) (lf 15704342535))) (node (node (node (lf 221195) (lf 7895981168451274506268) (lf 221195) (lf 221195)) (node (lf 1556650) (lf 128656551526476) (lf 1556650) (lf 1556650)) (node (lf 48934106603593) (lf 108858631045156) (lf 48934106603593) (lf 48934106603593)) (lf 3162391)) (node (node (lf 1286291) (lf 963870381587218472) (lf 1286291) (lf 1286291)) (node (lf 125907571875973) (lf 7231799291609604079624) (lf 125907571875973) (lf 125907571875973)) (lf 122609909481630) (lf 3473755)) (node (node (lf 12819112095) (lf 8633977040986658373676) (lf 12819112095) (lf 12819112095)) (node (lf 972888033719779464) (lf 8781623031379431981064) (lf 972888033719779464) (lf 972888033719779464)) (lf 13355938164705535279146) (lf 112155286634507)) (node (node (lf 26941055131661) (lf 8633977051981774651456) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 7969930271034297679894) (lf 1712209) (lf 1712209)) (lf 1859795) (lf 1035913683047514136))))) (node (node (node (node (node (lf 548875) (lf 327704) (lf 548875) (lf 548875)) (node (lf 90673421238057828838834188) (lf 7896161332227578953792) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14027432137) (lf 999881587628425238) (lf 14027432137) (lf 14027432137)) (lf 2023543)) (node (node (lf 1400971) (lf 8633850931400998748188) (lf 1400971) (lf 1400971)) (node (lf 4362575901) (lf 8634112166567665778764) (lf 4362575901) (lf 4362575901)) (node (lf 66526426882073) (lf 122052770775076) (lf 66526426882073) (lf 66526426882073)) (lf 3522841)) (node (node (lf 1745053) (lf 981890277923356712) (lf 1745053) (lf 1745053)) (node (lf 8412670172896167502018) (lf 8781325793804024987656) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 15504023779) (lf 3375461)) (node (node (lf 12819095703) (lf 8412634126500250615852) (lf 12819095703) (lf 12819095703)) (node (lf 58829979623499) (lf 6493929530858903093260) (lf 58829979623499) (lf 58829979623499)) (lf 131407411765419) (lf 327691))) (node (node (node (lf 1597603) (lf 12214255640) (lf 1597603) (lf 1597603)) (node (lf 16040468655) (lf 125357211287616) (lf 16040468655) (lf 16040468655)) (node (lf 14698569875) (lf 7969741125347505913888) (lf 14698569875) (lf 14698569875)) (lf 1117028512710705334)) (node (node (lf 7527046280383705464964) (lf 8633941003393546321948) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35738356162593) (lf 9150611997831264501844) (lf 35738356162593) (lf 35738356162593)) (node (lf 52232909840411) (lf 999890383721447462) (lf 52232909840411) (lf 52232909840411)) (lf 3391789)) (node (node (lf 48930482233353) (lf 1026932871938015272) (lf 48930482233353) (lf 48930482233353)) (node (lf 127007083520195) (lf 765686706262540296) (lf 127007083520195) (lf 127007083520195)) (lf 107598678076771388835266596) (lf 3482023)) (node (node (lf 105563922071696) (lf 9150566939844758159404) (lf 105563922071696) (lf 105563922071696)) (node (lf 44535388921925) (lf 765688909446594572) (lf 44535388921925) (lf 44535388921925)) (lf 15906726093) (lf 13422878792))) (node (node (node (lf 73735) (lf 14227767320) (lf 73735) (lf 73735)) (node (lf 12953460911) (lf 8412679177889687191624) (lf 12953460911) (lf 12953460911)) (node (lf 1761367) (lf 7969903254934091546656) (lf 1761367) (lf 1761367)) (lf 17181802716)) (node (node (lf 1695903) (lf 8486466129995403804700) (lf 1695903) (lf 1695903)) (node (lf 13624713411) (lf 128657491050586) (lf 13624713411) (lf 13624713411)) (node (lf 990912328639266970) (lf 7674737355146901635140) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522881)) (node (node (lf 1286173) (lf 15704342568) (lf 1286173) (lf 1286173)) (node (lf 48933703852103) (lf 7231916385199915925512) (lf 48933703852103) (lf 48933703852103)) (lf 108203214782563847118569510) (lf 3473789)) (node (node (lf 819750800901554310) (lf 7527172402059630149686) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912724033677) (lf 8191075027137100775446) (lf 114912724033677) (lf 114912724033677)) (lf 16040911023) (lf 1035945571099918422))) (node (node (node (lf 79791760533807327459983364) (lf 900805692213231644) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 16577454263) (lf 9150539935839179931724) (lf 16577454263) (lf 16577454263)) (node (lf 122609976631495) (lf 972870983906312228) (lf 122609976631495) (lf 122609976631495)) (lf 3227913)) (node (node (lf 14026940553) (lf 918828887084204072) (lf 14026940553) (lf 14026940553)) (node (lf 112713432342723) (lf 999917872384557144) (lf 112713432342723) (lf 112713432342723)) (node (lf 1826911) (lf 8191327257303536304202) (lf 1826911) (lf 1826911)) (lf 3391829)) (node (node (lf 990879889489084556) (lf 8043645201829859950636) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 114912455614661) (lf 7674737322161552801800) (lf 114912455614661) (lf 114912455614661)) (lf 57731273498665) (lf 1105944)) (node (node (lf 1400875) (lf 8412697182392592056374) (lf 1400875) (lf 1400875)) (node (lf 7449862223) (lf 7969849206241004863510) (lf 7449862223) (lf 7449862223)) (lf 974965) (lf 1053967664244621323)))) (node (node (node (node (lf 1106053) (lf 136347495235608) (lf 1106053) (lf 1106053)) (node (lf 96768634470540) (lf 8634031095177303195712) (lf 96768634470540) (lf 96768634470540)) (node (lf 1728595) (lf 891797395594592282) (lf 1728595) (lf 1728595)) (lf 8121147447)) (node (node (lf 80999653353768227677749252) (lf 8043600157037493141532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362592303) (lf 8486466160781729382484) (lf 4362592303) (lf 4362592303)) (node (lf 66526426767385) (lf 792724800862027814) (lf 66526426767385) (lf 66526426767385)) (lf 3391773)) (node (node (lf 47832447000599) (lf 1116998268757737512) (lf 47832447000599) (lf 47832447000599)) (node (lf 8412670172895966150788) (lf 720650709586149384) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15772475619) (lf 3506533)) (node (node (lf 35736342749213) (lf 7896161321232462676012) (lf 35736342749213) (lf 35736342749213)) (node (lf 120410282221763) (lf 8191029985643268849676) (lf 120410282221763) (lf 120410282221763)) (lf 1071986469458493610) (lf 981879282806915083))) (node (node (node (lf 2483101701) (lf 981890277923356696) (lf 2483101701) (lf 2483101701)) (node (lf 12819226791) (lf 8486529200181396406336) (lf 12819226791) (lf 12819226791)) (node (lf 12544308438262711230546) (lf 792721502327144480) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 1693419988264583256)) (node (node (lf 1187979) (lf 109961632350236) (lf 1187979) (lf 1187979)) (node (lf 1441187618913386528) (lf 119861129461846) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 12765561280206010400794) (lf 7969876242132420296752) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3211569)) (node (node (lf 1269787) (lf 981901273039798312) (lf 1269787) (lf 1269787)) (node (lf 127008023044291) (lf 972852292208590856) (lf 127008023044291) (lf 127008023044291)) (lf 15369781444) (lf 3408249)) (node (node (lf 15235113123) (lf 136350985551916) (lf 15235113123) (lf 15235113123)) (node (lf 44535388872717) (lf 7969876222341210996748) (lf 44535388872717) (lf 44535388872717)) (lf 1941677) (lf 13691314252))) (node (node (node (lf 1122439) (lf 14630469656) (lf 1122439) (lf 1122439)) (node (lf 864788446912544912) (lf 126457259802696) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470535) (lf 936836690403262496) (lf 52232641470535) (lf 52232641470535)) (lf 210014640521278)) (node (node (lf 2214731789) (lf 8634058096983858167836) (lf 2214731789) (lf 2214731789)) (node (lf 14161600707) (lf 9150612001129799385178) (lf 14161600707) (lf 14161600707)) (node (lf 6241869901) (lf 936856481612562500) (lf 6241869901) (lf 6241869901)) (lf 3211591)) (node (node (lf 10478164998020239958042) (lf 1117019159478976552) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 48933166964745) (lf 8781442887394336833544) (lf 48933166964745) (lf 48933166964745)) (lf 135805726941383) (lf 3383707)) (node (node (lf 26940786663461) (lf 8043699250522946633782) (lf 26940786663461) (lf 26940786663461)) (node (lf 8117504253868195217548) (lf 765694402843934742) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040960177) (lf 14630871130))) (node (node (node (lf 900799099506311300) (lf 10469310492) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1107989974220062870) (lf 8634040108973627719756) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 9076798002144061571270) (lf 96764002959396) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3260685)) (node (node (lf 7674638256168252833928) (lf 1026915279751708712) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 125907840311491) (lf 7969624018563054534664) (lf 125907840311491) (lf 125907840311491)) (node (lf 12913148743045081579550) (lf 999917871512141912) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3539285)) (node (node (lf 6375612447) (lf 8633941012189639344172) (lf 6375612447) (lf 6375612447)) (node (lf 119311039013061) (lf 8781541966586139164680) (lf 119311039013061) (lf 119311039013061)) (lf 66527500738633) (lf 963856087935844363)) (node (node (lf 15772000427) (lf 128655075131446) (lf 15772000427) (lf 15772000427)) (node (lf 16040730831) (lf 7969876227838769135638) (lf 16040730831) (lf 16040730831)) (lf 974899) (lf 774704900767711256)))) (node (node (node (node (lf 1204359) (lf 963864884028997656) (lf 1204359) (lf 1204359)) (node (lf 129754184654988) (lf 8412679173491640680512) (lf 129754184654988) (lf 129754184654988)) (node (lf 14430150867) (lf 747685501624156192) (lf 14430150867) (lf 14430150867)) (lf 7986798647)) (node (node (lf 95118293082253) (lf 7379562406379015110684) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953575599) (lf 8486484175180238897236) (lf 12953575599) (lf 12953575599)) (node (lf 136903762026697) (lf 882796793409601574) (lf 136903762026697) (lf 136903762026697)) (lf 3178785)) (node (node (lf 118209782210711) (lf 13422362664) (lf 118209782210711) (lf 118209782210711)) (node (lf 47834058006599) (lf 7231844327605877866504) (lf 47834058006599) (lf 47834058006599)) (lf 15772442787) (lf 3424615)) (node (node (lf 35736342700049) (lf 8486457131592242069548) (lf 35736342700049) (lf 35736342700049)) (node (lf 129207314800843) (lf 7231844329804901122060) (lf 129207314800843) (lf 129207314800843)) (lf 7315742821) (lf 954863182198259723))) (node (node (node (lf 4630814725) (lf 1053947873035026456) (lf 4630814725) (lf 4630814725)) (node (lf 1450033) (lf 8412634141893413404744) (lf 1450033) (lf 1450033)) (node (lf 14564368595) (lf 7969876233336327274528) (lf 14564368595) (lf 14564368595)) (lf 140754200477912)) (node (node (lf 1695889) (lf 8486421093999130017820) (lf 1695889) (lf 1695889)) (node (lf 12953460897) (lf 128657222615126) (lf 12953460897) (lf 12953460897)) (node (lf 121510733373595) (lf 972874283515314224) (lf 121510733373595) (lf 121510733373595)) (lf 3424567)) (node (node (lf 120407194837147) (lf 14362001448) (lf 120407194837147) (lf 120407194837147)) (node (lf 8486466154191170060422) (lf 6494001586253917896712) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 61029942616135) (lf 3506553)) (node (node (lf 88255274378863047984037892) (lf 8634112148975479734316) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 121510062301387) (lf 972854492306014220) (lf 121510062301387) (lf 121510062301387)) (lf 1957999) (lf 1026932871938015243))) (node (node (node (lf 1122313) (lf 15435874328) (lf 1122313) (lf 1122313)) (node (lf 34638307680295) (lf 8634103157169387765832) (lf 34638307680295) (lf 34638307680295)) (node (lf 103367511405016791359471638) (lf 999887085186564128) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3260675)) (node (node (lf 5435957257) (lf 128653330300956) (lf 5435957257) (lf 5435957257)) (node (lf 8338874188302428700867) (lf 136354743648356) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6241755165) (lf 7969903275824812474438) (lf 6241755165) (lf 6241755165)) (lf 3244363)) (node (node (lf 10805813403) (lf 8043600165833586163756) (lf 10805813403) (lf 10805813403)) (node (lf 44535120437257) (lf 8191210127429340741640) (lf 44535120437257) (lf 44535120437257)) (lf 1108016365720846534) (lf 3506559)) (node (node (lf 57727649128487) (lf 116560447045686) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854109071898083468) (lf 6494001593950499291158) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906513073) (lf 15301959780))) (node (node (node (lf 109960827576452) (lf 7379472334386467536924) (lf 109960827576452) (lf 109960827576452)) (node (lf 2040001) (lf 8634058123372137234508) (lf 2040001) (lf 2040001)) (node (lf 9076798002144061472918) (lf 107759119400996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3244303)) (node (node (lf 1728659) (lf 864791188308672552) (lf 1728659) (lf 1728659)) (node (lf 112713432342661) (lf 6124994647185017716744) (lf 112713432342661) (lf 112713432342661)) (lf 1004422578034032798) (lf 3359067)) (node (node (lf 6375858207) (lf 109962706092076) (lf 6375858207) (lf 6375858207)) (node (lf 972891882211819716) (lf 936823496263729160) (lf 972891882211819716) (lf 972891882211819716)) (lf 1925227) (lf 100064618266664)) (node (node (lf 8633859947400709554314) (lf 109964048269376) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14966972615) (lf 7969885235038023893014) (lf 14966972615) (lf 14966972615)) (lf 13651122103079349665842) (lf 954848888546885656)))) (node (node (node (node (lf 1335435) (lf 1053936877918584856) (lf 1335435) (lf 1335435)) (node (lf 7449468967) (lf 8412697187890150195264) (lf 7449468967) (lf 7449468967)) (node (lf 14698602707) (lf 87967909838880) (lf 14698602707) (lf 14698602707)) (lf 16712130743)) (node (node (lf 112711552835717) (lf 8043645193033766928412) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819292319) (lf 126458065109076) (lf 12819292319) (lf 12819292319)) (node (lf 1117012018962530504) (lf 891803992664358950) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3211559)) (node (node (lf 963870386419851398) (lf 1117002666804314152) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 98531217785703672605851654) (lf 8191075019440519381000) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 57731139018789) (lf 3441003)) (node (node (lf 106113677893777) (lf 119858310889516) (lf 106113677893777) (lf 106113677893777)) (node (lf 8634058124478226456714) (lf 999876089398722572) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 7315693613) (lf 12885426187))) (node (node (node (lf 1155205) (lf 1053952271081603096) (lf 1155205) (lf 1155205)) (node (lf 91880723694654925561987088) (lf 116561655005256) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14832836821) (lf 7674737335355692335136) (lf 14832836821) (lf 14832836821)) (lf 1711431637323710524)) (node (node (lf 1302663) (lf 8486457122796149047324) (lf 1302663) (lf 1302663)) (node (lf 4765294659) (lf 8634112172065223917654) (lf 4765294659) (lf 4765294659)) (node (lf 120410684874907) (lf 891817186803892286) (lf 120410684874907) (lf 120410684874907)) (lf 3408193)) (node (node (lf 10671579283) (lf 1026940568519524392) (lf 10671579283) (lf 10671579283)) (node (lf 44535120453701) (lf 8191102041038283653128) (lf 44535120453701) (lf 44535120453701)) (lf 65427854647335) (lf 3375485)) (node (node (lf 88858040197222780681601030) (lf 105565330604086) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 112713566560397) (lf 6125039690877872898070) (lf 112713566560397) (lf 112713566560397)) (lf 16040943847) (lf 14228217940))) (node (node (node (lf 40133852274697) (lf 1053967664244621336) (lf 40133852274697) (lf 40133852274697)) (node (lf 11437512784544503578646) (lf 9150639012831959007304) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 135804653084887) (lf 972868784883023908) (lf 135804653084887) (lf 135804653084887)) (lf 3514795)) (node (node (lf 10805715085) (lf 8634112140179386712092) (lf 10805715085) (lf 10805715085)) (node (lf 55530505183301) (lf 9150621013826612281444) (lf 55530505183301) (lf 55530505183301)) (node (lf 14832804045) (lf 8191327255104513048646) (lf 14832804045) (lf 14832804045)) (lf 3490125)) (node (node (lf 121506572230797) (lf 7379562415175108132908) (lf 121506572230797) (lf 121506572230797)) (node (lf 57730333810761) (lf 7674728314962298044424) (lf 57730333810761) (lf 57730333810761)) (lf 1108016365720617126) (lf 2684551179)) (node (node (lf 57727112224777) (lf 117659958689846) (lf 57727112224777) (lf 57727112224777)) (node (lf 6375989323) (lf 747680008495218710) (lf 6375989323) (lf 6375989323)) (lf 130857723101360) (lf 15704580202))) (node (node (node (lf 352267) (lf 8043555121041219354652) (lf 352267) (lf 352267)) (node (lf 1556634) (lf 136353133035596) (lf 1556634) (lf 1556634)) (node (lf 66526426882133) (lf 972891874627551268) (lf 66526426882133) (lf 66526426882133)) (lf 3277079)) (node (node (lf 14295474323) (lf 981884780365135912) (lf 14295474323) (lf 14295474323)) (node (lf 125908377247941) (lf 7305586267904576503816) (lf 125908377247941) (lf 125908377247941)) (lf 1859683) (lf 3490139)) (node (node (lf 14966595743) (lf 9150485875051465343020) (lf 14966595743) (lf 14966595743)) (node (lf 972891882211819656) (lf 999873891047030792) (lf 972891882211819656) (lf 972891882211819656)) (lf 13355929156955920744490) (lf 116553870016523)) (node (node (lf 24741897609229) (lf 9150485886046581620800) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396576851988690042896) (lf 936831192845123606) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16510632146) (lf 1053928081825431576))))))
set_option maxRecDepth 524288 in
private def p26170 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4c603e8130863f013418f431d809a0c72190c04d064104ce03e81328383012c0e041138092044a1c4c0810711024603d80908863181421844358c0a10d2219c605086510be302842e8c5b180431646318c0218c2216c605085914a630185288a47180c29145258c061492385c7330e2d1bce39986f28d6f1ccc35b46a38e661a8a341c7330d051c16399870a8db71d0c3a046c98e861b6a353c7430d4d1a3e3a1868e8d031cec34046c78d921b1a355c6c90d551a9636486a48d2b1b2434a46878d921a1a37fc7050dfd1bb638286ec8dbf1c1436f46938e0a1a4a390c7270e411c6639387188dbb1c9c36e470d8e4e1c3238dc74f0e351c4e3a787128e071c0c392469d8e061a72380c7230e011a6e39e869a8c7f1d2c31f47478e9218fa3a0c7410c7d1cfe39f863e8e8b1d1c31f465b8e8a18fa006c65b0019195e32b800c8333034c02381989b23014c6c84d738c3635ca6a7c0871a9d352e0438d4a873702241cd40ab810602aa053c083014d071e02981c6873b02241ce43a181120e820e5c0530395072602981c8839b014c0e641f7810e07da19ac055066904660288118823f014408f4075809e01d2052c0830149028e04180a28153020c054411d80a2047208dc051023501c6027807099f3021467c4145810a051219bc055066d0ce602a8338866701541994da98c3635b2692c2cd1a49369e1198d8883330664032417b82f636060288d809b4b145401446a98e4e1aa26d1c5b504211b8624a861d0c6d100637084008677015419d4da189f613f46cfc41f098d1b662d482128d771aec36c4d9d880e0f326cdc38714d13666012830e8d9b02140c286cc9b0b03d40144d03865a11d233cc22d0b9502b633c80ac80db00e4027806c8e5303b41f580ca8d9b03b41f680ca8cd719ac0494077807a01da332c6cd0cc91b563008d028d9f1b3c39e86d48ce7021c11080ca873f02241cf4003808e02b4339873b0cca01a4001867c8d63092c06543a381120e8a33bc7510c95199e05686770cce01a2350c44109451a0633980ac8cfb35ec0e045f78e861ca42fb40098cce1ac2000c12101a6075410c804700021c0c35081bf0012000c33e4001808e19a434080008cab00340568d850ca91cae11385ca8d971cac3654d9781e61ab2335c66b015919d633a80ac9b2b364c157469981c2093a0ccc69903311d5e30087569b1b0a1411d82ae8dc7013c6c646718dc61aec3384d938e621b026c8c223038d363e316863f0e5e1d0c3a046b3816602fc359462f8c02104c24684cd0c5d197e32f86ec8eaf182431646f98e861be2398c7330e6119ee33d80ac8deb1bd438287568dcf1d0c3734d8d81ca1aca6c5c5631a1136261f780ca9b0f0fec27d4d7d81ba361a356c051030e35f234cc6990ccf1cac333406d81ba01b2120c6ad0481342e327874d8c7e342c3a6466b8ce61cec3354d87810600e405146d18cee02b2357c72b0da119b635087030da5044616184530641000603280010221023e047823f0cda1cf435746b3807601b232cc08907d2032a121c0d5015a19ec12186590d6535de024802f01a6048403280ad1aee1992345c7230d151a5e36686968d131cf434446cd8e761b326c2c73d0ce9360e059824e9b0303cc08c467d8222019433e873b0cc9348e0448d229aff1964350471d8e861c726bec265023135ee35080ad0cb219ea6bcc37300e51ab605686ad1aef1cec3394073809e01ca037c03d00dd340e3048d029aeb0bcc35cc4df0889198633086b8835b06b42ff409989c602626b9c4970c6d18be21786ed0c5e197e32f87368cc71cb4331874d1ae318243274d6f846e0aa26b6c6510c6d1af635e86630e9a35ae30a864e8d6b1af43a786b49ad3032427e4d678c0218ba6b2c5ad1ac7136c3234d6189c6357e2d686468dd31ccc37446f78dee1d3c34646858cbe1a126aec6e51ab71d3c37b4d5981d2093a32ec65d0d6e097a6abc6e50de31d3c3784d559aa217fa6a9c24d048e032a6a8c023004a14626a7c1af045a07da04cc19f0132059a6a6c10f08a9352e11481f69a93137c2d882ff0799351e2d384db07260f326a2c52b0c8a11126a1c615051a09726a0c60508fa10442164d3f802200941844baf975e08046574d3d809e03940364477859a11da69dc08907e20b341d14d399242299c2b88a629a6f34dc6208349189934de1af834d187d34d669a8b7306922da269acd2f16ee0d345b34d33816602dc27d4d31816e031c0d04d2f86be0d1c5b64d2d80aa0cd431083328cff1c8c33f4d2b810e0a0a694c0bd018600a2693c63f0e161ccc3a24d2580aa0fc41994d2387e60e8a690c0550c6e186c30e833a9a3f176c2f282271a3b0fec0654d1b81ee10a268cc5f90bfa11ca0d3c04f00d9068e0d380b3034511de04483f1073511c623b85fb08e1345604482c71a2913e61f5805506ce0b1419a44f589f2031c27a4d1787da13ea037c04f01ce0dc40374d15876a0fa41cd4d138c7e0aa43a087430d7d344627186469a1f133c1c385990952343631f86f71a171d3c39f4d098c0218b42928d078e5e1c263a187089a0b133c1c384ae9a0718b4680c64d19ff1cb467ec74f0e9933ee300860d090e18ba67cc0fb028933de2fe85fb0aba155c11881c699eb1804307862e883b106c20e802899e7105425441e3837a078a315c6010c55) (q (ReplayFast.packedGroup 6 0x30c05885ad081930a63bb8767009e030c0588017001e18d45ab8bf916ea10346b0810a97f301545fc81211dbe315c62183510ef12fe602a8051180e2fe41a887a696af02fc0588ee88eef1d9c24a827704e602fc06184fd18520304150879916ae1ddc3c24b5780a2013c581825916ad1dde61480510eee3bae0ec8c068eef02fc058812104ee069476f82730eed30a605f80b100a601440278b3f17ba04846148ee984ee0692773c28d1ad63b9615486c70eb13b8e0e78b4c9dc330d41ae8c4e97ff2fd41a88bfe9dbf014c0278c29163e076462b4edd89ba191a3bbc75d0f02043c3bb4edb80aa014c76cc5070ab93b5e2c385890aad3b5610c80048cfb086433e4ed38bfa06c26bcc1a90383087c0e046d789c2111233dc0390cf51b2e01e8d7885cb0e2417286cb0dad3b461fc83349d9f031c05b81a49d9b02dc05a85ca877f0efc163839a9d9706b40e34ec9856609f2763c4211d8b0b542ff45e380860c2c187844106fd177e2ef86410bc53b0e26d838b1bc119ee06e80708b7b19ec2de4dfb9bf618c2760c6e90d813afe39086fc9d7b014c0e4801f01953aee39787090a451bde37b81509d73105c75bc6250bfd34be1be8d2f07013ad601d80729d67125c6ba4eb185c23abe28185229d5b0b847154eab8c8a059c01f80a69d53141c2954ea78dbe1c3a752c62508dd3a8e3218641071a0f4a744c5b50142084a175c2eb05fa00a26ccc0111b3108262cf8285036a08ec104468b851a1a2a6dbc04101552fb604480871b6d2e2e2dc85428dcb1b943788454971313547444529836a14a21d6c089010a137426243a7875a2e2c1d38b88875b0ea41d68bec833305ac0cc4ea18dda10b274fc4e307a53a762d185bf0bb93a6e36d8e998e5e18c274bc083010e16cc10a4d038106021c1248e808e071884681467b8e0619ea74acded0cb53a4e05e80b90112021473d84fd09893a4628185249d1f196c3988e0a9d1b0e1c2544e8b882610ba742c089010a13647424e89882212042174e87870e15fa742c419098d3a0e32281669d0316bc1094e7f8e8a1c342914e7d8e4215ea700ce010af51d363a6864c8cbb19743a94e7b811202146cf465f8cbe10ba707ce0f0cb538c6718842c9cf308a40d581c89cef0d740ef851f123139d6499892105be244a739c59b0b721b6c3a88e6c9ce306bc2ff4e6f8bfe06bc1414e6d8c221932735c0e902fa032a734c3f906711ed62d1858a8f53009472e841d02151e8e2b48cf1194a14f467046bb9a0e18b2345c285055511ae210846b05a217fa130c05104c119be20f8e068a4f140c29345ef8bde1e8c17087b48bdf0b8c16e87a8801b1aec006426180aa11c212dc25b0bde0982048c68b0cde0242733c225049d399611282a09cc7021c11580ca9cc3169c2c64e5f845e071a72ec5111cb7188c2ff4e5987ee0ce271ec3f11c79395e2bd8e558516394e0f3827c9ca333f43254e4f8a021492726c7130e0d392e304862e9c9311142fe852a9c8f10646ba4e4584560a82721c419088939063288e3f8b46191a71ec2cd066938ee2d786468623165471b4307860e00541884e398b5638de32886469c6b038c0534e338c6e17e42964e318dda1d1a36ec6dd076137c62cb8df09c5f07bc716c13d050538ae37387090a4617c42164e2989a60b8c1d844b189d212c2713c5ab0c8d388e26d86090a120e4c2608e230b15389631284789c4716dc273864a9c430a3412f4e1f8e8a1c842bf4e1d85fe14c270dc1ef050538661458e17827a09fa70ac4db07261302709c6930e8d351617c8d449c2314340144e0f8dd210ba706c28b04fd382e3048d669c131374703c13d0985381632986469c07143428580289c031c6c39f4dff883213026fec5fb09811ac612286b08d5f13343574dfb9b260aaa6fcc1ef0b1937de12485e49beb07bc13e4df3892e35b26f8c08100fe1b426f7c7310e3d37b63988d668da3140c2bf46af882612ba002c04b0da61abc6bf86d1000a07026f5c08301be032a6f4c4db098d379e02080a49bcb143c2c54de3807202926f0c4f1083e13026efc5b507a912ee25d8cf89bbb116c2604119830204626edc5cf0c8d37660be81a49baf062c27e4da58a2e36922a7c5490a9e17fa6eac4e10c8d374e16882cf0bfd374639d83089b9f0fac19a4dcd882e11126e5c2b90c8d372620984a89b8f062408c4dc58b4e16426d8c5a31b61370e284852a9b83089c12745d78bb2175c3234dbf819210326dec4df0c8d36ee2d782149b730a640654d1d831634726dbc50f0b2136d624884171ae917062e080ca9b4f061c0288da69b671cec1864199805a05240cc4d1d846634726d8c5090b2119fe2d185908caf0fac1994113822619fc32b4daf87d610321e4c0e302ca0f240524dad858a0c226d5c027061535de162833a8d030fe4162833488031a042004d2f87d60cea695c1871b011d3e363863e8e97101c2f247498b6234423a1c0e3078e029a3a0c0eb03411cf631f86c705551cee16582c90bfd1cce11982a0811f00ec0d340338432073c06880330402023a394c0eb081919b6336831e811f01ec047466b80f619aa33ec04b0cf91c9e0b68d7682230f7c0884725810a34aa391c0550e5100060b680008e2f0d846974069808e01a2032c04700c9019e02380668a4f180c29341bf809606fa049c07b0125) (ReplayFast.packedGroup 6 0x3540ba81d504320ed41e38cd7176602041ef8241040231ea600c453022307543c040d19dd60e242738261067a300419e80c30162103402a805300a2013c0228b4b16d22c0459e83e302ea2dec1a1853b03ae2d841da83c716e22bbc08880d11da93be61a6835916b53bb619e8c009dd7015402785d70eee3c14728cd3516d91dde02a804f0d9e34d43bb834716ed2ffe5ff8cc906ca332a5ffc35b1e112c0e1a28351069e334a367c34f0d9d1fa6273826100a2013c58084530f851e8e273826100aa01440278b6915fe112c3e1477780aa013c69a8b7a8d9f0d2c1a88cec8abf198c3ab453f96da0d045b144518882005c220845089ef133474544518036003c18685b106110e2678084f708a21f6413a87e30ad20e2419e8053009e2ffc5a08b630a7a0cfc2518b8116ee10fc77c445189ee0e2478082750fc60cf402a8053009e156c5ff84a3094210fc77e8b63067e3be45bb438989ee0e241a58351069e114477587d888a3014c2288ca487130e2413a87e3009e14fc3ec85690fd22dea29fc0c3017e3bb43e184fd1605114613a87e30a7e14f43158e510e590e2627b82750fc6013c3de84890abe0e245b0834316f50e2602982750fc61ef4244804f0abe2cf40288b0116f213dc19e80550036003c16c8309071234d4318872f0e5a1b9c67e8431081e17b422887c308ea189477f864e87130e9402783b516e2014c0278b3d16f60e2429d87d88abf09d43f187bd091213dc19e805500a6006c007834b06a21b3c18683090b623bac67687d90786157c3d146cf86a20d1466944f784ea1f8c02a804f0eee13dc3de84890d9e2da46648f0986ba338227bcf0109ed3c1e3cc87718c4a09ba27bc4f7087e1ddc02a804f16b61d9c78387d305be1ebc2d687709e0f1d9c21f8055009e16ac3b8cee91c0a2c643ce8193020e1dc277ec5690ade1f6477087d289ef015402784f70fd22da227bc777067a030c05f80b100aa1fa466f8cc906ae336420684df088a105c27b4033817e02c402a81a1034a051c0b082a300662eca5ffc33d0d411dde13a87e3067a2ffc3de84890d4209d43f1805519c21ddc2b487d897ff09d43f18bff00aa110417f87d30ade33843f4c2750fd12ffe19e80c30162006c007840d0612110461a8efd09061f0c5ff86250c422fe277ec33d018602c4206801b001e0c242208c3500aa013c5b48c999dfa31e261ac05500a6326c61a8c9898f331ec1b08c789e0b3c141b0836319c13c1666c836519b53c0e37384349e031d9c03187849dff09643cc4efd83a21e123f4c767091e1f8a3c4c5b700aa014c29b855b0fd215d43c44efb86862d7a77ccc430abd2d965c0834316c93bde28185970a493bd6283852c9de7137c00b4ef18bfa17e423a4ee39dc62d0200bc017001e34440854eef8a02148a776c62117fd3bae19e80c301620d141a78cd319da33bc20683a5076a0e246744777818602fc02a8cdf09fa18843bb4ee99c0a3ba21c4c2c307ba030c05f853509fa13ec22384a507120c822afc5d10c8d156e2af85f90ab53ba605f80b103492fae5f5812118653b863108eda99c716dc5e3c6090c952dd61c9858a96d712f427d46e58b6a02841eb44f7883213da367c33d0dc90e2636783888ebb0b0c1c446e584ea128a2f7c4d90c8d09d613b85ef04ea1d9c372849509261e9c05f80b1034a2dac3c28017001e042c02a804f003618d43ae8b6d067e2d8c6b083088ebb0154029804f06922cb40e98b3a8dcb2f1c3ae85ef08f609d41fe8055009e2dd43d3849706f61ef416c87c30c3210443728430978f1d9c5ba810f0f852dd613987988ebb02fc13a80c309fa1d725b5c05500a20d8c1a587ab97f6048462247798b5614aa294c59f0a511d7602a804f0eba338c1b18b6a8ebb0d2c1a48b7e8bdf1de413a83fd00aa013c3ae87ab178e17bc0298b7519452f1e2f7804f0f562de23bcc5ef04ea1eac02a804f16f20d2c66f4763882210b23aec37f0ef117be13b85ef04ea0d841fe8055009e1d745e3812506fe1d8a5e3c0bf0162069402887ab178d1d7609387668bdf09d41fe805500a2013c2f78aff068e0dfc3d345ef8ece02fc05881a504ea0ff402a804f02462c7c3ae837f0bdd32762268bcc991731740ed8c8a986b0154029804f068e0d8459d4c298f4e11f43e14b57839e07445a545ef8ece30045ff8b5684eb09d43ae85ef0eef030c05f805500a213f43bb84fa984b2f4c5978121183530063b387c3090a1e9a5ffc05500a22f7620b847496af1ef424587a68ebb030c05f861d09f909d613b85ef04ea01446008b57160602fc05881a518a204840298ca30eba2dd60ec8cee84eb17bc5ab8b7504ea2c0c028805317ba02fc05881a5178e049c775875c84eb014c0288b7517ba17bc13a8da917f31e643ec81bd0f092dd65ab844d0bde2c0c092875d00a6015464e81d919c52c0e02a8051009e2de4581844d16d52d5e02885ef00aa11c43e147ab818602fc02a805109fa13ec30e8777883e11d22f7c7670eee2dd406180bf09f613f4249845f16ae18d45fc8d6500aa014c00d800f061230a45ff8c4f187e30d46128ee10a761e943d58edb0bdd2ffe02a805102422ffc3d34c2980aa013c5bb8b6716be0d0c3d34bf9818602c42068c431ac52dd605f80b11dd21d9c3bb8c290c6a013c5fc8b7518863b7e21f86469887))) (q (q (ReplayFast.packedGroup 6 0x165c35d8eae9f67167c36d4ea19d5e3a843874ab188222ac27c5c4d51f153ec628685309f5f13345634fad8b3a3eae1718e309f1713344644f7b8b7218447c587511ef619327d4c7050d813e2e37c871d0d5e3e2c2c04fa783ce0a0a7d2c5b90c22192a7d1c4131c613e861718e2a9f3f06d46844f9d850a3a527cdc2850e8d3e662b8893c9f2f101c3724f95899a134c5384ec78c4a3b1a7c5c1e71f153e4e1418f4302893e462cd896a9f1f18742ff4f8d87ea176a7c5c12f05053e262db85de9f0f079c3684f859eb61c3a389c7130e59362e280860b1b153846299852d060638426b7c28b1add1b7e2db86de8e571cac2f24f838c3a35b27c0c6c10d0604b2718c6051c613dfe07085de9efb022c0aa46ef831a04bc0a746878dde1a1c0964f7b851609f27bcc56f1d613dde20385da9eeb064c6c64f4d8c163d3236fc2370bbd0ec617185990c0a1d1c32d8e230dbe1c141d881ff18f53b161698ec49ee719442ed4f7188fe2aca4c3c597130d3dbe28285b90af13db6076824e852b0a5413f4a839506167c2ce898a950726cc2d08a82930f166c2cc89869ed7103c2174f69811a1d1c36f83b09ecf3d9c45d84d714c13d9e26984d511653d9614682aa9ec7122474a4f618b32165c53c4f5f8b32165c5424f5d81c602927adc6ed08693d667158e989eaf0b5428c4f55884e050c26147f5891a1fd27a9c48d1bd93d461f4839c9e9f022c10b4f4d8ac618b270fc5991c3d3d2e31085569e930b341f8839c9e8f0ddc01e837e9e8b165c36d4f43853e09f27a0c68f0d7d3cfe69385249e7b137c1da83e9088a106c20c83a29e7715d42b4894a9e73064c42a4f3789d212a279aca4d091e2152799c0c7054136160448445058e3612796c01b1e593cc621080289b2b36546b346d18b2e1b42797c615051a1932796c0c307453cae282860b0bee3c62794c6ed0e1d343668686ae9e4f0b54792c2c70a553c8e0d7852c9e033c043a94f218912294278fc5fd0bf211ba78ec2f51d513c6e0c080f902893c66397862c9c27384c0aa4e1f8a0a387a78bc1a706f13c560148717884617fa367c6cf0e2d357620986af1aba10b2789c4e915693c4621181151c493c3e32185e49e1b03140d246638cc6359a2c0c5050b721602785c2f707ad3c2639087550c993c1620382f506f53c0639887569dff05e40654efd84922fd277dc6db0e5e1d5a779c82d063220d2776c72f0c553bae11685de8f4b00143d24ee98c06388a76fc36d0ab519ae1f3866a9c47165c2818e1e98ff169c71147898ac61e2263dc59718fd310e3068c7a97ff0ff462141bf8b5206fa3dcc3510f712c0e5818bfe9d63165c7584e6b844a39aa258c41509611d2e2d6874a9ca313747284b6b830a2daa372c4e30dc9149e2cb85269dab0a346b5466f89ba19ba08cc0f9023112ee0c284ba879300fc1e44d4f8b0a353a75dcde31d76029a703c39f073a0b4c7034ebb802600540fb80c90739394609e84c49bc702d405b81f7004e0e726a5c3fb045a032a69ac07d0102103c20c84af0f99335e309864a999712442224cb38ace06d42cf8e4e9963088c0e64ca18a1216942964c9b81c602a264cc3fb1917062c27d4c7f85c6149a63dc47f0822115a3fbc84509a21fda63cc6250c460cda621c34b002d1b3e3678d348e2f1b3c5bb871716f51b3e3678f0498830b8c1708910986b03746f14c298832130a600c5ff0e762ff6289802897ef0b1432b4bf58ca617825f8c1ab1a95001e64581d5000d2dae1f98b6a9767169c28a83910b151a7e2d7824e8d3703a40d241bf83de08420dcc1a9037e06e434d869e96cb01040514b478902121c55147c780ea01cc05b801506651e8e2ce85228f13182c2808ebb0c591dde3de867d88fe1f0a0e0c53d03810e262668413085909063258cff1acd03461a28cce80670a2c2af40178eee0d5c1ae8cda8017136c1e9400783a231aa002c33d018602c41c4803304823c045d9840d18860014027805516da014c59d87a30ba22dbc29c805500a6156c3ec4005867a310c06180b1081a01540298051009e0f8c5f88b3915fa2d8c068817508a614ec58b8005168e17642ea80170ab62d943e384930f11001629d81d7043203640028321000e002c33e4bf1867a030c058840d1886014c027834316822fc42e887a297e30154029804f0ab62d9429e87d8976709047808055009e2fc45d98b5a97e31ee45b1833f16ed2ece5b3835516d91fa602a80530c4215723dcc3491df51e8e76f80168f0309640004777998e0d8c66547278b563aa2228c12117e103460688ee88897087c33543df835206fa120c033067a006c007844104820c221edc05500a217f42fc847884831a8431a8450822318346b340338066191419e8111018602c420686431de50446019838900aa04443d18c99186904462738261067a013c0888c29069e0d1c22483410f72110c5af411189ce098402980510fd20d2c6508bfd08a631fc0e8878081a302fc0588163034100ce1c48eeb01a200cc3bb8055009e3942019c4e704c2015402886cf186a00cc1b08bf51962112c088403380aa30d40288cd919662fdc1ed81d5043231e40198c410eb61c9a068c3891dd6034427382611dda014c028824106a232dc6528c011805090627382611dda0cf406180b1081a01540298051008a32cc5fb8c9b17fe) (ReplayFast.packedGroup 6 0x39f280bc1bd0a850b5e19182d69f971afc35382029f73287c14289a09d7f3afc2bc4f9d88663ca475746838d061b027c3c4931b5135761c382e307123574375812f0e423e1c1414a838e760c2a4c3c98715053e6e4b381b5120d3d8e7f3828300463d8a7bdcdd306753d8e01384291ce13a861718ea09ea711cc23a83f709f51b7636e86fc88fb11f4522848110753aee76084349c0f02dc27e4de389ba13147038ebb1bc6031c80b4eab8b363e6a13ac275027a415a680cd011acd350626e813d05320ad415986471d5602dc6f18da11ca1343e063840c8fd308ec31f8d130d560a2c72982028f4b1afc6c642758f4a350413a8103204a041c2d58d0f208e006400d87bd0f5e1f2c3ef812f203e18241c38d051ef61bec3ec8ded0a0e1fa43bb4f2d88420c9416b427584ea1f2c687427584ea1f8c68742758f4a194468786e104ea13a43e14d4189c60bd42d88407079a3cb4687d0250206406c573c5ab0a591e966878ac715ce343c3d28107128e29445508575091218c439786e707120b747b18a7c95cf343c5738adc9a1f1e946878f5302064094083893d1492267c3e58a930aea166c80d84890c621cbc39686e70e3a33f48078ac51ec62a4c8248a7105ba35042168aaf081e3f4a7a9cd0f15ce2b22739c4210bfd343e57387a51ce63d8c08181072092343c51f89310aea128c423807300c6123c5bd4d0fa07e1824081810708263d4c2448ded0df61c7c3a9900f0b563ee40978d05095629ec2748d0f14d13d4e3048107146a16ac7dc812f1a0a1bec7a9883a9ce71e947398f638ca61d22739cae7020e29fc5298aa3070e0b742d58fb9025e40846ae47a5820e39cc3d28e731ec61f7c7ce4f6395ce39cc7b18fcb14913d8e81b86091f3a1334302879d0f221e9c142859b1ec540de3f18f9c8f4b1e947ce4fcb800a3e762d88103204a406c2964f2187060b641e64e7395ce040c0839049207e3c84551899315422a4c5058a610c020a141c3873f1ab61c6c2d58e731f722a7c0978d0f09622a2a790d03f020e41245738f9d1f962b745158a7d14a226b479082dd20713e763028a49133e28747ce8ac89f97041c573904920c6181481f8103206e04bc7e58a7f140626147cec60909123e727e5c38705ba34146ae86fd0912120c3908d0f1f95418e302903f13ee28d44bb82850b561cfc7dc8d5b025e34127adc72f0e5a38c638e8d2999fa403a687c5070c4217fc210906295cf2b9c2718e3895cf2b9c13b8107209240fc530898514e2280c694860508260a1481b8a690e7e04bc2748d5b09552b9e13b8107074a40dc0978d2909ea126c7188a8b13262a845498a0b108e28fc2748415090a0a145738d0e9c630e9481f8107209238c4524899f143a0b7423e82851eb538c630283a5207e104c83382dd08fa3574718838714560a144d6447d88fa122c425506794a227dc522897709d20a146874d298206041c81b8d2920c6108430e8d290bfd3d6e3028f5b0e8d419616c8388a06f40dc7f38013004e418e184852ea0c3098c13e505f9c8a02cc0be8eaa9c8b0a0c722827e9fff275c7ff841313c9417655084d314f9416e11d8ee68cef1b6c33b505987e60e727dcc28304fe08ac7dc5007883e401a82bc5ab208d413e310904ea0ab0cb47a550538b563bd2739ce730b72141472b50518b5614ca827c32d0ab941267ca904897eb16dc5fa504d85ba0e22682c4131a093ee67dc81f72097004c0138308a09329842678a92a08f40dc29650458a0e396a821c4e71f4940fe81f85992083166c4c2503f94fa16844d6501b8a1a142c80d5021a042216a81ec4892077123441d5039850a3e8a810c48b14a534a609c8135027a0214286850b1a52408480d50378a1a3f9a81ac4cd159140ce11d82a8a0632b242098aa2a05f2b2455184cd086540b62668a1ca057098c7f5502987da0e2c1e6502787e613f26aec4cd1ab9408e00c81b103e2032a241c483204e408a80fd01f2035120e5458aa3090628fa813c47f09122912812c085003e3f9a811ca5308fa2ae274ac6011d29408627d83daa03f03040fb501d810a021c140501b805204e47f35019a032121c2478a44a03320ec241884aa02f06940b35015844207da809c27d1a9e17fa7ffc9e51ffe274439f8d5b1a094046163839ca01f14142dc8e571cd940360cf82bc9dcb3b943264cd789d2335a805c4e9178d402620b84930889401e2ae8559200b0fe41995003831609fa78ec5b11e394006797828d1dc93ffe4f284cf13a13ff637986fa9ff700fc0514ff98b6e17727fbc50515bd3fd60ad82829fe7188c28985fe9fe300fc07080a29fdf13a455c4fed9592134446c4feb97e209f22b0c5fd0bf615827c9cf9301ea0a0a7f4c4df013a0c041eb4fe7850609fc11581f69fcb16b47f1c4df1c093f8653c84cf15853f7e2b789048ac3070c2b04fdd89d22aca7edcd070c553f6626c8419088a0b1c7ebc04306153f563008e8e9fa718842ff4fd18476250a7c8c5971f213f3e14e827c9f9b236426b8a7e9f973dbc56d46bd8d7a0aaa7e4ca0309ae22827e3c4d710dd3f1653c84d711a53f0e38f870b0a8538366b8812f1c193f061468d129f7f08ec6894a65952e133c5324fbd953a264c65989309ee716ac7b94fbb8c3e17fa7dccfb103ed3bf62d78efc9f6f2a4c26888ba9f6b176c34f85de8d77)) (q (ReplayFast.packedGroup 6 0x20e614b8db8905b20e4508482b905611fc415848d1059286e30486ba931f0fdc1bf482b940e121c41548399436120441c4815902a12242468812902b25d42478814902f263c23f848d102d263e4c784871029349e1708d269e6b18842ac4e8f9332267424088209bdb186420a8387099e13a43ee8ffd0951371e23a8dc708dd378e1bf8f47034d35760f38d5c9b3b04f42634d718bf61112560c611158135761c1857e9a9b02d405982a09a830b1419b4d078a0615e2609c1f704f91f7627487dc975f18246834a9198f6248a509c6230ab1278e209841114251f7620a8d4c87630ec41c44275975e31d20b7c6130c2a278a06cc413082a2a4204cc27501b204cc56b816f18261f746a08a79099e02645614d419a822acc6da8f349a83121c42a47dd8fba304e083813304ea05bc54e84cd158604f413f828b01b22b5c3048ad51352166c6b3872f0e5a1c7467e900f0c9e193456984e70b6e38242fd8d5c82df041c0b74bfd90aa121c559416f82de1f76099827501b22b5c345ca9d091a2152344c28504763f020b7c107026609d43458ab3153a05bc56180d915ae182456a89a90b3618046f686fb0e3e1d4c32d900f050a2b4c51386211ace1cbc3738689025e34147488a788d1704cc13a8a9d02de2b0c20980d915ae18242748fca82df09d409980d915ae378c54e4099813205ba344cf6b1cdd19d64eb84cd13c919be31085ff080314445fe43b98b5a0bcc6ce409981323aaa0cbcff3005105be20c813d0cde3aaa099c1070d1618247cf8aa1026621642468d670e5e1b9c6a08ac707120b8c7488a7c82673e7c4d6859f15421a2c3018133091a2162099c9ad14560a1455087e10fba182406c81471ace3a3c396873909961334269905d1f5e33f4363813d04fe0a2c83382ab055235c43268859093a06340b781970472139c1f38167080219d47288689077204cc6094f9f8d1618247cf902f20d3264c246881aa05f31ec8175067827a107c3375063890e211a817c931204b12344034f9f9f3e1a2c3048d670e5e1b9c8128609205d409668384f713253e7e3458f9f0c12409282dc4cd082640c62748e0ca05f24c43178806a04b40944cf4f9f8c1204f426e827f05060a2c0f38f9e8cdf09fc73782670cdd4096683893c8d17041c34550238c26043c76a86f58dea11527e5cd671c1b1cbc39686f919fa38342554d078b2e06d46834c7b8a06165c63d46638c12198a7cfcd670e5e1cb438e8cfd0da235c41c184e7098919be09e8f9f0cdd0266812813d1fce0a0c5f880989f3f13cc7224eab8832406a711c28520b5378e304813d04fe0a2c6b3872f0e5a1b9c67e842f1bc635c263dc5711f3d1aae1508233045e156a345c27501b21a2c56b4099827a0a0c0d7802704fe0a6426e866f083e13c4263902301320e72345ce2301b22b744d7868b1a8240c44a481b51d2229fc1718c7b1e5240ba345c0d915ba26bc4dc8e230c0628b41428fcb206a40c4345863f09c61aac3018eab0dda252421784330412408416c808b080e417e2d683d69f9703644d78a2d050a26e409e827f05060a2c0f38949036a08ec7e582a89fa31a9c35f4fa3884214447e94f63884239724dcc59f0b2e26e2748c6531ac1350609e827f0506350415a8d609c4703645514de389ce103c7044d5d9cde0a0c2fe8bf10ab1197e32f863091f715c447d4d138ac615c44a24d078ae2341a685c1b50405341e3158d071d211a2e56e8ac9135e28b43458a7e8e9f123423f884a8e031b9c217468b850a1d3a277c6f10e590f0617182e114690ec6794852681b309dc13980d904ea27ac1d8810715390ec606c82751352289c56a83c115863f44142859b0c0a13347e04385851a0aa206cc27701b226b4515903f14fa378c5638385020e2a821c2c603050a167c267865b0dd2104c0c8c2e30865036681f8f6320de041c13b80d9133e261440d89931aba122c823897681b309cc0c89049088e165c06c8385208e1d3c4218a3505c2122c7d14385888e036430190490b2e1d1438686db0d7e282c53089d7070e0a348238e23055228fc0fd90628323419c823905e81b341242cb8603143a1f343e48a7113ca41e44278a93050a0ec430a8d0b070a1a2c68980d9032208e4056c0ad0e0213ba82fd069050a41c424589f69fff0cb42ad4fab836a24c27b1c27720de165c301903f20be191432184cb09c241cc83a82851d563eac37f8273050a3ffc0978e451ec6031405980c70c36172c12785dca0bf041c81f906f20ea09cc82f5075933e261483a8992a0bf41bc81f90732092165c3018eab050a1bfc71b8fab1ffe04bc82f827e9fff412439f8cfd1ffe41dc6828ed509d229a283bd07715153eae8248aaf1526213c538841109023eaa839d073141541e614689e4a0ef13a476a50759336206c2408d5ca0e728548388481106141c650e8d5d140541be13b83c0a0af06d482b506d847624c2835c28512b141a641882851035419e4c982851415418e16f8526a0af08ec101474f870e0ec2345c2850e9e1a2a823c61d092a35b281fc4e3206d40e60be827e9e133c2480f50378b5a38da80fc5030af539be7378fe687830f046f1501b89ba04f470484c72006409a6f1c13d0506378c80182731c89349e6938eae878309cc32884dd0c8e137409e827f1c8a400c0be84c50782059a73ec7450a06) (ReplayFast.packedGroup 6 0x36e6093812315e136261f490109ad70e0c2604d2f804a00442d385a50615345e339827c985316cc2954c098312345a5fcc20b03612f960d58229038d06060e680c5023d03e607c818097a70fc4166833a8f7b1ef426384c30a5e0b1c82c41778b4a05da5e6c64104212a262b18544902f16bc10847e3872637a23efc0f302391f6611881cc8fa7061c08f47cb8a220cbc2ae47c3882211fc32f464b8c1616e432547bd8bfa130c26382d520b11ebe26e8e368d0f1a1c21a47a7850e3d923cec8171d1d1e6626f83d68f23143c2ac47858e321d523bbc42308e91d9e14082bd02f236223b1c2490ca60af23adc60109ae0a1c74d46978c0639f233ec5af1c09197630a865d1ad5199e570859d15110f6e0f981e901310c7e0ad8144863b011c333429386763dec013826b039509860438229019507061ee82c3063905de284858c8187136461440c182422f4a02ac05504dd02fe1f281a903810156145866280a31a5c18f40459c76026200dc5b70481003e17c8778800b1e1400787e304e6003c3f180050f4e411c3e180bf00aa0144027879900361e743b3810f008a2fe4355828d17d2076457d404580a601440278af717be077c5e6401b801e09dc3f140198e3a3edc0f38210801f00643ec860b1b723c6438480190fb2182c6dc805300a218b43968cfd001e006c3e98cb30f2201142738a110abe16dc14580b10f3a3b5478340b18b5e194c12485dc808b16bc00c87d90a0236e4305862d0e6a1c64314804517f209e42a1865304923fe2022c0050f4e098424887bd00a201543b38e25083e18bc3e5401b801e00646dc87d90c1618b43968cfd0b5614b428483db20861f7a007c0191b721f64305862d0e5a33f437380050f4e030c060805500a21f0c00787d3008a14243ef85cb0b723e94604845319c9003e3e18709000a1e9c00c8db90fb218a4280800f05b205dc3d190d905e61eba007c0190fb232cc3c885af0a0200143d38db901620154027801b001e0dec69784070f5e1e8c17187bd087e041c2eb80a5042d090e21b85fe82ef14043738709000a1e9c16c87890f4618e43d7876305e61ef2022c7c300aa013c3bc8f0505b20be43d787bd0eee134c3b1401980aa013c00280190f4e15c486d87d30f7a3b8428387791e0a19f43e182d90f5e382c269872f0dce1d8a00cc75b018201540298051009e011400c855b0b6e16fc3ef875714221b54397828b02ee1c748708799051a0a4c3ce8edb0c4209f43e181f709d641dc0fc824904862f9276dc05300aa156c2db8edb0fa6438e13e81e71f6d4386029805121bf188c13750dd851637d26fcc5a91bf1436e2b887d31d5316ac17c8ea8a1b3111c3bb87e2a18716bc2e98216a16b154c83a501f8b4642d26efc0a11bbd341e2cb8d069b3b13746ce4fb78b2e407a1dcc4df07713e2e7c58fb69d5f19443a54e438b2e3aba70ec5b11c3904ee26e813a8f5316cc861466d89b2390a1e8c0270f510f3e1e88645079d070629e866d03813ece3018fb2a1af180c36d465b899e196a69fc0431a7e042a86ac5110665434e30684870c55434602183089b1303ac6c4472b8e56176a867c08301120f52866c0850112131a845cb0316c2422c5bd50cb822a3bc2864c11508ea425c2394cdf99de337c1a88b78a18f17147a540dd81ba029a862c50b05e214aa560c609158115462a885fea1670fa42064c858c461572639cc7321663212861c50d0a593c3605a8f0ca1833fbc56450bf8a1a2b9a85ec029027209fa739c6251ce542ee6418b7b03a2329285ccecd0bc142de13f817d1c89335666a80050f4d42d62df858ca14742942ef47178c421c5a66ac725020616ac8444cab9546134c53f4c6799aa32f25d4c08921452e9627d8b6b20052e765ce8cab175207fc6364b9d973a07ec1008ba4973b2e740fe8c66a167192464050b187da13f2857cca101313356668864919a9401e2fd9006978f156c79a8d24827704ec5e350ad883e3ada852c0c92149089e11082270b1901ce01e80729a1f02cc687507fa0fe3b342ee41818302046a855c26704fd42a6527856b122d360e0628d829b833b346e050a7851a2742852c0b7049d428e1638028a14324c40de8a9ea13f092410b509d85a60e6a819c28520652b063098ac0a13708bc0e45027a04e131a84cc2330b95425e1fb83348003314c5bd8cb718060004652509581c2424e76685dea123180474d508f8b56370a846c4a31d49422e1a18b689da3373c76885de956341642634a9b81b22ac454d507f8bca41fc2ee50898a5a142c286908781fa00a23a1c0410e85421606383349e5718047955083902a4082840ccf119861924677507f87de103283ec3ed081941ee2e585dea0ef2c142298b6c97cb2f942298cb499732dfc6038c571972000465350758462072281dd03b147d34063048d00848318241205021a0422a8a839c42d07121044557482d905620b2838c6250e2d41be07f8028a0cf139c508502f993213ec27a81890ee13a7e0508e9e9ffb28b47e5ca0b091227da7d7cf2f13bd3e7e54584e915253c9642784e9109537460218dd09e03045c7124e8981ee17fa0b7c60902dd377e2718dde9b731e142b587d89a8706f46a14bc7884e130a3a4c1ef1c5a2f1c28485a903de16343a485d31d112f1e28485a903de16342c883f51e4a0e6a508cf01178d)))) (q (q (ReplayFast.packedGroup 6 0xd5c5b4423995ca384a0cdc2890b423da209bc4152061014608386210bf6406c028412b99421ef2028c12b00a218848298a9d1ee2382c54e905b158504ae310805120a62aca069cca504b2300a028c6210c0e0144397862d0ae224dc3038d6708fe24c2028c621085a014406985fb203618843a7812b155e04ce26684130e0104ae310874f1c161b9c21686230c363cdc09584e90dea267c33e82788257104439686f10c0e1154087884f099a3832069c6071516034c5498847090e33ec27787dc81a717ec80d4051885a18842fd805120362a2c54990630c0e382c39686f10fba211a028c6e7026e16947d984cd08fe382c39c86c70e5a33f40fc842d0c42188c2fd8535026615dc80d87cd0f92014483c8f2f1daa0aa427584ed047208f42de4051882211fc21681470c0e14d421882e105b6213c23f8e0b0e6e1a1439686f10822043c09581291886115406983e309da01440cd45a58c7a43ba09bc5a503f21b9c3108a6918c618f40998cad026e2abc3a78e8a98c707e43108fb3099a318c5574e2b8ae224da2d2c6e70c4216942b889371e6e24c22d2c59f0c42169454584d305c61d3c71545a58eae1cb42cf86e7085a181c79b8847090e3eac68485f10b4939f614690328b4b1bc430385fb021e1f7422a8a9309ce3822216c6210c46277c2d287570e5e1b9c21689eb020e275c73e8f3788fe446a73ec62313a2169473e87570e5e18844ef8f3718c7318c04c4f3793ae11fc37389e50cea3a2a73ec623085a27ac2d287570e5e1be4373862113be181c08389d708fe446c4e88f3713de39f435d89cb05b23e5a79bc62313ae16a409b8f3720ca279279bc5a90c4618844ef89d7082204dc79b8ddea2430a2c680511d83de36e2216ccd50b4a1d5c39786e70c4618844ef85f91e3a2744216810713ad169631185f90b4a44744f5800f19a94476311911c8b4b188c31089df0bf2275c23f8e0b0e5e1b9c21689d10b4a447e4f5911d8ae2240279bc9e50cea0e0c79b45a59e3a3352216c41108fe134c21682d905c627ac29585a50b660262631c5a7026f18842fd87e31c2a04dc631511b88220b8c269842c98c7318c27e5119850a3eca88bc5a903de164288ac267056a0a8281ec029206b145c0fa8e9f872637126c4c8d909aa2a8a656c5a70b6a0262637d035154531a63218641079a0f5434ec0e301450c7e2da8e9e83ff03d418f41fd83fa32b40ff8c6e83fb08040fe8c688cd30e34259c5a71bc906de1628332835312cc0a2406983a206a40178069036e1a743344d7f835a072201ec03d034d35e607d85548b07160c2c3c3a3073a136c26145558a9a15542ff45518a9615422b0c5611fe50c7628785870ab1035e06b831c86770fe419d46d3809e039406543e582fa1a6a190c1cf064214f43698d7f1af101a606b8068876b0ed46c4400381020f6400143218a7a0afc1f28320a07740ec5b0834b199940ee19f834516e540868108f4da07640f424788469513123454e47139e9a1c4c544511383c2076c641511188c611642ff4a898a022a221ddc3bb1b952e1e88881ff03f62e1a888cb8303fa2f42834d069135d443e3128472a21b138c1e650c78656431a885c3f9216a154c013833a88970f842255109828209fa883c61b0f2316fc3c8510599622f946dc51038506060c13e51018b421b6a62dc1d303b22cd2594cb29100d2cde59b8c1703b22c3a59bc1df03a62c42594c909032621ba592c4fb1d26032a0b8c171166e316c5928171166e316c59450ff839209ba87ec0e700e943ee4fb8ee713952cde0b881dd03be074c59b4b2583ae2c9287cc5a3044e170c2ee50f795fe13f287ac14d041125ce2ce897290ef0a141438876a1e7061413f50f186960cfc5b1407781ca01da877c41108fe10ba3e7c5b10f9d1dd63ba84d50f7d1f3e26f82ff219d1ece3d984cf0f9d36ee04180871b753afe1c385991d7e12a2876c5ad1eed43ae0878bc29d0316d4688401786a2005a62dc1d903c2077c62d4aed8106021c7404aeb882a12aa574caeb21d62ba40fd8aeca1d707f40ff8b28968b0224043867e964f11041864aeb95d62c9c1008b449c2316c470850e98b6214aa873c5af1c6d43962cc84d70db5438610582250506060c06550db9142134450e50d9a08641660f5827ca08700a40a1827e9b63021c0448db0a03f07bc0df9017842a404607080a4a007235c2688ac68ccb0b8c72141c18cca07021e3c3c71bcd39fe2808e7e9fb7122454e4f7b891a215a7bcc40b0bc93d962e385dc9e33185c80b4f078fb232c42ee4f05836a3bda771ce8900513b860f582829b57004c6d54edb807e02aa74dc28505513a3e83880289ca30e4c7284c6387f60fcc6f24aff830a400a579c41f21391bd627184dd14e105c60b88ee3166505c60b881d503a231ba0b8cc6303b6323a0b5c0470092013457f406582e205ac579400980ca076c00440dd8c261bd432740398072037273ecf7909123f6a712c043088936e6287901e999716c42994bf7882e332a379c5bf1bc9115e1f5833884bf1adc379825f0bea115a5f1c60509aa1b6a032c02f00c92d2e5a5812702422f8a5a5cb4b15f103065fb812701812d2e0918b4a97ef2cbc0918af484d707340e4826b035908fe25281448013002411f4bbb9b722c340908bba80cb076c032406786ce2fda016c02d00cd) (q (ReplayFast.packedGroup 6 0x3bb274cc48d1d3145e62da80a1042945de2b8856312353a667d08e98a2eb001428483931b8a07d48ba91550606423a8bac005072614246e281f522e62c9418182ef208540f6180903c964b00143f181411c2a0e4c26d85a31a8e102459285a503e6163a8b9c0050fc6050c70a83930b4609ec798858f1a3a102404a800aa2e307d413e516f87f63682704c005027a38240818adea2db136c1c98e9f04f6131281ec00506161f8c0a1903ca2d717fc6d2c0051b4945a608191689e5313bc794911a93eb0b8c4fa5169800a38b470481eb22a9459e1318be4a2cb0bb435c5087800a040c8434a138386284a15fc0f3023502fe15f80be8253121c0944cc58822383a019c4e7006532e66408b7903a2328a603ccc51972329c12c8c06a2c7068415e51619c7e026215ac2b50c8d457e2d68e049783159c77745e18c861782589cb13178204946164bd783a22f5a8aecb37183e2c840e88c2aa2b7165c807509d894a0e6a691c0cf0bfa38525ffc1db16792b7e8aa8a5983ea0a0a4a7c41919f125364a6894f15be15cc52e494f8ada159c52c494d923e25342b2894e81a32ffc5bb80d119b52ffe5ff8d2316d92c9620184091649392617c84970c6e19043218e489dff159c0f14d458bf217ec24b8d449d1f23245cac4e9118519c60428efe86130c3418485b11de912e603d808117290ffe25c83f321390f6677884308753180c3028aa681270f641d483ff0ce2024a739c629085910c67398e8e885b10c42165159882a28228abc5ff22ab109c2128028a2a70b4c72e4d79864e35e40144de7851a0a1c39e4b098876346a1e5c3cb1bcd2bc605b80b308be13f20b6d07716fd01960328b0902da2bc28a8c12518a944f60928c268db307bc36c4d8f8c02363a68ccd191e69352e0438d4a800707641b1800299ff33d467f8f2e9dc744f468c404b8092012c5ef404f809e00ec771514f883e11ca8a6c419084e042a8a5c4472293406452951478b6614cc3d482ea82ef07bc0bb4b6587a62d941e649b5a28e2a142d089b4a28f167c2ce898c937326e44da859b15c145162cf859d130912ce1c984b28d6b1ad4155514382661cba8a0c5bf21d944fe01485171d713f7e305856b0c59364e1fa839a93f30aac6c987569217242c2b8857513f1242e7ef890aa27b425c77846bd851a1af2389c60b0e2544ee67e8e6ca273282c26a88a0a26f12345305135834e0df2878c8550b2e216284fca9d0b2e2a8281dcadb1f4a2b72817cde7041d40a651588d70326216227cc36f09f23bc2803c4df1abd3e862ce8fa0971718445c54d23869243c25bac5fd1a451d761ee875c902f194c5ba432f8b6a358a066c621065d00b6066802c8f97092440b42618c421f2a029c05304c137fe2d7909e998f16b4663416189b237fa06fc16101bd05e60ab81788de7168c37943c781c60f1a1e8c02107a12e961f98ba49e13165c7844f7787f640ba750c5971d413cee30d85589a47109480347dd8c261f72664c4db2051331e3288f76835315bc79d4185830a03d40ae81a8868f12f4691423d847a40ec1a7834706822d7a11ec23d198e0d6c1a98b66998f331c1b08b5a847b08f466451338bf20efa898c10501fe1002897c22f039944b630e84930c6d44ae2d78dd4a2533acc2fd8df284bb1adc12e4129821e04a26e5c3c31b953de6329824d0b563de2893c4e117ed35de1c08d7706fd3ea66598fa91b1906c60e181b0a24b17cc12e4e0f8c0a383a7d0c4d31f4111563028454a2470cb4310841708dd3bee3008efaa09b12248264cd98a023c6211ec23d19b141963108474a0c7165c2cf896e971714145c5505b8c0618145204af38c3a2bcc2ff4bcf8a1233545c3c2f50ef111f623e8a3f108e12145454b2780862c9a5c2cbcf170e2e127e9c5071fa540c623a80f31b8d40260e6822f04f93f0e0fa81b09f57132c81b4f9d97ca09f4141822f03060a827cbc50109dd3dee804804315051ad635a825c9ed31c2c78c4f5d9d3e17f43f14f37831213f2798cda50cfd3b5e0e881df192d118623080f89d4f194c71f4e8b9d16059c09e8c989d17137464c4ddb8ba6376a693c5971a4d370e2d88dc298cb0bd46654c4185120a1c4b44be1988231944934bcf81162e1c5e7820117c139d66e983329c27004c011810a9bef008c013904b1c220c32632ce7518820b7448c4c63820603f42004c61808636ca620cc411ce9035e10e81d101ad316e01f816698870b8c7ce4bab81ee3cc25d3c679213209f20cbce5d032d0ece2cc82df0aca0ecc7538e4296eb16bc2f74b439c0630a2598c0f502892b9601f8f5c82f303d40bc814481bf037c3e4c03f01490efe6e98336829316842ce89a08263164410a83f5077d033e2d38b748123145c74f4035806a033c0a4809102611ef660d851f186d1e8e701852e8e9f16a40f7821485ab0b541d0473789be40da380c59d0b2e29da34bc5970d2d1bc63788ca9191207445c046f198b62d0c0ef8c648d0b31840ec8b308b83168c3798db908ee3b5a2dec6530b5e37da2d2c5c30b8113be17187a289db064c15586c709ae18fa275c5ed08a904a631881290d0a1cda197c511065e155a22ac4d51c1d10c65a38431091a2a2a0fecf7b153d07ee0fe8bab174207ec5d34431968e2ae2216c85b0e9e211a1f1cf6f0a0a3f0a16dcb7916fa19245aa423da076) (ReplayFast.packedGroup 6 0xa4402943d18006102c31480cd093a1c941e883f3038a032c311872505b617fc13f910901f610a400a8327059244d21f9c00308160334311872505b6469a1e8c725019a000c203840b0a22144c31182db04fa036c13f91a717e2014c09f85af2212100427285d7007e085a16dc29d18e50a460a0829f04fd03360668002848301b41bd40cd8c4603348638241236503361968f110e4a3d8c06681c300520a442df854b0aa242b4392826304fa036c13f8bf119f216bc059808f008600fc1bd85d5042d0a4619686231e9609061348c66819b0cb478887250ab632142e385fd08023c04065840b012701ac021837a80ab00541e8402b8b6e188c89091a6803703e413f40038006015480c824109ce006c31187250126070c06683f70055090602a90190c52128400182910b6e090461884190186058426c8ff3054b38946c242918006188c392809303860a44015c02b0aad0a463928555051f042420e40cd8386188c392802b1cea155a049c7250ab20176289802b8a22361a001c00300aa188c2e28e750b6e116c1208d0109ce30c4145802b0aa2017425a827e80bb015400185c50c4639d422d85b70482139c6188d01051600ac2a881c30c1216fc2e3862909321094145890b0e4a3ed406d910904fe376c32085d10346471406584bf148e34dc61682a514ad00ae3118c8516ea397413780f90b061322001c62900aa126422d86230e4a000c2738a41038a070c06680b707da0fdc1f98ecf00ea177c2ab86cf049e17f428881f909ea198c145827d1b3a410c10591c500562c746238c4d173220ec48b805d0125033602a90f7000718a402a849908b6188c00186450c8611b42ed80cd01da315403a84e304c61222001c05508b6000c62a828f016e01d4314849908b6188c0818db304c60b6a147c05508b6000c62a86230e4a39d4631855681b7040c85e4003921618a402a849908b6188c29a855b0ab234943e385fd0a22130473a865718623b3c67586631946339c5bc8c5101b60a4414780029f6b38ec7f54d87821246b252bd0851d2a46f48be8a569863463c2b7c5750ade250a523c4db0016130404a91549483156c2ac83f721a9122618382da88b7122422d8571148e11fc520445b922a11fc48940cd8ab615642888e750cae032405b8fb480ab03342db8055082e361c31182411a02139c14591c31862154c22d84789863105c311872504de04540848196819b46fc02acd87019a139c00d8d87019a01543118f350c52128c1348c3080ab188c02a4f358bfa119c2ab4c31a3764192066cd87019a30c42a98629094609a42384c318b6e18a4680828b21be46dc84640cd9b0e30c40668c558c52128c0d191c518aa31441319198819b070c06691c0986303346c386291e6a144c2518d192382068c8e28c5518a219241328c30a38b2ca42b88575149947063929086a3730a7c358809888b7116c2a84c73853e032a633c5fd0a9a11e202ac0550ab50b6e63382db1cee31ca6c3c72508f646e48e084172386361c7bb84d9215a38940808400a387105c311854f08dd47068dc91bf819a1c9408481010802284c01451bda2fa166451b4d878aa6152c8328117215a361a8ddc54d0bfd46e62448933949a15c448b44898aea15bc244893288db191432185dc80ab139c2368054a36f17f42348c84a11b153c84651b589e63dda8d9c5c50656156a8d8c3eb1ce946be2688136a35b040401451ab8822115272ecb751cb92126243847f109146a626a84cd1195455e0818c631426455a8d3c27f01f209ba8d2c1c31909468e8aa8196a3431354469519f850e22ba5f1c28717c54676210866ea33703d40855165883a4592519c39118d122b65bd90bb2226364465b48ab946622ac45651998c9230c28cbc83904f946561428efa912f040c70d8139112d464e09e8e1722d2062c722517ba2f628fa8c8c2891f65463e52484e914892f9e05084e302cd2f1e5f28bc696ab2f9c5aa81211861463678d826ea31744ac2709160a31315ac52a46f78dee12ba8c3c59f1d294616383871b1f6d460e20b866ea303191410b4a3389a2135c51948ab899e22aa842c8af09ae28d2153cb4d054e2c827ecc0c11fb2306c0928bbc9fb303045874fa99fb2058277fd0851b011c4607080a88d4b06d4659823b0e221a9477f4adf83263ea2002c00515bd352e0028d4a9af300146bc4671800a19c21ecc00507b1455e0029156a2ab00148aa4431800a10c289fc005227d451e0029146a26300148984f31800a3cc23d1c0050f452d0e0028b429bef00146fb4bab800a2eaa200c005080119be002866e98c700146314197800a065a2d2c0050b4919660028658a1c3001487050d9800a4362821c0052085380e0028e029e2b001478a4d17800a345a3b3c0050ecd42f600290bca11300148444ba9800a2ea241cc005107141be002906e9c2300147084d85800a3612600c00518010bae00282ea8ce7001433943d1800a0f42731c0051cc539ae0028e6a8d6300143584deb800a37aa68ec0051a391b3600286cc9aa700146a94d1f800a347a065c005019500a60028028883b001420e4cf7800a33da78cc7151e31257e1438193055d13b614384ec912f36946fc487790ee225c144895ea2ff0e0c26449738b3e25ca8bec59d0b2e28ea8bdc4d5115d1f4e13287d28e7b064c39e4eed9f42))) (q (q (ReplayFast.packedGroup 6 0x2194142886290e722dc077860916ea3d9c6b388830e5e1cb431d871d19fa22142b5900f11c621ca442c96d110a0a14452496d850e0a244b64b7581de15a46328550916f22dc32980ef0ad210747138c6509ca42fc5cc892b82863f9a45bc0ef16ea194c2b487250aa216ac7bc8e2709ca2124884827d04c23c8c2028c2c91073f5445b856b1a6e220c49585a111e534de434859910e52dd632980ef0ad216b4203874b0e56176c12680c707ea16dc5b284db1a020a2c598827e936f03bc5ba48b7916e26dc4418a8684c3194c0d0826099ff009400a810a925318841968491116b105c818456f93a2134c4eb43858ca60fcc4248377833a0af2077c09901dd093e44884d713a103be12784cb0ad203bc7548cff0b5a101c17983b907ae35f41bd8d3b08320424051854f1efd03be127856901de3c747b340ef849e18a407789210ae222d2077c24f01de15a4203837708f618f489c83850add0dde2b489290ae20dda2b7c0031a6e15ba077c569049e03bc7548fe519ff3f142b88cf59f8e249245ac6df1a72135c45e46df89aa134c45a424fa0a6093a1c2ccf50e721b1c67f86df0709093e1278b66864f418c7c88a30849f0c9c12746ef891a22ea193c327051223b42b889a8864f0c9c0778fe51dd6183c4c386010e8e1a4c36d87510ca615a472e82bd0dde09fa193c56901de1c9408082b1021209f413f918317e204bc8d983270282354a077c0030ad203bc7a5c2471c26304e1588c1281df194c3928e131fce03d4085803f00763d1c7a581c7236603ba7a5c0b5052e458a077c1f70126032c76480ee9e8f03140fb8f009e6f11ec0278621065a3bc42ae4f01853209f2775c003223d3976392828b05320a5c32680931f11315604985de9243248426a8c5486ef0ddc723d1a1153935ae49584d710e524a61bb88fb9ad624c21bbc40705e60ee472383768073326c01c456f800623ec4ec45698ad215bc854487190e2135c4944e2b89ae23524dbc5a10b3226da703c28910e115a62b785689b0b133c56248838c02359c441872e9267138433e456fa0a615bc4994d798b6a36f25a9c34d16a515be829856e96cf000c3dcc62904f1005e00b87b916b60d545b349cf89ae13444e7496b851225aa6b5c4d510dd238e144828711c534de26a889086631714198855a9a4b264c266899e85df0bbc87441c99cf20722675ce890215328e2118a4098e745542604c679ede139c6b543779a760dda490c92109ae21aa62ac4d310d11b4e2d982168447142c36941c98392088c1084c518a0e0c140664c478f52361a37fc0110dfd2a2626884d714e9220e36d90e5208115865fb849109b22a2423944f989f2177a001c88300061584618c2f920a130b60fb82211dd5295e4b38289113d15862b0800311062dd46328c2d0b5614cc16c86091ace1cbc373843514ad30b652b80fb09a615ac53d4b998b561c9429990bf05d52dd60fe856b204a295a544c18b1ea5295e54f856b1261291e1fc909894831894864490b91aa064c42b48b7910a168445b48838ac215a485448498ca60a2c1588ff91a011bfe39285330a5a0c1470146d38a1a361a2f1c50b1dc5160e111826a8aeb102420180ca8ad315d42b489448ac3414c001455990922aca24cc285050e220a01ccdb700720e02001c0030932000c68945519a2612622a5c65307de175420584f18ce20af225ac4d714c5126621489428913105c23c447f9fba2b0a22dc4d3153910a62b58ad2883b07f42b58563151220220d4c1a922ee06a48c48918800709c40014415849a17921f9c6530e4a354c7b280ca84c3354c15e40fb89a6249202ec0b31c0d00ae2d185bf0bb5000e01580030e4a042408084010c460cac27a84170bfd000e311802b0e4a042408084010656000c083828b1d723e4c066860903d6284c2db8d010c9a1d4407d8261090e1fec42a881b09a24642001c02b0c46000c121872500ba00aa195c4190bfd000e311802b0006448c19581c3234d0cae01586230e4a017414785fe864f180407d8261082a13a425586fb0dfe1cc43a38cfb21e1098649b85711565093e437857111a503ee7cc8ac281b70bec01d8380819b107472d4093880a102c065404f809e24c42b88a9c809f3dc423f8e2a8057000c31186290056013c20285c5065646cc2b085570a220fcc24e84f104c6031c392827f01b62cc2027c62901f612740498003019a013a07dc003065a00ac31180fb0aae42b464c90f309f503ee0498263019a024c2a585df0056143c3928aff04fa1ac45f840cd8006024c0e2802b0e4a102c57f80ca812700ac0498dd70c463cdc13740938c461e440018725065a09842ad8c850b8e3ddc8da85130196102c049840102863f9c2d780cd0d62085a066c06d0136014e2f1837a8057000c3118629019a127401584050b8a0cac8d983f30aad00ae31480cd093a000c029802b009f0fcc0e186230e4a03ec885837f06ee1cec02740fb87e6070c0e286230e4a155c2ef832701f636e46fc9167049e09fc2448d7881f717fc131827f04fa03ec5f8842902821ac2015c629019a10b4015845a891301ac021838088b7014c0668629093a000c31185590bfa177c3c88725234e0a7c14e91b90da61ac41c08e6f1662050c021840087e715342a5837f1e8e0f4669e85de80a7000c311840708160f446dc87910b82) (ReplayFast.packedGroup 6 0x666180d3000108065db8cb719062dec601820122261fca253ccd32116407c5bd40ef81de0d143d5424d82121e8a078ced718ed019626b9190806b2c345808b7115de2d845bc824d00ca2c7425380f100690ebe1d79148890b09dc0d4866d07aa0ebc82043d5a292463c27a8cee875f4064242431b89be0f52126cb6115de0ebc5b940ef86ba0d146228c0f03322ed2017ceb501de194c71f84cb04e209dc650849f090600bc23685bf0fb239a40d481711ef6422c831402f8e4a09dc241849f1c2603bc65082710ca638fc26585a3049a364415887d30bb600ac73485a503521b3c0b48b7b115a320c6708ced194a330c48a877b12360c6c01747d39c263644241849f107e30340d488ad20c5006e3e9801a908316342c780891b4903be75a8e1301de3b2464680d103ed1fce47088eb100103be13b849f0906384c138865317fe32347f38c130fe603d415e8171021609ec01f8b9d11ca23d40778840991b194c2de8dff079238ea3f9c277093e120c13886530b56414c2998ae71c4e350428584cb21a21f7c1e186cf0fe6294c0778c6d98a62dec0908c0298bf334c666836316c120fe2eb9065107e422a609c24718252ffe6c88e5f05792d5e5ff8b57165e07546364bff991a2ffc62f4f85808633aa7bdc04319fe0c32431c0430619210647788f310c63e1447447f3908203bc3f94c0d8baa156c41fccff0cad1fce41f87f3102621041448f7a976330ec6068bb103322d8a844c3b7216541961e18306a0c7245448987c3123d410e1db8f50a083334c5bd908b06ae115c6765025858a1b3a80fc3570cae33b20d0cfe70086466a068c0b5018a068200bc01701a114fe581853e890b216c2428ab8a03b043c49d4f8589aa3ac61708f851d613fe608789f09a4f180c6934feb9c063ae26c2cd8514f53f1e26784d71191282650484d7099e21fa504c87909a2260a435c86d099a21aa44dc89b09a22822790c7090e3a390c7908d06917b46a454a84d111793ed626884cf11650f8646a84d115890b9643784d112790b063688fb705820f841724f9994060b8c5054f91906212345054f8997a60f32291caa109aa235a219c7090dce148c2f884329efb021c0418214940f135450348118a06204435d4f7b8b3642424fac2df13e93dde819893e9ee32a742668ac28f673a143d94f6b89a62612503c4cd113d278e4f18a069ecb07ac7b1c28322062cc2558c4191562030a3f7c287050a1fba79cc4d1109d23ae08788ea9e6f06f45c5431f8dca2ea418f4f359d2e16cc70e481185b22042791c287050a21ea70ec1032111384674b80fd228d1f3e70e87cf04452d0e08081091685311e74b85b3218a311a704c8d31e72289a09fc01d027d178e28385e2912f1c9444b4df78c423cd21d6c3ad1c1125361d69168835306a44a64b09803e37da509c2ef1c2112e62898a1285930b2458442ef8a160bba1d4c07d097104c630083a881af04c42c6402f805e035a3b3d01d0ecd310e30e8f7a8bcf167462143e38b720f8a0cdc4d7033513ae2f384ea8c33020c870425f8c32097a6fbc0131bed3afe2678ebe9d43407482140d58b52407a004c0d5001135762698ea096873a5c5a14c41a03a4362408d1791aba377a3f8c7f1051220424b2cc41114122764b282891139258e2d8852c92c3258c144889a91333c8c44c828912c13c8e142828710f125be791896f0512229a791c285050e221a78ec1211e493c4e021830e950704245414e7b9cf6107c3374c018e4a3002446c88d09aa1334447488d93aa13444464a07a2b2281a775ceeb119e133c45c4eeb89a2135c53b4ed391ae135c53e4e8d809e3bea72ec28f088922d6196862111693656435828911d1359e142882c9a73234c14489a89a6f3dac2ff4a0d942e43bc5064b9983ce3b4a07dc0fb12612d9e24891229247359c6ca872f046e1a3c7be821690932a7c26a88d48ad315a443484cf10d915a626b84d112450f5e45e90ef11890986306860f13c1013e027810701de21242b480ef1732102c202826116cd09066da84df05e60ee41eb8bd304812e660778b9910911cce0c18732973303bc2b4840508161c945b380b11072171c5cc43f38326379a027c0ef009e21221c2c27d22060a82027c04f01de15a42028b67016219e43e5404f81de15a40018629009e10142de8278809f03bc42480ef20a6013c2d7856900061c942058b67049202c41f9819d12da1d8c6d38f37070933de13f827d026a0f6c065496b865a25aa027c569009e102c42480ee809f03bc2b4804f080a21262de8b668aa33d8456a40a582822bfc262404f81de15a40018629009e029413c404f96ce154407785af0ad202c42de804f04c2171c4248b998a9609fa09fc27d04fe07a409f80ca814b1c948a380110b5e092405885bd080e0294109867907e620e409f827e92db2f94108455181de000c314855120a6098413c455192da1542130c72504c202c24b6c0ef0ad2000c314896d04f12dd623c89b795fe39124b6c32d0b5e0fcc4b5c62115fe440c0f58cf708f2061c45bc11904fd105620584148dbf11cc1b48478896b1b7c25a46ff801e1bfc07f8e0291473c4c562487388263a32077c09901dd116e22d8a78896b12d445e42618b9642640628260893312644b588a281df03bc2b48c3110e503be077855090e726dc439488391c6)) (q (ReplayFast.packedGroup 6 0x9fa18ec3f907e2164a166c7f709aa13343fc42b99a0e3fdc2bc42b7968a10c213ad0270985096645f8289132d091e14c827e80133ad400441999ba611d2071c0e3040103be1e08a3e805f2fb41d9400980123a4401740e3a04a0c32017c009005e0ac415c824901a7026413f815d1c7d00be0048cd5001200bc13b8107094500be004802f0ca616f41908098805f0024138802f0ca6034c806848e81a7343c15980d301de36bc0718dff0ca60024083827720421c9413882a31b02026408180fd1c7e3cc4379815d17ca06a40cc40ef8566034c01780091a1e09c40818d81191a11c47788e3501323a2c3da40d384e20fa406982cd066a3d246dc8589101d034e01782710012343c3298c8d1b0202642388e3f09ba2e92004c00904ee09c401780d3048e096415b82751a9216c425180ee84eb002415c80d304ea091a15bc3bd077509d68038f7a84b30f146e542478012092412380d300120ae413b8258848f00241588271116e00247f880d3048e0ac4138802f04ea0f3c13e827f17ca38f41668b6b07e2188418e914f074509d600480d3048e09d42eb4199a176066213ac3eb0012034c15c82b704e200bc32283b709be136c7098cff0baa2ffc6e78d2d1bca34646fb8484848f0ac415c8271005e09fc08c8471030a357a069c27501a6091c00482b915ce389c285843d21a109d6828824781a6091c2208306848f002412484a704ea005c0698009005e118c22c845d04e2091c765852f1c7a09dc2518161057210fc71f84848a5f0024392802f06621e446a9852f1c263d1a297c101021219ba13ac009005e0ae415880d30e4a09dc13e827f01ea128c20b843f021219bc71f81a9202a09d47388607149a294c4bb8c7b14a1129e00480d304ee175c21f84a281a7034c138802f0b5603be2968ef501dd123e6d7907d116e11c2069c00905620ae406983071b56110c323827d041a38fc80a40d3891e002413b8249094e06a41009085149a22bc4b9897701a6294a253c24904e20ac413e8be50e4a00bc310879108a23d2a247c009056209c401780ed1b5e09f413f822102321b34238445182020d7e084918284b3401c251420184b208041b2835906be2d7a1fed08b16063be429f43b38a1e0c2a1b0d1110ab90d4e321907e8643168c2f2430b8e2e4674014427591ca1dec2d0891084b3080412c835b06a62dda12ccb6306c2333a0fdc1fb06ca2ba20bdc8151332122c41040ef8bfa17e428585e31dfe40c2004c653001102ae012830c801302ac15980090b5a358c3f940ab857a002439285ad1c0a11b42f283ef081220e2004c72504ee00bc329800901a234c439480ab094610fc0848101082e19bc07740ab8ca6002406f827102f603441598277015640847098d3f038e2d5c12c86d3211e07dc135cb9d11d909665ab8be1197a2fbc64a824d84b22402055c653001234c439480d105660424080802f0e4a460c055844301df38fc83d40ab8cda1fca004c2770012128c21f810901de38ec05540ef84ee00242518109020210fc01784170d420af46cb8725056a19bc135824d035205c42ca84a3082e0af46ff8e3f0ef637fc15180ef0bbe291c00b40ef82e20ff42e680ef0fda2024406880b100a200426b808d076503be0b8844711da07ec13d8e6f08c603bc0a2cc3b08a22d8a077c17101de2db45c08b33169a0c845a04009857a365c13b8271005e0a8c0a290211c2634fc0e38b5704ea00fc05581f900122f842f18c2880132fbc5b08c95195e002461b427584ee40845ab8d3f1b2e00bc151827517c2178c297427597de2d8464a8caf186e09d4004cc75043204840044145821205140558ae50b7905160848101005e105c15e8d970e4a09dc138866f028a178c573426b845e09aa0a2c1a9057a105c6cb82a31bfe051422282b51c7e36ac18582c50b2a071c23881710ef61b3c83e80b503ee07ec47641458352191426c84431e0e17940b88d0f028a06642478a4d12e61dea247c48f1012201416f8bb0891f123c4a4419996f6300c6298bb7182a04840cc402f9d6a00ba1ead17101310d56286850b210d080662f820106aa0d5c5bd420196e60d74676404589c2138c1834035820e0c1a017c02f008a041c0178cd5006a194c6af8306808b00d401784e109c633541834035805e194c01a8e3f008900d601784e1093600bc66a802f04ee138423e84dd006a06a482083d4806b32343928271005e318c4078098805f3ad401782710202047401a86530e4a09dc25083af200e1f4c2538e3f1c4e191c71d8d871b6e0b1439d81c7040230b478086270f46156c7d485c509f908062e685d70ab606a410041c797fe03440e344a7805e110c01ac277075e09dc2508034890b1e8c7388e6f1e022cc201ac02f090a04243298e3f04e2040408e87250a6209dc3368445200e38ec20d80ab074219b4470841b0bf6422c2538e750cae031c1fb8d3118be253c1ae8034890b00bc39285310ca609dc32284df09b2128424288e1211620fc475841b0a9d23ae322865308da176c1238d0f0e45238627a84a1231e0f546688c811cee2de241fc657200a176a407c5bf0de62f1c6dc47f3857a05e413f47a39fce3d1c59845318f4614c23e9c653200e36ac2218e268f57203c80e89028f4716ac7d845318b5614c42858d868ef72444472891f10ce135c069c2891df5) (ReplayFast.packedGroup 6 0x7d470688ce8c17002408387570e5a33f4397871d135618a43c4900f05b22fdc31389ad101a28cc0fa8f62894f18a4083810907461d5c39787090256191432184cb09b22a042218439087e3d8c30584a71966464446a44a793561d5c3968cfd0e5e1c7480789590eae1cd438c8629037a336438985b7062626b46d2916b0b16129c313489384b21d5c39a87191f8a3bec4ad828911b6224c79b8ea711b9256e4ad89b11e6e3a9c4d94a81825618a432184cb09c213647b183a3088610fc3058a759a723bea305c109130e07d45a68da50ad7361c31383251e5a129e5d2847084b33a9c4c341fd8c1204ac39281fd14ea013c32985a30c8e132c09585710ad626c45408aa510ba16842468fd50512129c46d41fd8c1204ac53a87570e5e1c24095862904b21a2c57781fc84b3182412c8725094f026400486530b46034c1588b4484b31d5c397812b0c523d9c12c86ef0d16464483442599ece1d5c397870902562e745e384a70c163ef412c4bc79ece1d5c39786e7085e3e842f891451a1206d44c24b9d9ece2d2469c860a969329e42d089a8968b0a2c14c82971a02024c5fa4927973a249a388c08501121312054c711193602a42ef83211d992d0e2d18098967f3a1420c866d1fe63142520cba918e51f3e312811508463d4a2f1c5a11df510d62dc9028860b070c13742f1882e0bc452083051fd509960f580cc8313062406141a183ea41ba072c0e5042d035e0f780d681ab0354020874e8257068474b8b3320a6068474b8629167e2f1c3dc8bb502561f3c63284a31e9a18c439786e7168a0a2c14e829f04ca157c2ba84e7086a136c7aa8b43021510d675a8cff086a30a42f18337047a463a21acf8b05b210d45468930968b09fc8cd8b438606332a095d05303423a5c5e387b9176a16cc31489b7168604ac23d8b45228e2b9c00880f30bf2121413781e9053e024c5a480b71bc60ca42164b49974e1ac42ef4b4596864082095c1a10b6614cc0d08b431d2e2f1c3dc85b3167e0b640218d3f16921214085919b0bfa07a413f828b053e024c3ab855f0daa1cbc27385b70dce176c2ef8f670c86092c339843502562d147cf4b438b663a5c0848b43132e2fb60f58484978f00246ff8f7918ca1f22034cc4d184e01a458e4bb7a31a09fa5a4c043233642ac7c241a1947e0682599c35515cd1de60f8919683431de45a490511c262ccc0d04bb59cf24182599c0431666466c8554779976e04240808bb50ef121c6438900f1ad52ede39290bf132d2ed63928e0296932d248288e13194206825a4c629169209e25d8c48d1dd92e762ce859f11cd2de630487571b1e1cbc4938fb30b3a239a59fcca1009d249e47785a1124d2a9e6c78e9517fa15c455346858d0a077c0e98b3e96e316fc6dc86f317ca11dc2ad4b6b9eda00aa5a6ce3f087245aa5a4cc310011061e67a8fc5030e06d45044b4586523c42599c5091f0a423a58ac5a91b4a021c2424b0d8e763c4a581ccf91e3611ca553caa712912bee43a892d011a23d23aec0071676073c5a44203850a080c7e89032879f082c1e742c3a30a3bda006c2c3001a1d724a8c95115c12bbe659906894eb201c498848d14e9199e7af866695d33934659460b8c16363a377c6ef0ff52b8e0da83bc879709242d780091ef21b4c1e585328033159c28180191e312aae55587fa955b17f42c54aab890e230a535c59f0b4229aa553c937090e201a546cca5190642ec0e786e3196d2a1660f8bd502422cca435c86b09a213544974a75928624944988d131dd9299e26d915e81a3034415e495195c6159c4a841879f9a061c7e24a658802090a531c5750bbd292e0f78f628ef7190463490cf0ef5291e11b8f4e931f263c6bb4a3f99423cd404c4a3d88ae0ff251bc1ed090928ce080810910292036392880c873716342c785150735281e70d815b0e9d26de06a803f0e9d265e1788d86932b04248b28d8692f325e45a2499180520e6479848159d0a20524c0ca65099a134c53a45eb8bd60ef22a1c5010a851a7634e83cc90f721ec26a84d1132125e62fe90cc92e712a4679860f88262a32305c60b0c1e27b243dc87b099a21fa1dbc7250212361c2d383b692c3064c0a748eb83262202472c59d0c7d23862df850f20a922de83c8a1c87830f0446c452f829229ca1f8c3f10a5e25c244dcf63035e208241fce3d02c2425c2358e5890433f9c4028b30902b3694195480d82020424405c28f22d517862f083cc8a5f0fc429748098b5a101c3ccc2f30f31201606281f72205200652f8a3d070e292a3fbc13d136e0eb20c3cd8b1b09046608c8e45030e09fa0c2caff030a39123f9c4d31f591fc6240828723551fbe3f7812702462bea3f7cb15024a2f0a3e9c2e91b0d1ed62208f7a8d0338f4340858a8f4711ec6e683ae8ef73b1401447178946408466146cd827a13742128399098d19be0648f328b9b10847c74593955a16e455545878a7214dc648453f842a0594323425d8c2a193412e87528a6329347ed8ad68a5f0a1c44444a7894e16742cf89808a1725cc51b85a112f1121680b821085bb121416e8aa6894f26542d08a62891f281c44d42dd85ba0b84542448585be0b8453344639e46258221ec4c3099219148218f8d0b0d0fc6144828511510f060c98a2c877b180c79f43bb8fde1fc21dbc2ed146636f21d1c1191a56))))) (q (q (q (ReplayFast.packedGroup 6 0x10640678e150b6e419a1afce0704850b7e2a5824684cb393c89d870684b304ac12c8a7904c304ac12c82df06be3f1432f825902560d7c7e282df04ca09843148aa686bf0014095825905be099431e84990e4a26dc30487b9009e18b4397872d0dce1c7467e84b5050e231446e83d7026e403c080810911960d7c46d44b5809e1824316872d19fa1cbc38e86e70f721c9450b8a31141a04dc80781010212287c517835fa29a065a16fc2650b3216842f5800504b204ac31c8a270006165431d860905be2ff47048dfb12460a2c6fa88dc85bf0964305426584ca0b7c2f784b5025609647e2804f02023bec143872511ba1d5c1af872f0e5a38c446d44b584b204ac25a85ef05be013c1328efb050e234a2f7c2df009e099412c812b0c76165431c8599130e23743ab872f0e72217c34786c70326257c523815485bf0964002812b05be17ac3b18eb91f8a17bc377476384b204ac25a85eb000a26dc377c00309323bea2f7c10902022c5216fc9b704b204ac5a44265800a04ac513825984b21bbc0028a03050e22ca12cc0050bd61bbc12c82df0bde040408487630f421c94143863d0c76000c3ab872f0e5a1c7467e88d7201e099409b88c90f122352132c265118d1e863928287050a18f431d83bb12de21f467d81370e5e1cb443f871d19fa1064807819711091d8e37782df050e0a144db88808bdf1bbc3fa82df800a17ac00186ef04b217bc51582df12ca1c9408481010c7a18ec3ab872f0e5a1c7467e900f0ec604dc5148a1d0f1310640cb476384ca28622f7c7250dde17ac16f81090202096431e8003000a17bc4db83bb113a434c09b872f14ae1c2420c8197110a32cc4b442df84b21bbc2f58629000600143d0882d136e18c43f6872f0e123e6472142598dde17ac0018763050e1ffc20b81010212203c3928197176a0b7c46b825905b2286a12cc4910c4a096216fc0050bd6000c37787630ffe1c940808109082e065c312863b0256068c541880d05be1e244858c3a901b1bbc8cf87628fff1bbc3b187f5850e17ac00180050f4226dc3ff87f511751ffe4608e990ffd1d8e2f58625000600143b1880d09220404407872506be2ed45158a1b05b209663368bb71b2e0962407c1090202105c312872522d520362f58003000a3e44318872f1f42282a3fac2e3029617b435d47ed941e3a6441b47a187763a6423147638bd6189400180050ec6105c08081090f4228ac50d82df13ed1e8600287a122d51d8e00285eb0dde18f431d800313ea3f2c7ac8a0a8e27450c31846ef8fea1bbc38987630bd6000c3ab8efb0e5e1cb43d98ed30e3a33f48078101021229ec3f682658b5e100413284848feb001437787130bd6000c3ab8efb0e723f2467a86c7136e22cc4c28f7510851fb600187570e5a33f4397871d0e1218243f684d10fea188c200832b1dd62a4450447f590e21fd44c5900f13111fd67828cb3150d1fb630488b910d231ec43c47138dde165c3898a7c8ec717ac0018f671df61d8c377859714f91d8e7b385eb00063bec389c9b722891bde6fa8d6f037d1bbe37b85eb0b3a000c37787b31f8e18243ab84190e5e1c743898ed30d76040408483ab032e3dbc71547138bd6000c37787570e5e1c2437b8fc70832135c67a87b3136e04240808881032e32cc71546f78b3a17ac0018f671df51bbe2f5859d0cbf000c77d46198a1e396a2f7c865136e238a23bc4a508ed17ae00287b88bcf06d42b545e3811a2e322b5c08d174115866d891748a53159c66c44b78a2e3f0a253c4d9156110e60128ca28363144c0d843e39a8a392212cc4170ac1071e3929192830f12048d5414d89a21bda0a5c4d30bcd04a630883e281bf038430c406584f63a0a002c00501be04a403240df800a02c46ff85b70daa0a2c06f87628253013c3298dff02ca38fa032c9b7009d00ce4a680331c2d00ae2f58d8e800b09c40c380050e4a013c287880f0a1e194c379802b16e243e471f8093096e091a002c1870012001408389290202047476d81c70eae1cbc0a58065124a210c4e88a69116606d40878129232205345c1406580ca1fec4618891021e21bc0da8bd48297040400481071db624a408e8959130a451440d899b1102043c09484d71df6052c5c841c7825626a47e28a791a72178a028c6530b4617bc5b84005830e0014389812b04b215ac25340058e4a061c38987ed000a1d5c39787ed0c1231ec2b581b500123d9c70991910dde230432985bf038e00ac76f8c82800b18242cf81b51a1217c43ab872f0e1214a463d82e30872197c824905d01fa0144081813d000a45aa32fc7f50c12167c68485f10cbd1fd6246884288733d9c21c47ed932618a483486091dda2612389c713030e15ae2b580988e27182c0958a7908b6168477d828911a5182e09589a88ad7194c2d18edd16e1129e3ab872f0c1224845bc91911b2a1fb45d8886884b304ac49388e704b223a221cc6e723221fd421742598eae1cbc0fec2e309a610ca0c3c12b0c5207f40c38725009e06a432985a31baa040432385ef1ec60e8c0848443087210fc0fa8da50ad645aa121c8ef0ac623c20c3c1fd0256061c0838cf516f223b4144886e830f07f4304812b0c521d5c397870900121c940808107094e0964449860b18f632cc29481b505b234245fb84ff0be2189c121832b1cba061c7b188a32322) (q (ReplayFast.packedGroup 6 0x20400646ff83d607d404c421383d2084a2e7c14313210f2e32380091c220f2a2a1c0930b79121e37f8cd4883b10746fa8233112d001e0038b56845f08bc13182b10709020e68e80831d150b0e25284f4857f169c5b2419f833e032a132c0290e761dea118c00b1a65035e00487b881ab16cc284874903de423c06b8e9f01a905b652286130352121c2db816d14ba18b44fa872f0e3a20f20b6ca450c2606a4526816d123e247431685971eb505b624385b7148a184c0d4850102da08c4684859714a108c652f82c304c905b62438ecd10e239a42db8a450c2606a403a82bf0a86297c2cb87550b9e05b411883fb1d791d560e88b8b0e2b1c5438c871d0eaa403a2a1c62d14221cd483b871903a2150a2e7c87102e2173c2ea85d30e560fec15f816c890f06a42438a4522961284678483d851629548718a5a890f29140d48813115a20f475a8487123612845da90ba915b16e452842658b72165c13248ab976a469a43bc273002d1126224845318050c162fd830490cf16647b74829912202344ac4823801209e2409ca5d0b72297a073c0e7011d200e4858a288fdf0a147df475d8c52000c3fa82788e6f1c940cb45c18b82188c5b8472981260dea355c40511e11a1609181251641142e8a28b48818303041a1835d163113f62848b86890b06d448141d58ace14042a241a7823a047c00880b3034d001e242800703aa073c3ae844d15ed0756596844d15e9001e00381db03aa327224dc827051a20c2242ca0f089a2f445eb8af887fb1fbc5aa43bf8d56404c2ad4203840246c41fe40358476080a00bc725001209e400b861b006a126c080810914c903066198351162d00d600482791b52005e39280c1020e3ad400b800904f2121431980c10ca20424080843f086e2d342ff87371c76343c44d80352162058201acec51ea1005e0048279090a18cc01a88230f6a0efc00b4485890a002406082790ca2208c39b8d0f09fa110c6d58e3b1c7e42c47d4882089fb121422b83fd0069121601a847d8402350436740c1806a002413c8823018240fc75a83070936204a0b2cecf0e51030601a88231d6a3dec67f83370181034e75a83fc8183126c1fe40458b5e286201ac0c1001209e432880351c76208c3ef8eb501a640fc02284dd02ca11f424d84f5231e28cc65c891281a73ad406080091046384c48b849b08fa068c0e588ab1159030600482790ca200d471d84431046002413c8651006a38ec26c918f09ea13840d18d790b5e3ad4084848517ca20a45948685190e2dfc0e88ca6806b0304411800904f2034c81f803481a703040218823001209e47bd810108861cdc6d5850b0396034c48c8867100623e448289110c060a3427640d3801221dc0398171046e360c85284fd1482463c87d40c1801209e4060882301a6041c24d40d392ee002424d87370a16421451e89f7149a22bc5278adf1075030606081071d6a002413c903f104619443ef891308fa291c5ab8d831cca034a489c913100623e448a8be1021e12045f74a4797ca4022060c823001209e43ef8eb512ee030470981cb08fa45ec52389190b3e28f2523c1a3217622ae59b8e090ace293a060c7370cda142c45584f5231e068c51e80c1105128f648c886711f2241459486031bcd28ce5f28cb1041d02ae00880aa945f09f41128384943724040878936943301b40728074902728f410040c19c12204c0da80c0905330e460e8b1f1cee315a411d0511432002413c86510b5638ca409c8131046388c4144a198882126a50bc0b51b7d283e3ae8c6a941b22bc0c989f6941300446d949f580061b520d8c1eb036126de6f58216936339e484d827c9313141470049659aae13da4adc80d227d0bc63368b3f05e114ae8998d410a55249e0c988c2924715d482f492187063cc2478c5a30b4a176a477c931099a24f2474c99309aa2202473c5b90c760994161ce550585238e76283a091bb12841d78cee872b2b0432742d7872a0ba416b418981f2062413a46778c2613a42668676918b041483748c19ed6264a13ac4d904e91a7673884848637137c34e831a91733f1c45c4275883209d245ccfb514e10e361c682da913b40b450548938bae0f4a43ec421005121e68a986f290e3031406385ca90d3134c505485f8fea1ee2416c5a707220b9c886480d8b4e0bb41c8910c8fff145c730409d89c6027478547a1872200a2067c7a10bfa033a3fac243000b3a4400247ed8b3a29f23d0c3931b39033e2718393019e394409e80a522dd1d9e89b88428ac745c485e453d8b3e2b8a24cccbf0a7a324a121c2430f71037e0f781bf0e9e09f433780de883b07bc1c2435fa07a2c92121c499009e096400485710ac61c9428d865314ce1d9c8a090071f16182420e824306be461a3b3c653049216f405884030812170c41c81ef0ecd1e2604f82168ec7136c749865e89331264377c5ef04b11a3e31788588bdf002425ac4070b79126624c825914ce20847f28e128933002412c84070bde12d412c85a70ca636f400491410eae1a3c14486ef0932264a377c75704b2299c25a8653001245043478289133d1a3e3978709110221bc65988d48cbf0e4c88b8df50bfa45ca305c99f09a2220225ac7570e5e09648af80090996101c7d984b50bdf3bf42db90dd0da912d612c8a6722be137c4c9899f09331824317881a87af) (ReplayFast.packedGroup 6 0x1c7415789930b5e10040948523153a180c3288a0b00664474550909f0a061b6c14388bb1ac21ebc5308a93070e15fc2bc81e70b6e28bc2ee4129953e148c54e82af0252264a291c4010ca20abc4c985af13ae3bd48508f0708020abc4c985af0ca238cc8288a0b12623cd442386cb1176068c0c98b37185513e6139840188022a74551838d90be05de157899302ee09c45058aa300061efc019812b153a427c3ab8efb050e22ec0948103006a03f454f8197152606c45d58137151505de5518271141613e415789930b52000c3df803303de37d414587571df627d439c85b70d8e05dc2c782a9153a08dc2ce86d914c2026c1c644f9855e264c14388bb112e37d422dc5b7051627d2157c2af1416116c54e84f91546143613887f489f30abc13b8a0a88b70abc5058277080304ac55142af855e0a8c20087b91545100620085ab1262194415789d7054607e430a836b0b6e3dcc2ee844d9b0642940768673145d1006498823b055e275c1428033153a180c2cf8fc0855f09cc22684011542167c54e85090b4229845c38aa300060a1466a875711761ce4363906d055e064c423444d9546000c14280331df5100614280330aee166c1398e8d154504a60948930837f44f458841299416146c29a812915463f7c397872d0e721c7467e86c7037e281c37b8287117506fe550909f201d04a65058a9f0ace16bc328827313ae42840df863b050e22ec6b087af140e29845498aa1070e04a20dfc273153e282c4eb86170c0600cc14684011f821d3411b85b9037d100628d80df213d06fe0df8aa086d70a1411d8303851a3b9217ec40106d62b9c286905320a20c0c17e817120ea09a427c42fd86d6411c095905315b62b9c2fe8ca10606160c17e80bb017a1fac2e585b90de10bf68298ae70bfa160c200904702562b6c1818ca120a20bf41b585f91c060454137844d21321bc42dc8adc889b411c1818ca120a2414c57385fd0b0610042fc811504de0a2c0958adb0c2230c4019836b05b20ca478890cb09ce0fec23d864f0de21d44781859288030dac573850d20a6328418181cb02e210041248c128803411c13c436b8256411c4a441db86d610045c081db191110060f081dd16690dae65d8b4f03be31c2181d05115ce0dac17e83731de20c0c0798e02860716ac00e85330a5a0bf401e80af1c050aee3e78c8b018a43fa0e0c3fb213106362528d1481f7010c085402d869e11340e0802c819f058c6ed404d810a056c0ff82db1d861f2201ac1c71c2e253414584e70abd00ce026803303f2026401a80cf04aa00cc0fc804d099615ec07d8f7110be40dc63740fb809a2f3c01a40cf819e013401a803303f215ec33a40cf819e013401a803303f215ea067c27311de03ec63787570e721b1c39786a7019e227401a803303f2013431c863d047640cc145809904fa2f3c0f38d0b1ee103ee001827318dd00d6067840101f600d4655803304764124026818d0ade000c3ab87390d8e386474d418d806a32ac06782550f7100d601980fb099600d40da8e3908b500d601980cf080203ec824804d0c72148c01a81e71c59033e15d80cf03190aee748804c831b063413b803303f201342bd8caa831b41242d68653009a34448244033806609c40c68033009a16c479a830318de1fd47b8418d809a06342d8813d17ce00cc026818d0b6216d415d8d10831b00cc46084cb21ce32ac067c2710fea04ac22d4033809a0c0c2d880cf031a32ac0199048831b0c0c2d8818d0dfe217c2b846ff8b620134325c72501fa040c325831f0dfe45e2325c40308120b6c67b418d809a3cd40678a2715ae013479a8f710c7a04f470b8be7051606344fc40cf809a033c79a8ad7009a033c6558c6f0e4a132c3258e3b1292159c56d86230142430c8ab464b819e15c663781c70099033e001804d019e3cd442f8f70819f013406785711e6a116a2b8c0cf0ae203ea067c04f019e01322d8c04d1a4a15ec460455f8006157a2bdc0cf0131148e70c804c880321a4501430389961944873804d1ac22302026c04d0802391c12183031b11100620084cb1ece16c47024401809a0c0c3dc8d8886073eac7b3404d9ece132c81b8d890c12000c3ab872d19fa0c0c273864f05161cbc353804d11d216b431c863d04fa079c2008e471c0a23ec82b913888030c0c7c58f67099640dc6c4860900061d5c3968cfd09ce193c145827f0976158482285231f4a2122181cf8b1ece132c81b8d890c120c0c2918f55009a23a47b384cb206e36243ba88fb18f6284c72343039f163d9c26580418b5a0e4c70a8d230bfa1094323867f22da17441e983cd03ea0104750404d9f163d9c3ba865f009a391c2918f67099640dc6c480030b5a182435d82d908020c0c04f82170a0b175c82f4401809a391c7c58f67099640dc6c480030eae1cb467e87350e321cbc38e85030c7206c44248b8b0b7214140dd8b990af50c0e7b38f8b0eea132c81b8d8900061d5c3968cfd0e5e1c7430491550a0a212418185110802192c273864f05163a82325cf8b09963d52282c4cb0c72319c32543039f161dd43a4404d9f163d9c26590371b12000c3ba87570e5a33f42828523009a212439385070f520c0c3a4d1551cb514166e185091d3e07b463f830322a901367b384cb206e362400187570e5e1c7431c85050b72395c4fa400d809a))) (q (q (ReplayFast.packedGroup 6 0x4a2060c0c101490ae62678872853318541b5429188360b5a0c8c4d3032109962668dc884c3144c8d242578b9219a2122c7b30065068604381a0817702ec3bc419988420662120c28712c108c62d685e0845f1e8c810417b867a05ea114c5971021084e3908d2883e7000c3ab41f193da0a3451441bb8b323a1a0d5c5671966393479b41898b56121a0b0c2450425044608383b681f70b6c68b40e38ca2168c2df9107220a1772070c4931f0502966228c3b068a2c8204fcff91571026e04f895c801f125c007885a81170e94130400f801e026c42a875d08f612444258111014a003c04d885501c2137c40483b901160e4c427915f10621cb467e872f0d4e201c104900b103616dc6fc40e188f6003c04d88551086167428688310eb6041c3fd40a5801e145c28a876b1b0d003e05288551d52215c00785f909fe1244425860d08f6013c315872d19fa1cd438c88590b722e2c7d280e10daa1504227882704ae3caa070c5b917163e9436a81bb1e4a0a2c0c4826e814b1244425860d08f6013c315872f0e1221647218ef70a42041c3fd825909be16b42038f210b6e43b43298831050e42440058f388147041c12c409b85f2423a048c5291c9a3bba016ccc117d22d645d68cbf005a330a047c83905b61ee203bc5b91e6e1e14797406f83261a1a02ecf6d0bb501060208365069e32fa020cb5316b100fe14c82bc80170174020800b011e35942bd84db1d260a44037803f0022284a01fc6530346194401f803b20be248c20385d91f9e08a4251902102e22ca461b8c1b18a639dc58e406f811e359426d8e930af6002c634839305de0e3c0148e130083002c0478d650af6136c74986530b5a106459282ef00ba0424148819706360e2c1c78ba71b0e01042ba89230d32177a02ecd650ca2194c13c400b811e359426d8e930ca61944005841905fe0bb418082f306be0bbc02e819704f1017626d8d651d26002c176841905fe0bcc1af86530ca220fc02e816107160ed45d385df00ee09e4037816d09421b3a037cb271d49017600582f305fe359432884db1d260c04176808f08320d7c17780290ca6028c57f81ab0aea07c47e78278808307c47e7400b808609040478d650af6136c74986510b5a01bc1c986f3012201040fa80a503e639e48aa857522e61f8c15f800b1d42050c02e8d7d01c20b9c1658265215a05c457880e3123e090c48c406f8482359404786530136009c186840700de17f428980fb0357023c2bd84db0b5a2d942608ecd046101be120809b004e0c34203806f06260b64047857b0b5a136c0d591a5045e002c84a8b64845f023c6b2865301f7028c07d41ab9aca194409883130066023c2bd86530f720fc44dc873f0e3606ac1c182f515b608bc4a8853705710bd67ce87b90ab616dc2e3838503ce15f456e41ab880e023c6b2857b0ca616b426d800b16ca038405a80b70bbe0e145d381ab209e157402e8dfc8137023c177824109b63a4c0148ba914820b2c26d8d65014a023c177857b0ca619442d6809b16ca30b405a805d215a0e1204dc4e7026242c473d90ad0f720fc44dc809a85df008c4954241811e136c749856105ea2c244958a12845f04c44dc873f1cfe33f438d900f15c1028e1c9838b071e0d1c117824080df3594047857b09b6194c2d682ef1afa01bc1e980fb045e028a177c0430b5a023c6b286510ca603ec051841f09b63a4c1178de9028600cc16c857b1cf6100c01382ef08d60b9c165873b136210c409881a908be31f464f8ce116da074429890831106090c2cf8e7f15b5100e2d6808f1aca194c07d80a3083e136c749822f1bd2050c014903509b6359474985ad011e194c07d80a3083e08bc6f481431cf63b0c2bd8ba704622d94203832f94260c32118c5ad08123dfc118422f883e13cc1c9838f068e39bc3128e44814715ec02e8043014608bc1c9838b071e0d1c120cdd704fd08be26d80a52162002a020c4db008103ee26d8f55011e15ec07d40f9996a327c5fd8c45197e1e045b6409581f211846ee40918b5a136c1c989791eba02446e2858f0b9e05042fe85c30b4a15d42608095046107a607090b8813f12144f9409b80661cfc67e903a811f0cbc0f484bd09b63a4c052808f0d62368a047c1e9097a136c749852d013e130c0a180a1045e12ec04d87630ca640dc2d68403199237841fb8505142628bc0cb808f2336090422086cf02d9141611783fb0806177a0f4c4bd09b63a4c296822f014a026c0f4820b1a96298a261cde91dc2455225ec5ad09b6191c1c5822f011212f4358818b221112f625e838f011216b410b8bcd013e07ac01444bd845e0e3c1c584bd011216b401180111d422bfc1418e630d62026c10b422f89b61c44117894d098508be26d8f550e22131426085fd084a14b404f8c41005209ec282822f17f1141626d84c509821094388852d013e16b428286468a5b136c05285ad0016224c1098574898716b41c5838f065e130c0a086b10f121416620827b1799130e26d838f1eaa16b414184c3018607ac2fd85fd0052027c10b8f850a09148e06380b7019202f434f8d1e850307a414b828089f3013c35d4401a14a360c33942af9ba611ba094c4f9080209dc15789930b5e10040948da90ca2275c50588470a461afc3a88f2f0b6e176c2ee80ed046e257c45d8d611f3a156c76f8dae8a47) (ReplayFast.packedGroup 6 0x20403d807f020607fc147916b052e2e8c0fa8bab048d0a5e081813922d636940838ec5210e158c68d81f50cde0bbc579428f8c3a091e3c9879b0f0e1f143e684e91c45088e08c81e90f3e057c04c807900fa020403d827f216e0a0c722866f191635340fa80fd0206421c3598da504461734147824718162e4c19480a6851f206c3b08f251c461d7a123c07d0c662eea111c07900fa02048b58ec508422ee45858c0b1e3a30420f4c15f013209cc3fb415fa07e057c0f4828f075107a60f4815f0446091c16a83a105a63eec337827f051f0574873424787ea225a111c74f073d07a626e90e682bf057c05086510b5e44ac3d78f350f6207a42cc859d1c361f9a0f4c7d5006601f4040807b0f9a04a435782e30db9057e0af90e6838309dc3f241ad835a09cc56d41ad835a04ac0f441ad844609640958609038206b455d885d00e22a94317800b159506b611181ad0016292a0d6c12b038218240d68abf10c201c4554862f00162b420d6c12b044606b42cb828f00e2384c67f8519215a091c3fe88bf1c962332147c12b0382088c0d688c70016091a111c64b02562b4c00181f30e5e04ac0e0822300e229ec0fe8128844721345368e99020e2a3a0f4c9ab00562b4a0e0c1f304e2070401a8ac5020e00cc09b41c1838207cc00581e911b646bc56541e9888e070400581f30e5a33f40d68629044637d413381e88447088c2cb88d5048f0a1c1f08e8c84472b448d788de838307cc00182710381083e0f785cf1c35070612c8107006a260409b87c3152d06b61388a28805714340d6802b0382090c0f9872f041e022c1118aab1166091c88c800b05ca2ebc801424790ca2ebc453422383f2022c459800b1ec607d4088420f8382090c0d681f91d7209643928109020236940f6c00b113507a64518395051622aa0e0c107035b143401581ad050a228428681c1035a0a144158e0b0e5e1b9c01981f90252285488d8137140615ec50e41ad835a217a0e0c85f04e2217c0d682851f22217c0d682851212070442f81ad000618c43978709050a00ac0fc8cb3114202644708a288383217c00180330b3e18a40e091951ff9070642f80030c6206b414289f70e5e00cc2cf8ead025106b600180330b3e3bea015c1470486167c01581b50512000c77d814704b2002c172402b828e090c00182890b3e00ac019827104b21d5c39787390e121b1c77b852509fe06b40cc90db07ae28aa0d6c03300060b941eb894683330bd46c640e581d61d043388247034503461478cff1a3502fe14b80d080b7016c02c8916812b1c9408380bf05f60ba46da8d87012a16a451b4095820e12446da8071082e02543e480b31b02066407282790c3a3d4a072c07112523b340728efc833301c405f82fb05d2310440b8d4c812b01c408380bf05f60ba46da8f65094e31040f58141041e0ac404a40e5820e02fc2488071082e0d9c1e381011b8e18746ff8278817f02fc30e8df2817f01c413c824917ee19147be91271b6a190c0388929092219b410b8c3507920de419280e5017e361a072c21703d21f2205fc0270b52145c0f680e4814b3b8401440959a9a39948174071820e01c42488625082e02542228e2505d20074600880f1b6a088c31284171d7216bc1b4409580e21244111880f0c4a105c32284d908863df475c8f6508a2146400a82d103320abc6048d331e2d01c62d781091efa189420b80bf00e206b46c34071817e3df46c38071012a189475c80bf0836105c2898e711dc638f46e78215042210fc1e68107202101c604a862504de0a2c75c80bf00e2106c7be822304e6203c20b8475091211ec21f84e7056a361c2898e71042a07047fa80a4817f3ae404a80710836088c139880f0c4a14441688199091211ec21f84e7087209bc14582b50382041c052c41f034606a462c8c1f187630ac0528c4522ba02fa21cceb90a22009c0e4441b9efa189420b844108ea443c1629097082e3ae40cb9131003902567be8625082e045404a80430e7600a473886ad04f902560838f7d022a189420b82690d5a2edc13f827d09b219b404a8e711d8a361a111ceb90b663df411143698a32004c34e432981121e82072c58d1b261642038c67b01ca01c215dc7251b0d007620481150c4a0da400e801100460ca421187030dbe03d40128d8705fa36646aa87e305750da63128423022a102436f80f5004a004400e802309220da41b782fd1b3209fc14f8f1504c6106a20fc66307830f0442d441b81ea09fc00e841b0fc6386c6458d331ff63a8c478441b9aa2156c0058c9888130094204810110c50d96636868506c910262118409208a10e2204c2730d41100e82c809887a7098418543b78a02159c29e432986521ddc43e8474871f20e413f438b8de232c40ed4293839a0324149436b97ca32c41084365960a049c5e4419189de17c40c8435f883e33e2032c21700ca083a1a3c5511ec21fb218dc10700650c36249849710ed06fe0df8bbe824b30dc58b81251789077659191511795001e003884a83af0c3440d41cf83ae073c61081dd1855073e0e981cf185d075e60c8c1703ae307a189c2731be6124c00b430d91d625a2180cad50ace2b6217ac2850b3e1a9c87a90d685df04e46d285a704fa1ccc2c642ed84e6038a0fec59d03f90b9e3fc8287105d0b5e2cb8e8c857f128c67742bd8916)) (q (ReplayFast.packedGroup 6 0x1cec8298c611fae361c2da8f7c800300043118015020e040c39d8308802b1c94021800120a63dec080843b032d00060008441000209cc251400184e601cc00886cf00021c9413380151612007c2418c610256328457383b50bfa0d540218dd1233637a4020401f80860f6200ac01f17ba005200fc1070e4a17f416580430202361c8b58e711c060b2c1e38fd7078a08540f6401586560b242ff4001802201cc367827304aa2ed413787710bf2000403c807302d600542418725003e421c1638ae70352329485d8cc319c22dec6018c8319d20874403805f02e60f7c1ee8d7a803f3dec4b18d3e802b041c39280730012265c4ca81a904b2216c0d183648003007c01380b3020e2b9c2218073001206a40d185d700010046008801480432d2c5894011809a004428b807503ea0c72008c04d0e4a0b1401080111a5e02ac3409071019a06dc12b8dac8157142408080aa809b0b1402680b9004203d47f340b980ea0fe439282c509720cdc059883f1d7206bc0838f628167008c009832f209501d600982c5066a0ccc7f98417061101361628c79009a02dc19a8333036201c401080f71fa62822026c2c5009a031c14f8f43027e07ac010404d80ea0a0c13e82c50e4a010c07a85af005206c410a804d066d01d6162872503d600846c390871ef610242d790530a5500863928043005100560598027004a00841678015032e0b442188339016e01d422b8dd30c3e128410040b381721c9413980b3016e0cd41998451094502ce07580090e4a0b6c1fc80b9016609cc25084a300e2428a075cc7901d61f1c10180eb04e61282075cc790172119422c826f022e0cd40648d7e817302cc75a820081670fac32b8dcf016603ac08a81170172071486f84690a9e08d420680c507b609fc0058b30822f1194888854d21bd02e605983eb01721c9406540b98cae373c07581150172045c86f81c30a9a154c2aa830b08ce43f413980090206068c236822f03f504563928009016604547b684011f9d045600480eb07d6373c87e865704e601c408a8eb720e244442338469060a00a486f90b5038a040c072902103f7420400183c1186e0d7458e41159b9e195c1f5854d21be045c35840eb87d602cc39282da816702bc6e7865704e631e407580230022108c08a83b30a9e108c07680b3016a02bc08080f50aea11b47a484a31b3e3d4a075c1fb015e373c32b80eb0052460c0d88e13041312dc04c40eb81d602cc05a80af1b9e195c139800902061144393857504b2128c1e0902105ba30da0fdc0b3015e373c32b8c79038615342a9855504c60c2c85691111bee040c581827e82f707ec0bd42058b2e16e404841c1909e064c50e415f880642f20a6ccc513b9049e79e839c81bb17d406e412395a6250c0de89ea8223137433e410d850a0eda06ac289076d020638a8f3680ff07740918127160d01f615981a280f7463c27a8cef19ce013c4004041a18213d466f400186ca000407c883b00820d3c1538ef280f3035403c872f03e603540af82a30f7101e603c815f0546035431481f304f101e60a6815f05460354314807b00f209e408382590222002c0fa8f9280f305340f7807b02be0a8c06a862900f237d470d8109220609e4503810104ce253c8b5407b81aa01ec0e080d50c520e3403dc07f00f6020403e86f90d5e053406a810d04b238bc3d6410d829a04340f78a071ec504360a680790cbd01ee08686a702be01ec10282470f1a08243bf4247840a1be4353815f00fa020403d86af048e08243be800b0f05091e040807d0df21abc3c5800b0f1d081637c807d01021f043db86af00161f4203fc0d502be180403f820509a6091c0958795050a4402123c08100fa1be410286af074a053406a812b04b238bc3e8420581aa070609587c080ff0e943968cfd0d921a9c0af80d500f601fc2ce81c1040a090c3cb8f2f0b6e091c3c68285040e06d43bf4247829a057c15185a903de37d47178296840b035400186c90382167437c814d00f208141238efb09ae1db4366813d050607d48434247829a057c14282870f1a38bc3b6420581aa1674398814d02be18043dd865b050a0a1c3c68a07051d053610280d502be0a8c3dc814d0fc108163f080d502be0a8c3dc82050e3e1cc40f94205840a1f6c82987d4840b020403f858082bf1e7c086815e8383020403d859d1c51057e06a82710fea1f520a8c6231d12454c014414d83e637bc6f8410d8256035612380d50f261e1c0af828700fa01ec03f823b029a0434102863902a21a4c3628d8c829b0abc0af410d8d521b0c6c640d581aa1f940e0807d0102057c3cf87cd09a2053409482b10d221a3435b8d5b096212b42578d350f8a139c2f685f50c3a124c03884730f36043471042b181aa057c3e684d103821e7c143807d00f60abc0a8414d8f9a07043cf828700fa020403d8413029a0abe0c9876882bf057c3b942978cde0e6a147c07d01021abc258876d00e21dba111c60311c903560e0879f0446057c03c865f01aa1ec43ea859d0ee60a1c26b860300fa01ec31f869502a5088e12382230fc21ec43f2815f010201fc87385af099613643b98129050e18147748e1f0faa3bd43ed424783821e7a111c7e509b640da0f4c13d1c5a040c07e81eb22aa02946ce8ec72035057e3f281c104e6088c09c813503d21e7c0af809900f2) (ReplayFast.packedGroup 6 0xcc45c81b101f6003c4ca41178a8e15143249124822704ac561410d8236044c08b8287143e0a244d0810d0dde2b3a09fc1ef0f95046e08d810d022e0a1c5128289191a269a08dc243022e0a1c144827112ce0b9c08a80fb1445045e086811311962344121811704e2227a08bc28510fe043446881131196045446780fb0ff104560f780ea821b232413b810c8227044c0958115050e01540398a24822b04ac08a41138256044c08ac05511a1044e1448287134e09dc4b340fb8aee217c304804f0c5a1cbc2cb872d19fa1c7437380fb04b2041c08180fd0e4a403c0d68197081e04a42468f95085d03ee2bb8609009e18b4397871d01f608a404c40fb919215dc42f8609009e09c435d82d9015a051c12c80fb09963bec086c287143903ee2d684070aee417c1e6806d1a760dea045c08b113103de29781490b3e260a077c62f10a903ae2d782832206084410a824b02b607fc00587c8817330c400040af8ab22b5a03dc0c7016e1aaa022c19317123b043d34019800200244fb8045115e272c0758019050e0a8c03d8877015e1afc41d8a0d0f4d01164e5828d01d6006403d861b017203dc18d89170fde25dc8298da905da1ebc23d8a51149201ec81f8a35070e293448b81070252011420980ef060e35741d881df11c62d7207bc60501e7041c09440af80f601547c3905b015d03ae00c807b20a629342cb82ed14a1006600c8a4e81a7180c2cf87ee803300044e580eb0b7201ec069891700aa29342b380b9003201dc12489f681d7294406980090002037a069c07b00aa245c0698a4d01d604344bb40eb801227da069c4cb017238dc03d40b980f6191402a90370b4629340698273122e02e407580f3138e28ec0d58a3881d7245c03d827301a6015452686030012165405c80eb13f61a244e640eb8172245c03d827300aa293400480eb021a26ea05cc91700f609cc06985af0b4616544aa897b12fa02e404040f38b5e191403d903700aa134c26b80f301ee03ac4ba8c4310ed03ae48b807b00aa29342d180090d4a03ac4fe40f781a6290c08388b081e701ec13989c9020e222a075c91700f609cc0698055149a00244dd81ab13f503a61398f9c81a701ec2d785a3001202641398f9d0c3636a42d785a30c8a40dc139887706623e8c1ce83610bfa144c73788051662130422e83be81a318dc30e88768173191403d85671c722932056c009015901ee03d8a53000202e2066c07304f102e642f8a4c81672b0c0998128815f00cc36d40ad80021ee2055c055053227c203dc05500f30004411405584ee09cc03c8055089a01e402a90531ee632846e040798b56194471985ab0ca2191c2d586510bba179403d84951dea0fbc2d58079078632841a9407b8b5619442ee82730bca0fbc829801706de01e68478ba680ab311c32880730b6638ec57385fd0a12141c3928273166614cc0c28043233609fc03c866f00aa0f0c3954079887a3c9c264407587da148a039c6530b660f2a02ec5870931015627290e6809b18d45bd404180ba177200fc0790225005603c80ac802301e432a40018002245c00882731d6a00542d7801f020e3354251902103522a340268e7919e208442e9853e803f00442d780151d6a09cc00089170012007c0e487a91c2606a4039401f9076068c506915c802b00442d78f7d0002414c5268eb504e620ec48b8009002a068c506915d00aa09a40e18d8710c6128c8108074802b09cc0008917020e128c810801503862a340018a52802b00448298623020e09cc81084a318c216bc7be8c6301fa040c0009087234610c40a888791bbe01ea008c001122e00241398eb5003e188c00881710f22360c04c869b002a4572008c2730022007c0009053149a1c9431186431d6a20ec004826904c6070c815827f0082143c2df88790de617fc25f822f0aae421c0688179022e005403ac7bd06c9007e008864104e6000448b8bb500121c9475a81711b061a6c8ae8015020e3874251902103522a32008ceb504e6000441d8917001201d40b880110bf21894311826d15ce06a40b68e3f21f235641b2843f093d00460048001122e3ad403a81711b064294392827301f603a48ae80ab0022414c04c801e802302ac00089171d6a01d40b880091b061c9485280fb01da09cc0d68ba70e561bc42d58813002200ac52640ab8002245c03a800904e632843c88e3f149a06b426580ab005625da055c9ff021a25fa03ac00920562ed403a81c516d501d68158e9d17690136139804d00e7000441d8273122e0024038810709420ebc0d18a8d04d20d92026c0011076245c00484a320422dec546911304d2098c65b83650e2e03a40d2817f0c920afa008c5b912f9000602680010022034a026c2730002004400484a10946041c03881a31d6a030400ac3c10256007a000c00100220134311801504d23b6200ac04d002200041348c8505962c9c0268011000209a42ad8c85059609cc130862300e61b3c2ea801502e2353c3a182bb02f609aa026c04300e600040088273009a06a403a810704da36ca03ac011000201cc139804d04da00240d18f7b087601cc3da86cf0e7617fc7eb800b18123c7c1d78c5316f6337c59480631e490136079804319aa1a8408586cf08760bfc687811b0c4a11bc1f6907d09f602bc17840418e76361c630401f8782075c0158e08802b)))) (q (q (q (ReplayFast.packedGroup 6 0xf3c11840fb81f6217c05680370016003c31481770c121a3a07dc0fb015a00ac2038d470dca292a07dc0ad0056217c07f82f7006e03ec00e810a81ff02b401b8e730016217c16c81f30e5e1b9c00783890c5205e2015c50d0055030e260800e8117030c007402b805605cc019808b1102135c0a889848117217c015816b02e600cc31c81f30e62022c30080ff001e05440a640ff9d5603fc0828625102905ce31481730b3a217c01589851036002c00786090c5e05e60a8817682e7217c001808b1df505ae42f81f30e5e00ac045860102d63d144d6416b813200cc12c8151806e02b20a6c65b13090456097813904f62484357408b90be07cc39780030116053423183bb03fa123444c872f0dce13dc08a414d8e4a217c08180fd029a00a40a8885f02e6099c07e808b02061c940f9872f0dce18f4314816b0132369469b812882e703f439281030116217c0a6802903e61cbc37386291c2e003c0a8816b02db13dc094416b9ace1e720a8c4310a2a02620a6c3d504c60822045c0ad006e041c045414982fa39ac4db40bb816a02ea096c1e9038d046e533800e822b002c0074113800209e207bc23d06f2006201bd1290b5a00dc7f18278806f101c005803700da202201bc03705e60dec69d83b8806f0bcc2d3879900da03dc6ba8619006d03de17985a70f3201b421b8380806f03dc1bd4031806200dc58740f785e6137c6da836d1f1103a626d800e813b1c4c007c00f143a09dc04e400f801e2b0c02a809c801f027413989e5127a03a408a8ac701ee095400782a3083903a600782a304aa03dc20e8ac502262b1c04e8da908f6186c07b831321ce03a482380190ae604a4758801881d3003c271809d1b52186c189850308f60a8c096812914e22abc08d8f2903a602746d4861b0626146c4278aaf021e03a400d8b0d17b104b6094811b0a4e1c3c37690728237003c09482e30de9044e089809c822b159c03b40f781ee132c04e865122c2003a089cda9061a00ca07bc28d133e034c49e409d9592046c3dc80f7159204ac04e8ac2821b0cb463183d2813b027456481f30e5e1c7438480030c12003c08382290252199453840f7821a0276089800f013204540898ac903e61cbc08d8601006632844cf802b1f721b6c07b800102362b2400785a30056287c39281f30e721b1c203809d105a158c1458f76822b044c56481150056267a08ac00f0e4a06245614113801e041c089864b001d044e0898ac9001e0454566812d08b6225a08acac903e61cbc00181150b8229dc0fe8a98822b2b2400181f30e5e1c2408a81ad14ee3e5c54c412d9bea2b3208dcac90a1a2b0c089c12b1591043600785770131005e000801681f73a44325841c80730b8400c400f801e09dc00781130072186c6f9893d025a054407d8ac313ca2874019828d023500e60a8812d001e044c07d810d0072052449f89a1143e22f44f38a9504760a643028fc10b6e331c07b414980720524096893d029a288424780d512cd053649e803902a20524096814d12ae27a444680d4829b24f401c8149025a053426a887b0d4a2a5a0a6c28d127a04b408dc0d3133d00e60a88149025a003c08980fb021a05342fd86071d6603dc0b586030072241c47f88070ad20fca01cc10d01f605240a8800f029a181c08985fb1d6604b407b816b007227a451089a31512046a01cc10d01f605240a8800f029a181c08985fb1d6604b407b816b092e00e42b3816d1402259c7cd856a82db03ec09680f702a205240b68957139e03520b6c603025a0434352828d1032182c39e416b927e287c4288acb13ce29cc1468193037a13b42f486b4829b003c6f981128293003c44f814904e6223a0a4c86d025a21fc11d80fb1196167c3018113021a388c3528fc109ce23347478b67006504b60078113021a04b40a4815102d609dc32890471d5e0bb487691291b5208dc2db847b029a227c4478e8f1dcd05360a68a1d1dce27920a6c033158e3e7c2cb8e0f029a13ac18189e282d704b408984b5143a0544096800f022604347578cc7046e16dc0b5900113d105ae3088151021a41e4772415184e6003a0a4c0fb158504b607d8ac3001e09dc007827301be04b20a3c59d1bcd04b600782730c061c0450e88c914e222dc276884e82270004089882282370a34069411382260024000801901f6052408d88cb13ce287c4288a950326018c245812d0d061e9a08dc11b021a044c4228149028e0b3400c8009105e349c4298001104a0a3406980df1031046e089814900120064031811b113e123c09482e109160704343411b8032044c0a480630002046c447888d13aa064c170848b0d0d046e08d81931191046e0898019057a0064089814900c60434146811a82930024000801901f621b449f8907125e21ac47f880703260b842458ebb0f4d051e0048001003203ec08685731196279c50f8851152a0a340c9848b00c6046e7c082aa822719448968876801f003c56440fb801e0154564400f801e292c08980fb0056182a07dc113048607cc397810d1f66267a007c113048607cc39c86c70e5e1c743848001067a09c40018609021a003c7b181e701f613e477b82d70da200dc1d582c1104210ac70940fb934a233c4a081991445003e089824303e61cb467e872f0e3a003c0d6915b158d003e563811304860004392810d05ae) (ReplayFast.packedGroup 6 0x7f61a1801883f70d7400c41f3868200620f7c359003107b618c801883d7129427d400f898a003a0dbc4c7001d06c61c9800e83230e5c00741418282003a0c4c399001d050e0a1800e827b04f4007417d884a003a0b3c427001d058626e800e82b31364007414b8ace081203dc0bd00f505263298414824f0fa4093413f8b5e0582088c5150521007e024801e81d7181433b40e5830e07a206bc1b501ad002e0c8800b0311033600e8df4818300240e44097942a0a3447e409181820062043c47d0031020e2b3809080e716bc0b08384803b03ac04191670dc600fc00e807304f62f9c0e48069a2ba04da00ec1ef009e07ac13d808700e600fc00e810704f201c46c3829f04ce09d40e48ec5001e13d40d8816d070e312200ec08322ce365c37181eb0456021c039803f0b5e07e404b80031e6a0334299829f00020bac00e8093067a07a40e4842d093a01a46124097806607bc027827b03ce0a2c04b812902da052c0728413001d025e041803f012e04dc8b386e300e6072459b40e585c6165c219866502961d44383840f0bda193c38d84e722fe1b4204bc0830dc600fc12581eb0456021c03c8279210e0a7c16d826706461cec394408380f207bc0728f350006013c14580970106071a04bc07304f6039404b822b010e04fc08840978b5e025c2058f0f02cd04fe06385c518a9044601f80870291039601f81ef009e021c0f38111027e000c072840b080a052616d827881cb177c0c481e701c904fe2d790530a661b4c1e390930f910446632800b0322101c01f804f0006177c072c5b70d2e02c60bd828702a1020e2dc86111e12079c0754073807e0f9401f807302fa16bc04182a1216e05640b0408395da16bc14e8ecf029101ce0d1803f801200fc09f804e807f02c401f85770492194c2d785e5049216bc2028679042100fe03980030a06340c12486530b5e07b42de80b10e96105420285b70b8e032c01f893302220ddc0ce8da701060394196862108e211e42fe896d06c1039600781b1036e3afc0b6403f8ca616bc20a80b10b8e340c2de840501960924072803e83db194c2d784150162171c68185bd080a032c14d854b0529000e0018ad6813f000c04f40ab800602aa0f4c00310b5026e001809a8393000c1e041c780062b6a0e2c00315f5070e00186668383000c1f841b780062a6a0d8c003218106b600185928357000c4dc41a580061eaa0ccc0031369036600180d8832f000c7f7419180063fb20c4c0031f9906160018ab882f7000c51641798006274a0bbc003131905ce0018a0482db000c53f416b800621d20a8c00311b1053600188888277000c4e241398006276a09bc003129104b600189988257000c4d7410d800625c2085c00313e103ee001895c81df000c45440d7800624b2059c003133902be001893a815b000c47a40a38006243a04ec0031129023e0018934809f000c56e40358aca0062015c13b001d001620c800e800700d46508003000a1ee401a85a300061c9401a804f03ea00ac36690868057000c081802b006a000c0f9872f0df2023c02781f5056e11fc2af828b04fe04bc08380ee811f00d4001804f03ea1c9428a9086809f07cc39786f9006a000c141827d025e04e409e828b001e27d42db858f108204141c186af0251000e12c80ad006e013c0f987390d8e000c051802b0c52023c632868b02ee26a404e8e091b1a289a047c04f006a00ac0568037025618a430487d702ee2154317865f001d013e09587b9015a013c01b8258809f023c01a8d03015e197c0278e13041d02be2d48e050bde1392047c08f014600ac214802b0eae1cbc37380ad015e00dc094800b001e1a2c27b40af8056023c05184290a1600ac7e28a74811f023c05985ea811f414c01580b301ae00d43148037011e02bc705872f0df21bcc01983830726003c23f897281df003c019847f09562bac30740b381f6023c82980350c46143c2ff86f30706103c0f9872f0df200ac077832b001e3f8405940ef8c46143c2ff85a3081e07cc01980ef0de6143c31185ff07fe0eb412c40fb811e00d428786230bfe103c0f9872f0df2414c01580ad006e16fc37984b3070600cc059800e81df1cb467e872f0df200ac007847f09520e0c6718de4816711fc254408f806a2384056404f8206096201ac12b015a023c01a80b3006e261c077802b009e3f1477d40ef811e00d407740b3811e00d405980330056013c53a40b3811e261c05980ac813b299c04e40ef805634e2047c035005616bc3eb80ef01ae1ee432982490b7a02c420a8211080a08b404782df019503be01588d3009e02b40598fc5068e3bec1438271144d02ce304802b001600dc00780ef025100d6027802b0eae1cbc01a800b020e03ec0594035809e00ac3ab872f0e3a1be437387d715aa02642d78a79006a381449984dd0252003c8268d0505720e1c00c812f08fe219c14a828115a625ac2a14035868e013c01587570e5a33f4397871d0fae2b543dc900f15a60c6c0568103006a003c09b810d156503ee01581070d15028e015812b128500ae01580fb014500ae42f802b01f609646dd8271025a03ec00181f30e5e1b9c3848629001e042c0c88176821707cc39786e70ece05b207fc6e300da085a07dc0fb10be000c0f9872f0e12390c16c80ad0e3a00ac20380eb03ce3edc36885b70706)) (q (ReplayFast.packedGroup 6 0x14e0628d68807704a402981e904e200ec085818500d600ec029827103d2027c24e8185168e00fc08d816d0256008c00d8edb0bc60542035c48112ca1f7201dc053007e00ea029c01d025604dc035807902f601f4027803300a6023c3028131012a04e46328000812b0a6482981ac811f1b6c39f87510e361fa480781b5038e414c001407d825200cc035807900a6181439f8d5b00fa1bcc1c181b104ca00ec0cb407d8256071c019805300d601e430286db0d7e05ec03e8003076e04da03ecbcf09fa04dc0608d8c80f3008c0e0406b8252008c035805300f205cc08680ef011a03bc00581c10c0a1d1c34981c902a901e60e08605025601de00586db0d7e07246c6406b804605ac0478053014602b4142803b01ca02ba029c05300d61684095406b82da01ac001859f00a604aa035c06b18ca044a035cc65001101a65908c3b043a3112029c03f003b014c00180cd009e165c00e86030142002c13f812f039201a431f8695029e0542034c0a10161014e392801d04f209fc00080f5228d00ee011803b00a6238403c4053807632840348053025501a600181c7001601a40b583b7029901a60958003038e002c06a813680a70a240a8403b80f200ec03b872500a600ac310832d0aba0cc47ff85fd0a26171c8098e6f100a032c03e919b039201ac0344077a0563e72029c03b038200ac0e3805305fa071c0278001026e051c04a859b01f601dc086409580020704029804f0b7202040554053809e002c09881ab0e8a084c39f403b809e1c94015800904e20bf40018131035600ec0e386110b72027406b85b90a06002c029828b04fa079c4c48fb700e21c7c2b387050129014e0058e6d0e9a1d4403887090ace025201dc0090ca60bf40158fa3065a035c7098fe71e8e304c8cd80bf0076024c02940d7a2be03a47098fe71e8e04fa04ec08f027204b45748528812b13bc29280d702ed01ee0a4809c805700ac03d80e1104501ee618807b01c200dc04a8199000600ac0e3810701b201c42b380f3009e239c040809a81e70384083809501b207040808ea702b2168c3928491006e00ac08483a31b4a05fc192811108e22bfc0f5407180e202b206cc0e1000603640708095026e06d409540d981c2041c0058003038e140401b8095033208bc1de407b892200ac45a4071851205aa017d103047e0a0a015c0b904e609c40018071020e09cc0e08603082e01c43128001020e04240808273001600dc0cc873f19fa1c6c392873722d6071c807804e80470284857800f820601ec08280a101321c94015800f004600bc083849d085a0362011c023004e145c0bf407b80f6028404c8725020e09e407e8bb51b4a12dc15b849d085a168c06cc10501e601ec0b380030b3e003c09482c3032e03646408e0f036a05f2082c0a101321c9408a81c7020a421c03c8407105904560508725013236e437981f50722421a082ccad020a04a4007807b01421c9404c81670006167c30180130046009c52c81f51e62158c0978383022a062437d82850e0a32cc051410580f6358465680a10e4a026409d8105031617440bc880d12b6008c462418b820a2ecc46281a10ffd04ee656800f032e0b0c09d803711b904ee01b80a10e4a02640d48db90de607d41c888c481e703cc0194089811206da079c0a1013204ec12280f280f7028413888230e4a02642d18ea702ba01ea0c4c4cd1a1905fe01481f5108216441fa909c82fb0a1405141799fd2203483781a105de29620b3c0a1025500ae0508b42801f04f439281610c8e028404c81670056064400781b707f62ab20b3c3db050500ae0b080a1013205e452c817d18b642f401482830056059c0c581b70b124454744417d82c205f4007817f1b4105f6050809902fa05840bc8a590312040c85e80291a9a0a0c01581670b123adc87b4189a072032a0bec19d033d05e60be8189036d03ce270813d000a06dc52c8105031241ba050c0a1027a05e2050c179025e02840b680f3019a013a079cf350006007428180f30dfa1c8472981ba81e734140794179803a09fa007c13d02c2003a09fc0f5047d028674080a10ca2007409f87251bea100c07e810304fe0c7c09a8574829303ec046817881bb037432e40bb817630fc6278209163502ee05d821704522c8205dcb19041e311201ac0bb006a186c1868d6c8187056406140bb806a05241b387250fa609842058405088609e4329838f107202ec2eb84f08293052400181ff026d05268298035806a071c0a482f9000608be2b38136829300d40a3c1c7040204da01ac149006a09dc11781471452159c48441478c06101c08382310ace249467a8b29028e21ba118c60314f623547158803028d08be02a885504ee0524328912d00aa2acc091c10f04aa289c4a18123051a096c33086b70eb21b0476a8e7d1fba26a40ac8e3a806b08bc1188035128908c602a8942845f015410081ff15a50526139814900aa27ac2b3890083bb23f42b389e0829309cc4f6407f80fe0774602812116f904ee267816c8157015407d80ab027501ee329814900f60e3a00cc315003108b618b801884570cfc00c42298692006210ec3450031085e1a58018842b0d3c00c421186ae006202fc05f003101860308018841f0d8c00c420986a20062102c35b0031080e1a6801880c7018c00c42018ada00620ffc5730031) (ReplayFast.packedGroup 6 0x11e01786031782052c386896f0e89010e0178a28807f00bc4844015800600bc01b89bd11ee0f8c4e08497001619446d489c31c76159c05485e712a50016002803f002a064c413403f8006125c0058310802b000c0178287092e002c01b86511b5238ec054824f13a2068c4148238800b000c1438497000a1af47738193100e388c0178003046e075c6d485af01fe0dac0b8400580060a341f18037005600142748ab30c06212c534859d09d90016001802f0212139c01584970fbe002c1f18037004600140458383054a111409782d9002a00fc7e288551c1209047a087a6807f00bc301803f008e16740cd8de70086075a023c28d124a034c4c280438b5e2fb201fc02f03460a3467a84d71086064c0878bbd178606d46a6827b130a1f240394015956629a426b80030c060c4430a828d050e379c7e0874d031e064c0ca821b07ce1d9400a403b84e6000a01cc003208e0002018cfb30f4900be13b8002801319640114001800621dc01f803b007200240008eb503462ca404880430006187408c802f005600c48cd8b74807f00ec01c80090002041c08c8eb5100e00fc023804f009601340b2814504122faa027d03f0005013600180090072000408c8eb5002e187402580f70c6a0134210847915fe391409e81eb07f601d42ef404d809a040c0008009083a1c9407e9087014a100c09a815702b63994032404d801200047ce8725013212dc843404b8006005c30e81071ba1011e00480390076041c00081191d6a201c01f804b008e2d8a025c003001200e401d81070002046475a8807007e3e7402682030096011c59c8b6115fa18d46b08a171a1e0a841268b508097000c02682030452002401c803b020e000408c8eb5100e005c01f861d16be2dcc39d804a809b002401c803b020e000408c8eb5100e00fc0238b5a809718d46b090d0808f000c083903f008e000a01fc03f000601340f781fd16d218d4025404d80062db40f9804d0097358402a8be0807f000c16c81fb040a084410e8cdb19c22fec31a81211ac20594034403b802e000c01d8107007218740258a3f18c2013c01f81d118fa087463b403f8006013c30e803b020e28fc630803f1d6a00e4004800116da2d8c0f9822b009a2ddc6b08d0f0bae0574722404f809600ec75a803903a6076459681fd0006187475a8107147e3184595404b8006187401d8eb5020e00e400480011f3a012c0278b3b03fa28fc6308b38809f00e400480011f3a077c1048c5c8097000c5a08c9f043a085464b8ca50c6a3584023c055060d00fe75a800100123e740b8402f88e211d457f802e8077000c00480011f3a3ad400b802b0c3a068c8ae804f025100e6001800900023e7400b8eb50056187401d801d007e011c8ae8039025100fe0018017007e1164888861d1ba61c940048001210e318c738827d0cde0cd2023c003002e00fc88886350c3a374c01580090002384c0238ed10a1e15242ee85df0b5a16bc50b81f70709011e001801700122ca40158e130c3a00746308051007e117488886350076374c75a800102323e743928a2f044201ac28c901500a615240fc820b049638ec3918d0f211205a41d2804700962c846158c4b18b22e6c02d805f0895011e0238b0f162e147c4a14047808e016c0fd805f184630f45cb8c39043e19aa035c003001200045178221002e00fc888863501be168c2c2804080a7146480a8549041a176a028c003002e00fc888803b0c3a374c0158eb5001200047ce8725100e05c48ae8a2f035e421c423804f80aa00e66308e0903fe00e40788b62807f000c7c180168077002400090b702ae068a018c5fd086e33aa017c35f1c89008624081288017000c32180d10c8a190c00585e501b634f4017400b8006002c13b802b01ce005c205803b00ce0084733840104f9008600186430c6e187c01587df04ee186c3228f0700aa13840d18171100e2ca41b28021024a3f640df82190a3e00c40dc8123127100ee015801701ce110c1be400b8006190c31b85fb0886002a017c0030c8618dc30d802b0c8a176c1bf83f91aed001e00388068017111435c86d70016000c6d4827701ce007457281590c8a00ac13980170fbe0dac0d18df323020df42fc85d508ee162c017880716523f641b2807f024a06fc28f8539129500be0d1915d071610d4401401d80aa000a005c003088a190c322802b0c6e186c00580ff0701002e75a80868007000c01d80b9001609e2007c0850111000e017800b000600740cc400380160074007812b007e000c301800b038201dc09b403f801605ea017c00b007600dc0894023800a030a005c271007e01ac01d802b00a2189c39280090212291c00584b71015002e01d802b004600dc76d8c31033204740e38003009e002c0028197058601e40e2807b0ace0202005c03b0056189c0118e6f001600bc11f8e711009002e01d802b0c4e17fc0278c31006e06640e3816f0006002c145827d1ce23d5c0fb80530185002e2dc800b0c0619343a6875100e21c242b38081196603ea035c1010075014601d806b001200dc0284079800607a401d802b171e2e7c0d2809b036a043c059406b8012008c01f803b006e30c400181c300d601e4095800b0c060a243a287470d521a4c09b8153036a04bc7d3820680f3008c0a8406b807e008c0a8803b001200dc095808d02d9))) (q (q (ReplayFast.packedGroup 6 0x3ac811906a809b025c66b81330ea1012e000809500930074208803b000a27ac14c8045204626a44698fdd012d011e019802e808300bc29a8567037a2e043ec8b40806701d4019803d803a00ec42a8827006f159c00740338066215a01ac03b000900ce00e8855003a00ec0028003104e033442c86151e12079c13e80c304660062017c021004f0004012c03f012a008e00e802d0076201c00480051286240449b8a1b051a3cbc02280dd0ea221bc2749119012e23b2010c001013e015404e8b7b011e009401182930041008e012809d011e2dec04f8023004e00ba011c001003a0dfc203837d004a02740478b7b013e008c009802f965e072c0e98b3c804b027c4a2801d000202740478b7b00aa027c0178807000a2df43ec8b3d0a762da419d8025023a286c580402f96f6007c010cb3d03a62cba003c007004100b6003803280570224783402981123442011c007061d005e00389d8802b011c04c400f802206f41468f2f04ba1d4c2f98f688017001c094848100f9002609480078112001c01580a1002d001e0048007008202340058445001e02dc01e400f800e023400580410dc60224712801507a20c845d340099d6a001e015801700120104044802b011a002c04884451c4a023c17480071aee02f406380c900b604fc04680890122023c064827e800f023400580891c7e003c024808d0016010401580890122023c3ef8445006a0d9401180c51c76019c06185d717e2001a011c089011a024404780ac801f023400580411c4a111417480f5010a00a4024802b0112024404787df006a0d94004818d00ce0b0c2fc80371c76462c054823f030600b400791030112002c71d8041088a00d401580670122023c3ef804917e2175c0b88c0701f21124017400f83ea19fa004c041011200ac0ac800f0012022c011814302822f4c026808d06fa0bec174837f024e369487c80928013041c024802b00960fdc00483fb00a202ec07280e103da00446728cdd041e2dba028c02b011a263a025c02b21ed012603b80892315010604485fb0096024200ac08d001602241b88d710121001600a80530092004400080550082041c00288d48083004455a85af0b4616540308041015e44bc0288099017e03840e7894480c30044146809900d204a403f80c1030d01060088ab50b5e168c04c801b01c201dc8758856802b16dc008804900a6005404485dd00820884065401595a6005404488570086000432380d700aa02ac56c8ab501c629ec0108ded02c1005604480150c8d014e2db8018809300442db89ed0033000400f8089013e036406f855b1dbe144c28885df00a6032a008c03b002216dc00c40118b7200444f740198b4602242ed85dd01da0062008c001002209542dc801d00aa01f40248073010201ac08781bd0ace007c02ec3a317bd012604482550b6e168c2ed85dd0816006606b80d10195004604d81f9051a09542dc85bb0b6e00440008055128e022429a85b70b463c1c02085dd044208942c78bd300b9004614686111c4639f435281bd04761b0435186b70e16350c12d85e904a2094c02481750146078c0f281170366114c058806300c2006400840b180aa02ac05840a39cfa1b0435b8d430bd206f4146825b0d4a00740448201014602ac058810f10a902c600e8abd14d6011c26587ee81370a342dc809b01660a1c07d801d04aa14d42db85a3016220744038567037a03da058c5a3011214d42db800100aa17742ed8f07008203b405f80b101ce036c02e811f06da0ff2059c0390b6e16e400b82550a6a022400e85af0156035c323801515aa2adc0948947060229f442c850100423ca204dc0f3051a09542dc86110b6e022404d85af0bba08dc77382a90d821b1c35b870b01ae251c0de825b03aa114c323800109960154055822314dd026e04482550a6a16dc07e88f30b463c1c2ee85db008203b405f80b3044e017428a80f106da026a07ec60304aa14d40de856701ee16542d685a31316207c27680fb8132221a07bc0891e0e17742ed8c9301da02fa079c01d0b7216dc04480f31366168c2ee85db008203b405f822104f903ce00e85b904aa035c56a40f187d638f419a82d10b1503be046812881cb01f4493884a812f058405c4051815e0142017c02f012d038e0178230808300bc020400385da000a070c02f1005037e79d800281b700bc78640d981c6000a06bc02f01bd035601781f081a300bc20040cd805e126a065c02f145d0326017866e818700bc1c240c1805e221205fc02f1ccd02e68738002816700bc85240b1805e360a057c02f1a9902b60178e448157331c00140a59d5e000a051c6e1000502866b98002813f36a4001409d9ada000a04dcd210005025624a8002812318dc001408f8c3e000a046c497000502263288002810f00bc4504081805e28c203fc02f114901f60178a1480f700bc5014079805e289a03bc02f034501d6017883080e700bc41b4071805e28aa035c02f121901a6017883480cb00bc4e0405f805e26fa02dc56302bd0156823800280a300bc6ec401f805e00ec7ce4011802208b400f4009818e02dc06483ed00110136015801680970c3400140479c82000a00ac003061a002a002c03b000a000c017802b142a125c00583e3006e00543288df31b5217ec2228e3b05b238fc1938fc9007e010c02381231065) (ReplayFast.packedGroup 5 0xc1a3809f01de1814016847b0c2610443f990a70e99003e0068003050a0a1c04c8880801b0004012802100aa00340118017001200ec00880130ace005400789de801b0004011801700120154010800d00270074009400d801a009401080190046005c004802d0076159c007889113a20b8c0374023800201540114025803a00ec56989ed004a00640714025803a00044a2802d15a600ec06a80d31356002401080550056013455a402180020154005401b800e16bc07f4019800e000437180a4801b015c003c00900020064003802b004a00ec00d800300aa00344ef8ab71e5e0a642cb875113361c745f185af1a0e230c0148d9b012d003600c8021005e001c0128059005600ec00d8003013e11ec00a800d13de22442cb87f0801b000420886130036180c0038003013e11ec02a828d021e0114797902311ae1d443a98b950a061b9c38e85f704be446c683825104a6003200cc001003a00bc003802b0076006c001809f08f60154004807d00e200642e380c303ce3edc38f86e922362e2403d804f010d0096000809f08f6009200dc007003600be019880680370024000801d013e11ec02a894300f2004e0248ab2800f000400e80130036015455a800700122b4c021803b005627b400a804511a900ae00e80348037215c009c013002f00bc40340138002007401d803100aa00ac009856703ba019400b84810091004e000801300aa006c010802b002200dc01e81d1150a00ac008807702c605c46ed86f0807b000402a8ca9191e006c5ef81211856033c03b4037846e05c2018c001003a00ec0108055002600ac0de803100fa043c03c856700b900c60de80111e5e0a3400787530eb2078435b86c704b60484156402b8002015401f80238016008a009c00100aa00ec0088e791962072c0e687d9005606040528013016a076c2d780a714362e14476402180020154010402f90ae00f403a40218042002e23d809f0012002c0178481100e00f442b402f803a002c01d847b013e2acc49b8ab5006e277a005c00b00e900860008021012a00bc023803100fa00ec02f810f003e006c5828af703a62bd2018c001004203bc000801d004202540188ab30076000400e8031005e008404a800513be0a64797804113361d4455a8003156e165c5f188c30266025a018c01d008e00bc0108411009600ec00280150062014444890231e5e13a43a886e70172446c07488b280a300740108047005e012c016803b000a005403b8411050e064c03784550a3a2c82018c02d007601441438045032600c44ac405191220a6444040158076013400a804f22890056026805102c20052028c41109d2)) (q (ReplayFast.packedGroup 2 0x1bac02185bf0e42341c038400f800e000c01d805f00ea00e403e810f034e002c01f809f008606f400f8bda801b01b40034003801a027c23d802700020074006809f01de11ec02a800310aa012c559400380020074006809f01de1814001802d00aa00ec00c802b068e006c007873f19fa3ebc00e8001001a) (ReplayFast.packedGroup 1 0x4003801d00760024006800300ea01e402f803f0072002c03e81a7021e003c1ba83730032001403d859d05c6446c1d3808317e6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26170 : (runProg 6 (evenMask 217) (s26170,get4 s26170 0) p26170).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h48 h63 h64 h76 h82 h84 h90 h93 h94 h112 h116 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1336 u82 82) u89 89) 90) u94 94) u122 122)
  have u74 := (R (R (R u90 (R (R Z1339 u82 82) u89 89) 90) u94 94) u122 122)
  have u10 := (R u74 Z440 74)
  have good : Claims4 f s26170 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4751 u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1088,Z5600,Z1088,Z1088⟩,⟨(R (R Z2054 u48 48) u56 56),Z7287,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4930 u48 48) u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5738,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2246,(R Z7561 u82 82),Z2246,Z2246⟩,Z3428⟩,⟨⟨(R u90 (R u74 Z476 74) 90),(R (R (R Z5095 u48 48) u84 84) u112 112),(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,⟨Z1756,Z6760,Z1756,Z1756⟩,(R u57 Z2509 57),Z3754⟩,⟨⟨(R u71 Z742 71),Z5258,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1870 u116 116),(R Z6883 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,(R Z2745 u61 61),(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4782 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z1158 71),Z5627,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2123 121),Z7412,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3058 121)⟩,⟨⟨Z293,(R (R Z4984 u48 48) u112 112),Z293,Z293⟩,⟨(R Z1604 u127 127),(R (R Z5770 u48 48) u112 112),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2293 u76 76) u112 112),Z7623,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3505⟩,⟨⟨Z551,(R Z5138 u84 84),Z551,Z551⟩,⟨Z1791,(R Z6791 u116 116),Z1791,Z1791⟩,Z2579,Z3806⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z5286,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1922,(R (R Z6957 u82 82) u116 116),Z1922,Z1922⟩,(R u62 Z2792 62),(R (R Z4444 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4847 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1205 u56 56),Z5666,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u74 Z2177 74),Z7470,(R u74 Z2177 74),(R u74 Z2177 74)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u71 Z328 71),Z5017,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u1 Z1666 1),Z5809,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2342 u125 125),(R Z7785 u116 116),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3616⟩,⟨⟨(R u93 Z641 93),(R Z5168 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1820,(R Z6816 u116 116),Z1820,Z1820⟩,Z2634,Z3874⟩,⟨⟨Z940,Z5437,Z940,Z940⟩,⟨Z1960,Z7191,Z1960,Z1960⟩,(R u120 Z2854 120),Z4567⟩⟩,⟨⟨⟨Z160,(R Z4894 u76 76),Z160,Z160⟩,⟨(R Z1366 u28 28),(R (R Z5710 u48 48) u112 112),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2222,(R Z7498 u82 82),Z2222,Z2222⟩,Z3339⟩,⟨⟨(R u71 Z363 71),(R Z5058 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1726,Z5858,Z1726,Z1726⟩,⟨(R u126 Z2393 126),(R Z7828 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3689⟩,⟨⟨(R u74 Z689 74),Z5236,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1836,Z6859,Z1836,Z1836⟩,Z2665,(R Z3991 u76 76)⟩,⟨⟨Z989,Z5475,Z989,Z989⟩,⟨(R u7 Z1993 7),Z7227,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u120 Z2928 120),(R (R Z4659 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4762 u76 76) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1102,Z5609,Z1102,Z1102⟩,⟨(R u120 Z2072 120),(R Z7292 u116 116),(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4935,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u62 Z1520 62),Z5748,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2256,(R (R Z7566 u82 82) u116 116),Z2256,Z2256⟩,Z3443⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R (R (R Z5120 u48 48) u84 84) u112 112),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,⟨Z1760,Z6764,Z1760,Z1760⟩,(R u121 Z2538 121),Z3776⟩,⟨⟨(R u71 Z749 71),Z5263,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1893,Z6909,Z1893,Z1893⟩,Z2764,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4826 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1167 71),(R (R Z5633 u48 48) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2131,Z7420,Z2131,Z2131⟩,Z3071⟩,⟨⟨Z297,Z4989,Z297,Z297⟩,⟨(R (R Z1628 u28 28) u64 64),Z5779,(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R Z2316 u61 61),(R Z7632 u116 116),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3531⟩,⟨⟨(R (R Z569 u10 10) u28 28),(R Z5143 u84 84),(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨Z1796,(R Z6795 u82 82),Z1796,Z1796⟩,Z2586,Z3835⟩,⟨⟨(R u1 Z814 1),(R (R Z5292 u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1928,Z6988,Z1928,Z1928⟩,(R u126 Z2807 126),Z4490⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4862 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1223 120),(R (R Z5680 u48 48) u112 112),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2194,Z7476,Z2194,Z2194⟩,(R u63 Z3231 63)⟩,⟨⟨(R u71 Z332 71),(R (R Z5029 u48 48) u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1694 65),(R (R Z5821 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2347 u125 125),Z7799,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3620⟩,⟨⟨Z654,(R (R (R Z5176 u48 48) u84 84) u112 112),Z654,Z654⟩,⟨Z1824,Z6832,Z1824,Z1824⟩,Z2651,Z3878⟩,⟨⟨(R Z966 u84 84),Z5444,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1965,(R Z7200 u116 116),Z1965,Z1965⟩,Z2863,(R (R Z4621 u48 48) u112 112)⟩⟩,⟨⟨⟨Z164,(R Z4910 u84 84),Z164,Z164⟩,⟨(R u92 Z1375 92),(R (R Z5718 u48 48) u112 112),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2230,(R (R Z7510 u82 82) u116 116),Z2230,Z2230⟩,Z3357⟩,⟨⟨(R u71 Z368 71),(R Z5063 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1740,(R Z6717 u82 82),Z1740,Z1740⟩,⟨(R u63 Z2413 63),(R Z7838 u116 116),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3710⟩,⟨⟨Z705,(R (R Z5240 u48 48) u112 112),Z705,Z705⟩,⟨Z1846,Z6865,Z1846,Z1846⟩,Z2674,(R (R (R Z4023 u48 48) u76 76) u112 112)⟩,⟨⟨(R u93 Z1051 93),Z5483,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2007 71),(R Z7263 u116 116),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2937 57),Z4702⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4771 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1124 u82 82) u94 94),Z5615,(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨(R u57 Z2086 57),Z7385,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z269,(R (R Z4959 u48 48) u112 112),Z269,Z269⟩,⟨(R u63 Z1563 63),Z5759,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2270,Z7598,Z2270,Z2270⟩,Z3454⟩,⟨⟨Z514,(R Z5127 u84 84),Z514,Z514⟩,⟨Z1764,Z6780,Z1764,Z1764⟩,(R u121 Z2547 121),Z3783⟩,⟨⟨Z764,Z5269,Z764,Z764⟩,⟨Z1903,(R Z6915 u116 116),Z1903,Z1903⟩,(R Z2770 u125 125),(R (R Z4226 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4831 u48 48) u76 76) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1174 71),Z5639,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2160 u10 10),Z7457,(R Z2160 u10 10),(R Z2160 u10 10)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z319 71),Z4997,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 Z1637 92),Z5794,(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R Z2321 u61 61),Z7713,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3547⟩,⟨⟨Z621,(R (R (R Z5150 u48 48) u84 84) u112 112),Z621,Z621⟩,⟨Z1808,(R Z6803 u82 82),Z1808,Z1808⟩,(R (R Z2611 u82 82) u122 122),Z3860⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z5298,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨Z1949,(R Z7014 u116 116),Z1949,Z1949⟩,(R u126 Z2815 126),(R (R Z4527 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4877 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 Z1250 57),(R (R Z5689 u48 48) u112 112),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,Z7483,Z2204,Z2204⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R u7 Z337 7),Z5034,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1701 65),Z5828,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2358 62),Z7812,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3645⟩,⟨⟨Z676,(R Z5188 u84 84),Z676,Z676⟩,⟨Z1828,Z6848,Z1828,Z1828⟩,Z2657,Z3882⟩,⟨⟨Z973,(R (R Z5457 u48 48) u112 112),Z973,Z973⟩,⟨Z1973,(R Z7204 u82 82),Z1973,Z1973⟩,(R u120 Z2912 120),Z4627⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4916 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R Z5725 u48 48) u112 112),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2237,(R Z7521 u82 82),Z2237,Z2237⟩,Z3380⟩,⟨⟨(R u1 Z398 1),(R Z5068 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1746,Z6748,Z1746,Z1746⟩,⟨Z2438,(R Z7851 u116 116),Z2438,Z2438⟩,Z3716⟩,⟨⟨(R u7 Z716 7),Z5245,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1857,Z6870,Z1857,Z1857⟩,Z2681,(R (R Z4094 u48 48) u112 112)⟩,⟨⟨(R u93 Z1060 93),(R (R Z5492 u48 48) u112 112),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2016 71),(R Z7270 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2945 57),(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4776 u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1135 7),Z5620,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z7400 u82 82),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3034 57)⟩,⟨⟨Z288,Z4980,Z288,Z288⟩,⟨(R u93 Z1582 93),Z5764,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2289 u112 112),Z7613,(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3471⟩,⟨⟨(R Z540 u76 76),(R Z5132 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1773,Z6786,Z1773,Z1773⟩,Z2556,Z3789⟩,⟨⟨Z779,Z5275,Z779,Z779⟩,⟨Z1914,Z6942,Z1914,Z1914⟩,(R u62 Z2780 62),(R (R Z4342 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4836 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1184,Z5658,Z1184,Z1184⟩,⟨(R u74 Z2169 74),Z7465,(R u74 Z2169 74),(R u74 Z2169 74)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z324 71),Z5008,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u92 Z1650 92),(R (R Z5800 u48 48) u112 112),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨Z2332,(R Z7730 u116 116),Z2332,Z2332⟩,Z3579⟩,⟨⟨(R u93 Z631 93),(R Z5159 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1816,Z6810,Z1816,Z1816⟩,Z2620,Z3864⟩,⟨⟨(R Z888 u26 26),Z5308,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1954,Z7182,Z1954,Z1954⟩,(R u63 Z2836 63),Z4554⟩⟩,⟨⟨⟨Z155,(R (R (R Z4885 u48 48) u76 76) u112 112),Z155,Z155⟩,⟨Z1358,Z5696,Z1358,Z1358⟩,⟨Z2217,(R Z7488 u116 116),Z2217,Z2217⟩,Z3326⟩,⟨⟨(R u7 Z342 7),(R (R Z5040 u48 48) u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1712,(R (R Z5843 u48 48) u112 112),Z1712,Z1712⟩,⟨(R u126 Z2380 126),Z7823,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3670⟩,⟨⟨Z680,(R (R Z5215 u48 48) u112 112),Z680,Z680⟩,⟨Z1832,(R Z6854 u116 116),Z1832,Z1832⟩,(R Z2661 u116 116),Z3886⟩,⟨⟨Z980,Z5467,Z980,Z980⟩,⟨(R u7 Z1981 7),Z7219,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 Z2924 120),(R (R Z4654 u48 48) u112 112)⟩⟩,⟨⟨⟨Z194,Z4926,Z194,Z194⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R (R Z5732 u48 48) u112 112),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨Z2241,(R Z7547 u82 82),Z2241,Z2241⟩,Z3386⟩,⟨⟨(R u65 Z424 65),(R Z5090 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1752,Z6753,Z1752,Z1752⟩,(R (R Z2450 u112 112) u127 127),Z3735⟩,⟨⟨(R u71 Z733 71),Z5252,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1866,Z6878,Z1866,Z1866⟩,(R Z2740 u61 61),(R Z4142 u84 84)⟩,⟨⟨Z1076,Z5592,Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z7275,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2955 121),(R Z4743 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4756 u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1098,(R (R Z5601 u48 48) u112 112),Z1098,Z1098⟩,⟨(R u120 Z2059 120),(R Z7288 u116 116),(R u120 Z2059 120),(R u120 Z2059 120)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4931,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z5739,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨Z2250,(R (R Z7562 u82 82) u116 116),Z2250,Z2250⟩,Z3434⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z5100 u84 84),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨Z1757,Z6761,Z1757,Z1757⟩,(R u57 Z2512 57),Z3756⟩,⟨⟨(R u71 Z745 71),Z5260,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,(R Z6903 u82 82),Z1871,Z1871⟩,Z2757,(R Z4159 u84 84)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4801 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z1161 71),Z5628,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2125 121),Z7415,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3059 121)⟩,⟨⟨Z294,Z4985,Z294,Z294⟩,⟨Z1606,(R (R Z5772 u48 48) u112 112),Z1606,Z1606⟩,⟨(R (R Z2294 u76 76) u112 112),Z7627,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3510⟩,⟨⟨Z553,(R Z5140 u84 84),Z553,Z553⟩,⟨Z1792,Z6792,Z1792,Z1792⟩,Z2581,Z3823⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5287,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1923,Z6976,Z1923,Z1923⟩,(R u126 (R u120 Z2800 120) 126),Z4470⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R (R Z4852 u48 48) u76 76) u112 112),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R Z1206 u56 56),Z5667,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u74 Z2180 74),Z7471,(R u74 Z2180 74),(R u74 Z2180 74)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 Z329 71),(R (R Z5022 u48 48) u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u1 Z1672 1),(R (R Z5817 u48 48) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2344 u125 125),(R Z7792 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3617⟩,⟨⟨(R u93 Z644 93),(R (R (R Z5172 u48 48) u84 84) u112 112),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1821,Z6817,Z1821,Z1821⟩,Z2635,Z3875⟩,⟨⟨Z958,Z5438,Z958,Z958⟩,⟨Z1961,Z7193,Z1961,Z1961⟩,(R u120 Z2855 120),(R (R Z4594 u48 48) u112 112)⟩⟩,⟨⟨⟨Z161,(R Z4904 u84 84),Z161,Z161⟩,⟨(R u92 Z1372 92),Z5711,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2223,(R (R Z7499 u82 82) u116 116),Z2223,Z2223⟩,Z3341⟩,⟨⟨(R u71 Z364 71),(R Z5060 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1729,Z5864,Z1729,Z1729⟩,⟨(R u126 Z2394 126),(R Z7830 u116 116),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3696⟩,⟨⟨(R u74 Z691 74),Z5237,(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1837,(R Z6861 u116 116),Z1837,Z1837⟩,Z2668,(R Z4002 u76 76)⟩,⟨⟨(R Z992 u28 28),Z5479,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1995 7),Z7244,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u120 (R Z2929 u116 116) 120),(R (R Z4666 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4763 u76 76) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,(R (R Z5610 u48 48) u112 112),Z1105,Z1105⟩,⟨(R u120 Z2075 120),Z7301,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u57 Z3020 57)⟩,⟨⟨Z247,Z4954,Z247,Z247⟩,⟨Z1553,(R (R Z5754 u48 48) u112 112),Z1553,Z1553⟩,⟨Z2257,Z7581,Z2257,Z2257⟩,Z3446⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z5121 u84 84),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,⟨Z1761,Z6773,Z1761,Z1761⟩,(R u121 Z2541 121),Z3778⟩,⟨⟨(R u71 Z751 71),Z5264,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1899,Z6912,Z1899,Z1899⟩,(R Z2766 u125 125),Z4211⟩⟩,⟨⟨⟨Z35,(R Z4828 u76 76),Z35,Z35⟩,⟨(R u71 Z1169 71),(R (R Z5634 u48 48) u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2136,(R Z7421 u116 116),Z2136,Z2136⟩,(R Z3092 u64 64)⟩,⟨⟨Z298,Z4991,Z298,Z298⟩,⟨(R (R Z1629 u28 28) u64 64),Z5781,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R Z2318 u61 61),Z7639,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3534⟩,⟨⟨(R (R Z570 u10 10) u28 28),(R Z5144 u84 84),(R (R Z570 u10 10) u28 28),(R (R Z570 u10 10) u28 28)⟩,⟨Z1797,(R Z6798 u82 82),Z1797,Z1797⟩,(R (R Z2607 u116 116) u122 122),Z3854⟩,⟨⟨(R u65 Z849 65),(R (R Z5293 u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1929,(R Z6990 u116 116),Z1929,Z1929⟩,(R u126 (R u120 Z2809 120) 126),Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4869 u48 48) u76 76) u112 112),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1224 120),Z5685,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2196,(R Z7477 u116 116),Z2196,Z2196⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u71 Z333 71),Z5030,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u65 Z1695 65),Z5823,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2348,(R Z7801 u116 116),Z2348,Z2348⟩,Z3635⟩,⟨⟨Z666,(R Z5178 u84 84),Z666,Z666⟩,⟨Z1825,Z6835,Z1825,Z1825⟩,Z2652,Z3879⟩,⟨⟨(R Z967 u84 84),(R (R Z5447 u48 48) u112 112),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1968,Z7201,Z1968,Z1968⟩,(R Z2877 u127 127),(R (R Z4622 u48 48) u112 112)⟩⟩,⟨⟨⟨Z180,(R Z4911 u84 84),Z180,Z180⟩,⟨(R u92 Z1376 92),Z5719,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2232,(R Z7515 u82 82),Z2232,Z2232⟩,Z3372⟩,⟨⟨(R u71 Z369 71),(R Z5064 u84 84),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1741,Z6719,Z1741,Z1741⟩,⟨(R u63 Z2418 63),Z7843,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3712⟩,⟨⟨(R u7 Z707 7),Z5241,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1848,Z6866,Z1848,Z1848⟩,Z2675,(R (R (R Z4024 u48 48) u76 76) u112 112)⟩,⟨⟨(R u93 Z1054 93),(R (R Z5488 u48 48) u112 112),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2010 71),Z7265,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2939 57),Z4716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4772 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1126 u94 94),Z5617,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u57 Z2089 57),Z7388,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z270,Z4960,Z270,Z270⟩,⟨(R u63 Z1571 63),(R (R Z5761 u48 48) u112 112),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨Z2271,(R Z7603 u116 116),Z2271,Z2271⟩,Z3456⟩,⟨⟨Z515,(R Z5128 u84 84),Z515,Z515⟩,⟨Z1765,Z6782,Z1765,Z1765⟩,(R u121 Z2548 121),Z3784⟩,⟨⟨Z770,(R (R Z5270 u48 48) u112 112),Z770,Z770⟩,⟨Z1905,Z6917,Z1905,Z1905⟩,(R Z2771 u125 125),(R (R Z4227 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4832 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1175 71),Z5655,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2161 u10 10),Z7461,(R Z2161 u10 10),(R Z2161 u10 10)⟩,(R u92 Z3107 92)⟩,⟨⟨(R u71 Z320 71),(R (R Z5005 u48 48) u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 Z1638 92),(R (R Z5796 u48 48) u112 112),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2325,Z7714,Z2325,Z2325⟩,Z3550⟩,⟨⟨(R Z623 u29 29),(R Z5151 u84 84),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨Z1813,(R (R Z6804 u82 82) u116 116),Z1813,Z1813⟩,(R (R (R Z2612 u82 82) u116 116) u122 122),Z3861⟩,⟨⟨Z876,Z5299,Z876,Z876⟩,⟨Z1950,Z7018,Z1950,Z1950⟩,(R u126 Z2816 126),(R (R Z4528 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4879 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1251 57),(R (R Z5691 u48 48) u112 112),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2207,(R Z7484 u116 116),Z2207,Z2207⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨(R u7 Z339 7),(R (R Z5036 u48 48) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1703 65),(R (R Z5838 u48 48) u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u62 Z2365 62),(R Z7813 u116 116),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3649⟩,⟨⟨(R Z677 u10 10),Z5209,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1829,Z6849,Z1829,Z1829⟩,Z2658,Z3883⟩,⟨⟨Z974,Z5462,Z974,Z974⟩,⟨Z1974,(R Z7211 u82 82),Z1974,Z1974⟩,(R u120 Z2913 120),(R (R Z4650 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z4917 u84 84),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5726,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2238,(R Z7535 u82 82),Z2238,Z2238⟩,Z3382⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z5069 u84 84),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1749,Z6749,Z1749,Z1749⟩,Z2440,Z3719⟩,⟨⟨(R u7 Z722 7),Z5247,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1859,Z6874,Z1859,Z1859⟩,Z2682,(R (R Z4095 u48 48) u112 112)⟩,⟨⟨(R u93 Z1064 93),Z5497,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u71 Z2018 71),Z7271,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2946 57),(R Z4739 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4777 u48 48) u76 76) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1139 7),Z5623,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2117 121),(R Z7407 u82 82),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3046 121)⟩,⟨⟨Z289,Z4981,Z289,Z289⟩,⟨Z1585,Z5766,Z1585,Z1585⟩,⟨(R (R Z2290 u76 76) u112 112),Z7614,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3489⟩,⟨⟨(R Z541 u76 76),(R Z5133 u84 84),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1782,Z6788,Z1782,Z1782⟩,Z2560,Z3801⟩,⟨⟨(R Z782 u48 48),(R (R Z5278 u48 48) u112 112),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1919,(R Z6944 u116 116),Z1919,Z1919⟩,(R u62 Z2781 62),(R (R Z4343 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z4842 u48 48) u76 76) u112 112),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1193,Z5659,Z1193,Z1193⟩,⟨(R u74 Z2171 74),(R Z7466 u116 116),(R u74 Z2171 74),(R u74 Z2171 74)⟩,(R u62 Z3192 62)⟩,⟨⟨(R u71 Z325 71),(R (R Z5014 u48 48) u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u92 Z1651 92),Z5802,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2334,(R Z7732 u116 116),Z2334,Z2334⟩,Z3613⟩,⟨⟨Z632,(R Z5163 u84 84),Z632,Z632⟩,⟨Z1817,Z6811,Z1817,Z1817⟩,Z2623,Z3866⟩,⟨⟨Z917,Z5431,Z917,Z917⟩,⟨Z1955,Z7184,Z1955,Z1955⟩,(R u63 Z2843 63),Z4559⟩⟩,⟨⟨⟨Z156,(R (R (R Z4887 u48 48) u76 76) u112 112),Z156,Z156⟩,⟨(R Z1362 u28 28),Z5698,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2219,(R Z7490 u82 82),Z2219,Z2219⟩,Z3327⟩,⟨⟨(R u7 Z343 7),Z5042,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1720,(R (R Z5845 u48 48) u112 112),Z1720,Z1720⟩,⟨(R u126 Z2382 126),(R Z7825 u116 116),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3672⟩,⟨⟨(R u74 Z683 74),Z5216,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1833,Z6856,Z1833,Z1833⟩,(R Z2662 u116 116),(R (R Z3947 u48 48) u112 112)⟩,⟨⟨Z982,Z5471,Z982,Z982⟩,⟨(R u7 Z1986 7),Z7223,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 (R Z2925 u116 116) 120),(R (R Z4655 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4927,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u93 Z1487 93),(R (R Z5733 u48 48) u112 112),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2242,(R Z7548 u82 82),Z2242,Z2242⟩,Z3388⟩,⟨⟨(R u65 Z431 65),(R Z5092 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1753,Z6755,Z1753,Z1753⟩,(R (R Z2451 u112 112) u127 127),Z3737⟩,⟨⟨(R u71 Z736 71),Z5253,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1867 u116 116),(R Z6879 u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R Z2741 u61 61),(R Z4143 u84 84)⟩,⟨⟨Z1077,Z5593,Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z7276 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2956 121),(R (R (R Z4744 u48 48) u76 76) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4757 u76 76) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1100,Z5606,Z1100,Z1100⟩,⟨(R u120 Z2062 120),Z7289,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4932,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u62 Z1515 62),Z5741,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2251,(R Z7563 u82 82),Z2251,Z2251⟩,Z3437⟩,⟨⟨(R u74 Z484 74),(R Z5115 u84 84),(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1758,(R Z6762 u116 116),Z1758,Z1758⟩,(R u57 Z2518 57),Z3763⟩,⟨⟨(R u71 Z746 71),(R (R Z5261 u48 48) u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1874,Z6905,Z1874,Z1874⟩,Z2758,(R (R (R Z4162 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4805 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z1163 71),Z5630,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2126 121),Z7418,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3060 121)⟩,⟨⟨Z295,Z4986,Z295,Z295⟩,⟨Z1608,Z5774,Z1608,Z1608⟩,⟨Z2295,(R Z7628 u116 116),Z2295,Z2295⟩,Z3515⟩,⟨⟨Z555,(R (R (R Z5141 u48 48) u84 84) u112 112),Z555,Z555⟩,⟨Z1793,(R Z6793 u82 82),Z1793,Z1793⟩,Z2582,Z3824⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5288,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1924,Z6978,Z1924,Z1924⟩,(R u126 Z2803 126),Z4474⟩⟩,⟨⟨⟨Z88,(R Z4860 u76 76),Z88,Z88⟩,⟨(R u120 Z1212 120),(R (R Z5673 u48 48) u112 112),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2183 u122 122),(R Z7472 u116 116),(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z330 71),Z5023,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1689 65),(R (R Z5818 u48 48) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2345 u125 125),(R Z7794 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3618⟩,⟨⟨Z647,(R (R (R Z5173 u48 48) u84 84) u112 112),Z647,Z647⟩,⟨Z1822,Z6818,Z1822,Z1822⟩,Z2637,Z3876⟩,⟨⟨Z961,Z5441,Z961,Z961⟩,⟨Z1962,Z7194,Z1962,Z1962⟩,(R u120 Z2857 120),(R (R Z4595 u48 48) u112 112)⟩⟩,⟨⟨⟨Z162,(R Z4908 u84 84),Z162,Z162⟩,⟨(R u92 Z1373 92),Z5712,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2224,(R Z7500 u82 82),Z2224,Z2224⟩,Z3351⟩,⟨⟨(R u71 Z366 71),(R Z5061 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1734,Z6041,Z1734,Z1734⟩,⟨(R Z2396 u112 112),(R Z7832 u116 116),(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3707⟩,⟨⟨(R u74 Z696 74),Z5238,(R u74 Z696 74),(R u74 Z696 74)⟩,⟨Z1838,Z6862,Z1838,Z1838⟩,Z2669,(R Z4013 u76 76)⟩,⟨⟨(R Z995 u28 28),(R (R Z5481 u48 48) u112 112),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1996 7),(R Z7246 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u120 (R Z2930 u116 116) 120),(R (R Z4667 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4764 u76 76) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1106,Z5611,Z1106,Z1106⟩,⟨(R Z2078 u112 112),(R Z7375 u116 116),(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z3021 57)⟩,⟨⟨Z267,Z4956,Z267,Z267⟩,⟨(R u63 Z1560 63),Z5755,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2258,Z7584,Z2258,Z2258⟩,Z3451⟩,⟨⟨Z493,(R Z5123 u84 84),Z493,Z493⟩,⟨Z1762,Z6775,Z1762,Z1762⟩,(R u121 Z2542 121),Z3780⟩,⟨⟨Z758,Z5266,Z758,Z758⟩,⟨Z1900,Z6913,Z1900,Z1900⟩,(R Z2767 u125 125),Z4215⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4829 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),(R (R Z5636 u48 48) u112 112),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2157,Z7440,Z2157,Z2157⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u7 Z317 7),Z4994,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5784,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2319 u61 61),(R Z7641 u116 116),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3545⟩,⟨⟨(R (R Z572 u10 10) u28 28),(R Z5146 u84 84),(R (R Z572 u10 10) u28 28),(R (R Z572 u10 10) u28 28)⟩,⟨Z1799,(R Z6799 u82 82),Z1799,Z1799⟩,(R (R (R Z2608 u82 82) u116 116) u122 122),Z3858⟩,⟨⟨(R u65 Z853 65),(R (R Z5294 u48 48) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1931,(R Z7007 u116 116),Z1931,Z1931⟩,(R u126 (R u120 Z2812 120) 126),Z4523⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4871 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1228 120),(R (R Z5687 u48 48) u112 112),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2198,Z7479,Z2198,Z2198⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z335 7),Z5031,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u65 Z1698 65),Z5824,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2354 62),Z7808,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3642⟩,⟨⟨Z667,(R Z5181 u84 84),Z667,Z667⟩,⟨Z1826,(R Z6837 u116 116),Z1826,Z1826⟩,Z2655,Z3880⟩,⟨⟨(R Z968 u84 84),Z5449,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1971,(R Z7202 u82 82),Z1971,Z1971⟩,(R u120 Z2907 120),(R (R Z4623 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4913 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u92 Z1377 92),Z5720,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2233,(R Z7518 u82 82),Z2233,Z2233⟩,Z3373⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5066 u48 48) u84 84) u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1743,Z6720,Z1743,Z1743⟩,⟨(R u63 Z2420 63),(R Z7844 u116 116),(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3713⟩,⟨⟨(R u7 Z710 7),Z5242,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1849,(R Z6867 u116 116),Z1849,Z1849⟩,Z2676,Z4083⟩,⟨⟨Z1056,(R (R Z5489 u48 48) u112 112),Z1056,Z1056⟩,⟨(R u71 Z2012 71),Z7267,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u57 Z2940 57),(R (R Z4733 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4774 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z5618 u48 48) u112 112),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u57 Z2095 57),(R Z7393 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z286,Z4964,Z286,Z286⟩,⟨(R u93 Z1580 93),Z5762,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2276,Z7608,Z2276,Z2276⟩,Z3458⟩,⟨⟨Z535,(R Z5129 u84 84),Z535,Z535⟩,⟨Z1768,Z6784,Z1768,Z1768⟩,(R u121 Z2550 121),Z3786⟩,⟨⟨Z772,Z5271,Z772,Z772⟩,⟨Z1909,Z6926,Z1909,Z1909⟩,Z2772,Z4231⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4833 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1177,(R (R Z5656 u48 48) u112 112),Z1177,Z1177⟩,⟨(R Z2162 u10 10),Z7463,(R Z2162 u10 10),(R Z2162 u10 10)⟩,(R u92 Z3116 92)⟩,⟨⟨(R u71 Z321 71),Z5006,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 Z1639 92),(R (R Z5797 u48 48) u112 112),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨Z2328,(R Z7716 u116 116),Z2328,Z2328⟩,Z3572⟩,⟨⟨(R u93 Z628 93),(R Z5155 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1814,(R Z6805 u82 82),Z1814,Z1814⟩,Z2613,Z3862⟩,⟨⟨Z877,Z5301,Z877,Z877⟩,⟨Z1951,(R Z7020 u116 116),Z1951,Z1951⟩,(R u126 Z2818 126),Z4530⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4883 u48 48) u76 76) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1341,Z5693,Z1341,Z1341⟩,⟨Z2212,Z7485,Z2212,Z2212⟩,Z3319⟩,⟨⟨(R u7 Z340 7),(R (R Z5037 u48 48) u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1704 65),(R (R Z5839 u48 48) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 Z2367 62),Z7814,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3663⟩,⟨⟨(R Z678 u10 10),Z5210,(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1830,Z6852,Z1830,Z1830⟩,Z2659,Z3884⟩,⟨⟨Z976,Z5465,Z976,Z976⟩,⟨Z1975,(R (R Z7213 u82 82) u116 116),Z1975,Z1975⟩,(R u120 Z2914 120),(R (R Z4651 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z4919 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u92 Z1427 92),Z5727,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2239,(R Z7542 u82 82),Z2239,Z2239⟩,Z3384⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z5071 u84 84),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1750,(R Z6750 u82 82),Z1750,Z1750⟩,(R (R Z2448 u112 112) u127 127),Z3722⟩,⟨⟨(R u7 Z723 7),Z5248,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1862,Z6875,Z1862,Z1862⟩,Z2686,(R (R Z4096 u48 48) u112 112)⟩,⟨⟨(R u93 Z1067 93),Z5588,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u71 Z2019 71),Z7273,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z2947 57),(R Z4740 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4778 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1146 7),(R (R Z5625 u48 48) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2119 121),(R Z7408 u82 82),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3047 121)⟩,⟨⟨Z291,Z4982,Z291,Z291⟩,⟨(R u93 Z1590 93),(R (R Z5768 u48 48) u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2291 u76 76) u112 112),Z7615,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3495⟩,⟨⟨(R Z543 u76 76),(R Z5134 u84 84),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1787,Z6789,Z1787,Z1787⟩,Z2572,Z3803⟩,⟨⟨Z787,Z5283,Z787,Z787⟩,⟨Z1920,(R Z6955 u82 82),Z1920,Z1920⟩,(R u62 Z2789 62),(R (R Z4442 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4844 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1196,Z5661,Z1196,Z1196⟩,⟨Z2173,Z7467,Z2173,Z2173⟩,(R u62 Z3193 62)⟩,⟨⟨(R u71 Z326 71),Z5015,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1656 u94 94),Z5803,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2336,Z7772,Z2336,Z2336⟩,Z3614⟩,⟨⟨(R u93 Z635 93),(R (R (R Z5165 u48 48) u84 84) u112 112),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1818,Z6814,Z1818,Z1818⟩,Z2632,Z3868⟩,⟨⟨Z926,Z5432,Z926,Z926⟩,⟨Z1956,(R Z7188 u82 82),Z1956,Z1956⟩,(R Z2848 u56 56),(R (R Z4562 u48 48) u112 112)⟩⟩,⟨⟨⟨Z158,(R Z4889 u76 76),Z158,Z158⟩,⟨(R Z1363 u28 28),Z5700,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2220,(R Z7494 u82 82),Z2220,Z2220⟩,Z3333⟩,⟨⟨(R u71 Z361 71),Z5043,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1723,(R (R Z5848 u48 48) u112 112),Z1723,Z1723⟩,⟨(R u126 Z2384 126),Z7826,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3675⟩,⟨⟨(R u74 Z685 74),Z5220,(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1834,Z6857,Z1834,Z1834⟩,(R Z2663 u116 116),(R (R Z3978 u76 76) u84 84)⟩,⟨⟨Z983,Z5473,Z983,Z983⟩,⟨(R u7 Z1990 7),Z7224,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u120 (R Z2926 u116 116) 120),(R (R Z4657 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4928,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R Z5734 u48 48) u112 112),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨Z2244,(R (R Z7550 u82 82) u116 116),Z2244,Z2244⟩,Z3422⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z5093 u84 84),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨Z1754,Z6756,Z1754,Z1754⟩,(R (R Z2452 u112 112) u127 127),Z3738⟩,⟨⟨(R u71 Z739 71),Z5254,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1868 u116 116),Z6880,(R Z1868 u116 116),(R Z1868 u116 116)⟩,(R Z2743 u61 61),(R Z4147 u84 84)⟩,⟨⟨Z1079,Z5594,Z1079,Z1079⟩,⟨Z2030,Z7283,Z2030,Z2030⟩,(R u121 Z2961 121),(R Z4746 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z4761 u48 48) u76 76) u84 84) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1101,Z5608,Z1101,Z1101⟩,⟨(R u120 Z2068 120),(R Z7290 u116 116),(R u120 Z2068 120),(R u120 Z2068 120)⟩,Z3018⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4933,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u62 Z1516 62),Z5743,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2252,(R (R Z7564 u82 82) u116 116),Z2252,Z2252⟩,Z3439⟩,⟨⟨(R u90 (R u74 Z485 74) 90),(R Z5119 u84 84),(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,⟨Z1759,Z6763,Z1759,Z1759⟩,(R u121 Z2535 121),Z3775⟩,⟨⟨(R u71 Z748 71),Z5262,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1879,Z6906,Z1879,Z1879⟩,Z2761,(R (R (R Z4163 u48 48) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4806 u48 48) u76 76) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1165 71),(R (R Z5632 u48 48) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2128 121),Z7419,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3069 u127 127)⟩,⟨⟨Z296,Z4987,Z296,Z296⟩,⟨Z1614,Z5777,Z1614,Z1614⟩,⟨Z2310,(R Z7630 u116 116),Z2310,Z2310⟩,Z3528⟩,⟨⟨Z564,(R Z5142 u84 84),Z564,Z564⟩,⟨Z1794,(R Z6794 u82 82),Z1794,Z1794⟩,Z2585,Z3830⟩,⟨⟨(R (R Z810 u76 76) u112 112),Z5290,(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1925,(R Z6980 u116 116),Z1925,Z1925⟩,(R u126 Z2806 126),(R (R Z4486 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4861 u48 48) u76 76) u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1217 120),Z5674,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2189,Z7475,Z2189,Z2189⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u71 Z331 71),Z5024,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1692 65),(R (R Z5819 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2346 u125 125),Z7798,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3619⟩,⟨⟨Z652,(R (R (R Z5174 u48 48) u84 84) u112 112),Z652,Z652⟩,⟨Z1823,Z6831,Z1823,Z1823⟩,Z2638,Z3877⟩,⟨⟨(R Z964 u84 84),Z5443,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1963,Z7199,Z1963,Z1963⟩,(R u120 Z2858 120),Z4602⟩⟩,⟨⟨⟨Z163,(R Z4909 u84 84),Z163,Z163⟩,⟨(R u92 Z1374 92),Z5715,(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨Z2226,(R Z7508 u82 82),Z2226,Z2226⟩,Z3353⟩,⟨⟨(R u71 Z367 71),(R Z5062 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1739,Z6689,Z1739,Z1739⟩,⟨Z2401,Z7837,Z2401,Z2401⟩,Z3708⟩,⟨⟨(R Z702 u94 94),Z5239,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1845,Z6864,Z1845,Z1845⟩,Z2670,(R (R (R Z4022 u48 48) u76 76) u112 112)⟩,⟨⟨Z1023,Z5482,Z1023,Z1023⟩,⟨(R u7 Z1997 7),Z7261,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2933 57),Z4679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4766 u76 76) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1123 u82 82) u94 94),Z5613,(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2083,(R Z7381 u116 116),Z2083,Z2083⟩,(R u57 Z3022 57)⟩,⟨⟨Z268,Z4958,Z268,Z268⟩,⟨(R u63 Z1562 63),Z5756,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2262,(R Z7586 u116 116),Z2262,Z2262⟩,Z3452⟩,⟨⟨Z503,(R Z5125 u84 84),Z503,Z503⟩,⟨Z1763,(R Z6779 u82 82),Z1763,Z1763⟩,(R u121 Z2544 121),Z3782⟩,⟨⟨Z761,Z5268,Z761,Z761⟩,⟨Z1902,Z6914,Z1902,Z1902⟩,(R Z2769 u125 125),Z4223⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4830 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1172 71),Z5638,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2159 u10 10),(R Z7442 u116 116),(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z318 71),(R (R Z4995 u48 48) u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R Z5789 u48 48) u112 112),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2320 u61 61),Z7708,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3546⟩,⟨⟨Z599,(R Z5149 u84 84),Z599,Z599⟩,⟨Z1805,(R Z6802 u82 82),Z1805,Z1805⟩,(R (R (R Z2610 u82 82) u116 116) u122 122),Z3859⟩,⟨⟨(R u65 Z856 65),(R (R Z5296 u48 48) u112 112),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1937,Z7012,Z1937,Z1937⟩,(R u126 (R u120 Z2813 120) 126),(R (R Z4526 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4876 u48 48) u76 76) u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z5688 u48 48) u112 112),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2200,(R Z7481 u116 116),Z2200,Z2200⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨(R u7 Z336 7),Z5032,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1700 65),Z5826,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2356 62),(R Z7810 u116 116),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3644⟩,⟨⟨(R Z675 u10 10),(R Z5185 u84 84),(R Z675 u10 10),(R Z675 u10 10)⟩,⟨Z1827,Z6838,Z1827,Z1827⟩,Z2656,Z3881⟩,⟨⟨Z971,Z5456,Z971,Z971⟩,⟨Z1972,(R Z7203 u82 82),Z1972,Z1972⟩,(R u120 Z2908 120),(R (R Z4624 u48 48) u112 112)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4914 u48 48) u84 84) u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1393 u89 89),Z5721,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2236,(R (R Z7520 u82 82) u116 116),Z2236,Z2236⟩,Z3376⟩,⟨⟨Z386,(R Z5067 u84 84),Z386,Z386⟩,⟨Z1744,Z6727,Z1744,Z1744⟩,⟨(R Z2423 u48 48),(R Z7849 u116 116),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3715⟩,⟨⟨(R u7 Z714 7),Z5243,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1855,Z6868,Z1855,Z1855⟩,Z2680,Z4087⟩,⟨⟨(R u93 Z1058 93),(R (R Z5490 u48 48) u112 112),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u71 Z2013 71),Z7268,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u57 Z2941 57),(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4775 u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5619,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨(R u121 Z2112 121),(R Z7398 u82 82),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3033 57)⟩,⟨⟨Z287,Z4979,Z287,Z287⟩,⟨(R u93 Z1581 93),Z5763,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2282,(R Z7610 u116 116),Z2282,Z2282⟩,Z3469⟩,⟨⟨Z538,(R (R (R Z5131 u48 48) u84 84) u112 112),Z538,Z538⟩,⟨Z1770,Z6785,Z1770,Z1770⟩,(R u121 Z2551 121),Z3787⟩,⟨⟨Z775,Z5272,Z775,Z775⟩,⟨Z1911,Z6938,Z1911,Z1911⟩,(R u62 Z2777 62),Z4331⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4834 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1182,Z5657,Z1182,Z1182⟩,⟨(R u74 Z2166 74),Z7464,(R u74 Z2166 74),(R u74 Z2166 74)⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u71 Z322 71),Z5007,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 Z1649 92),(R (R Z5798 u48 48) u112 112),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨Z2330,(R Z7728 u116 116),Z2330,Z2330⟩,Z3575⟩,⟨⟨Z629,(R (R (R Z5158 u48 48) u84 84) u112 112),Z629,Z629⟩,⟨Z1815,Z6807,Z1815,Z1815⟩,Z2619,Z3863⟩,⟨⟨Z887,Z5303,Z887,Z887⟩,⟨Z1952,(R Z7032 u116 116),Z1952,Z1952⟩,Z2825,Z4531⟩⟩,⟨⟨⟨Z141,(R (R (R Z4884 u48 48) u76 76) u112 112),Z141,Z141⟩,⟨Z1352,Z5694,Z1352,Z1352⟩,⟨Z2213,(R Z7486 u116 116),Z2213,Z2213⟩,Z3323⟩,⟨⟨(R u7 Z341 7),(R (R Z5038 u48 48) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1706,(R (R Z5841 u48 48) u112 112),Z1706,Z1706⟩,⟨(R u62 Z2368 62),Z7819,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3665⟩,⟨⟨(R u74 Z679 74),Z5214,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1831,Z6853,Z1831,Z1831⟩,(R Z2660 u116 116),Z3885⟩,⟨⟨Z977,(R (R Z5466 u48 48) u112 112),Z977,Z977⟩,⟨Z1976,Z7216,Z1976,Z1976⟩,(R u120 Z2920 120),(R (R Z4652 u48 48) u112 112)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z4925,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5728,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2240,(R (R Z7544 u82 82) u116 116),Z2240,Z2240⟩,Z3385⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z5089 u84 84),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1751,Z6751,Z1751,Z1751⟩,(R Z2449 u112 112),Z3733⟩,⟨⟨(R u7 Z725 7),(R (R Z5251 u48 48) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1865 u116 116),(R Z6876 u116 116),(R Z1865 u116 116),(R Z1865 u116 116)⟩,Z2719,(R Z4130 u84 84)⟩,⟨⟨Z1072,(R (R Z5591 u48 48) u112 112),Z1072,Z1072⟩,⟨(R u71 Z2021 71),Z7274,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R u57 Z2948 57) u61 61),(R Z4741 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4780 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1148 7),Z5626,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2121 121),(R (R Z7409 u82 82) u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z3048 121)⟩,⟨⟨Z292,Z4983,Z292,Z292⟩,⟨(R u93 Z1591 93),(R (R Z5769 u48 48) u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2292 u76 76),(R Z7616 u116 116),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3500⟩,⟨⟨(R Z544 u76 76),(R Z5136 u84 84),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1788,Z6790,Z1788,Z1788⟩,Z2576,Z3805⟩,⟨⟨Z798,(R (R Z5285 u48 48) u112 112),Z798,Z798⟩,⟨Z1921,(R Z6956 u82 82),Z1921,Z1921⟩,(R u62 Z2790 62),(R (R Z4443 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4845 u76 76),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1203,(R (R Z5665 u48 48) u112 112),Z1203,Z1203⟩,⟨(R u74 Z2175 74),Z7469,(R u74 Z2175 74),(R u74 Z2175 74)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u71 Z327 71),Z5016,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u1 Z1663 1),Z5807,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2339,(R Z7780 u116 116),Z2339,Z2339⟩,Z3615⟩,⟨⟨(R u93 Z637 93),(R Z5166 u84 84),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1819,Z6815,Z1819,Z1819⟩,Z2633,Z3873⟩,⟨⟨Z938,(R (R Z5436 u48 48) u112 112),Z938,Z938⟩,⟨Z1957,Z7189,Z1957,Z1957⟩,(R u120 Z2852 120),(R (R Z4564 u48 48) u112 112)⟩⟩,⟨⟨⟨Z159,(R Z4890 u76 76),Z159,Z159⟩,⟨(R Z1364 u28 28),Z5703,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2221,(R Z7497 u82 82),Z2221,Z2221⟩,Z3337⟩,⟨⟨(R u71 Z362 71),Z5047,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1724,Z5855,Z1724,Z1724⟩,⟨(R u126 Z2391 126),Z7827,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3677⟩,⟨⟨Z687,Z5235,Z687,Z687⟩,⟨Z1835,Z6858,Z1835,Z1835⟩,(R Z2664 u116 116),(R (R Z3979 u76 76) u84 84)⟩,⟨⟨Z986,(R (R Z5474 u48 48) u112 112),Z986,Z986⟩,⟨(R u7 Z1992 7),(R Z7225 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u120 (R Z2927 u116 116) 120),(R (R Z4658 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4929,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5736 u48 48) u112 112),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨Z2245,(R Z7557 u82 82),Z2245,Z2245⟩,Z3427⟩,⟨⟨(R u74 Z473 74),(R Z5094 u84 84),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨Z1755,Z6757,Z1755,Z1755⟩,Z2507,Z3739⟩,⟨⟨(R u71 Z740 71),Z5256,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1869 u116 116),(R Z6881 u116 116),(R Z1869 u116 116),(R Z1869 u116 116)⟩,(R Z2744 u61 61),(R Z4151 u84 84)⟩,⟨⟨Z1082,Z5596,Z1082,Z1082⟩,⟨(R Z2052 u48 48),(R Z7285 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R Z4747 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26170 ok26170)
