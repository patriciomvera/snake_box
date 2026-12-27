import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s32120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3892510731) (lf 7453376411968333201450) (lf 57349)) (node (lf 127005875364007) (lf 1080989262411497496) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695943) (lf 8855473083357955145782) (lf 1695943) (lf 1695943)) (node (lf 974931) (lf 8781541966586139164680) (lf 974931) (lf 974931))) (node (node (lf 13490069641) (lf 100064886702132) (lf 13490069641) (lf 13490069641)) (node (lf 1369155862660497424) (lf 1117012562409111580) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14967054487) (lf 8855464086054305038408) (lf 14967054487) (lf 14967054487)) (node (lf 3195139) (lf 891813890684928012) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 954873077803057163) (lf 1812111379) (lf 1812111379)) (node (lf 17114325151) (lf 1144034160575987756) (lf 17114325151) (lf 17114325151)) (node (lf 23623114846) (lf 9150639026026098540640) (lf 23623114846) (lf 23623114846)) (node (lf 3457325) (lf 101165002719252) (lf 3457325) (lf 3457325))) (node (node (lf 4228112411) (lf 119852807454744) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 1080987063388209204) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 62129454227529) (lf 7453160220494521352200) (lf 62129454227529) (lf 62129454227529)) (node (lf 3375457) (lf 891813891624452122) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335429) (lf 126453166161944) (lf 118760544862278) (lf 1335429)) (node (lf 101166882275464) (lf 119852807585820) (lf 101166882275464) (lf 101166882275464)) (node (lf 16174915785) (lf 1144024264971190330) (lf 16174915785) (lf 16174915785)) (node (lf 958517) (lf 7453151215494289850380) (lf 958517) (lf 958517))) (node (node (lf 81000833945388945089052676) (lf 126452897726516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282388643) (lf 1117024657037197340) (lf 12282388643) (lf 12282388643)) (node (lf 14564368585) (lf 9150593979034708475980) (lf 14564368585) (lf 14564368585)) (node (lf 3293449) (lf 7453160227091591118868) (lf 3293449) (lf 3293449))) (node (node (lf 46731190542357) (lf 981901273039798283) (lf 46731190542357) (lf 46731190542357)) (node (lf 5033730115) (lf 1026920777309929524) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 9372063014101892137072) (lf 15369789603) (lf 15369789603)) (node (lf 3359035) (lf 6272586621870053474326) (lf 3359035) (lf 3359035))) (node (node (lf 18144022470681) (lf 112155286732824) (lf 18144022470681) (lf 18144022470681)) (node (lf 110514274869385) (lf 1144046255204073524) (lf 110514274869385) (lf 110514274869385)) (node (lf 129207851638955) (lf 6493974564656153624584) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359083) (lf 7305793446681575456800) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630585349) (lf 109960491499548) (lf 909835983359918150) (lf 4630585349)) (node (lf 26941055131661) (lf 954863182198259740) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 1117019159478976570) (lf 6107603027) (lf 6107603027)) (node (lf 16577781943) (lf 828747003226963980) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302673) (lf 900819985864507403) (lf 1302673) (lf 1302673)) (node (lf 105015777091751) (lf 954863182198259756) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558295504352788506) (lf 8855464092651374805076) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227927) (lf 6272613642368306118676) (lf 3227927) (lf 3227927))) (node (node (lf 10256632915856606773254) (lf 1053962168901124186) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55530505183301) (lf 1008916274136809524) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369781412) (lf 6272523563778688778248) (lf 15369781412) (lf 15369781412)) (node (lf 3227975) (lf 891813891356016662) (lf 3227975) (lf 3227975))) (node (node (lf 6644097059) (lf 125351036928024) (lf 6644097059) (lf 6644097059)) (node (lf 58829979607107) (lf 8855337975369133785142) (lf 58829979607107) (lf 58829979607107)) (node (lf 140203907735787) (lf 7231871349203642138632) (lf 140203907735787) (lf 140203907735787)) (node (lf 3375481) (lf 101166076461092) (lf 3375481) (lf 3375481)))) (node (node (node (lf 73735) (lf 9328607276) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 1026930672914726940) (lf 7449600047) (lf 7449600047)) (node (lf 12544308434414017740820) (lf 8634031099575349706824) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1720444884563640414) (lf 6272640659568023879692) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 3288473613) (lf 1116992772206690358) (lf 3288473613) (lf 3288473613)) (node (lf 16711622839) (lf 1035937872303685676) (lf 16711622839) (lf 16711622839)) (node (lf 15101321435) (lf 9150612001129799385178) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 972868788909555732) (lf 3277089) (lf 3277089))) (node (node (lf 119857371897994) (lf 1080989264223535204) (lf 119857371897994) (lf 119857371897994)) (node (lf 125907571875973) (lf 1008922871206674484) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941351) (lf 7231790284410349322248) (lf 135805726941351) (lf 135805726941351)) (node (lf 3391829) (lf 6493974574551758274586) (lf 3391829) (lf 3391829))) (node (node (lf 15369281699) (lf 1144026463994478616) (lf 15369281699) (lf 15369281699)) (node (lf 182524098199564) (lf 8412697182392592056374) (lf 182524098199564) (lf 182524098199564)) (node (lf 9372026984762366017710) (lf 855785093397463048) (lf 9372026984762366017710) (lf 9372026984762366017710)) (node (lf 3359103) (lf 972881984257245222) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 548869) (lf 112159514787864) (lf 8781559999676346351658) (lf 548869)) (node (lf 11208532105) (lf 1117019159478976536) (lf 11208532105) (lf 11208532105)) (node (lf 14966972619) (lf 9150666024534118629430) (lf 14966972619) (lf 14966972619)) (node (lf 679987) (lf 1071931485487693832) (lf 679987) (lf 679987))) (node (node (lf 221195) (lf 109960491499572) (lf 221195) (lf 221195)) (node (lf 1450129) (lf 1117015860944044060) (lf 1450129) (lf 1450129)) (node (lf 14967005335) (lf 8855473093253559795784) (lf 14967005335) (lf 14967005335)) (node (lf 3318163) (lf 855760901994168332) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 1026930672914726923) (lf 12013707411) (lf 12013707411)) (node (lf 1564857) (lf 1144039658134208556) (lf 1564857) (lf 1564857)) (node (lf 123710025179297) (lf 9371981942711529554020) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244337) (lf 7305793440084505690132) (lf 3244337) (lf 3244337))) (node (node (lf 6375858207) (lf 136347495137304) (lf 6375858207) (lf 6375858207)) (node (lf 15503794375) (lf 1053967664244621364) (lf 15503794375) (lf 15503794375)) (node (lf 13282160193960349040712) (lf 5903651732698609958920) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3490145) (lf 7305649331493499338784) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597575) (lf 136347495104523) (lf 111063023288394) (lf 1597575)) (node (lf 32438613270563) (lf 100059182432284) (lf 32438613270563) (lf 32438613270563)) (node (lf 16174915729) (lf 1035947767908483130) (lf 16174915729) (lf 16174915729)) (node (lf 8121147447) (lf 8781316788803793485836) (lf 8121147447) (lf 8121147447))) (node (node (lf 112159850864778) (lf 128652189450292) (lf 112159850864778) (lf 112159850864778)) (node (lf 1387172460461703204) (lf 109955995041836) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711885001) (lf 9150666036628746534988) (lf 16711885001) (lf 16711885001)) (node (lf 3244301) (lf 5903651739295679725588) (lf 3244301) (lf 3244301))) (node (node (lf 83418980732527781374738436) (lf 1035944471588290644) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 14161584323) (lf 1116992771199516724) (lf 14161584323) (lf 14161584323)) (node (lf 15772442819) (lf 891789699885613068) (lf 15772442819) (lf 15772442819)) (node (lf 3506491) (lf 828750302432985110) (lf 3506491) (lf 3506491))) (node (node (lf 87046200935750735069642768) (lf 128649974415384) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14564270277) (lf 1008906378532044854) (lf 14564270277) (lf 14564270277)) (node (lf 129207784521898) (lf 7305631303900850290696) (lf 129207784521898) (lf 129207784521898)) (node (lf 3539307) (lf 909815092638990368) (lf 3539307) (lf 3539307)))) (node (node (node (lf 4630814725) (lf 125353654517788) (lf 122060287049822) (lf 4630814725)) (node (lf 1351106279510458380) (lf 1053942375476805660) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1745107) (lf 1144046255204073530) (lf 1745107) (lf 1745107)) (node (lf 1693419988264583272) (lf 972862191302819852) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1433739) (lf 954863185621057590) (lf 1433739) (lf 1433739)) (node (lf 105015642841239) (lf 1080963973643681836) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 9150621005030519259220) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195163) (lf 7305631310497920057364) (lf 3195163) (lf 3195163))) (node (node (lf 819742003734659206) (lf 1117012563684425818) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 55530505150469) (lf 1080973869248479284) (lf 55530505150469) (lf 55530505150469)) (node (lf 1892455) (lf 7453115184498247565320) (lf 1892455) (lf 1892455)) (node (lf 3457353) (lf 1071957876451164182) (lf 3457353) (lf 3457353))) (node (node (lf 15235063971) (lf 918844280247222296) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385788735498) (lf 8043699250522946633782) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192058063) (lf 6494019600652427411464) (lf 132507192058063) (lf 132507192058063)) (node (lf 3473785) (lf 7231889380094826070054) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1122439) (lf 112159514787884) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 1117002666804314140) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 8265123239698251857992) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884494345342271550) (lf 747674510937079820) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 9731940489) (lf 125351036928011) (lf 9731940489) (lf 9731940489)) (node (lf 1414164371814629418) (lf 954875276826345516) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101321375) (lf 9371981937213971415130) (lf 15101321375) (lf 15101321375)) (node (lf 3162407) (lf 972870987932844052) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 1144039658134208523) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 1080980466318344244) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 8191020976244990836744) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539285) (lf 7453205266386399789082) (lf 3539285) (lf 3539285))) (node (node (lf 10846928735012479320070) (lf 1035944469373550616) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13758980237) (lf 9371927874227233570870) (lf 13758980237) (lf 13758980237)) (node (lf 9372022478413690945710) (lf 118759604944904) (lf 9372022478413690945710) (lf 9372022478413690945710)) (node (lf 3539327) (lf 118758396723238) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 548875) (lf 119855827861528) (lf 855780693203468336) (lf 548875)) (node (lf 12416589989) (lf 1117024657037197336) (lf 12416589989) (lf 12416589989)) (node (lf 16040845519) (lf 954873077803057210) (lf 16040845519) (lf 16040845519)) (node (lf 2023603) (lf 6051198665889813790732) (lf 2023603) (lf 2023603))) (node (node (lf 1269899) (lf 116557561364532) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 1080989262411497500) (lf 1466419) (lf 1466419)) (node (lf 16577519767) (lf 9150639012831959007304) (lf 16577519767) (lf 16577519767)) (node (lf 3482023) (lf 909804097522712588) (lf 3482023) (lf 3482023))) (node (node (lf 14161207443) (lf 1080973871060746312) (lf 14161207443) (lf 14161207443)) (node (lf 12819308705) (lf 1117021358502264876) (lf 12819308705) (lf 12819308705)) (node (lf 1859683) (lf 9372026978707803340900) (lf 1859683) (lf 1859683)) (node (lf 3391797) (lf 8191246162823429537812) (lf 3391797) (lf 3391797))) (node (node (lf 14966595743) (lf 109955994976280) (lf 14966595743) (lf 14966595743)) (node (lf 1646665) (lf 1053968763756265524) (lf 1646665) (lf 1646665)) (node (lf 1630363545429098570) (lf 6493947543058389352456) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3424613) (lf 972870988738150432) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335443) (lf 9328492572) (lf 972886383914434622) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 125351036878876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 16175079569) (lf 1035951066443415610) (lf 16175079569) (lf 16175079569)) (node (lf 17114800375) (lf 6493929530858903093260) (lf 17114800375) (lf 17114800375))) (node (node (lf 647185) (lf 136347495333899) (lf 647185) (lf 647185)) (node (lf 1499191) (lf 123151745187884) (lf 1499191) (lf 1499191)) (node (lf 1117015867454554312) (lf 9371927890719907987540) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3244303) (lf 6493947549655459119124) (lf 3244303) (lf 3244303))) (node (node (lf 116558232961156) (lf 1117009263874179083) (lf 116558232961156) (lf 116558232961156)) (node (lf 14161633475) (lf 125351036928052) (lf 14161633475) (lf 14161633475)) (node (lf 57731139264581) (lf 130854232694894) (lf 57731139264581) (lf 57731139264581)) (node (lf 3309887) (lf 6272631657866327261206) (lf 3309887) (lf 3309887))) (node (node (lf 15100813471) (lf 100059450884120) (lf 15100813471) (lf 15100813471)) (node (lf 972888033719779464) (lf 1116992771199549494) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 69826572574827) (lf 6272631650169745866760) (lf 69826572574827) (lf 69826572574827)) (node (lf 3408241) (lf 828755800930730020) (lf 3408241) (lf 3408241)))) (node (node (node (lf 13221568645) (lf 136347495137287) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 109955995090972) (lf 3288719399) (lf 3288719399)) (node (lf 1794259) (lf 8412634141893413404744) (lf 1794259) (lf 1794259)) (node (lf 16712122584) (lf 828750301761896460) (lf 16712122584) (lf 16712122584))) (node (node (lf 1695879) (lf 981884783653765174) (lf 1695879) (lf 1695879)) (node (lf 7010591510958326464662) (lf 123151745237036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410617757850) (lf 9372026969911710318676) (lf 120410617757850) (lf 120410617757850)) (node (lf 3391773) (lf 720657311219318804) (lf 3391773) (lf 3391773))) (node (node (lf 18143619751945) (lf 1035951068658057312) (lf 18143619751945) (lf 18143619751945)) (node (lf 125907571876035) (lf 1008918473160097844) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731273252903) (lf 5534689829625983565832) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293515) (lf 882787997316579350) (lf 3293515) (lf 3293515))) (node (node (lf 12013887651) (lf 1026930672914726936) (lf 12013887651) (lf 12013887651)) (node (lf 8043708269824413548682) (lf 9371864823832450269238) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 140203773485287) (lf 972870987127537672) (lf 140203773485287) (lf 140203773485287)) (node (lf 3219847) (lf 855785095410728998) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122313) (lf 131950724382764) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 1008922871206674460) (lf 12819226791) (lf 12819226791)) (node (lf 972894631594852500) (lf 8855419050058031251528) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140203773386943) (lf 7453250294686092181516) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10805715081) (lf 128649974464523) (lf 10805715081) (lf 10805715081)) (node (lf 69823216705591) (lf 1117004865827602476) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587355) (lf 9150666044325327929434) (lf 17114587355) (lf 17114587355)) (node (lf 3309863) (lf 972874286467776532) (lf 3309863) (lf 3309863))) (node (node (lf 1279038238836817932) (lf 1117021358502264843) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412670170696942895236) (lf 1026940568519524404) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 5903633718300100444168) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473755) (lf 6493992588950267789338) (lf 3473755) (lf 3473755))) (node (node (lf 88859811120685952352403462) (lf 1026940568519524376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1695823) (lf 9150593966940080570422) (lf 1695823) (lf 1695823)) (node (lf 1657386792662138928) (lf 7305766411889671651336) (lf 1657386792662138928) (lf 1657386792662138928)) (node (lf 9059926040) (lf 101166479114282) (lf 9059926040) (lf 9059926040))))) (node (node (node (node (lf 77978150488493595035746308) (lf 123151744958475) (lf 104465953521726) (lf 77978150488493595035746308)) (node (lf 828759099600830600) (lf 100059182366748) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15101190345) (lf 1035937872303685690) (lf 15101190345) (lf 15101190345)) (node (lf 135255098540210) (lf 828743704692031500) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 24740957921293) (lf 123154362794036) (lf 24740957921293) (lf 24740957921293)) (node (lf 3557187603) (lf 1117019159478976540) (lf 3557187603) (lf 3557187603)) (node (lf 1108004269683425430) (lf 8855392030659290234956) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3178761) (lf 6124994653782087483412) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 1117004866834595916) (lf 1220629) (lf 1220629)) (node (lf 1450145) (lf 900819985864507444) (lf 1450145) (lf 1450145)) (node (lf 6913024035) (lf 9372026979807314968678) (lf 6913024035) (lf 6913024035)) (node (lf 3522869) (lf 999917874464931860) (lf 3522869) (lf 3522869))) (node (node (lf 12819095703) (lf 139646432804888) (lf 12819095703) (lf 12819095703)) (node (lf 57729259970569) (lf 1080992560946430004) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355938164155175485482) (lf 972862191034384392) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3424615) (lf 118759605141536) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1089541) (lf 100064618266652) (lf 891820485338775620) (lf 1089541)) (node (lf 1053937981793255562) (lf 136347495333916) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1080987069697327248) (lf 1035953265466703930) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 17114783975) (lf 5903651734897633214476) (lf 17114783975) (lf 17114783975))) (node (node (lf 647215) (lf 100059450884107) (lf 647215) (lf 647215)) (node (lf 11437512784544503578662) (lf 131948911951916) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 50033349713947) (lf 8855446078252865290324) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195157) (lf 7453178241490100633620) (lf 3195157) (lf 3195157))) (node (node (lf 84022336846697872777953286) (lf 1008926169741606923) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 46734412128323) (lf 136347495383092) (lf 46734412128323) (lf 46734412128323)) (node (lf 13134604253569890156580) (lf 5534653800828964536328) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3195205) (lf 6494019608349008805910) (lf 3195205) (lf 3195205))) (node (node (lf 2617548835) (lf 1116992771199516696) (lf 2617548835) (lf 2617548835)) (node (lf 50032947060803) (lf 8265042165009354391606) (lf 50032947060803) (lf 50032947060803)) (node (lf 110620845065368920025317422) (lf 972867688592605192) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3391859) (lf 8781415881189735350308) (lf 3391859) (lf 3391859)))) (node (node (node (lf 11074183301) (lf 9060122668) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 918844280247222300) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 9150503904843137646664) (lf 14698569875) (lf 14698569875)) (node (lf 16711876792) (lf 972865489837752332) (lf 16711876792) (lf 16711876792))) (node (node (lf 7600842271574581133446) (lf 1026920777309929483) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651826838) (lf 918844280247222316) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701915) (lf 8855446081551400173658) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522845) (lf 972867689397911572) (lf 3522845) (lf 3522845))) (node (node (lf 85232590831888008332066826) (lf 1117015862219309152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 117111747322053) (lf 1080976068271767604) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143526599) (lf 6272559592575707807752) (lf 131407143526599) (lf 131407143526599)) (node (lf 3457357) (lf 999881587628425238) (lf 3457357) (lf 3457357))) (node (node (lf 55528357404707) (lf 1117002666804314136) (lf 55528357404707) (lf 55528357404707)) (node (lf 8634058124478159274122) (lf 8634031089679745056822) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140203773485231) (lf 7305703361494888349704) (lf 140203773485231) (lf 140203773485231)) (node (lf 3441021) (lf 118759605190694) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9740205138888510980100) (lf 136348770959404) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62125695672337) (lf 1117009263874179100) (lf 62125695672337) (lf 62125695672337)) (node (lf 14564352199) (lf 8634085142770878251080) (lf 14564352199) (lf 14564352199)) (node (lf 140203706269886) (lf 7010555458514021908492) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 1319057) (lf 136347495383051) (lf 1319057) (lf 1319057)) (node (lf 12819292335) (lf 1117009263874179116) (lf 12819292335) (lf 12819292335)) (node (lf 17114587343) (lf 8855464099248444571744) (lf 17114587343) (lf 17114587343)) (node (lf 3244331) (lf 891813891221798932) (lf 3244331) (lf 3244331))) (node (node (lf 2214846487) (lf 1144050654123114616) (lf 2214846487) (lf 2214846487)) (node (lf 12027628456416746422278) (lf 1144034160575987764) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66528037642343) (lf 6493929528659879837704) (lf 66528037642343) (lf 66528037642343)) (node (lf 3244383) (lf 828755800259641370) (lf 3244383) (lf 3244383))) (node (node (lf 12282355879) (lf 1026943867054456856) (lf 12282355879) (lf 12282355879)) (node (lf 6375989319) (lf 8855464076158700388406) (lf 6375989319) (lf 6375989319)) (node (lf 16175186096) (lf 8781532959386884407304) (lf 16175186096) (lf 16175186096)) (node (lf 9060122648) (lf 855777394668585002) (lf 9060122648) (lf 9060122648)))))) (node (node (node (node (node (lf 90117) (lf 9328607256) (lf 891806191687614506) (lf 90117)) (node (lf 8486322024707295297670) (lf 1117018059967332376) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1827023) (lf 9371981917422762115126) (lf 1827023) (lf 1827023)) (node (lf 974899) (lf 8191264170624869285896) (lf 974899) (lf 974899))) (node (node (lf 900799099506311300) (lf 3892740107) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1450159) (lf 1026943867054456860) (lf 1450159) (lf 1450159)) (node (lf 14564253847) (lf 9150611991234194735176) (lf 14564253847) (lf 14564253847)) (node (lf 3227907) (lf 101164465848332) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 954873081494143048) (lf 1812127763) (lf 1812127763)) (node (lf 140200551833775) (lf 1080987063388209196) (lf 140200551833775) (lf 140200551833775)) (node (lf 193520556818464) (lf 9372063005305799114848) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522861) (lf 1071957876316946452) (lf 3522861) (lf 3522861))) (node (node (lf 6375596059) (lf 125351036682264) (lf 6375596059) (lf 6375596059)) (node (lf 127007083520195) (lf 1117015860944044084) (lf 127007083520195) (lf 127007083520195)) (node (lf 66527500738633) (lf 972859992011096072) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408225) (lf 101165405372442) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597573) (lf 128652189450264) (lf 108864000032838) (lf 1597573)) (node (lf 101166882259080) (lf 123151745122332) (lf 101166882259080) (lf 101166882259080)) (node (lf 13758963857) (lf 1117004865827602490) (lf 13758963857) (lf 13758963857)) (node (lf 2023543) (lf 972858892767887372) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 126450682724363) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12282388627) (lf 1144046255204073500) (lf 12282388627) (lf 12282388627)) (node (lf 16711885013) (lf 9150611993433217990732) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 972859992816402452) (lf 3326217) (lf 3326217))) (node (node (lf 46732801155093) (lf 1008922873824018516) (lf 46732801155093) (lf 46732801155093)) (node (lf 5033746499) (lf 1035927976698888244) (lf 5033746499) (lf 5033746499)) (node (lf 15772475619) (lf 747672312786239496) (lf 15772475619) (lf 15772475619)) (node (lf 3391803) (lf 972862191973908502) (lf 3391803) (lf 3391803))) (node (node (lf 18143888220177) (lf 119852807651352) (lf 18143888220177) (lf 18143888220177)) (node (lf 14564270279) (lf 1144050653250650164) (lf 14564270279) (lf 14564270279)) (node (lf 130857656139978) (lf 828750301493461000) (lf 130857656139978) (lf 130857656139978)) (node (lf 3391851) (lf 882793494874718240) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409392645) (lf 116557292929052) (lf 999917877820375110) (lf 1409392645)) (node (lf 24741897609229) (lf 981884780365135900) (lf 24741897609229) (lf 24741897609229)) (node (lf 5704933395) (lf 1144040757645852730) (lf 5704933395) (lf 5704933395)) (node (lf 2023607) (lf 7010456379322219577356) (lf 2023607) (lf 2023607))) (node (node (lf 1433745) (lf 900819990360948790) (lf 1433745) (lf 1433745)) (node (lf 105015777091735) (lf 981884780365135916) (lf 105015777091735) (lf 105015777091735)) (node (lf 12765570287405265141786) (lf 9150611997831264501844) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277079) (lf 6493974571253223391252) (lf 3277079) (lf 3277079))) (node (node (lf 10671546515) (lf 1080983766665396314) (lf 10671546515) (lf 10671546515)) (node (lf 55531042054213) (lf 1026930672914726964) (lf 55531042054213) (lf 55531042054213)) (node (lf 125909249589412) (lf 6493884492663606050824) (lf 125909249589412) (lf 125909249589412)) (node (lf 3260743) (lf 118759605059606) (lf 3260743) (lf 3260743))) (node (node (lf 11208532131) (lf 126450682773528) (lf 11208532131) (lf 11208532131)) (node (lf 99739700883462732043010058) (lf 9150485880549023481910) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192090831) (lf 7305658325498614562824) (lf 132507192090831) (lf 132507192090831)) (node (lf 3408249) (lf 118758262505508) (lf 3408249) (lf 3408249)))) (node (node (node (lf 188423) (lf 109955994976263) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 1035937872303685660) (lf 11879702699) (lf 11879702699)) (node (lf 1531287650685190164) (lf 8855392028460266979400) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1720444884563640382) (lf 828753600296828940) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214731785) (lf 1116992772475125814) (lf 2214731785) (lf 2214731785)) (node (lf 2039993) (lf 1053952271081603116) (lf 2039993) (lf 2039993)) (node (lf 140202833862875) (lf 9371972930014716657754) (lf 140202833862875) (lf 140202833862875)) (node (lf 3293473) (lf 747678908983590932) (lf 3293473) (lf 3293473))) (node (node (lf 981871590588432522) (lf 1117018060974129252) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125908377247941) (lf 1026937269984591924) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143297191) (lf 7305577260705321746440) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424597) (lf 828750302701420570) (lf 3424597) (lf 3424597))) (node (node (lf 15369281669) (lf 981901273039798296) (lf 15369281669) (lf 15369281669)) (node (lf 1495237412451287052) (lf 8486484158687564480566) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8855513644349823500462) (lf 882806691161735176) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3383707) (lf 882796793409601574) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286727) (lf 116557292929048) (lf 118758665158698) (lf 286727)) (node (lf 12416589991) (lf 1144040757645852696) (lf 12416589991) (lf 12416589991)) (node (lf 16040714443) (lf 9372026953419035902006) (lf 16040714443) (lf 16040714443)) (node (lf 13651122103079349665842) (lf 5534689831825006821388) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 352267) (lf 112159514787892) (lf 352267) (lf 352267)) (node (lf 1974449) (lf 1144037459110920220) (lf 1974449) (lf 1974449)) (node (lf 14161600663) (lf 9150620998433449492552) (lf 14161600663) (lf 14161600663)) (node (lf 3326211) (lf 7453376395475658784780) (lf 3326211) (lf 3326211))) (node (node (lf 14161191059) (lf 1026930675532202056) (lf 14161191059) (lf 14161191059)) (node (lf 1564849) (lf 1053968763756265516) (lf 1564849) (lf 1564849)) (node (lf 15101321377) (lf 8855491123045232099428) (lf 15101321377) (lf 15101321377)) (node (lf 3260721) (lf 882786897804951572) (lf 3260721) (lf 3260721))) (node (node (lf 10805829787) (lf 139646432673816) (lf 10805829787) (lf 10805829787)) (node (lf 15503777987) (lf 1080989262411497524) (lf 15503777987) (lf 15503777987)) (node (lf 1925227) (lf 6051225685288554807304) (lf 1925227) (lf 1925227)) (node (lf 3514795) (lf 828753601639006240) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 136348770959384) (lf 14497022056) (lf 1204363)) (node (lf 58827831877675) (lf 109955995041820) (lf 58827831877675) (lf 58827831877675)) (node (lf 16175079625) (lf 1117012562409111610) (lf 16175079625) (lf 16175079625)) (node (lf 8523800679) (lf 5682272791614206427148) (lf 8523800679) (lf 8523800679))) (node (node (lf 112159649513604) (lf 131950724382772) (lf 112159649513604) (lf 112159649513604)) (node (lf 1387172460461703188) (lf 112155286732844) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123709622493385) (lf 9372062994310682837068) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260685) (lf 6051225691885624573972) (lf 3260685) (lf 3260685))) (node (node (lf 10000416900) (lf 1053958868151468043) (lf 10000416900) (lf 10000416900)) (node (lf 15235326147) (lf 1144014369366392884) (lf 15235326147) (lf 15235326147)) (node (lf 15772442787) (lf 118756651999244) (lf 15772442787) (lf 15772442787)) (node (lf 3522875) (lf 7305631311597431685142) (lf 3522875) (lf 3522875))) (node (node (lf 10625756950164884652048) (lf 131948911951896) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13490495625) (lf 1026920777309962294) (lf 13490495625) (lf 13490495625)) (node (lf 1071985919098699946) (lf 7453205256490795139080) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3285391) (lf 118757994070048) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9463472261) (lf 126453166161948) (lf 130856380121192) (lf 9463472261)) (node (lf 1351104630041640972) (lf 1080963973643681820) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14698586323) (lf 1144050653250650170) (lf 14698586323) (lf 14698586323)) (node (lf 206716307161204) (lf 693631315408535564) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1695883) (lf 954863182198259723) (lf 1695883) (lf 1695883)) (node (lf 100617327796375) (lf 1116992771199516716) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060489244874) (lf 9371981933915436531796) (lf 122060489244874) (lf 122060489244874)) (node (lf 3244315) (lf 7453205263087864905748) (lf 3244315) (lf 3244315))) (node (node (lf 18143619768341) (lf 1144034161180262490) (lf 18143619768341) (lf 18143619768341)) (node (lf 97926090784102505085681668) (lf 1117002666804314164) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391796839) (lf 972854494452875272) (lf 65428391796839) (lf 65428391796839)) (node (lf 3162443) (lf 7305766419586253045782) (lf 3162443) (lf 3162443))) (node (node (lf 11476983971) (lf 954873077803057176) (lf 11476983971) (lf 11476983971)) (node (lf 129206375243971) (lf 8412634131997808754742) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192058031) (lf 828755799051681800) (lf 132507192058031) (lf 132507192058031)) (node (lf 3506553) (lf 7453250308979743342630) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1237127) (lf 116557292929068) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 1144024264971190300) (lf 11745452199) (lf 11745452199)) (node (lf 119311307415701) (lf 8412697192288196706376) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204310388959) (lf 8781397853597086302220) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805715085) (lf 125353654517818) (lf 10805715085) (lf 10805715085)) (node (lf 1414164371814629402) (lf 1026932871938015276) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 140202833862863) (lf 8855491117547673960538) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211559) (lf 765693307493105684) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 1080990363735162982) (lf 18143888187405) (lf 18143888187405)) (node (lf 8412670172896167502018) (lf 1117009263874179124) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1071983720075411622) (lf 666607518621007880) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3359067) (lf 972865490777276442) (lf 3359067) (lf 3359067))) (node (node (lf 10847144907794593103878) (lf 1080980466318344216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 112713566560397) (lf 8412724203990356328502) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 999900281473581064) (lf 1974385) (lf 1974385)) (node (lf 9059893259) (lf 828759099868315690) (lf 9059893259) (lf 9059893259))))) (node (node (node (node (lf 286739) (lf 119852807421963) (lf 882802290967740464) (lf 286739)) (node (lf 11879620745) (lf 1144046255204073496) (lf 11879620745) (lf 11879620745)) (node (lf 13893214409) (lf 981894675969933370) (lf 13893214409) (lf 13893214409)) (node (lf 1859795) (lf 6124985642184786214924) (lf 1859795) (lf 1859795))) (node (node (lf 1400971) (lf 119855827861556) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 1117018059967332380) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568621060294) (lf 9150666034429723279432) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3514795) (lf 118756651892748) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 1117002667811340360) (lf 12013756563) (lf 12013756563)) (node (lf 12819243169) (lf 1117024657037197356) (lf 12819243169) (lf 12819243169)) (node (lf 6913040483) (lf 9372063007504822370404) (lf 6913040483) (lf 6913040483)) (node (lf 3424565) (lf 891794097059708948) (lf 3424565) (lf 3424565))) (node (node (lf 10671579287) (lf 112155286667288) (lf 10671579287) (lf 10671579287)) (node (lf 57729259987013) (lf 1080990361923141684) (lf 57729259987013) (lf 57729259987013)) (node (lf 1630363545429098538) (lf 828747002958528520) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3457381) (lf 7305703374689027883040) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 9060122652) (lf 118760007335998) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 126450682724380) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1080987069697327304) (lf 1080987063388209210) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16712130791) (lf 828744804203675660) (lf 16712130791) (lf 16712130791))) (node (node (lf 385031) (lf 136348770959412) (lf 385031) (lf 385031)) (node (lf 34638307680295) (lf 125351036878892) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794139) (lf 8412724220483030745172) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 828747003763834900) (lf 3260687) (lf 3260687))) (node (node (lf 116558232961156) (lf 1117009265149542484) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235375299) (lf 126450682773556) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 107759992111172) (lf 57731139018789) (lf 57731139018789)) (node (lf 3350935) (lf 6493992586751244533782) (lf 3350935) (lf 3350935))) (node (node (lf 15100813457) (lf 900819985864507416) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 7527172402059630149686) (lf 1663051) (lf 1663051)) (node (lf 62129856929839) (lf 6493992579054663139336) (lf 62129856929839) (lf 62129856929839)) (node (lf 3457393) (lf 7453250307880231714852) (lf 3457393) (lf 3457393)))) (node (node (node (lf 10000375941) (lf 136348502523932) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 123151745237020) (lf 4228259887) (lf 4228259887)) (node (lf 1728707) (lf 8486421118188385828936) (lf 1728707) (lf 1728707)) (node (lf 16712122552) (lf 7010483400919983849484) (lf 16712122552) (lf 16712122552))) (node (node (lf 1433759) (lf 1008906381149601846) (lf 1433759) (lf 1433759)) (node (lf 9076653869361651925158) (lf 126450682773548) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999919527894007962) (lf 9372062998708729348180) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3440925) (lf 6272631656766815633428) (lf 3440925) (lf 3440925))) (node (node (lf 1269787) (lf 1080987064931844192) (lf 1269787) (lf 1269787)) (node (lf 117111747289283) (lf 1026932871938015284) (lf 117111747289283) (lf 117111747289283)) (node (lf 61029808136231) (lf 5682263782215928414216) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 972886381230080022) (lf 3342667) (lf 3342667))) (node (node (lf 15235113123) (lf 1035937872303685656) (lf 15235113123) (lf 15235113123)) (node (lf 8634004080183119200394) (lf 8265096208204882935862) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407411994831) (lf 8191120055436793167880) (lf 131407411994831) (lf 131407411994831)) (node (lf 3375485) (lf 882806693175001126) (lf 3375485) (lf 3375485)))) (node (node (node (lf 40133852209157) (lf 136347495268359) (lf 40133852209157) (lf 40133852209157)) (node (lf 16040452263) (lf 1026937269984591900) (lf 16040452263) (lf 16040452263)) (node (lf 117112082825364) (lf 9150566955237920948296) (lf 117112082825364) (lf 117112082825364)) (node (lf 140204243271902) (lf 972870987395973132) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 11879456905) (lf 131948912001035) (lf 11879456905) (lf 11879456905)) (node (lf 11732412989545260630046) (lf 1144026463994478636) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 14967070879) (lf 9372026973210245202010) (lf 14967070879) (lf 14967070879)) (node (lf 3326247) (lf 792714905257377812) (lf 3326247) (lf 3326247))) (node (node (lf 1279039888305586188) (lf 1117021359777448042) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 8412670172895966150788) (lf 1035947767908483124) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129454243941) (lf 6051207670890045292552) (lf 62129454243941) (lf 62129454243941)) (node (lf 3490139) (lf 828752501724708890) (lf 3490139) (lf 3490139))) (node (node (lf 11745419427) (lf 1035947767908483096) (lf 11745419427) (lf 11745419427)) (node (lf 5302214727) (lf 9371954895824997842998) (lf 5302214727) (lf 5302214727)) (node (lf 202317723713584) (lf 7305793433487435923464) (lf 202317723713584) (lf 202317723713584)) (node (lf 9328361496) (lf 1071957877793341482) (lf 9328361496) (lf 9328361496))))) (node (node (node (node (lf 1106053) (lf 125353386082328) (lf 891820490707484740) (lf 1106053)) (node (lf 101166882275492) (lf 109955994976284) (lf 101166882275492) (lf 101166882275492)) (node (lf 16174932169) (lf 1053952271081603130) (lf 16174932169) (lf 16174932169)) (node (lf 991349) (lf 7010429357724455305228) (lf 991349) (lf 991349))) (node (node (lf 24740957888517) (lf 123154631229492) (lf 24740957888517) (lf 24740957888517)) (node (lf 3959873587) (lf 1144040757645852700) (lf 3959873587) (lf 3959873587)) (node (lf 1108007568620961942) (lf 9150539935839179931724) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3211529) (lf 6493929535256949604372) (lf 3211529) (lf 3211529))) (node (node (lf 29139004465171) (lf 1117004865827602443) (lf 29139004465171) (lf 29139004465171)) (node (lf 12416589985) (lf 918834384642424884) (lf 12416589985) (lf 12416589985)) (node (lf 15504023779) (lf 9372063008604333998182) (lf 15504023779) (lf 15504023779)) (node (lf 3359031) (lf 118757188763668) (lf 3359031) (lf 3359031))) (node (node (lf 14966579351) (lf 100059182432280) (lf 14966579351) (lf 14966579351)) (node (lf 1477237857281671176) (lf 1117021358502264884) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 131407411962059) (lf 693629116385280008) (lf 131407411962059) (lf 131407411962059)) (node (lf 3228009) (lf 999900283084193824) (lf 3228009) (lf 3228009)))) (node (node (node (lf 872488965) (lf 100064886702108) (lf 118760409989188) (lf 872488965)) (node (lf 128654538793098) (lf 139646432870428) (lf 128654538793098) (lf 128654538793098)) (node (lf 1080987069697294480) (lf 1080989262411497530) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 2089207) (lf 6051225687487578062860) (lf 2089207) (lf 2089207))) (node (node (lf 81605370723245044590002182) (lf 100064886734902) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 136347495333932) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275530) (lf 9150593983432754987092) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227925) (lf 972862191839690772) (lf 3227925) (lf 3227925))) (node (node (lf 10256524826167014998022) (lf 1026940570868416602) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 55530505150531) (lf 918844280247222324) (lf 55530505150531) (lf 55530505150531)) (node (lf 13134604255219358924836) (lf 5682227753418909384712) (lf 13134604255219358924836) (lf 13134604255219358924836)) (node (lf 3342661) (lf 7453250300183650320406) (lf 3342661) (lf 3342661))) (node (node (lf 2885984291) (lf 1144014369366392856) (lf 2885984291) (lf 2885984291)) (node (lf 58829040083011) (lf 8412616117599299239990) (lf 58829040083011) (lf 58829040083011)) (node (lf 110621361578709332299202606) (lf 8191093033839028895752) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 3424627) (lf 7453277329477995986980) (lf 3424627) (lf 3424627)))) (node (node (node (lf 13221666949) (lf 9328558124) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 954873077803057180) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 8043735289215570313288) (lf 1744981) (lf 1744981)) (node (lf 3113076) (lf 7453223273088327909388) (lf 3113076) (lf 3113076))) (node (node (lf 1187857) (lf 1035927978913873974) (lf 1187857) (lf 1187857)) (node (lf 9076653868811560468630) (lf 954873077803057196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12913153249393756454942) (lf 9150593986731289870426) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178785) (lf 738671709728833556) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897410068490) (lf 1144037459715145824) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840344261) (lf 1117004865827602484) (lf 125907840344261) (lf 125907840344261)) (node (lf 131407143526567) (lf 6493920521460625080328) (lf 131407143526567) (lf 131407143526567)) (node (lf 3490125) (lf 6051252716781923729434) (lf 3490125) (lf 3490125))) (node (node (lf 55528894341157) (lf 1144024264971190296) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 8855392018564662329398) (lf 1679437) (lf 1679437)) (node (lf 140203773452495) (lf 972874285662470152) (lf 140203773452495) (lf 140203773452495)) (node (lf 3473789) (lf 999900283486847014) (lf 3473789) (lf 3473789)))) (node (node (node (lf 9740205143286557491204) (lf 139646432804875) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1369121227842879504) (lf 1144030862041055260) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14564352151) (lf 9150593976835685220424) (lf 14564352151) (lf 14564352151)) (node (lf 1148553160883421374) (lf 972874285930905612) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1450129) (lf 136348770959418) (lf 1450129) (lf 1450129)) (node (lf 12819292319) (lf 1144030862041055276) (lf 12819292319) (lf 12819292319)) (node (lf 17114587295) (lf 9371972933313251541088) (lf 17114587295) (lf 17114587295)) (node (lf 3260715) (lf 909828289731313684) (lf 3260715) (lf 3260715))) (node (node (lf 4228128799) (lf 2953019416) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 1026943867054456884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129454243913) (lf 828744803935240200) (lf 62129454243913) (lf 62129454243913)) (node (lf 3277151) (lf 7010528444612839030810) (lf 3277151) (lf 3277151))) (node (node (lf 15503581351) (lf 1080987063388209176) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 9150611981338590085174) (lf 7449731143) (lf 7449731143)) (node (lf 974965) (lf 7453376393276635529224) (lf 974965) (lf 974965)) (node (lf 9328558104) (lf 8781505956480817807402) (lf 9328558104) (lf 9328558104)))))) (node (node (node (node (node (lf 155653) (lf 109960223064088) (lf 8781541985277836836906) (lf 155653)) (node (lf 11879637157) (lf 1144039658134208536) (lf 11879637157) (lf 11879637157)) (node (lf 1958095) (lf 8855491097756464660534) (lf 1958095) (lf 1958095)) (node (lf 811091) (lf 909801898499457032) (lf 811091) (lf 811091))) (node (node (lf 1138699) (lf 9328607284) (lf 1138699) (lf 1138699)) (node (lf 16174686383) (lf 1035951066443415580) (lf 16174686383) (lf 16174686383)) (node (lf 16577667223) (lf 9371972920119112007752) (lf 16577667223) (lf 16577667223)) (node (lf 3252619) (lf 1071957875780075532) (lf 3252619) (lf 3252619))) (node (node (lf 10134659219) (lf 981894679258415176) (lf 10134659219) (lf 10134659219)) (node (lf 140200551833759) (lf 1117015860944044076) (lf 140200551833759) (lf 140200551833759)) (node (lf 23623114784) (lf 8855473108646722584676) (lf 23623114784) (lf 23623114784)) (node (lf 3178801) (lf 7305766418486741418004) (lf 3178801) (lf 3178801))) (node (node (lf 4228112407) (lf 126450682527768) (lf 4228112407) (lf 4228112407)) (node (lf 13893181639) (lf 1144037459110920244) (lf 13893181639) (lf 13893181639)) (node (lf 66528037642313) (lf 8191029983444245594120) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440993) (lf 882790196339834906) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1204359) (lf 131950724382744) (lf 1071965575314260038) (lf 1204359)) (node (lf 1400875) (lf 136347495268380) (lf 1400875) (lf 1400875)) (node (lf 16175079629) (lf 1008922871206674490) (lf 16175079629) (lf 16175079629)) (node (lf 8523817079) (lf 8191020978444014092300) (lf 8523817079) (lf 8523817079))) (node (node (lf 79174300680324) (lf 126453166161972) (lf 79174300680324) (lf 79174300680324)) (node (lf 100067571941522) (lf 1144050653250650140) (lf 100067571941522) (lf 100067571941522)) (node (lf 15101272265) (lf 9371972922318135263308) (lf 15101272265) (lf 15101272265)) (node (lf 3178765) (lf 8191029990041315360788) (lf 3178765) (lf 3178765))) (node (node (lf 46731190509573) (lf 1008922874092453972) (lf 46731190509573) (lf 46731190509573)) (node (lf 13356277955) (lf 1053942375476805684) (lf 13356277955) (lf 13356277955)) (node (lf 15504007363) (lf 666609718516678668) (lf 15504007363) (lf 15504007363)) (node (lf 3440955) (lf 6272613643467817746454) (lf 3440955) (lf 3440955))) (node (node (lf 53328528777241) (lf 125351036878872) (lf 53328528777241) (lf 53328528777241)) (node (lf 13490512009) (lf 900819985864540214) (lf 13490512009) (lf 13490512009)) (node (lf 130857656139946) (lf 7010483398720960593928) (lf 130857656139946) (lf 130857656139946)) (node (lf 3441003) (lf 972886381901168672) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483134469) (lf 116553869918219) (lf 118760544206918) (lf 2483134469)) (node (lf 26941055082509) (lf 1026920777309929500) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107586627) (lf 1117021358502264890) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 7305604284502109274124) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 918834388870463542) (lf 1695889) (lf 1695889)) (node (lf 101717107859607) (lf 1026920777309929516) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 9371972926716181774420) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293463) (lf 828750302298767380) (lf 3293463) (lf 3293463))) (node (node (lf 12282159251) (lf 1117012563415990362) (lf 12282159251) (lf 12282159251)) (node (lf 55531042086981) (lf 1035937872303685684) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909249589412) (lf 828739306377019400) (lf 125909249589412) (lf 125909249589412)) (node (lf 3293511) (lf 999900282413105174) (lf 3293511) (lf 3293511))) (node (node (lf 11476967587) (lf 131948912001048) (lf 11476967587) (lf 11476967587)) (node (lf 99740291179273090748661770) (lf 9371846809433940754486) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132507192090799) (lf 7453232278088559411208) (lf 132507192090799) (lf 132507192090799)) (node (lf 3424633) (lf 828755801064947750) (lf 3424633) (lf 3424633)))) (node (node (node (lf 319495) (lf 109960223064108) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 1053952271081603100) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530437) (lf 9150539933640156676168) (lf 119311307530437) (lf 119311307530437)) (node (lf 1720444884563509310) (lf 7305658327697637818380) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3288473609) (lf 116553870163979) (lf 3288473609) (lf 3288473609)) (node (lf 34638576115739) (lf 1080973869248479276) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101321423) (lf 8634112174264247173210) (lf 15101321423) (lf 15101321423)) (node (lf 3195173) (lf 6494019607249497178132) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236565) (lf 1117018059967332363) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289221) (lf 1035944469373550644) (lf 117111747289221) (lf 117111747289221)) (node (lf 135805189808295) (lf 7453151213295266594824) (lf 135805189808295) (lf 135805189808295)) (node (lf 3473749) (lf 7010483408616565243930) (lf 3473749) (lf 3473749))) (node (node (lf 125355399856260) (lf 1008922871206674456) (lf 125355399856260) (lf 125355399856260)) (node (lf 182524098150412) (lf 8855419040162426601526) (lf 182524098150412) (lf 182524098150412)) (node (lf 9372026984762365821102) (lf 891813890416492552) (lf 9372026984762365821102) (lf 9372026984762365821102)) (node (lf 3408255) (lf 972886382303821862) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 155659) (lf 116553869885451) (lf 101166881767472) (lf 155659)) (node (lf 11879637129) (lf 1117021358502264856) (lf 11879637129) (lf 11879637129)) (node (lf 14966972615) (lf 9372062982216054931510) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 5682263784414951669772) (lf 2023651) (lf 2023651))) (node (node (lf 614411) (lf 116557292929076) (lf 614411) (lf 614411)) (node (lf 16174686353) (lf 1035953265466703900) (lf 16174686353) (lf 16174686353)) (node (lf 14966907031) (lf 9371981927318366765128) (lf 14966907031) (lf 14966907031)) (node (lf 3416479) (lf 891789699013197836) (lf 3416479) (lf 3416479))) (node (node (lf 10403111059) (lf 1035937874518523976) (lf 10403111059) (lf 10403111059)) (node (lf 1564833) (lf 1080990361923141676) (lf 1564833) (lf 1564833)) (node (lf 15101272225) (lf 9150639028225121796196) (lf 15101272225) (lf 15101272225)) (node (lf 3309873) (lf 7453376399873705295892) (lf 3309873) (lf 3309873))) (node (node (lf 10805829783) (lf 3490021400) (lf 10805829783) (lf 10805829783)) (node (lf 15503843527) (lf 1117018059967332404) (lf 15503843527) (lf 15503843527)) (node (lf 61030076801099) (lf 6125012661583527231496) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375461) (lf 7305658338692754096160) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335435) (lf 139647037456408) (lf 130854232637544) (lf 1335435)) (node (lf 58827831894059) (lf 119852807651356) (lf 58827831894059) (lf 58827831894059)) (node (lf 15101141137) (lf 1144034160575987770) (lf 15101141137) (lf 15101141137)) (node (lf 8523800631) (lf 6051207673089068548108) (lf 8523800631) (lf 8523800631))) (node (node (lf 253969) (lf 136347495333895) (lf 253969) (lf 253969)) (node (lf 11363716796102272647188) (lf 116553870114860) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 136904298930389) (lf 8412697198885266473044) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162383) (lf 6125012668180596998164) (lf 3162383) (lf 3162383))) (node (node (lf 116558232961156) (lf 1080980468130512980) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624729795) (lf 109955995090996) (lf 13624729795) (lf 13624729795)) (node (lf 8634112179769926238370) (lf 765696606900404250) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244351) (lf 972865490508840982) (lf 3244351) (lf 3244351))) (node (node (lf 10625756950164884619280) (lf 136347495333912) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 119310502109321) (lf 1053942375476838454) (lf 119310502109321) (lf 119310502109321)) (node (lf 1957999) (lf 972865489569316872) (lf 1957999) (lf 1957999)) (node (lf 3309935) (lf 999887085186564128) (lf 3309935) (lf 3309935)))) (node (node (node (lf 10000343173) (lf 128652189450268) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 1116992771199516700) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 7822338331533634011208) (lf 14295916739) (lf 14295916739)) (node (lf 206716307144808) (lf 6125039685380314759180) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 1302663) (lf 954863185889493046) (lf 1302663) (lf 1302663)) (node (lf 105015642742935) (lf 1144014369366392876) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244826) (lf 9150639019429028773972) (lf 122060489244826) (lf 122060489244826)) (node (lf 3277083) (lf 972865490374623252) (lf 3277083) (lf 3277083))) (node (node (lf 13745439023113) (lf 1144034161448697946) (lf 13745439023113) (lf 13745439023113)) (node (lf 97926681115941660810297348) (lf 1144024264971190324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029942616135) (lf 8190984947447971807240) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195211) (lf 972881983183503382) (lf 3195211) (lf 3195211))) (node (node (lf 12013854883) (lf 981894675969933336) (lf 12013854883) (lf 12013854883)) (node (lf 129207314784459) (lf 8486421108292781178934) (lf 129207314784459) (lf 129207314784459)) (node (lf 140203907735759) (lf 7305676339897124077576) (lf 140203907735759) (lf 140203907735759)) (node (lf 3539321) (lf 8781415882289246978086) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1368199) (lf 119856096297004) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 1117004865827602460) (lf 12819226795) (lf 12819226795)) (node (lf 118761551708356) (lf 8486484168583169130568) (lf 118761551708356) (lf 118761551708356)) (node (lf 140204310388927) (lf 828755799320117260) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 11879456909) (lf 126450682773515) (lf 11879456909) (lf 11879456909)) (node (lf 1414162721943142426) (lf 1035940071326973996) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 140202833862815) (lf 9150639022727563657306) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227943) (lf 8781415872393642328084) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635348) (lf 1117019160485757030) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 7822338331541218279556) (lf 1144030862041055284) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1108012517094375590) (lf 8781316786604770230280) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3391835) (lf 720660609754202138) (lf 3391835) (lf 3391835))) (node (node (lf 10847144912192639614982) (lf 1117009263874179096) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758931085) (lf 8486511180285328752694) (lf 13758931085) (lf 13758931085)) (node (lf 62129856913457) (lf 101164197412872) (lf 62129856913457) (lf 62129856913457)) (node (lf 100064886702087) (lf 972874287944171562) (lf 100064886702087) (lf 100064886702087))))) (node (node (node (node (lf 548883) (lf 119856096296984) (lf 972886382974910512) (lf 548883)) (node (lf 12416491657) (lf 1144050653250650136) (lf 12416491657) (lf 12416491657)) (node (lf 15101190349) (lf 1008916274136809530) (lf 15101190349) (lf 15101190349)) (node (lf 1859763) (lf 6272559594774731063308) (lf 1859763) (lf 1859763))) (node (node (lf 1663115) (lf 119852807651339) (lf 1663115) (lf 1663115)) (node (lf 3959857203) (lf 1144039658134208540) (lf 3959857203) (lf 3959857203)) (node (lf 999917878626533526) (lf 9372026963314640552008) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3547567) (lf 1071975467966119948) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 1117002668079775816) (lf 14161240211) (lf 14161240211)) (node (lf 1515697) (lf 1144050653250650156) (lf 1515697) (lf 1515697)) (node (lf 7181475939) (lf 9150639029324633423974) (lf 7181475939) (lf 7181475939)) (node (lf 3473717) (lf 972888580119150612) (lf 3473717) (lf 3473717))) (node (node (lf 12819095707) (lf 116553870049304) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 1117019159478976564) (lf 40136939708425) (lf 40136939708425)) (node (lf 1630363545428901930) (lf 7305604282303086018568) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3506533) (lf 855785095008075808) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 3489890315) (lf 972886384317087812) (lf 1597603)) (node (lf 90068884532267569981440010) (lf 128649974415388) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1008919579920498832) (lf 1117015860944044090) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2040055) (lf 7305586270103599759372) (lf 2040055) (lf 2040055))) (node (node (lf 385055) (lf 139647037456436) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 126450682724396) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909905947) (lf 8486511196778003169364) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293455) (lf 7010456383720266088468) (lf 3293455) (lf 3293455))) (node (node (lf 14228299908) (lf 1144030862041055243) (lf 14228299908) (lf 14228299908)) (node (lf 1613893) (lf 128649974464564) (lf 1613893) (lf 1613893)) (node (lf 13134604255219359170628) (lf 108859503738950) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3547567) (lf 972867689532129302) (lf 3547567) (lf 3547567))) (node (node (lf 123156108132496) (lf 1026920777309929496) (lf 123156108132496) (lf 123156108132496)) (node (lf 50033081294923) (lf 7822320307239519846454) (lf 50033081294923) (lf 50033081294923)) (node (lf 69826572574823) (lf 7305649318299359805448) (lf 69826572574823) (lf 69826572574823)) (node (lf 3482023) (lf 972870989006585892) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074117765) (lf 136347495137291) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 131948912001052) (lf 7449485359) (lf 7449485359)) (node (lf 1728659) (lf 8633995070778330677320) (lf 1728659) (lf 1728659)) (node (lf 136905708208312) (lf 7305631306099873546252) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1695903) (lf 1008906381418037302) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651925142) (lf 131948912001068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 8412724223781565628506) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 6493992585651732906004) (lf 3473693) (lf 3473693))) (node (node (lf 50031738724379) (lf 1117015861950873696) (lf 50031738724379) (lf 50031738724379)) (node (lf 125907840311491) (lf 1035940071326974004) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 5903624711100845686792) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375437) (lf 891795196571336726) (lf 3375437) (lf 3375437))) (node (node (lf 8338730055520019054755) (lf 1053952271081603096) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8634058124478226456714) (lf 8412670160794827784246) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411994799) (lf 8781415865796572561416) (lf 131407411994799) (lf 131407411994799)) (node (lf 3391869) (lf 891813892429758502) (lf 3391869) (lf 3391869)))) (node (node (node (lf 9739988966106397196292) (lf 136348502523948) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16040583343) (lf 1035944469373550620) (lf 16040583343) (lf 16040583343)) (node (lf 118761551593620) (lf 9371927884122838220872) (lf 118761551593620) (lf 118761551593620)) (node (lf 140204243271870) (lf 765688909446594572) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 1187977) (lf 131950724382778) (lf 1187977) (lf 1187977)) (node (lf 11732696719070564040734) (lf 981901273039798316) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 140202699612367) (lf 9372063002007264231514) (lf 140202699612367) (lf 140202699612367)) (node (lf 3162411) (lf 855785094202769428) (lf 3162411) (lf 3162411))) (node (node (lf 1302559) (lf 1117024658312331376) (lf 1302559) (lf 1302559)) (node (lf 8412670172896167501956) (lf 1080983764853276724) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500755045) (lf 6124994647185017716744) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539291) (lf 738675008263716890) (lf 3539291) (lf 3539291))) (node (node (lf 12282290339) (lf 1117012562409111576) (lf 12282290339) (lf 12282290339)) (node (lf 6375989323) (lf 8486529194683838267446) (lf 6375989323) (lf 6375989323)) (node (lf 202317723664432) (lf 972885280778911752) (lf 202317723664432) (lf 202317723664432)) (node (lf 9060057112) (lf 7231979454286396899370) (lf 9060057112) (lf 9060057112))))) (node (node (node (node (lf 1138821) (lf 125353654517784) (lf 107764488405060) (lf 1138821)) (node (lf 96768164659336) (lf 112155286667292) (lf 96768164659336) (lf 96768164659336)) (node (lf 16175079631) (lf 1080973869248479290) (lf 16175079631) (lf 16175079631)) (node (lf 958565) (lf 7231790286609372577804) (lf 958565) (lf 958565))) (node (node (lf 42334217805837) (lf 125351036878859) (lf 42334217805837) (lf 42334217805837)) (node (lf 3959840803) (lf 1080992560946429980) (lf 3959840803) (lf 3959840803)) (node (lf 1108007568218308758) (lf 9150566957436944203852) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3227913) (lf 828744804740546580) (lf 3227913) (lf 3227913))) (node (node (lf 46731190509587) (lf 1117004867103031372) (lf 46731190509587) (lf 46731190509587)) (node (lf 104465954111648) (lf 981884780365135924) (lf 104465954111648) (lf 104465954111648)) (node (lf 15772459235) (lf 9150666053121420951658) (lf 15772459235) (lf 15772459235)) (node (lf 3408183) (lf 999880488116797460) (lf 3408183) (lf 3408183))) (node (node (lf 14966841503) (lf 3892740120) (lf 14966841503) (lf 14966841503)) (node (lf 13490512069) (lf 1144042956669141044) (lf 13490512069) (lf 13490512069)) (node (lf 131407411962027) (lf 6125039683181291503624) (lf 131407411962027) (lf 131407411962027)) (node (lf 3309929) (lf 101165808025632) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1409359877) (lf 9328607260) (lf 999906876395864132) (lf 1409359877)) (node (lf 128654337392778) (lf 100059450884124) (lf 128654337392778) (lf 128654337392778)) (node (lf 1080987069563076752) (lf 1117018059967332410) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 17114783927) (lf 6125012663782550487052) (lf 17114783927) (lf 17114783927))) (node (node (lf 1187979) (lf 900819985864507399) (lf 1187979) (lf 1187979)) (node (lf 101717107957927) (lf 900819985864507436) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558297154224275482) (lf 9371954912317672259668) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3162391) (lf 6051252713483388846100) (lf 3162391) (lf 3162391))) (node (node (lf 10256632912558071889926) (lf 1026940568519524363) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 55531042021443) (lf 954873077803057204) (lf 55531042021443) (lf 55531042021443)) (node (lf 125909316706469) (lf 5903588682303826657288) (lf 125909316706469) (lf 125909316706469)) (node (lf 3162439) (lf 972870988067061782) (lf 3162439) (lf 3162439))) (node (node (lf 2886000675) (lf 109955995090968) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 8486403093894271664182) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361574202983892762670) (lf 8781388844198808289288) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (node (lf 3473779) (lf 972874287541518372) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221798021) (lf 100064886702124) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 981894675969933340) (lf 4228243495) (lf 4228243495)) (node (lf 1531287650685304900) (lf 8412670170690432434248) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2089087) (lf 972867688861040652) (lf 2089087) (lf 2089087))) (node (node (lf 1140957193) (lf 1053942377691824182) (lf 1140957193) (lf 1140957193)) (node (lf 1515703) (lf 981894675969933356) (lf 1515703) (lf 1515703)) (node (lf 12913288357932668928030) (lf 9371954915616207143002) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3211553) (lf 828753600833699860) (lf 3211553) (lf 3211553))) (node (node (lf 120407194820755) (lf 1035953267681312868) (lf 120407194820755) (lf 120407194820755)) (node (lf 125908377215173) (lf 1144026463994478644) (lf 125908377215173) (lf 125908377215173)) (node (lf 127008828350631) (lf 828743704423596040) (lf 127008828350631) (lf 127008828350631)) (node (lf 3539277) (lf 6125039693076896153626) (lf 3539277) (lf 3539277))) (node (node (lf 55528357404677) (lf 954875276826345496) (lf 55528357404677) (lf 55528357404677)) (node (lf 42336231399437) (lf 9150539923744552026166) (lf 42336231399437) (lf 42336231399437)) (node (lf 140203773452463) (lf 8191147077034557440008) (lf 140203773452463) (lf 140203773452463)) (node (lf 3506557) (lf 101166210678822) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9740205143287027277830) (lf 100064618266676) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11216124826914795126800) (lf 1026940568519524380) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14967054535) (lf 8486529204579442917448) (lf 14967054535) (lf 14967054535)) (node (lf 3162371) (lf 792710507210866700) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 139646432919563) (lf 1204243) (lf 1204243)) (node (lf 17114325175) (lf 1035947767908483116) (lf 17114325175) (lf 17114325175)) (node (lf 9371954918371161129118) (lf 9150621011627589025888) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3375405) (lf 118759605043220) (lf 3375405) (lf 3375405))) (node (node (lf 6375612447) (lf 3489890328) (lf 6375612447) (lf 6375612447)) (node (lf 12027736542807803314182) (lf 1035951066443415604) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500755017) (lf 7231799291609604079624) (lf 66527500755017) (lf 66527500755017)) (node (lf 3318163) (lf 8781415875692177211418) (lf 3318163) (lf 3318163))) (node (node (lf 15503646887) (lf 1117015860944044056) (lf 15503646887) (lf 15503646887)) (node (lf 7449862223) (lf 9371972910223507357750) (lf 7449862223) (lf 7449862223)) (node (lf 958563) (lf 972886380290555912) (lf 958563) (lf 958563)) (node (lf 100064618266648) (lf 7305793452179133595690) (lf 100064618266648) (lf 100064618266648)))))) (node (node (node (node (node (lf 286725) (lf 109960491499544) (lf 909820590197129258) (lf 286725)) (node (lf 12416508069) (lf 1080990361923141656) (lf 12416508069) (lf 12416508069)) (node (lf 13893198023) (lf 9150639002936354357302) (lf 13893198023) (lf 13893198023)) (node (lf 811059) (lf 118756383457288) (lf 811059) (lf 811059))) (node (node (lf 106507) (lf 109960223064116) (lf 106507) (lf 106507)) (node (lf 16174686383) (lf 1080987063388209180) (lf 16174686383) (lf 16174686383)) (node (lf 14967005383) (lf 8634112164368642523208) (lf 14967005383) (lf 14967005383)) (node (lf 3260675) (lf 7231979437793722482700) (lf 3260675) (lf 3260675))) (node (node (lf 10403094675) (lf 1008916276754251848) (lf 10403094675) (lf 10403094675)) (node (lf 1144019320927797406) (lf 1117018059967332396) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15101321433) (lf 9150621013826612281444) (lf 15101321433) (lf 15101321433)) (node (lf 3211569) (lf 972881983049285652) (lf 3211569) (lf 3211569))) (node (node (lf 6375596055) (lf 131948911755288) (lf 6375596055) (lf 6375596055)) (node (lf 127007486189767) (lf 1035953265466703924) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860044900) (lf 675614717875765256) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473761) (lf 118757591416858) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1335431) (lf 136348502523928) (lf 118760813297738) (lf 1335431)) (node (lf 32438747504683) (lf 139646432804892) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101173905) (lf 1117009263874179130) (lf 15101173905) (lf 15101173905)) (node (lf 8121147495) (lf 666609717644263436) (lf 8121147495) (lf 8121147495))) (node (node (lf 918813498284261508) (lf 128651921014836) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1387137825643986964) (lf 100059182432300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16711950553) (lf 9150639015030982262860) (lf 16711950553) (lf 16711950553)) (node (lf 3195149) (lf 675621314945531924) (lf 3195149) (lf 3195149))) (node (node (lf 46732801187861) (lf 1026937272601968724) (lf 46732801187861) (lf 46732801187861)) (node (lf 13624713411) (lf 1080963973643681844) (lf 13624713411) (lf 13624713411)) (node (lf 15504007331) (lf 101164465954828) (lf 15504007331) (lf 15504007331)) (node (lf 3473723) (lf 6493974572352735019030) (lf 3473723) (lf 3473723))) (node (node (lf 10625473221738958618640) (lf 126450682724376) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 119310502125705) (lf 954863182198292534) (lf 119310502125705) (lf 119310502125705)) (node (lf 130857655943338) (lf 7231844327605877866504) (lf 130857655943338) (lf 130857655943338)) (node (lf 3457387) (lf 891800694129475616) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630683653) (lf 116557561364508) (lf 118760812642378) (lf 4630683653)) (node (lf 1351106279510458404) (lf 1035927976698888220) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6107586579) (lf 1117024657037197370) (lf 6107586579) (lf 6107586579)) (node (lf 1693419988264583272) (lf 7453178237092054122508) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1302667) (lf 954863182198259719) (lf 1302667) (lf 1302667)) (node (lf 105015642841255) (lf 1035927976698888236) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 8855473099850629562452) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326231) (lf 7010483405318030360596) (lf 3326231) (lf 3326231))) (node (node (lf 12282224791) (lf 1117012562409111563) (lf 12282224791) (lf 12282224791)) (node (lf 46734412128261) (lf 1053952271081603124) (lf 46734412128261) (lf 46734412128261)) (node (lf 15369535652) (lf 7305541231908302716936) (lf 15369535652) (lf 15369535652)) (node (lf 3342663) (lf 101165136936982) (lf 3342663) (lf 3342663))) (node (node (lf 12013838499) (lf 136347495383064) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385855918090) (lf 7822338321638029361206) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 140203907735783) (lf 8191102041038283653128) (lf 140203907735783) (lf 140203907735783)) (node (lf 3449251) (lf 7010528451209908797478) (lf 3449251) (lf 3449251)))) (node (node (node (lf 581639) (lf 112159246352428) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 1080973869248479260) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530389) (lf 9371900862525073948744) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720444884026638398) (lf 7453232280287582666764) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 3288604689) (lf 119852807700491) (lf 3288604689) (lf 3288604689)) (node (lf 34638576050203) (lf 1117002666804314156) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114603743) (lf 8855473103149164445786) (lf 17114603743) (lf 17114603743)) (node (lf 3227941) (lf 828755799856988180) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236557) (lf 1117018061242564708) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311429) (lf 1053958868151468084) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365720846534) (lf 972858892499451912) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3490133) (lf 7305631313796454940698) (lf 3490133) (lf 3490133))) (node (node (lf 30239724199971) (lf 1026937269984591896) (lf 30239724199971) (lf 30239724199971)) (node (lf 13758980293) (lf 9150566945342316298294) (lf 13758980293) (lf 13758980293)) (node (lf 9372026984762097385646) (lf 909828288926007304) (lf 9372026984762097385646) (lf 9372026984762097385646)) (node (lf 3506559) (lf 891803992664358950) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 286731) (lf 116557561364504) (lf 7231979457584931782704) (lf 286731)) (node (lf 12416508041) (lf 1144042956669141016) (lf 12416508041) (lf 12416508041)) (node (lf 16040714439) (lf 918844280247222330) (lf 16040714439) (lf 16040714439)) (node (lf 2023635) (lf 5903624713299868942348) (lf 2023635) (lf 2023635))) (node (node (lf 1155211) (lf 116553870114827) (lf 1155211) (lf 1155211)) (node (lf 16174686353) (lf 1053967664244621340) (lf 16174686353) (lf 16174686353)) (node (lf 16577716375) (lf 8855491107652069310536) (lf 16577716375) (lf 16577716375)) (node (lf 3449251) (lf 8781541968785162420236) (lf 3449251) (lf 3449251))) (node (node (lf 12013723795) (lf 1035937874786959432) (lf 12013723795) (lf 12013723795)) (node (lf 12819308721) (lf 1117019159478976556) (lf 12819308721) (lf 12819308721)) (node (lf 123709958062240) (lf 9150666049822886068324) (lf 123709958062240) (lf 123709958062240)) (node (lf 3375413) (lf 972886381095862292) (lf 3375413) (lf 3375413))) (node (node (lf 12819112095) (lf 3892674584) (lf 12819112095) (lf 12819112095)) (node (lf 8486430125394151096454) (lf 1144039658134208564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 6272586614173472079880) (lf 61030076604459) (lf 61030076604459)) (node (lf 3391845) (lf 972868789714862112) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597579) (lf 9060057116) (lf 882809987549134910) (lf 1597579)) (node (lf 58827831861283) (lf 123151745187868) (lf 58827831861283) (lf 58827831861283)) (node (lf 16174882961) (lf 1026943867054456890) (lf 16174882961) (lf 16174882961)) (node (lf 7986798647) (lf 6272568601973985820684) (lf 7986798647) (lf 7986798647))) (node (node (lf 385041) (lf 136348502523956) (lf 385041) (lf 385041)) (node (lf 1387172460461588500) (lf 119852807651372) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 136903762026697) (lf 9150566961834990714964) (lf 136903762026697) (lf 136903762026697)) (node (lf 3211535) (lf 6272586620770541846548) (lf 3211535) (lf 3211535))) (node (node (lf 14228299922) (lf 1117009264881107028) (lf 14228299922) (lf 14228299922)) (node (lf 15235342531) (lf 123151745237044) (lf 15235342531) (lf 15235342531)) (node (lf 1876069) (lf 1071950177655177258) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 720658410730946582) (lf 3277119) (lf 3277119))) (node (node (lf 10625756950164750401552) (lf 139646432870424) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 14564270217) (lf 1080963973643714614) (lf 14564270217) (lf 14564270217)) (node (lf 62129856929895) (lf 720650714149552136) (lf 62129856929895) (lf 62129856929895)) (node (lf 3342703) (lf 828753601907441700) (lf 3342703) (lf 3342703)))) (node (node (node (lf 11074084997) (lf 131950724382748) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 1144014369366392860) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 8043699260418551283784) (lf 14295916691) (lf 14295916691)) (node (lf 136905775325369) (lf 6272613637970259607564) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1433735) (lf 981884780365135883) (lf 1433735) (lf 1433735)) (node (lf 135802505322663) (lf 109955995090988) (lf 135802505322663) (lf 135802505322663)) (node (lf 122060489179290) (lf 9150666041026793046100) (lf 122060489179290) (lf 122060489179290)) (node (lf 3293467) (lf 8191075026037589147668) (lf 3293467) (lf 3293467))) (node (node (lf 18143619768329) (lf 1026943869403299936) (lf 18143619768329) (lf 18143619768329)) (node (lf 117111478853827) (lf 981896874993221684) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029942616103) (lf 8781280757807751200776) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244363) (lf 7305793441184017317910) (lf 3244363) (lf 3244363))) (node (node (lf 15235080355) (lf 1008916274136809496) (lf 15235080355) (lf 15235080355)) (node (lf 129207314800843) (lf 9150503894947532996662) (lf 129207314800843) (lf 129207314800843)) (node (lf 140203907735727) (lf 7453250292487068925960) (lf 140203907735727) (lf 140203907735727)) (node (lf 3187075) (lf 828759099599880230) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1630343) (lf 128652189450284) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 981901273039798300) (lf 16040452267) (lf 16040452267)) (node (lf 118761551708308) (lf 8634058121173113978952) (lf 118761551708308) (lf 118761551708308)) (node (lf 140204310257855) (lf 7305676342096147333132) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1187981) (lf 126453166161978) (lf 1187981) (lf 1187981)) (node (lf 1564735) (lf 1080976068271767596) (lf 1564735) (lf 1564735)) (node (lf 14967070927) (lf 9371999951612480929882) (lf 14967070927) (lf 14967070927)) (node (lf 3260711) (lf 828759098391920660) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305635340) (lf 1117019160754192486) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8412634141899923931268) (lf 1008926169741606964) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108016365720617126) (lf 5682272789415183171592) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440987) (lf 6272631660065350516762) (lf 3440987) (lf 3440987))) (node (node (lf 10847144912193109417990) (lf 1144030862041055256) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 112713499443340) (lf 8855446061760190873654) (lf 112713499443340) (lf 112713499443340)) (node (lf 202317723713640) (lf 1071957875511640072) (lf 202317723713640) (lf 202317723713640)) (node (lf 123154362793995) (lf 792726999885283370) (lf 123154362793995) (lf 123154362793995))))) (node (node (node (node (lf 548899) (lf 123154362794008) (lf 891809490222497840) (lf 548899)) (node (lf 12416589961) (lf 3490021404) (lf 12416589961) (lf 12416589961)) (node (lf 16174932173) (lf 1026930672914726970) (lf 16174932173) (lf 16174932173)) (node (lf 1728691) (lf 6493920523659648335884) (lf 1728691) (lf 1728691))) (node (node (lf 1155085) (lf 119856096297012) (lf 1155085) (lf 1155085)) (node (lf 3557187619) (lf 1080990361923141660) (lf 3557187619) (lf 3557187619)) (node (lf 1108007568621060246) (lf 9372062992111659581512) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3383707) (lf 1071933684510949388) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 1144024265844047944) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515681) (lf 100059450884148) (lf 1515681) (lf 1515681)) (node (lf 7181492323) (lf 9150666050922397696102) (lf 7181492323) (lf 7181492323)) (node (lf 3506485) (lf 909808495569223700) (lf 3506485) (lf 3506485))) (node (node (lf 14966579355) (lf 136347495268376) (lf 14966579355) (lf 14966579355)) (node (lf 57729259986953) (lf 1144040757645852724) (lf 57729259986953) (lf 57729259986953)) (node (lf 1630361895557480490) (lf 7453178234893030866952) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3539301) (lf 891813892027105312) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7158066364012550996100) (lf 9328558108) (lf 8191246189211708604484) (lf 7158066364012550996100)) (node (lf 95668988559498) (lf 131948911951900) (lf 95668988559498) (lf 95668988559498)) (node (lf 1080977173958426768) (lf 1144037459110920250) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16712130743) (lf 675616916899020812) (lf 16712130743) (lf 16712130743))) (node (node (lf 647199) (lf 139646432870411) (lf 647199) (lf 647199)) (node (lf 65425170161703) (lf 128649974415404) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232909840411) (lf 8634085149367948017748) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326223) (lf 7305604288900155785236) (lf 3326223) (lf 3326223))) (node (node (lf 1237015) (lf 1008926172358901850) (lf 1237015) (lf 1237015)) (node (lf 42336097181763) (lf 131948912001076) (lf 42336097181763) (lf 42336097181763)) (node (lf 13134604255219359170596) (lf 5460866824533992112136) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3178821) (lf 828753600967917590) (lf 3178821) (lf 3178821))) (node (node (lf 1335331) (lf 1035927976698888216) (lf 1335331) (lf 1335331)) (node (lf 58829174317131) (lf 8043681236124437119030) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438324327) (lf 7453223270889304653832) (lf 69826438324327) (lf 69826438324327)) (node (lf 3359091) (lf 765702103586127908) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221601413) (lf 136348770959388) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 136347495383068) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 8855355999663247949896) (lf 14698569923) (lf 14698569923)) (node (lf 136905708208312) (lf 7453205258689818394636) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1695919) (lf 1026920779659116598) (lf 1695919) (lf 1695919)) (node (lf 9076626847213796245654) (lf 136347495383084) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034767) (lf 8486511200076538052698) (lf 53332690034767) (lf 53332690034767)) (node (lf 3490077) (lf 828752501322055700) (lf 3490077) (lf 3490077))) (node (node (lf 85231410240267290920763402) (lf 1117015860944044043) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 125908377182403) (lf 1053954470104891444) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 6124985639985762959368) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440973) (lf 118757322981398) (lf 3440973) (lf 3440973))) (node (node (lf 1351717) (lf 1080973869248479256) (lf 1351717) (lf 1351717)) (node (lf 8634058123378647646346) (lf 8486457137089800208438) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 140203773485263) (lf 7231916385199915925512) (lf 140203773485263) (lf 140203773485263)) (node (lf 3416479) (lf 909828290939273254) (lf 3416479) (lf 3416479)))) (node (node (node (lf 79791760533807327459983364) (lf 136347495268363) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 1080980466318344220) (lf 1450033) (lf 1450033)) (node (lf 14967054547) (lf 8412724213885960978504) (lf 14967054547) (lf 14967054547)) (node (lf 140204243140798) (lf 8781415867995595816972) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 11879587985) (lf 136348502523962) (lf 11879587985) (lf 11879587985)) (node (lf 96114251522628260181950494) (lf 1008922871206674476) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 140202699612319) (lf 8486529217773582450784) (lf 140202699612319) (lf 140202699612319)) (node (lf 3195179) (lf 882806691967041556) (lf 3195179) (lf 3195179))) (node (node (lf 2214846491) (lf 1144050653854679160) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 1117012562409111604) (lf 56630151028807) (lf 56630151028807)) (node (lf 57731273498697) (lf 6272568599774962565128) (lf 57731273498697) (lf 57731273498697)) (node (lf 3211615) (lf 828753601236353050) (lf 3211615) (lf 3211615))) (node (node (lf 15503515811) (lf 1144034160575987736) (lf 15503515811) (lf 15503515811)) (node (lf 7449731147) (lf 8634103147273783115830) (lf 7449731147) (lf 7449731147)) (node (lf 16175194289) (lf 882780300735184904) (lf 16175194289) (lf 16175194289)) (node (lf 9328492568) (lf 7453340383171314171946) (lf 9328492568) (lf 9328492568))))) (node (node (node (node (lf 1204357) (lf 126452897726488) (lf 909835988728627270) (lf 1204357)) (node (lf 101166211170440) (lf 116553870049308) (lf 101166211170440) (lf 101166211170440)) (node (lf 15101173961) (lf 1117002666804314170) (lf 15101173961) (lf 15101173961)) (node (lf 958549) (lf 7305577262904345001996) (lf 958549) (lf 958549))) (node (node (lf 80999653353768227677749252) (lf 125353654517812) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959840787) (lf 1117021358502264860) (lf 3959840787) (lf 3959840787)) (node (lf 15101272277) (lf 8855446073854818779212) (lf 15101272277) (lf 15101272277)) (node (lf 3260681) (lf 7305586274501646270484) (lf 3260681) (lf 3260681))) (node (node (lf 29139004497941) (lf 981901276059746388) (lf 29139004497941) (lf 29139004497941)) (node (lf 4765294659) (lf 1008906378532012084) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 9372063010803357253738) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 1071938082557460500) (lf 3522871) (lf 3522871))) (node (node (lf 1318945) (lf 109955995041816) (lf 1318945) (lf 1318945)) (node (lf 119310502125765) (lf 1117024657037197364) (lf 119310502125765) (lf 119310502125765)) (node (lf 131407411765419) (lf 6272613635771236352008) (lf 131407411765419) (lf 131407411765419)) (node (lf 3342697) (lf 1071957877122252832) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483101701) (lf 109960223064092) (lf 1071964470836527172) (lf 2483101701)) (node (lf 26941055131685) (lf 900819985864507420) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 1144039658134208570) (lf 1728595) (lf 1728595)) (node (lf 2023655) (lf 6272586616372495335436) (lf 2023655) (lf 2023655))) (node (node (lf 1187975) (lf 900819990092513334) (lf 1187975) (lf 1187975)) (node (lf 101717107957911) (lf 918834384642424876) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558297154224209946) (lf 8486529211176512684116) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211543) (lf 6125039689778361270292) (lf 3211543) (lf 3211543))) (node (node (lf 10256632915856673923078) (lf 1026940571136852058) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 46734412161093) (lf 981894675969933364) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369781444) (lf 6051162634893771505672) (lf 15369781444) (lf 15369781444)) (node (lf 3211591) (lf 972874286601994262) (lf 3211591) (lf 3211591))) (node (node (lf 3422871587) (lf 123151745237016) (lf 3422871587) (lf 3422871587)) (node (lf 58829979639883) (lf 8633977046484216512566) (lf 58829979639883) (lf 58829979639883)) (node (lf 132507192090855) (lf 828753600028393480) (lf 132507192090855) (lf 132507192090855)) (node (lf 3252619) (lf 792723701350400036) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1105927) (lf 3892674571) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 1008916274136809500) (lf 7449468967) (lf 7449468967)) (node (lf 1531287650685304852) (lf 8486457146985404858440) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 69826438225983) (lf 738667311682322444) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 2214731789) (lf 1080963975456096310) (lf 2214731789) (lf 2214731789)) (node (lf 16711622839) (lf 1026930672914726956) (lf 16711622839) (lf 16711622839)) (node (lf 12913288357382577569822) (lf 8855464095949909688410) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244321) (lf 7010510426915794632724) (lf 3244321) (lf 3244321))) (node (node (lf 86871821664394) (lf 1080989262411497483) (lf 86871821664394) (lf 86871821664394)) (node (lf 117111478853765) (lf 981901273039798324) (lf 117111478853765) (lf 117111478853765)) (node (lf 135805726941383) (lf 7010429355525432049672) (lf 135805726941383) (lf 135805726941383)) (node (lf 3375445) (lf 6272613645666841002010) (lf 3375445) (lf 3375445))) (node (node (lf 10773348923200854310916) (lf 1117004865827602456) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 182524098199620) (lf 8265123229802647207990) (lf 182524098199620) (lf 182524098199620)) (node (lf 9372026984762366017742) (lf 8781442887394336833544) (lf 9372026984762366017742) (lf 9372026984762366017742)) (node (lf 3539325) (lf 1071957877524906022) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13490004101) (lf 100059182432267) (lf 13490004101) (lf 13490004101)) (node (lf 11216124826914795126800) (lf 1035947767908483100) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16577716441) (lf 8634103157169387765832) (lf 16577716441) (lf 16577716441)) (node (lf 3187075) (lf 855785093665898508) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 954873077803057159) (lf 1543675923) (lf 1543675923)) (node (lf 17114325167) (lf 1117012562409111596) (lf 17114325167) (lf 17114325167)) (node (lf 1843297) (lf 8855491120846208843872) (lf 1843297) (lf 1843297)) (node (lf 3440941) (lf 999900282278887444) (lf 3440941) (lf 3440941))) (node (node (lf 2080595991) (lf 109955994845208) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106405347334) (lf 1053965465221333044) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66528037642341) (lf 7305586267904576503816) (lf 66528037642341) (lf 66528037642341)) (node (lf 3342687) (lf 855785094605422618) (lf 3342687) (lf 3342687))) (node (node (lf 127005875298467) (lf 1035953265466703896) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695947) (lf 8634112154473037873206) (lf 1695947) (lf 1695947)) (node (lf 974947) (lf 8191246156226359771144) (lf 974947) (lf 974947)) (node (lf 100064886702104) (lf 7453367404769078444074) (lf 100064886702104) (lf 100064886702104)))))))
set_option maxRecDepth 524288 in
private def p32120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a48d640bb8d6602ea8d6c4a5010546ae07d91a9880203628d3c0fb234b100c06c51a3850603628d0c5090931467e0458684a33b1cf434c519b89aa12728c0c3232301449689280baa333095c87a51978e7e1d363e8874c8e83024c13180d887ab02541ea46ad80c202ec35687cf0d3201e400390f88d6302ec35686b10f9e1efc34c874100ee00241bc5195859a0c1a1ecc09507b1464e036826501b146460c0808923211bc615a86f0a323040c8c7c2b50d09463601d80a2a31703941f9917ea31303941fc855122fd1ade35b80baa30f197c26f518581761ab43e7869900f1460e030814f027546062c783c8a2ff0e5c89ec061227945f61588684a2f71ab405d50f9a1f207aa3dcc7d70f72182a8bcc059025545d60309174a2ef1a74384407d80c201f28bac03f00e945ce0a780e304a21bc28b8c06121e5441e0308041073201da378c06122661df437881e90026001c883513380c21a843629132a24b44940f7516f80c2053c09f472f8f561cba8b6d1290d951d1e39987468d9f1cc43be86ce8d5f1abc05d516b8d3a1aa28b4c103027108c60458230a2c7186c8b151678fca1c8e3eb8722a2cb44a436f46fb8f561bea324c6490fab196c3e187d70fa9192e30d84410c951a4e34987668e43188439051638c4a19223b6c7d70ed91f163e387c48d6b1ad405d47618fae1d82854c29505551bd637a90a904f5458614a82a98c420aa28afc195060d413e827865aa2bb15d4834515b85360bc417550f181d643c28acc40501b1455e20884fca2ab03a43444721852a1c82888c0bb22221bda8a9c7cf0de9454628384988ddb1efc376514f8dbe1a763df869ca29301948a4514d829e069a342c0630d091c8615490cb05d51b063f187208d0b02ec35886850d8205028a5c6f7225e09f28a4c03d00e91a9e3e886a6a0e3182c32d90710f6d451e3f08664a1af186c86b51018c1644043c65145a13214da8a1c6eb22831f4437b5125a24a1bb289bc065226d44860bb81670dd302ec05086ad0f9e1a92344c08f0096029233fc6e90de219fc34486990e8a448289fc6b1017544f605d86ad0d6219fc34286990e8244868908078a2771efc3a051398de21df43a25137837a07aa89ac323070144ce03a8005027109fe13f80baa263027c13d86a7225f1f44383512d812a44ae1ff80d8a24f449c05d5123a24602ea894c7bf0d81449e36091258f7e1ac2891c6b3213e04e213fc6b504fe1c36344870ca24300241bd50f1811e43c288fc7cf0d794436031910ca1e701d405d90f30d3144763d586cca2370e741b750aba15609ea881d1030dd144660bf8138a22f09c416b51158f9e1ba2364c7d10d911cf63e7873ca22702ec36491118fa21aba887c6db035105860488160a21b040c885c0bb0d621a14360813aa21304140a446c38d861eac3775107827201d4882c6bd22071f3c34c46b98fa21ae2880c7e30f6d43de04990f6a12b025484a50ff8d121bc287ec5150b221a5e34b87a0a1f71f943d1c7d70f4543e637880bb0d121ad287bc26d0475058e0488162a1eb06f40f44163821a058a879c7cf0d5943c602980a48f6717c4348c6910f6543be312866320b2191a876c1fd0ad143ae3f08662a1d302440b1505d8c4a4172873c4050bd143962e386748e3f0d6423646958d2a1c7a865d0cb0e4119562518654a1c707340e78618a1c3434c28044af895e1942153c11903ae0a9a325c45f0ece192c349c6930f95437e0d28502a1bb0bac30484bca1af1f8486b50db8c4e15f432350d982aa05b286bc6250cc941de3e1868d8d1a1f5483b47118fae1c423ecc7d920ed435631b86508fc31f8434bc6970fa71f4c32d50d3a1921e0a868c1c9006d1d8e31686648e371f8c38d468f8ec61a3c867c7d90cb543363f090cb8fc61c3a84bc2ab0e27196c84b8712a1931a343ea865aa18f186c32547bb8f76182a369c6d3218b1f1c3b150c38c6219d23b5c7e30ed5430625e860b0ede1f1c3dd452d8a5a186285fc6d3217b1f1c3894287851e0a1c06c452d806200cc29650bb84da08da39bc26b047119f622084470696006439b87cf0cf910f628087c50f8e1e12219c433018a10f285cc01f00660db285bc1c5046d42d62468487022d42ce084812a89370cb424d50b1812a101c19683d8a15f041409550ad84fa42ae37490a98f9e1c12853c0c501aa06d2852c06f0c7e0e3a851c06901e2020a850c743213f1eac361509d8196034401b509b8c3a14ec84cc65b0f22425e3e387d88393071c0e48618a12b10241ec50938c6a1942848c06901f20ebc041508f88220362846c60d0c26125a845c0f1031a06d2844c0f100d20eb40415087880610ea842c2690bcd126e04a840707a1125624d860f0929420e24b84950c7e420283cc095064e41e2840c40100de0e74192838ea0ff0644285840309f941f60348401074a0e3a83dc06901ea0eac041507987ce0ffc1e8504f8fb21a3c38987d50d1a1f0c82750778c36196a83ac3bd097641ce32d876b20e31f8c3e9506f84de08ea836c1cb046d41ae1de8594a0d3186c324853720cf1f0c3c7c7d70f1d419632d87010f6a1f6a831c3bd098141862b1904ca0bf106421680d8a0bb192482dc66320b31f0482bc7e30fc1415630d90538c52192a828c44d089e00da827c64b0c060aa2826c1cb04d6080a323c61b0c8d) (ReplayFast.packedGroup 6 0x49c613a85e2a4df049c0b8526d8e06092a935c11302bd49a636c865a91db14742a048a38112022c47688a324cf18849335265a4ca1f4a933c7d3052a499636082eca4c713c433b5261852a0bb292fc08d0116495a92ec7d5218d496e3e290c6a4b3100c21880d8a4af14542cb5255888213028afc26d22bd1b563ac86d4a4a718ec33d525180ca1d1489d90ff227e003c0f5524f811a0fdc3a5524d80ae029a17bc2e705ed492e353873ea4930c8c1cb924786f649168ce8078a487064407c91a4a483018c3e390a102810bce12982f2a47f0104072839900f148f629185a2a47701041ca837b2473467403b52378096029a277c4ef246b11442655233832604340af52318a461792901c63b0ce9027e04f9203035148be0c282b5027148b622884e1099548ae083818b02bd48a60af8161022a132a913c23f0376452a912c0d7086d47f62f391fd0bc9157e2ac855f0c314446045825905ce4442881d10303d545a615a91690d8607a2911c401071d4886224846ca43f17343395139a27207b290ec06b0332036290dc63b09ce19da8b5d16b014148660cd8148a42f175c339510fa23e443a90ac51d0a7d484e2e085a6a36301ac8d852118a2614e2907c0d708694836173818102ad482e133819d234d423e0ce908e8e3f1284224871ea4130c7c1bc52078b860362902c05d06d947260cc806b2391480e35386dca40309442a785ed0b71423e13a908ea3ff14742d45139a2720dfa8fec5230ad9453e8a781a8a3f70a541744e8b9d16154474851f9a13e1a1a8fbc401086947d617591f38d821f4a8b2d165027542b6128854f0bda42b40f551f18de61d1c1be51ef8e96443a8f6c03103c947ae38982a8a3d316a428e852b03c91b3602a86cca3cf07240f251e5881e0c941c751e38c7619ca8f0c17f23bf040c09d51dd84ea476e20780d8a297093c8a58232a3b3427c09d51d7a13214e28eac76b0975474e88f9118a3a31a7403a51cf864a0dba8e6c0ef07da029a890c699223e1ed237ac241049e022c89080070de946d6894813aa357022c11f81bb0de90cae19583290c31464603a91052231463631d84e70ce50b660b482d8a317038402282452241462607c8434a30f1d6c3de518385ba0b423d5c49f0f554606377909f028145ee0829178a2e71be43769198a26b053c88c46cd81de029216cc1010d990b46168861105b144c60f7913906f544960818140a157019485546f5849e1bd2890c087226143e603290f88fc70194892467d81be4482222c4450cf91f7e046918a8fbb09448c4467f80ce19fa366c2590d991f6e12982808faf02348c047d187fa461a3e7c25d23211f1e1fa91348f7f05e48da47bb80de46aa3dac17923051ebe0bc91728f5b021c8c647ab80b204d203cc06100f101d6030807480f7018403d407780c201da29cc61d0a71055e044815683d301940f440a3810e028a119c08b04650566044815882b702240ad437d80ce0df21bdc06706f5027e043809e878b02341e2437980ce0de21c0c06707010dfe033837e83db01940f641f180ca07c20f7c06503dd050603181408277018c09d413d80c604f209fc063027d04e60318138878702341e143c7811a0f1a050c08701410ab631082ac8557188415542af8c420aba231c61f08c5118630f846088bf187c22f4235811608d21e4c08d0791193630d864c88bb187c22e453b8c3a14ea29ac61d0a6914de30e85368f371f1c3dd47998f8e1e623c8c7c70f211b463eb86d08d071efc341478b8f7e1e6a373c7bf0dcd1aee3df86ba8e971f3c8bd47358f9e1d2a395c7350e551c6639a87188e071cd438146d98e6a1b623c4c78b0f111dce3c587728ecf1e2c3b3475b8f161d6a36bc78b0dad1e9e3da87a68eb31ed43ac47498f6a1d223c9c7b50f251a2e3f1868a8f431f8c3d047338e661eba3cfc7330f3d1dfe399877e8e771ccc39d477d8efa1eb23cec77d0f391dee3d5877a8dc31eac37046818fa21a0239cc7d10e711b963e886e48cb71f7c32d47bd8fba196a3dbc7db0cb5182e3de860a8d171edc30540198d160062343c68700311a0e34180188d031a0400c51cb85ce060412c82f2a33301948cc51198206018c88c51c782ee471a854c6212151195631a86548e6f024c39b50bb812642ea859c059216542de04990b687a302541e840ab811e02aa830c06d20c10f4e04a83d287af02541eb420380da080a11bc093046d08e604982388477024c11d506d812641b211ec09304790e3e037838e829301ac0a4408380d2020a053c08f014d02a604780a882bf02440af508980a24222826c06d2099472613a9158a21306340359108a38f0224080816502ad1c063da8700a29303948a440a5811e02928e2c06b031a05228e1c4a92125395e72b816702ca388272bce5702d23b2a897c25301ce09ea37ac6f504651b36045818105ce1b340ab46f7a25e1bda344c0f10d1145a60c08065056a45a235ec7cf0d7a460a8e0c709050146fe286843a8a13064428481b4a37b18342d446cd8d9a08d28ddc4fd2373114426846fb8b8219e2366c6fb0d9943d689987318efa1cc23a9c7330ea542ae87a822b215546de04380e1048a011404f51b581fe052c09c51b38122065c8d351b1831a03628d7c389093144468888234a0df024c837507b80a241ea8d6c4b920e107ae03281ea8d67)) (q (ReplayFast.packedGroup 6 0x26e253865881331fcc9a2809510ba1fdc97f883b11aa3dcc04c922d11a1026646687ed0c36023c042809301220554220865b0fa61b643b587a124aa12f404c88c5013a0ee471f8e2b02e205bc1148125023a47e43df409987ea05543f6808f010a024c048842511be3c9446e822b078238fc7908d2d0132026c0c38607053e0a742c986810b661aba7b9c84711a2055404a808f003a024c0488f791c8208ac12188dd23d23dca7fdc44909ce18ec24b4f25812a024c8ff808f005e00747924f9185e23fea7b0c3450a6922063b3845c8fef1fdc97f883a8fef1fcc44092ff119a211c468815509fe031c05e80910fee1ffa757c5bf0bf1220675787671102049c22f86011eb7431c99287c29103186c86487c320aa2202757c61b0f79217697f885c9d573b1475981671c31367e30d925c8fef06d40d28f628fe70b8c75787f31d56217442d87f70536186c6cf88309e4b0fbc20f83708f9b0aac38c87cd218d3af6255846c9d631e4c38a4eab8fe6218271cc293023e0aaa45dc29305551fce1718eaf0fe6200e40188ba907b18fc8d748038c36200c4428293107a367e08f8d9f0555250624f9294909b186c32d47f3862e0b8c757861b268a02540498941107620dc3f9822b109a47fc42481db26b11fce41b861b0fe642a46cfc7190f9a414a3f9c7f3017a0074049880f1d563c940a68d9f1c723e42755c14b02a235dc79e8e398942020a4a0c02b003a04ac9a28095011e024c01680911c9e08ac4a08eab1d6238ac71c814b10461fec8ff81e5103a38ee0ed8e3a928305548dc889702aa00ac00e812b1c9e08ac04a808f012600b44a0881523fe047c0f2893f03b63af40b38e109d630904121816b1ec208447ad4eab811e0244706824104863ac41088eaaa6b7186c178905ca58b4b1432d4e79848608fc73c53598e2645829abc7c30e2245829aac22b1a593d7e28a85369d83025404884e3099d393e0498f5f1c9e059c0b48ec09c9f3d7c04780931c2a059472749419282213293ec61b0f7a433c3b3927ca6a70ef42c853518456164a9a7c3bd09752246220845e908f02540489346901f211c44887fb024e203a448c121023e2242423c7f3106e048c4234eaf91f63abc42b81551fef46e44a44f3b84560ef47fb8f3b056a3f2a9a6c51504560ef42cb534b88be4d261558f718e321da2757ceaf10ad3dbe0478093012238ec7b782411ee14d1e22584d09ef708ac7bd4eaf90f24d1c047802b003a024c048882b025622cc08f8e0d1d56090c7575347811e00ac00e809301220844415812b1166047c7068eb104823aba9a2c0c7005605229a1c4d509794d063db933f8d2217ba696c09301220bb469691f2a67b08ac176859326771e9c39347b38f661eda99cc7b70f2614d27afc08f0126024471f8f5f02d63aba99bc7a70b2549261f992489f2b145c1158f7f8d2e164a4a0c15512813d9604a809108a213c42694e7f812a024c9094e539cfe3dfa721ce431f2a3b1c0b48e529c87390c7b25335888241ce83984bc8d2b0aec34a87cca667186c998c15523e94cbe14a9096a65b136425e51b9812a02448dc532b88824a0694090ce8d1f1a3c22e5329a1921ec2993c4e70a1d3ad630d86489c873ad40b58e429f2b05940b38e1a9cb305a472c44b9897214448384e7f9cfe059c7ca53258c424322991c22b0fa61b04174532183a2074c30c531f87e60c8c1c0919707914c761fb83230aa60e0298dd27707b14c6604683f50e954c5e12e8189227d4c560ca815ea62718ac331531181ee4c3e0c780d8a61b03dc985c19101b14c2613190b6a60f013c04153058b0615fc64453038af215f42ba8c80a5eb01ac97a53018a2a14e297fc61b25fb1f5482a52fb8be24be634887c8a5ef18d49745239a4720de297ac06f09294bce2078672a5e349141bf52ef80b204c2976c56304054bae0bf810302ad4ba62538650a5cf474435452e5812609b406c52e381fe040c70652e1822643a2885c063221546d607f816902fe46d43658156a5bf017401b42318376090c11846f7849e09ec37b8230a5bb093c0dd823f04654b6e1fd854d06f54b1e20392c6a24f05e4893813ea5b314043c187850ec21f14231845f0726180432346d5813a0f9436a81708fcf1dcc3f387710f4e16c42c885ff0cc14b5e24f84a506d94b5607680a69ff708ac2d88ffaa10b104484252d38a2614da968c7890fcd04d6083815e825f04d400f812ea59f16c433152cd86b614fa965c44b08d94b2613790b6a58f0cb41c752c58db205c2961c61f0f6d4b0629a87910f494afe347846286eb18843db436b86d6008c1ba45f58f6e1a442fa52bd864e0db295dc29325731c6415452b78eb20f8a95ac4d90a054ace225846ea563461c1f152af8d1a1f0c93f52ad8c0e14d2955c7610f1e14d4302845ca553112c23952a78b5a1982952c36308e54a8e321849ca543190c16a529f851617e294ec44908e14a6e1ae8474a5331edc3d38596a52f184c2a0853f00ba0ca41b65295889211ba949c7a10df94a461b18544a51f1c9485e90a8a51b14742d1528b879a132a944c521006d4a1e26c84bea50b1d9c3e590c6a5070224046925508821dbc940d0c508bd49fe31290c6a4fb1f1422f8601218d49ee290851f006d49e622584caa4ef11442664595811a022c2ca52758b9e0362939c49f0a1d) (ReplayFast.packedGroup 6 0x18342b553cf80de4f3c9e9cef927a30e5c78053cfa79e01bc810d021072e40aa9e7c391272e01bc258846b27954f3621e864ca7974f2c1cc839520454f2e80d839720394f260088380a78f033409a4f6780764b9c0504e459c8a3d9c0b48e549c8b05ac0b28e44a78b01bc0358f2b029a3b229e1d3550c994f0622492a4a77f0d8c25853bd8c7e4dfa9ddc6250cc14ee61e685a2a24f0ad412e9126a76f06e49bc53b588d612c29c2c6392709465e8cb83c2a767189492e53b18c3e4e9a9d7c323078544360bf910ca75b033401290e8a75718ec9ca53a98c364e9e3ea864ca74b1f0c9d1c7110551362669e8d551a6e059c6a94d3da74634f40b48d88a74705ac0b28d3aa48f005c0039246a743144c29a538f80d601a49c7539f8d321cf41bc539d8c6e0b7c329523b863e48ea9cdc79725a54e668bb827ca72f18d48c3539381a20334037806b272613f29cac06f00d6112424c52318ada48c42b7539388a212629c7ce9d271e357403580692723052c6bd538f80d63a740348da29d3b4e3c0a781511d394e3e762814d1e5146068c081f0a71b009400d8130a717033405f81b4a713193c8c353878c62461a74cc06f00da01ac0a781511d323a7c2a88ea6a70b01bc03685c70add4d7e9bf881a9087210c9af53839ee242a29c0c6310ca54dfe037806d26fb146c2b6537b8b3e16842b342f382f60bca09fd105027d4de612890f88cff19fc0f5537783724dd612f81eaa6e711b40985371809603a4041509da13a0e3a9b7c40f071d4db62918566a32b09c48ca536b864e0f429b4c10102d205629b3c63d0ce91be6022825b0376090c34186f90465131e26390e88ea30f142dc877d0ea14d9625b815aa24b05fc892536380c6061c35a533388a60ccc30c533184ae07c28fac18502812a7631484e7153a46bc5d74ceb894a4bd482f4a9d8c4e2a7454b921b0c4e2a748fa8ce705de180c9994a9da43646349b191f505de180c30d85d119d64cc454e5363a4360bbc31486030c364c8c564936185fa486a8fad21b05de139c301861b24ee054c8fa4ffb8816166c19983d28ab3139c8c6921b093e25049938ffb22120b24224849308da42042ac861894e71e9c3b849e78f421c3a4c1d36113ce260c0918a7293cf047c09389e6a6c32694518812116c54d7e3f8880b024e1fe2421d35f1066048c421535f8242047c446535d936e15d44da53558f861e3c29a50c185360554860534b8c6219429a2c5c7259318e433952c18c4e191a95ec4492573190c30c52ad8c0e0ab28fcc5150a6946f63008603269546be31e82fd0ced43ee22884cb258e1272790c18f25c91f9e26c87e70c0a18042c890fb0cc11f9e26c87e71e41461e1718652a20714748ff92c90b45439628d853ea0a715dc289853507be403e3ad87949feb150429f805d25793e4604e8f798f6e1d641f24f758c86124a7b9d0bd0f224ab41554f6f8a2a4b042c84f2189b212ea743c5150f1a1e842c84e79a30e0f7a736c5af0a2e1642715c35106c200da696c0570155238e13b85f091bf18849ac48dd9b7e3f4c1ca8fd491ab3f147eb858f1fbd234628a85370f2f4ae43cb485da17a0aa2401c3890ad9140e881807881330264281880311f520ee28d907b0a7d16ce7f88e830482403204cc7f30b66026c04c4125812a024c8de40998b66049404c87f301960324063809310f2215c41d842512ea21744a488471d823c9418389790bca3e444b9485d90f2215c14d815510ba4d544b9485d90f2025400e8093005a02448ff89670b52107c291891512de15dc45981e503b63dd241dc095011e024c048891d013a20ec115897323fe234442e894891a3259c48e80c9018e023c017801d108e3b044998373060e25e41a282f11d0d20ee04780931cd916ce04c85030fe6049414d85b31076211c4a4887910ae24740478091013a21760aa8e409077211c4a48879019602f404a808f003a024c016883b12e647fc2d3896707de0d6421d85f710ae22cc0f2815503b63dba41dc8790456211c4a48d2d0fdb055442b45b38132140c43c8125053624cc30f87ed10ba16cc3db87a711a225cc115883b264625e417788d512de18e433a85ad0b26144428a8967019602f4966843a91ab18bc28b907091a3025404985a90a22148c838862f12dd16ce04c85030fda04944998879084216cc48a48cd8c724392462c2ef0ce916ce04a8093253e23143b287930f4e16cc4b991ff0b5216fc4b3851112de0d0c2bb85348b6716b4115883b0b66164a462c85d012a023c22e833507dd217604a8091087e110426889489077187c14d87f785e24c8a3f6c0990a0621e409280cb017a10e441d8973123a24cc3fb822b0fda092c04e88569077247449980c9018e0254047802f003a024c8ff8e7f12ce0dcc18389790b4e0d1417885f71fea3a1c120900e8fef026448e893310f2049406480c7012a023c017801d01261fdc4b991ff1cfe259c1b9830712f2169c1a282f10bee39e47fa47f7813221e43f9822b253e023c04985f70fee1ffe1228e6c8fef024c7f547ed8c3e41922d9c51712f2171c4b745038fe60f0631a86528773184c24e416f812a0244267412581321fcc471812502de46e4468429f8c4208a6869850282df20ec46a80c7017a00ac00e809102aa195446687ff036a04b40d281211d51049604c88e30fe6))) (q (q (ReplayFast.packedGroup 6 0x4f5c784806b1e9e009400d850d1f42053c6a98d57104e12b40984d578afa160c40f90e51035354e26e844300de40e26a8c7c90c99110e1cb839509ba247c9eb839509ba0e5c6a8850d0886053c7d14d5188860e5c1ca84dd00d640dc0a78f508887070426e8395072e247c0c383f908861fac037806d00be3f8c9e790130bee15ac9af903e888713741ca839701a202fc1c881c127ae0fe448f843b030e13fc253849f104e202c32687c30ec2118422184410276136c3bf86c6923f01ac7a844dda7ae13741c880290036034405f92d7086913769eb905d09b9193e035806902fa061c6b844dd8382193c1fc891f27ae01b402f8d531aa2061c26e83971dc60f9c2868f171da202340a793cf062a3bca26ec18709fe0f6c1fc80d1019e01b4034805f1aae407c6b583e707da109428685511aca34dc6aa87c70646037c39f874322761d343bd913f078a137412f858b0cba17946b64d5180d201ac6a883971d4d354e0e0864f0722354c1cb8d5307b60fe406880bf00da01ac7718ea707ce0fb421d81871e2e389c0468323007603747758381263a3a62775c0dd011a01b477180cf00be009c39f913b0e9a44fc1e282570b1608e47754d5380d20f6c1fc806d00be355c1f38d65064635ac2a887c70e7e1d341e184b3096e4eb46a9501f810e023469b83eb1ac93d9e35b877f09b53c760dc81e89d3f01bc03586130c1a1272327d3d70382193c82e806f00d21434066806b004a006c6b18e9f1d92053c7b380ab02be3c727b3c06900de358c0358e9f09aa03341ed83e707da387c7b392291d6d3d9e0a78f668c9f0e4448f93d70382135406880bf086a0f9c82e864f08ca132c037806b1d3e01a46b184d527163b2424e814f0c76204440b84d91059193e034806f01a202fc21a905d1ac60fb40358e9f0052006c1b884b10c9e4dfc9c590fb1d924eb40a78f1c923f0e4419a81c100de00a400d93d306da0f9c9e88ef9278e01a4037901f09aa01b47c084cf096e247c10f81d708c6224c3b4c7690e320aba9e8c39127a601a40e093d11aba01a4014801b06da0f9c6f383db1bda0c8c034806d1b7e0fe402f85510f8e1cfc3a683c3096e4f1c6c953d1a7ae41749e853d380d24f5c037846b27a635729ecc6170c221272349c69308b93d9e0718f66a7af07049eac4d525e94f3e0728251279b1d2c8858699000a01d29dfc3170a1d4ed61ca839720754e4e0de90f8a71b076c157853b9d6214ea89bc257226d1bc60c286f0a6bf154c40f52d9a2760e0281ad0351bf949f605f801b01494176235938ca087127c9c65037a7163e8a0e0cfa50381378e6f683931bc540d66fa83931c0d405e81a839920891fbe30182aa86ef1f0c38888ba838307041bb87ee9e3b01bc75b8ec9206e387a787c44908e51fbe0378f111e263c3c283939712aa15f480b41c186ee0e4406880bf00da01ac0e08395072e3c6c7858ee31d4e3c7428387ef087610d41ed83e707da3c5c71383f312c600ec06e89510aa63a6678f85f71de6094474c4f6782ce3d9a81ed12122e940de0b387f083834e5c03481c11ad1405e2c18951277a253a0e0c0691ace141c0349016837f07040df868a86ef01a427f8377272e3e946b490179ace0e4406880bf086a0f6c21d806909624f04224847307ce3594034806d1aae01bc6b18d6b12c615443a8896c9c1316b494f4df99c120e4c6fc4fa5804a006c0954d33904e431c86d864d0c46207c2c1935e92bb146c2a047518afa160c4ae458d8c26183424c456f84ba1bc21bbc56f07220ddc3a8858d1a663e9269ac63f272934ce1c880d1017e0e5481d9049087610d41ed83e712c6411a2c6c75100da01bc2b585ad07224e5c06880bf00d64ed469a83950b1a3f8c699843b0bee4e149c59013206e3e8a69ad39700da01bc2b585ad01a202fc0358d351fce3d5421d85f7270a4e2c80b8fa7206f0394128814f02f21bc4413905d10591d460378391272e01ac1cc83970ea23e949da90371e9e11fc0a7937f24f93e9606880bf00de410c21d93850c7e4e4a3a8c06f1f490dde2b7839100de0ddc3a88399207a3e9696c938b1f494b669cb806f276a449e9c58fa0a07b0e641c8939700de01ac89393b5207a3d3a893d39700de01ac7a9903d829e209c2be881e8ea301bc0358f55272e4e2c7d3814f103e209c21e92c086ef15bc1c8939700da01ac02f8395072e163496c8fe31a6640f49c58fa301c6053c3a888270fd6154c1bb9127207e40bc82e867110594b661cb856f07224e5c9da92d927163eaa96cd39707224f3c2b793b5072e034405f843507da3a4c06e83e7208e0fcc046806d1fd201ac1ca858d00be053c893830920651d469e6896c8b1b3d5c9da8f508adf0e449cb80d1017e01b42b78395072e3b8c78e8f0b087610d41f383ed0bd60f6c78b8e27011a0fcc191803b01ba258c9df8f1f04be154c3a8896d0b1a4b6432689290f860d8c3c7853512b94efe0358ea700da3b8c9cb85f71de609449df8e999d324e2c7684e9980be3a640bc90f2a77f01b4034896d043a19340eb87c31142465e38882ae92c70c8c1f980d1019a15249c284fd0966465c1c0456f87224e5c06880bf00de01ac74f8f13086a0e647878f0912c615bc9de938b1d92053c93ec8270b06206a4b1c3910aee15f49df89628adf25b42c1895d06c649f4494456b8ade) (ReplayFast.packedGroup 6 0x6fc27f839101a202fc21a4665908607020dfc1c1029604e440b84a70382052c40b839102f20cd407f81290052006c413869306e2202c09d86c70efe1fac33290c707f206fc26d47eb8c46189c9bf881e8ccb07040a588270d26202c3f58179066a03fc094806f00da431c3e187c90f821d843a49057102220b433286610b5a0fec130856b2216207c071854d07352046037806b0c76139c24e843f08b91a4e34981c08de3198482c90c68d2704644a04681a1a6141228cc1791a890fb6043808b019e01a4013927d046e350214ec17922ca06b20dfc4410d2504e609c81c107da05340948395007a03fc08c806d00be1bc43f593d51a96250427384e1101620b4408861f088211743af876b097612f41f9832302fe04ec35f86c70d921a043a383810c5614640df868b1f1e0a748e34d5382d6059472446f18de204e26a5c129072e412209cc13907da07040a69397104d04e609c81c107da053440b41398722034405f843507b604a41f681c1029a0e5c08c806d00be19343e58789276a3fa46fc84dd208e3a4c1f98323027214123dfc06b00de125406880cd0f7d1fc63c485048f7f4acc9d584fc87db0fb403481c10f7e36b40948e07072637d426e87f11a953516073910a8f7f0c5c0f343ed8382079c034814b062e36b20f3c1c100d2079c1f687bf029a37a23dfc3ed00d63d0a1f6c1e7038204646d3938e83cf01a41f681291bc60704034806b07da35ec07f812909ba351402187bf07b60f9c6f383f30646395435f81e702fe354c6c94e5580da01a46df80cf00be009c3a68df7078a372c71ac58b0471079e1f68069038201ac6d48d7a8273010c04380ff02f2375c06f86a90d4a44a4341874b03ce04e23dfc1c102320e4406880bf0052006c21a86b992820db226ec01b23990fb6094839101a202fc037839709ba037407193cb20423a0c7ce83ed0a1a10d226ec1c1007a01d40948397038200f41c880d1019e02fc037806d00d6017c01386990d361cd49e590211fba3d1c26e850d01fe10d41ed83e720520fcc19183c51bee162c11c8ff089bb1a6488f869b038200f40948119072201b4035805f0fd61ae47cc8f431fb237e43df817901fe409c1f9832309b938ce0bc8da981fe04ea26ec4dd0d011ae60e0806b07221a6c353803d01a202fc6d48435102e0f6c1f68e330d7213549cb843d1a6538ce7948dd71c6536a634f86e1038201ac27f85070d723ca47a2817d035205ac93e8e328d73070434c911f01fe1ae47cd8d7f830e04ea35cce35038113760f3874a825301bc26e86b9279635fc26e81c100d601bc35c8f41029a04a401e839101a2033405f80250a1a10d41ed83ed1d02037403a869b0d4e02840b4815f1f0135fe26e806f20421ae6094806f063635fc80a8d7f0252070426e8da9029a0c4435c4df98052006c1f3907925660db26d4c06f00d63d4a6bfcda702511bc628592f48d730394037806d00d63d4c7f2903104a21bc219bc2110a8104a626e81c100de36a47cb8d7f1f2604a403780bf0036029c7a58fa6825301bc0358f2b01fe01b47c68119278a00f41c8805f0052006c72a808701ba3c246fc86a901420f6c1088f8922ea06e434d86810d720cdc0948fa108b60db26fcc06f1caa037408c93c51bf13c260378d531c8935fe0e0806f1b52137406680251afe3c227a5c39907da3e82784c06f00d63cac07f8119278a01b47c691490d361ae435380e5007a0e44094845b1e123e841cc8fa69e1301bc014801b06da0f6c1f680a11ca93a6607180749c6b03fc89047f182d61fc26fec0e31d3136a6037806b1b5205e40bd8f4106123d2a6fcc03d23a137669738dd69b5337641c880d1017e36a421a83db09ba07040a880e3007a01bc03580750d321a6c88f86a71bae37e471a4dd981a202fc1c88da9086a13740e0815101c600f403780cf00d6009c1f683e900ea1a6434d911f046e37647a78df981fe1ed26ecc03d00de01b4035805f07323f9c7aa9041200603fc6fc4da989ba07040a880e3007a36a46e0d1d10dbd36a627f84dd0382054407180cd00de00940d48d7fa4fa057c72244dd80de01a40e08de51b8236a46fe84dd01ce0c546ec44dd89fe01a4037806b1afe052c26e4dfd80d201bc0358d7f038237046d4817901fe052c09d86bf072201a40378da901a202fc21a8dfd0086011c6a383ed1be537f61ed86a700d201bc6eb8f089bf30c846fb4dd782d6375a6fbc08b037a1a026ebc0df0141370603780691bfa369e06680bf0a1a06d26b1c04302d204a26a9c0cd004a057a26ec06900de01ac6bf817901fe01b46e184dd03521b7c894922f061237c226ec06f00d205ac78444438c2611ca0e0c06f00d2070426e84431aa6358c1c880d1017e10ec036806b00d20fe47d18dc11afa37dc9c581871b4e3e946eb85f71c1237e27d2c55104a2039c92883810022005c9bc4fa380d2009400d8393025635aa789cf0f0961354e221806f00d2354c6b1cfa51ac53c2693e8d469de701bc036863f0ad9354e9eb84dd0886354a775d2f90bdd35861c98d869aa7354c03483931f4a35826a9c069208635aa221cd530732110c0378fa51e253b8e15a87ae9d33053c6b6d14f00e9355e34c8074814709140514d5380de1374221901b27ae01ac7a78d531aae053c8934d5780de40e46ab9389104d354e03784dd0886)) (q (ReplayFast.packedGroup 6 0x4f96091897ea7c7076c988d31120a94e9614993a5218d4e2630f93888e27187c38953e188a2124a9efc6310ce54f76317861d0c9315d432453db83b6144c14987970a714f5e82a8b20a7ab01540554f4785260aa21f1c3450c3e1ef48678f470eb61e441f182430ea14f4e0ed8f8ca7a31edc3d393bca797075c4ae53c78c3e3d2e3de87670cb61c647a553c583b60aba9dec5170b6e16429dbc09d07c54aee95d865aa56f027495b87149ed73dac11c4da5813a3692958c09d25614ed602a80a6a6eb0a4c9ba52c18aea4b029d6c1fd0ad94eae01180a6a74f075c2a344618f7a1c4c15587670c1211829cdd3b317394e2e3b38462a7134bf4595537583ae0aa29b2d05d07a54d7e1ff83d2a6ab0d1409c5331824e46f68de8f5aa65f0cb420383d2920f017c48353178a2a4512988c29327494c1604480871e894be631d8618a5db055453052e7a042431a93ec57f0b062d22936c3ff07b149860d28228a4bf15fc2c08c90a48f041c09552418c3618745c6522ba456143a489c05f122548e630d8621115d48be14982aca3a3108c06c51978246192a8cac1fd0ad545a609391678c424cba8b2ca730981453e31c8570a0bb0ccc82e4f6b84c63daa8a4c579258144be309860d0925449e2c28646a2430d6c87241638326058a888c33521c9434e0eb8544a0db03e421d5065a74a193282ec3270a7d416620585e4a0a715fc9d347efa192433c3e190bd0fde191a824d33307b1410e3148eb4a06f146c81b5041a4d205ca81fc5130ae64ce23b4c76908bd40e631585b50cc140de3198566a0631e9485e82ae9317049c091898aa04f16c42db8b92a043465c3e1501f88aa186280dc455028a4a8a80bd0bd0edd4056090864aa02749848659160a007049c940437786ee415277fcef51e06197c77f4fe79542049c6674fe5a17a0aaa7f1c79b0f493e9e30d861f16d53e962da93129f47062c06c4fa183ae0aba7cdc5ad0bf13e5e30f8f93824e3e327c7d0c90f86458a443c05f110d3e3638982ae9f131f0c323483f80be20fa369c6d302d93e063b484629ed709bc2fc4f598c6219da7aac10702653d4e178915b1ea3459c3314f4f8c3a3d1a7a5c45f0c120aaa7a3c51525313d1630f812725893d06919849c9e5715cc9cd46f9810e1be204fc0df013d3ca60c09110827315d409c4f098682414a74cc065262d3a060c3924085ef096417b4e5984ba45a237ac0e10de9358e0808d62814701140514df780ca37da72ad3b5202d1f9e2d887e69c93060c9b24e378aea4c126fcc26726211f6e07387da8faf0fcc3eb47d183121f423e3c0670f8d13760cb84dc8f7f25043df4dd78086375a2acc63b0ab1378e0cc91949bb315cc9694dab84e64bb23d6c0dd0f59131e0cb84c69b4f09ac8364da5a0ca092a6cec3d507a6112c19384729aeb35b44744d738aa619fa6b8c4a1244135b6044808b24c13586208826f01b1354e85f82aa9a97076c12546978c421a5a124d0650491351692f81db24da1ea269ec6210cb534ce31991869a0f0bf49b346b18d62000c0089238987318542b64963829e15ba494c0e50cfd247e07780a8914308fc8974839881609bc2cf85e28cff491c33f482d8822067433884fc902306f499847f18c76114427884928fd713c493b477f8afe15e461c4751868a4c023a4cd531cb23daa39bc5810af616146834735968631740938a608d4b15cc2c0857f19151a4e641930318f9131e08a84c68cfb0ebc9b840e981d248da332c44b0999193e0cb81348bc3149c01b45df83961cda26ec409099213f21f6c5290796168a0f3c63f0acd07060e18202837f177c06b85e08273189c28993550c8d04a62a9937480bf01ac094813900be06fc1cb8f56837f01ac0348d8280bf04e4094806b00d2017c1ca8d6080bf079c9c5806b00d204e409481c10722034406780bf00da017c01383ed1aea35c40df8d7d086a13741ed83e71a72360402183f30646375c352873507860f14259858b275a35bc33e8257047235da1f6c39700d6369c48f8f2f072201ac26e80d1017e10d41ed8397007a038c0a88dd91c6d079e09c81290382079c1cb85070a1a01ac1f6864f02fa3d62327c06b1e5d0fb61cb850d00d63cbc1cb839500d60fb47a8806b09ba38da1f6c15101c600f427f816b1ad9079e0358069027249f41f68d3900d601a409c850d0a0e36143278d7101be361c034813900d601b46ba81290aa20fe40f386651ae64edc18a8d788ccb01a409c806b00da35d409483f903ce08447d28d78837f033c0358069004e022c11b8d76827306fc09c81c107221994349939709611a4e08c8f0e8ccb070408c89410cc90e6e220845c837f0e4409c81e70252070408c80d1017e01b403481bf07360534349874909461dfc3f58d9d0aa225b43a88363128210d23f5c94127151dfe0a68391019a02fc03680690052009400d877f06de4dfc3208309062e36746d280a702be0ad469e88388eff0e440a6874908ca046406880bf00de01ac03483db0c7e250424e938b07ce10ec4b18daa8e9300a400d8371277a01b403486930e9215446d38d9c8e9324a409188a08d2701a46d38dae87374e5c33281bf0d26205c69987f10f9506fe19a8139038203fc08c8391029605e40df84ff272e12c44138d330f9204ec3a4909f0d3e1dfc9e0881b0b060e6c01e8e988eff) (q (ReplayFast.packedGroup 6 0x145c9a842478456091a7ddc4e124ed3a767e08e8304863fc26d1ce9d1b464e446ae4fb593ce164a7d9cb970afa2d327d8c357089a11ca796c5bf0b4939ee31f901e9cb7396c7dd82411f651ffe7f587ff1f6139ce04a8f2c9cbb39747f68e7b04863ef272ece5d047e09147394e5d9cba09047da5543a39a4ae2aa0c26304754ae622892b8aa7f12c47ba553d84c609a42d25531aa6223b2a9dc263046d54e611582e8a92f0304a4b5537aa32545aa9ac1c5047954ce0c9810d029154c628e8ff52a593cb619380369b5b36b47668d67029e3a8a6d6cdad1b0605447964dad829605346d647b9aa422aea198c33107a112d639187b9096a0baa7d3c6211f4d54be96394810925483613a85e88d9f040490686cf05ed1036206838eaa3f547c58a552d8a3a4a342d481c52a2954ae22a8116aa5352042685517aa2e17e234ac6250d2a49faa93c641239a1862a92c2952645548e16b81110c31548659c822b1735547e68f822b1895547623b847f0391546e321901eaa2b16a42e28236a4bb186ca2d925ca39b0a84a8a405780ae4732a8cc0c3018a17a2a8bc405086954561518036aa27100c21a505b8c4a416aa88d00b20660b9c7c346f18c4a1bc29e7c065279d1176300845caa1f190c22a82a30c3154367ba950b8c86185c16946b180ce1ac2a84c1472545541e084810b0c31541614a829317513ca60de8f28aa071164266550189d2051c24e54ff88ae0f4aa7ec61d1f1d53ee31f85688a7714ec15452198932486424954f98c4a18a460554f78aea15fc5c9543383b650ca432c05f10c953d60fa82d6a9e72e7c2c08b4aa9e314542c854ef84424c1c10d54ed8aee345aa75d45b0c8d53a60ed9440a4b7496c86754e78c3a414aa6fc34529bd53962739344a9c72c4c0ed8b9ea9c344046ec54df868631629a1c76b268553761a28343189d536e213841501b1536628b8592a9af186ca1e93b317f953562bf8beea9a71d4c1e251eb8c3a47aa539c59114e612faa68c38b0acd533e250944b252950c6a188536a99b18fc30c85e18a4a1782a3ac52728e9532e1a98472a99315d496953f98c3a4fe2a63c61d25f935466a88536a60318749d947978f2e4c02a62c61d03b652ac867547d89aa51f2a55c791217a0abc15481190c0e52ac23954c389424a521c1c64103fa14941c1856ca98309dc1234571871a15c2a5fc4d913e952f62e39345241617e292dc79124b617fc29b4d518f263542a5dc4f90ce5419e32390671ebd52e61a2834318ad47568ea878ca96f425ca5ac119296152ce1498123055552c62519294a95f0e248ca4f4b82463d2aa56c1231f1952ae19a8538a95318b48a354a78c3a4322a52c5150b25528e31091470c06425a32ac2e30ca952861a1839a91a3076c468549f8c3e438299bc7b70a2a4cda8e8c41323a152765398590a3b701bc8ed51eb83b647aaa4dc3bd07bd4c5e0919476a133187498b47518c3e42643a84881868a22027c0c1231f0152660919348a0b7416c863549781aa10d2a4ac5ad09aa4f7aa49c76f0ee21f143d386470bfe164aa48c26f2405523e22992f887ab10241ea548d88a61862a45c61b1f1d5226715853ea90f075c8f545f18b6a17c2a42c123212d520e2d8862d0cc1520620483d2a8ff146ca38547d8b5a19caa3dc123112151e63ac83de900718fc40154778526425aa3ac1f70ad951ce2d694718712079aa37c641100551b628d8802887b10f4863546b82462762a34c021006a0db2a33c05104394cb6220932ca8cb078c2a354638b0a3ad2a30c62d0cc50ae61498629057144268849082a8bf01a40368220a8bb02f4065843a900b017c402545b8c4a18a43138c02a8b3102420593dea8af145c2d78592a8ab16142bd8b94a8a716145a25451973216145a34b41968216145c0544f88924be2936d26d07dd51360f18542a0c71f4c3b59062a897046484b544986c6511e19383d2a77716c49dd47e7877a1f9aa22c7e10cc1510e32081fd0a3615a299fc7c90b0a4cfa97dd2fb22c550de22494369f4304647d0485d8c0e2172a20d40d1d6950fe2c28f8ea87b18a47ad543b813a0f82a1cc51b0a8550de251846c9a17342c2bf858518fd342e6858583191d50d63138eb4a867458c9d1d0690f86181c9d154318c061e5aa17c149093950b626c9146a857046494a5429834a05b29cdc61b273549a63109268a6cb0ffc9b2542786c614faa12c5210a7d508e04e8d52a12f188484b54218c3a500a956d0bd2559507e5f38aff283b076c9f7541b8066008c09554158c365052a0cc61b25fa2ff26a9c293023e354c0b854178a4207842a054159eb6433c3018fe4a043431c0eb9020a82718fc30c541185321a0aa07d3ed260150363019064a8172d4c04e8ab2a813112c02e940780b211ca324c6270c9122068fc88810f29501630f90c8a80742648fc4c55868a0d0c62a50718246117a298c53120e150061a2868ea7ff189c7ad53fd8b6e18ac33053fb88821a3a9fcc1db209d4fde09191bca7eb02740b9531783b64c5a9f9c121135d4fc630886150acd4fbe149862123d54d269a484628f3b1e743a2538ba7161e52230c61f08c14576289862722b94a262a3854106ce4a229f6ceb1055d4fae32082d6a7d3049c30f865b0f7a1c643b3845f08c6182419a93a705594f9e28d93ad8c824eb2347c61f0d1d) (ReplayFast.packedGroup 6 0x6bc01d8dc09b07067c4a0846b0a1e138427484ff053a037c0d786df2252564c83d95971b0636640bc91deab2f041c87455958a3a5652ac9d59312815656a9e91a6ab27041402d812aab234c8411b4deb896e37aa6ffcdff096e37ea13dc241049e09eaac7d321217545de8bb827a9e4736640a78f22853b067c93989410c9e41ec0b3805b0a0e13fc09580fd020a3c8c14e814f1b310a7606f829d1e45563601d8076a91b030406a8436a88f0ffca235431813a265a9b9c01f26e54e9614d82ea95ab2ae48548ad49af3065c0af494f929e35e46ad53a3859a0b1418e4e3f8116022471f53998a7a512a37bc1bb047e1bda8d5ce171c2246ac70a537380660dba9adc03500660a94195535982963862973c24f0501408602690ae9a7b153c9bb86f30f3e1622577d25106f62bb60088aeb802e43e2574c7191a790cce19984d1099a150c1939480957f138c2664aab955617fca184aaba746191a50ec2dd05a60b5c11082f9051248724c9c0e5273201e2434c2730381219e9cb8af110ce18fc576857515d618342a081d70c862afc31193a51555219e5748aab272e2bc456c858515de160c575886910ce15f45769579143a2bcc312895d03ae4b9c08f899295d32aac9cb8af115d22bbc2bc8aed071215fc9ad8aea95d34dcc9cb8af126b22bb4313857515d642045558993291a2ba4091939715e240842a3548d95564e5c578948d08920d742a3847103ae04649735373a72e2bc49ac8aed0aea2baca4689932b1a2ba4224835d2a9a1264238810526e556365558123272e46f4578548da72e2bc455584a113264fdc574535990d2219c9ac8af3272e4abc5785359a68a171c27d842f26b1512e02e81e4a6b7146c4ae856d03ae07f49888abea6b30e2427c856b03f6036297ac525071615b292dc61d24b50cce30984cd09a20ccca40518588120f423bbc4db02b21b243bb51498b6a15e49ad512b8526521a83bc53f2a2a0f9ca984a858a4615a252fd05108d9288e17d831c8cb34e5c54490771446452432c8a8714be2a248b192f50afe2a144ae8a8294bf34cc1718653150a18342a08a2f1506076c2b98fc08cb319748a4933715060a2c511912b26b2297c32c8a890aea2a148c281db145d19661718659075e088a9acc5770b062a146998a88a257288c8b18a8905c644ac11191551d394cde145895d0bf215042a384050a3a17a4a8c8273043a01441d58082a293075c9cb9148a5eb15e48b1519788aa12628c2cd3322932a2430d8a5326b228ba895cd3305c64e74826821aa04701747394f3589e248d272dc2250486396a782c61d266d3bce2a9854f204524a612889289dbf062c04880f922553a6e19080490d0d3546030918492ef00f4080816501c60564a46807692db061c6d4495b81ea01a40ce91a492ab0fcc191837883a708ec11b81d30b45254e0c3814092a30ebc07a85072a25029e07783ff07d2029c01183d0929f05440a78e9a926f14742d249238b8217e2483c5c10b4923de0a78f3491c7079410e48db81ca01e246bc8bb217e05b240dc59f07a51efe09388ba827304e440d40d1852a0baa067c635019e034445786350c86238414989130942512c3df40d1819e18fc32188d301a250f446d40d1819e190c46980d100be50f445f40d18c76190c06880cd09424bd427e92cb066a0d74a1e813911ad234e012801b110e128409587be8f97049c84b40cf8c7618fc32186350f96033c4b64833824e118a067c8af125e009400d88270262048c4708977019e0334037806d11ee0c1c85482f10e1e3b7c78290570aa64c4a3e5c62311a6431c3e587890ff2205c4198505834a1412469c64311a623249fb87fc91a7188c86387c30e22210c45d4817a72e255440b895311c645244a848998c7601bc0358451129d205e4ad88d3126e205c2508906902f248c44c939712aa4fdc40b49378c864e5c4aa88e312a2189c037806b09324e542288923126e205c8cb889892b701b4034828b043a22640eb9397262225524a7c4f10939238e31f939712aa01bc03680690ad63bcc9bf85ad0a223a7c4a784d512b6254c2bf8d510c9a075c3e4821d0d22238aac5c14d029636ba4adc06f00da15ac9c285ad0de2256aac4c35d21c94906990823885ef060417b4e33829638ca051c0e10145448e3109240a157018c891422d845a42aaac3d0b72a6a0794137928cab0b49141bc55838dde1a7c03a800703d54436044910cab0310942df83d2a57f187c95f557fa17204b2abec04d010555ee31c85dd0ce955e6a5e88ccaaef14fca0b8e2aaaeb03e48ac5573a1b242fc85451498c361f548a45571852a55be08f87cca4eb173493a530d84d24c32ab6c30105fe0362a26c2a3054219049bf851b070638aca2691ccaad73bf46f4814d1e8555a626c8762aacf030c06285e4aacb034c06a85e4aac7023c04a83eea06b024404a84d09cab395481a5561828a1632aafc1450932103424b555d828a0b5a16ac2d5040e0b6aaadd1cd2a35556630b92a0aaaf0e342e481e6aaab09cc2fc55538c1e184408b555186ce5192aa7c51f06ae14fa6bcc151029635e2aa6c36928c9552e29081e103ea0a840ea554985a208142a095478c2a183416a5545893e11b2a46c6c90d354e462b08618a6a319042b6501f81ea08827f6c05b02613fae321948c96df2d841cd8b6e9f7b))))) (q (q (q (ReplayFast.packedGroup 6 0x31c2448481237213f46a38967095e0f0cac9846c8e9f059c0d444af884a25d42c0841f12290f0e4998967005e00741b9891d068a37d2092cd3b02de02540498091024a363c6e78d771ba612dc3a74125878605bc69d80c9018e049418380950586379a092c16f1a760494257874f8192031c18380950122190416182cd26a2184c2698653129112be19183f30a920324063809107021d1487f830705620b344088d8d096e371a1e1c1251b0a02546c08323012235bc1fc84b7011e34e42a4874f07920f0c1ed83dd095e574c6be474f87f24b643a744af8c6602546c0808f1a7200bc00e83db07ba35f41b784af06e5351e06580c725ee13f269dc2df013219043f9416f8c7205bc16f80990fe707f42b6861505a50b7e16e87f282df1fb416f938112e602540498dcb1bce05bc2c78dee82df0b7c04a8de70122364c9c0867102de37ac4a442df9a760b7c3f94d3b8fda15240928095011e0214049809112ce25cc28a8d470b5a19c42e389750b0234ec6cb8d491b9e164470187a303060fe43d88d4d1b8a095c0de90f901c217ca6a6c095011e081c1058e5b10f134ee3f689731a8e19c40b789490a92023c1f9832306f61cfc3a286a721fe353c89b83bd1a7612dc6a68dc7040e082c6dd80a31bb934ee04780911b1a34ec103820b1b16028c6c84d4f812a024c0488d8f1ba612dcae74d47811e024c2b58207041621e46a38d4f0b1e35066a08db1048a37226a7cd4f1bbe09146de4d47812a023c0498d491cb6373a3f6c6390a465132092c1251a6637946e18d47206a252404887ed1b29351e06480c70c1e184c6a3856d1b9a19c46fd4dcd812236540498dcd1be637c26fdc2c1060d1fb63f688fa9be70b9c47d4d478126373404a8dfb1c02159c2c7852312e50496ae58d4705c604926a3c08f1a8e02546fd89670aee15cc48a8975085646ec73f89732baa37cc1ee95d788422472aeac4212ba700bc00e891d06e657461de8847129146ee06580c7012a02448dd8dc38122365404a8dc2ab9f25246ffc45109a5370e2678dff129104969c086530196032401681250c6e17a41018e010a9e370aae5d5cb12dd573631a8656ab970b8c6f255c9806a00cc152444386c6110c9484d7989a235e426555c7812602548ff429989e2478a08dc29902360aaaadfd5bf16d5571626a928aab8753dc5c385791715570625b8b76ab7f0d145ad413d81fe04f2adec60705514c9e8ce8954a203440429a4a8ba436463499382ff060255d232cc659151556ee8ce807aab7306146d453398a264ce2adbc4e90a1d56d693a918ca43f13e490f55b38e46456aad8cc5d0afe318aad7c4e519d556b64ff95ab8af22802ad4c9ad03b6280aad3ca79024628e2664ccc3199e15cc66455a58b9e17e2ad1c5790afe32faad0ccc10aea331aacfc28503f208828b2c5cb2ae941ae53983bd20d618148b24a73877a29caacec49d092e12849b7559b852a08ac17655998c5a0bc487555978a461692955c5230ba216927a0cf4109a5193e268864f099523162d688c49f134aac7c455878a460e242e881e6aab716b49a0544d8ba2159aa19c5d11a0d4e66a2682d2a61b0d8c23651dfaab600da8eac4112619462e2e893dea2ef18ec27d8676a26318e42e88568a11711441984f63852e0aaa599cab5166608ac5c84f4da2ee45d27a1c62528653cfe2bf8a8c9e7b110428a83450a6a0ef48ea4f2d9282127c791c05b08d93b26178829b05d13ab62d885928db7148c796429d9d5a0a7436d4ebf820e042c2664ebb8b7e48f275bc09304de55d2756c16b0db538f60b581651c793946285908a9c8309740f74dfd8aa209748984de98c7e51d497a80369bc3167c11c4d7387f635ca6edc0dd00f137460df85e3082219da6e0c26f047136e616e8db783fa086a6dad56d0ced194607c850e895b12b43284d998afe500a6bdc2dd063923de47b8e1e8dc71b8c7094a5d9c463aec0b38ecc91ef3b240b38eb68dc73ab40b38ebe8db739440b28e40853b05a47b141af92ce21e40ed88b2835709d42f24001a0f625042359593035e028400081ab11ed02866f4814f1e85000627f80df20f60a744a0846b2b2606bc050804500021b6c0a783151bd11b6e36d83151af51b6e7a1830f00f23d3434f817b0db502860d79593128211ac14e907b09fe02846da819f20f62504235850f00b606ac18e819d025600c49cc82212a0e09c4167866f060d06ae00089412b2611a402d829d025600c4083944b05ba081c1b1835d147e29646db8a1b2b0e134452891030612297479d8a648003067c83d894108d6564c0d7850f080611a414e84ff1b6e06ac00080a109fe0e4419290a50dc623dc85981c9273218620d5c05b01be0c54185812b0c9e00c407e8f2302ee06ac36e86c902ae3664a9d8dcb05ce37826dbc19f01be41ec4a0846b2b2606bc287805b053a13fc83c84b309923c8c0bb81ab02561b7407e86c902b10006050819f0a1e13fc0004db58dc623de47b8db88dc7037c8db918b0d5602d436dc6e1035500061c8805b01be193c0958f23006200cc0bb81ab0dba1b8c36d86a70e1a46dc000827b1b69028679f814f1bb5000611b823d2b0e09341378001251a02841ed836e9b6b374401d8dfd1e79366601d8dfd1e850006043800100761d2c6da83f31b6d360e018812a835f360c06f829d09fe) (ReplayFast.packedGroup 6 0xac00e80930256227c3b485750db62292403c7490c220b7c015801d2b8e04ac3b4c897106e222c45483bd10811d2630882df024a1914047802b003a024421288370256199c3a4889f0d72108425847498c2204942c184211111199e3a48a5c8c23184416f8125005600743b48847106204ac420866710121ae4210881d0b06201a333c831023e199a404c1250126205440483bd1046571c4104841812a023c0488e5710823da40b58e4690630494418861b209e4ffc0eb895d109520c6092884927f220c2410c81d0db615d441047698ed20492420c095011e024472b8eb88c2304943088769901e5052308c2df024a18442c285790ed2023c04894151082047c3a484a1100d210642095891095209608f94148ed30494308857f103a505408f88488d730d8cab14611909e199a16fc1250d720b7c436886f104a1da430889110afa25ac28d895d0a7e075c19a83631f0224b23b4c2df0d7221bc092886d104a46e44a189610b06244443881db0e3e24b422081230ed121be35c82df10da46e4092857f0b0a15e4437881d121623ac38f892691d74fdc092486f8c22243c482851b0a7e0cd41b193fb120521b609288ab0afe16142bc889f1112448445242df8d7246e40928095011e00ac00e8d4305be22ac44b888b0afe161444f88892b8e22a41de885b025620dc433809d101e3882333d41502490b7e6a1866705be0074015812b0d7204944078867109e1614403811f1081213e412811f109d219e255929a85bf0074015812b23720b7c18c808f1c32025477d80931dce571c777824110de21b41de88668ccf0074015812b0d7246e404888eb104a250c427811f05be3acc0aa866691d746e40cf81250afe2074424893f023e49a486c88ea9a87031c05e81b49a830e249f346b9818e02f40da80990516007435c802d03ca02f4215808305ba088a35cc02b003a04ac04c8d410516571c21280cb019200bc00e842b0bf217a435c90e49a83142c8d748f58c02367a333c12511d615fc47a4125824a199c7fb4d3f908e00ac00e812c92b313548d74667824a215c092882b0cce25640d280c7017a06d469f882b0056007404888b30256047c7544d3f82aa23ea697c35d1ae125e61de949d097525d6315944492df08ac7824125824a00bc015801d005a34cc8e1909c91c7090c1208ed48ccf4bdc33347a982562502333c667084a247443c80930f521b6c4b98095011e215c04e88e312920ef47388967845623ea471c0911f75199e43c88fb12ea1ea4092866705de486c471897910ae25d406580c9011e00ac00e80930122162c11585b10bca3df473b815502d2252477688470259199e42b8093013223ec3d480910cce341c76082fd0ba225244b981551ef5199e47d89750f52049433388e392e6571c4b3858107122452333c97512f2032c0648095012602442c5822b0b6217947be8d2f0cce40223f0c61d21f9199e3f085b10122199c25b8fbb12911ea6092802f003a00b4015909d085602440658fbb129225bc06489750ae6259cae389730bc616bc8c689790c5621e428b88b311f6188404a8093052a08ac99e91ad20111a5e01d919d1bb5049609280710196032404c82dd0d2e19040fe88e30fe615ac14582fd23f91a5e0928d3f10f222cc04c88fb052a0b74038801d005a25bc34b828b0446075c0f295c7253e25cc2d6851704564cf42c987a50f5242f43818857055a05a412546979a7e25bc43c88fb116625d42b989672b8e25cc28b85af04561a5c2c948e3803a00b432081fd26fa238a1f2c09d07c934fe9ce80989a77128c86a412581324e740924d39a8ba18461ad9562824b049443c95c712e6026404982dd11f608ac6e581250c22082461cd07b0a8d18460928d3910f2571c4b9809911f608ac16e86110196032461c929f0bd246bc17e831d1ca20b4261cc61112de0494ae389730196032404985e312ea16bc61c90049a73184404c81252b8e032c0648093273a0a2c4b9896f11f6178c4ba8879045616bc6ea9005041a30e62a88fcc91ef05a4726461181324f9c09244af9c8a23da1e1cd41078634fc11f8d42878709041218db2824b049404c43b98c2230e21b9c23f1c2d05be70885331c3904969ce812502de259c1b989750ae625bc32081fd07710dce092896701260dcc36d896f0aee2454047801d012600b4145887903ca0ebc72e437392e604940b789790196032400e8093005a0a2c47d8879045606bc0f28db912de17a42db8fb882df4e7417e84af12ea23344b78e7f12e623ec1b9820d02dd0dce9ce8879273a12bc4ba896705fa23344b78577122a108448e88fb1cfe25cc1e1808f012608ac1b982090ffd0f0e107816f82de0f0a257c2fd273a259c31e857312de0b743f943c392ce15cc4ba8577122a575c1b9c3c32ba20dca1e1c095012640042a88fca86e70f6c4b3802f003a024c4998373068a3ff42a88fc882df08ac43c4125813204940b78099003a00b41e18573273a25d414582dd03ca088a1e1d39d12cd05be9ce896e824b0324063816f1a76049432083068773032c0649230824b34e41e18125026e0ee42b68d3b02de032406384ae9a7305bc69d80c9018e025404884d10c1e184c2b684af83fa0c1a092c12523720f0e69c816f0196031c27e8d470c7e35242838967095e0f0a6a4c449093e126269cc16f0196)) (q (ReplayFast.packedGroup 6 0x37526f5c3fb07fa387c23e8e249bbf0e5c2418e1e8b7716ec0c78e0f1bbe053c69ec3731a6d16ee1b98d370b760224706818b1c1e053c6f545bb9a6e386c13081751a7a053c70c8e0f0416081c0c88e171c4e384471280e50bda00fc1fe865f26c635443be8397073216ec70f8e1d0a92420269ecd371c3609846f58e0f031606447068e2507fa37d401f8e11040a34f40728e169beb064471283fd04c2018c0ba90f301ca37ce6f28e169bd70bcc7134ddf86e6067471283fd032a383469b80e31aae4432179cde505e5376e89a8e0c85e737ac7148d3701c6386c0ba80d501a6385c1298df10562377c899865d0e621c3417982810bd6369c2f385e51c2a158c2c582e71c3e46ac7068ddb032e38926f8cd371c36094c07189851c2200fc7a6823f1c2a072c830904d0472387c2a4859f249238826f5cd3701c6386c6f28e170bda1f6c38489850d3a379e8ba8e109bcb082c70c4ddf81c643d417a4ddb81c605d41cb83f90d62094c1028e169bab082c70b8dd38bda0a0269ec08902ea34f48b84d5781aa03040668d37015e096c13082551c2a386c70b8f21033206547078e0b25c6053c102903d1c211cce030825f0a9e43e43a580071aad16e6037812501b24b94126827104ce38547098e17037a374c0f580e50de61ccc900858f0b7238826b7c397017202bc12683231ade15240e08e11007e56126b7c0af249234f601f8d8e8f3f094c1308e171c5203ec20291928b13387418f85888e8b083418e41ed83da0dce1078e1883db389c0788e130f3e388c84481ed1c3e0e9c6ed90a3260e385401180391c2205bc0de837283db388c6b78e25211238743cf8e131c4e0494034855107260c7c1fc837b0e8a43fc89b8e1504de07b4705818d2ae907b67098e270aa2388c8448e1d07260c7c6b78e2507f20dec3a290ff226e38543a1909f0f3e07b415a8e1b031e37520f6c1ed0026254a1b9d36f0a9244dc37586e51c32077c10b83728f3f1e7c8448e228f3f388c7148ddf1c4e384c2a78de51c2205bc69e937707221bcc3cf850d0b0e19147894de5809e42426efce270bda352269ece1102de34f26eec39107320e3c1928e1c9bb7103c078806901263c841378e1b01b246c412e818b1c16383415a91250d8a43fc78e8d849bab01a475b4dd3824a15442a78e1f23ba38a26e7c2e702b507c60c28063056a373c89f86850dda004c0f84dcf801a003c8c04dcd811606f49bc4dcb849a09941338e131c3606f415a81f10d8644926e4ce291b8f0fec1fe8e1f1b8b36347124dbd9b7a370e07a8d369b7b06ec0eb85631c3e389c2a480db018a00fc1cb807924921a6434d8e2122a603ec3728e17047e4b740ef858b02de0c9c1f383d29b7738646d9c30f1c3536c60a78d978292382a6cac24f047e3d326c9c3a31c4536461878e189b1f38641038e109b1b11f47114d8b8a9e389a6c2c9ef1c21360600981ea9afb141c711417b82f6094c3a54d778116096489f432b86564b7a6b7c0f10a11353e2a88e2692b70fe44ad8e249a9b007c8514d499c2e351e10b8e189a8709bc205859f07a600d411c427d847e09f23cec2c51c3116262a68e1d02de0e4c96d879d0b1134fe2a6858f263d2ab60c58e0e950b0b0470c4a7581164e4a52ece1d143f0f9ca234a17824a389a4adc3f31c4202544ad46ad87ce3872281c54f0a061ab22dcc40700de17b42a7825125ca38540de9137215a1bcc88a823f0e661a6470885b90b164cbc1f38e1d247e34dc4f7c2151c312656705848d1c49140e001800f0a05262e4a18e18930b081c70c497b8902388a4b5c671060d250e4a18e0f238a0434706818112c30c4470d494382ee54cc706493f8252387a496c4831c45249e2a9831f07f60e02488d1a10939243e892916d25d50cbe90f80d882670a3407a8222818f031c099856304e6103c963838f006a0cbc10185a9060a17a2063c13305f6031a485c4492b39031e03680c1018e04cc207956d081e158c1398dab039e04cc0ca819d0bd216a42108905a4ee126a14ec29d1d5521be0e08222826721bc0998563258e1c7c250849b25964acc279835f1d7e04aa475c0e3229922264448243047e38c2444ce2d04823cca099c56310de4b1c09984f3111122ae0939476913f4d744dc4897909627ba445c4910c3104ce4378563258e04cc444c421093521c68e692a08267158c4378451081e09cc8bb85e92516162c96380c10bd602a42fb83a3074a22146d581c1004200c40998870910b051c321849690e339744388ee91ace3b647788e2301ba489a438c871110a287c0918a16910b047c0908aac90e326544bd8127131921be2b18273081e45dc2f485a90c2a073c101814705ba4a82436c31f25b51ab612f86ac90b716fc542484f930a29d40918a329097262c9f98a3a909303d4abe48419caa25fa41bd53d106317142fc482382462cfa14fc1a5053d20860798051010520767fa836a900f145c9a947698892504a3a4c95d04060872308c1fd04410b7e04e812702e5049616f8611100e571c0928749112e22a469f88371c9e08ac42d47498c222212092c4b3024a0b7c40395c70e9218444368768824b1d2430888ab100e1844092802b003a16142bc812d114a562444448158056007409548098882048422f48078e92184409288ab0afe227a3a4d1b9100e1d2430882df024a) (ReplayFast.packedGroup 6 0xa347098065011202d42b28aeba27e44ec4968e1f0aa62bac1c04565821e04341fe83fb1c4a42d470f428d8f3a0a322aec54d1c4d0a36088810f0062080c1468e1f06f715742b28618851b04440878031040634f47148549021a383414683731a6e0fec01883ff080638847128e27064612dc1cb837b1a7e1cfc70a874d131738d41e4428d804a00ac0b780d91b8600ac012816f01b2036c088810f0062080c0868e0d016a34f471483fb0a9202247138397131644f205ac031049a2bbc6a38e291b8e080c05a8e0b021e044469e40b580560934012816f051a351c714803115de371c10185d301b202d407e8d8d01ea34dc09d814f1bbf03e47074d8d80560934012816f051a351c714803115de371c10185d301b2389c6c68e1f015e427c34f8ddb81f203d47078d37029e0e5c03e4dc795de379470b82531be936361468aef1b1a38846e38d471c51371e0188dab0b36543a6a3cd4715dd36365778d8d1bea0a8c146826104b238a470a859d2a3536f6012802b01ea46a26c6c3b3051a2bbc1268031040636ac91e428d95de0a347148d4784aa37ca146c40515de0934012802b006205bc06c82391c2a093c70b828d1b7a363a146c28d0bc534f62ad939095df384c12e8e1b04ae385401890ba921319b42ce86188f3f19cc30685a28e67102c2cd931a8e5b06244a182c31c350bd632e8e0f02f20ac406d80bd02de053c70c82c11c361e7c17a872d0d3a081c6f346e584d24562359c0f501050e9e87f881083df363470f41cb925a382a0d6c3a71c4505d6359843a82df05bc70b81ad1a8e34da0b7ce27035a34dc0f68e0f0396384c0ba825101ce05bc1c883a50756387c70e8551063e2bbc8f881ee82df0304399948d0396384c1288e27035a34dc069907b01064c1c0b785470042008c01c8e11037224240f586eb0dca077c11f8e1504720fbc2cf85a11c5253ec2f68d04921315242a88dc68e6706b469b81ed1c1e039c0e58e1304a2389c0328175018217ac4f78e110e6606e483d808302de151c01189091a7a1c2438286ed0e9607ac0f785491b8f41f470f4d3d9c1e039c0e58e1304a20a02399c5eb035a34dc83d81cb1c2638440dc81ad1a6e07b470780e704a2389c0608e1d0726387c041802320fa15240f586ed2381140e84f87b4835b389c0e58e13035a038c707818d0316063c7058e0d1c360ad42818ddb1cb21b1484f800721fe1a7c6fd85491c81140e0e58e131a7a06b40718e0f031a382c0c78e1b0e66387c0728e1701aa03042818e231c520e8c28689638bee10ea399c2b50aa20e5c6fe8017227106b669e81cb1c2605d40d68e1f0aa20e5c577825d1c361ccc700910500f906b60e58e1312c6389469e81751b8e388404681ad1c461ccc70d8e990dda377c2418e0a9bbf097415a81e900261a12399c18f0332383c0a78e0a835b364c6e38e21011a072c70989631c4a34f40ba87331c5206b4883917500ea387470880072102152487c937904ae385c9848e14835b02340e58e1300ca05d406a80c10d321a7c34e93190dc23a641288e1b1c2e063c2fb8e0f087613fc0d64dc79b260cb40e58e1301aa034c96390a50a92371c70e8041073201e434c9115226e38546ef90b108a249026efc5230b3e15a26e3d2c707ce525c99789410a46207269ec0d5018202c46e38e2912c638941fc83f51c3e38841968d3d07220e649638e1d07ce525cac084369a7b371c71480b112c638941fc8e1f1a7a1a641fa8e21065a01e4711803900820e8c70e83e725ae525a4b1c1cb1c2605d40cd819d0322382c4b18e1a83df02e40e58e130aa20fe40f78e250336067470582b51c3534f688a911f0172072c7098d3d0a9244dc0f581ef1c2a06dc0098ddf1c160ad470d818f0f6a383a6efc0d3033638941fa8dd39bc2388269ed11f0162072c70981751ba6386c69e8e2503360644705896392c6383a6e9c18f033206547078e0b25c61ed269ec3f51c4216ee6c992c6839705d40e585bb1c1e07b40c58191031e34dc7118e0d1c4a386c28180891c52386410582071c4e385c70880e504a600fc69e8d5107f20fd470f8e210ac60e8c9634d3d87320e5c70e8e1f0ac642022ddcd3d039605d40a78e2301c6382c70c81990326066c103820b1c3638347128e271c22385c1298089007e120c70f839707f235420e5cdf303960bce07380e51c1e07b469b41cb9ba605d40698e19041e081c69b8e271c2201842dd8ddf0d4238943868e031c36094c98c8e2105e6382c0c68e0f11422ab470a8e2903963782179ce19041e380c7138ddf1c4a374c88f82f31c1e062c9718d7e9c07374c88f8e0182ea06640ca8e0b25c604ea6e9c6990b7634f2556c2551ba516ee7138df3155a034c072807d22ea0e5c7088e231c3e07042b18e29090616ec7054aad930a2ab26fdc07b07320e5c70e90811c3d2ab67088aad1be5376e0c6818b1c1644647064aad86e634dc01f82b101ca01d434c911f1bb638641628e271c1646441798aad1c19376e0c78199032a383c6ed8e0a9beb2a1470d4ddf833606740c88e0b05e6383a6abc77b0e85140e6e38e271aae384c12f854f0a06382c0a78e0f031606440c792e31c4a386c15a81ef0dde427c4a9450384be05d40c68e0f01c6140c6ef8e229aaf018403881750b76355c7058193031a3834707808901c637563a58e190e0a))) (q (q (ReplayFast.packedGroup 6 0x36c8d442b3822604541bd41ad80ca382c26980651c1606b415a8e1b1c320acc187c30f1c2d0ace0328e0b035a386415a8e1b056634dc25c8549016a03f417983111c1e053c8ec958289bf099c1368e171c2a0bcc53a42b3835a019470584df02de12e409d80651c1607b470781791b7a152413381fb04da385c7098e1505e6373209dc13b1a6e06b40328e0b0566137e70d82b506e70dcc70942b3827634dc1f88025005605bc07a80d904ea372209dc1ad0562019470580310276388c0a78deb1c32383c7148dab056504ee05880b7097215240328e0b016a03f409d909f2b06384c2b18dc887fb01947058025005605bc1fe44b9806610046c9838e80f7427c34f807a87fb482c07d8e1b23260ad470942b39c260ad44b04235816a413470a808b1aa106b6200801f035a08d43598d36846b0acc70b8033035a11541c780651c1603f4711847d1c4a061c0a0909f046a053c70c83171c1d08d6179854900ca382c05a95831c260dec2b181131c5238341fe910c835b12e484f869f035a34dc1598e171c460e7c11a8e1c8973019470584b909a7061c6e244b980ca382c07e81408567019470580fd00660acc132826704c6384c70d8e151b260e3c2a491f505ef1b0c40842b3805605bc3dd428d9bca384a11ad23f1c4d07a636586ed037a044615a81e880cb02d407e8033021a043c0888e0d01120a3415982f71c5209a413a826f04e6385c70d8e151c260bcc1738065046a387c2468e250e66388472483f5222508d614682f71c5209cc709826f1c2a06f405a82351a9e07aa11ac28d05ee38a41398e1300ca043470682751c3609bc70a82e7037a09a470b82f30566035c04480b501fa00cc37586ed22821b2489f823502b60fcc2c584b885ef0a3417b8e1704c6099470a8e1309a61bac26f8549226d137e26986eb051a0bdc70b82651c26098c70a81bd127e0a3417b8e1704ca384c0868e0d04ce386c1318e1505ce043c2d690b524a63894713865f0a9e310a269c10d1c1a0a3417b8e1704ce386c1318e1505ce099470981bd0566035c05a80fd00664504364823502b6162c2c784b989660f6471042f785ee12464968e1e85ef0bdc69b8061021a383417982b3011202d41fd86b50e1a0bcc247caad1c4d0bde0868e0d051a0bdc70982711c3609ac70a82e705e61bdc1048e1085ef0bcc4bd8e2507fa0acc032810d1c1a022405a8aea8253134c09442b3821a38340c183c8851b00ac012816f05ee03646ef848f1c5215940868e0d02ee12442478e29005600940b782f701b2036c1468e1300ca022405a80310d6a1df41598a75097112462478e29051a362c70942b3821a38340bb828d1c26123c714865d1b160a34709810d1c1a022405a802b004a05bc17b80d901b60acc2488e1a89a7005c1c044b99c2a38d42de448f82de0acc70d848f028a0c1a248c7e305620c1a247c02b004a05bc17b80d901b60acc70d828d1c2601940868e0d0112044408780b50066197433686710c3238940c1848f1c420fd425b80bb0ef6137a247c59b1b190f1e89d895485ef0f1c17b8e1507e203141598e1b051a384c0868e0d016a00ac20091c90806387c7148e250aa6060c53a43c78566386c146810d02222bbc20183ff09a60f1c69b80e501c6385c1898e0e878f38341ff8e210806389425b84011c5215ac0f68e0f1c26100470f855314fe068c4f942f78566386c17b8e190586250a17bc3ff021a383404480b507e20a3470980650d6e1d4c17b8031078e08e21e4c97b1c490f1e71083f1011202d403286b70ea6162c94683c7096e100c71243c787e200cc00f83c9078e0c8c19083db1c3e38741b7839f1c450bde1f88031081e10442058e1f1c4a388425b832313150ace1468e1300ca04347068089016a03f401881810fa22bbc385911d05660fc4207841108161adc70f8e251c421d4c25b8e4906460b9c69f83c885671c2c88e87d115de0434706828d1c2604440878031056615242af8e1f091e0bdc70a448f830202d407e8033037a0b9c53a913702b60fcc37584b31c4245041ec858b04690bde11c859d28250ace015802502de0364385911d0fa22bbc0868e0d03020a347098111021e03f40198031111612441598e211aae08e484a8e150966373a159c0330fa21244577810d1c1a06041468e13021e0444015802502de0364445870b0e5e447407e80311a4a123c11c85e91c2a197433582e705ee18640ad82b7056612e2247c0650b16123c30c859d1a8d12463e88aef021a383404480b503020a3470980650066043c088802b004a05bc06c888b0d6e1d4c385911d01fa00c47128dc31c4212dc72482e71c2a08e42ce858b0c320f2419184911c3d370e7068d571b1b13341ec4d5780ca162c2cf8d479e523852445cd471c4a0fe41fa8e1f1c421cce399888a9a8f123470f8d4707e638826a3cd8d08523fec24786188e1700cc08781110fa204347068181011202d41468e1300ca2bbc05d802b004a05bc1f88d571c4a1c2c3778031234e385c14085eb1a8e387c1f98e211b1a152489b8de11c2936362f185e70b3619ac30c4d5787f2387c6a3c55f1b264dba577c025005605bc06d91588fa30434706828d1c260094015816f1c522bbc06d80d90802100c1ff8e1f1c4a388425b87d09a7f162c11c8e148fa34c746ab87d095df38a40868e0d0302) (ReplayFast.packedGroup 6 0x3f413491a6816b01940b7806d016a384a07ece0f1a6e385c03283f102de036407e8e13022a386c09d82f51afa0ac47078d3700ca02dc1f8816f09fa04a432184511c1a45bc87186c50e62472c70a82390b3a4ae415e8e18827734dc032814f1be2389a08ace0f1a6e03f408a8e128253137471083f303dd04560b7867100ca2a1418340fd80ca05bc05ac7af1dc60ac44b58e1a80cb09cc13a8e131dc6386a008c0330276387c0948e0d0226045400883f107f60fe41f98e291c4a388426483d90b3618643358d7d09b900460948e0d00ca382c05a80fd004a00ac0b780111c4a05040ad8e2909be104406c80f9236603d47078e171a6e053c28c415b8276387c1058e130aa60044712814103d2019470580b5004a00ac0ad81792486383a0a0c20b1c2604ec70f80651c1602d410b8141046a38a42a981f11c3609b470a91370de61d1c98e89271c4241e470e414181ae082c70980111c4a04ec70f80651c1603f405682f31c2e0ff41348263028238a470a86c50aa60e9a11ac20b1c26019470580b501fa09d41378e1b1c2a061415a919e842f082c70980111c4a04a470680651c1602d407e84c91c42023410b82351c5209d470d8185231d08d610b81291c1a004471284c91c4212cc1058e130276387c0328e0b016a154c0f8931f1c36163c1368e14842f035c0088e2500ca382c07e80ad05e6385c1fe826904c605047148e150d7e1d3411a420b841609ac70a808b016a099470b82f300ca382c03182711c36061489f912901fa085c707910b0f6a4d641078d36846b04a4706813b1c3e12cc26487d71c41085e10580c3002238942848e228417004471281e900ca382c012802b02de490c2018e0f01b205e407a8d37029e004471281291c1a04ec70f80651c1602d407e910b0d6202341ca8e211c3a132483c41e9804a00ac0b780db234900460f48e1300220bcc6f940118252383426a820b00220ac401881e91c2609c41018115022634f411a8e15011615240328e0b030e04ec70f8063016a03f4012910b0d6e1d1c1bf87c7042e38849ac8edf1c1d08d6964915e802307a4709820b04e2019470581870276387c0948e0d022a044c05a80fd0062254c3638747046a1a14045808d0022385471083810a92177c10185a1059e186211ac13b1c3e2bbc159420b83d2384c09d8e1f004a00ac0b782350416036c1798e170dca0994159ce290aba0aca105ce1b041604ec70f80fd00ca382c11a89530d8e1d1c89481e91c26061c0948e0d0226018c05a80310d0a35dc0088e15070209ac2a492a10405082e11a813b1c3e03f40328e0b12a61b1c3a381e91c26061c05a820b042e385c1bc82f300221a1211ac1e91c26019470581870276387c05a82b11bca385c70c82f3041e081c10b8d371c2200fc03c86a3046a35443a385492791085e1078e27072e34da0f4c37b1c2e04ec70f82171c52154c17b80651c1607a426982b285ef019470580fd04c6099c70a8e1b056a0bdc4a9421786f6385c0328e0b030e02d407e826915de137c3428217056a383c1898e1a89bf00c4045808d1ba6385210bc37b1c2e09a457780651c16061c05a80fd2216053c9ac82171a6d12e62a9815a86f70bcc0f4c0651c16061c09d8e1f016a06b66a7815ba4a22bb41c0412982b604a47148025005605bc13481ad01f603620d6c129080a38a20adc0651c1606b4709815b1c320ad41848e1a82b7385c0ad81ad1c2604ec70f80651c160094015816f03d2386c1bd83f112b6036407c8d370f5e383a1bdce1705e60dea0f4c15b05e606b470980651c161f3c0328e0b004a00ac0b783f101b203d407c8d371dc6383a0adc2f3025238a40d68e1300ca054caa98e0b02fe04ec70f80b501fa00cc0b780d704ea09bc70d8e15056a0b9c0f4837b02b60fe41f984b31c4a38841ec85d922ae11548a84129835a384c0328e0b02fe04ec70f80b50aa60fec094855f1c2e0bcc25c82b509be386a2afc1290276387c0d68e130aa6019470582631b963852094c13b1c3e06b4709855300ca382c09482f30566385c269c2b51b7504a609d8e1f07f606b4709855300ca382c0bf808900c602d435a86b721fe1d1c09444b98276387c1fd80651c1605fc05a8089035a384c2a987e2856704ec70f80651c1603f4012802b02de036c06c840307fe38947408e20835b04ec70f80651c1603f4012802b006205bc0d682b301b60bcc70b826523261b948d3820307fe38a471282b11c42389c2a68e808567054c0d682b300ca382c0bf80890276387c05a84b91c5238641078e271a6e15348bf44b981120194705817f016a054c0d682b301fa00c4139917d04050ace09d8e1f00ca00c41fd8e2904e6080c151952a835b054c032813b035a054c159827109720194705817f0276387c07e8025005605bc20295751c4e03647078ddb01ea1a6435e8d36897304ec0328aef03590ace1598e2686f70194705808902fe03f405a86848567054c09d8e1f00ca382c012802b02de06b41398aef05660fc406c80f91bb603ec07a8e0f0d32385c69b911f226a053c1588df08567019409d8153035a09cc577854900ca382c0bf80890276387c05a8e19041e45fc69b41adaaa64fc42b38613022d04ee0328e0b00c602d425c813b035a384c2b18e291c4e0acc706808902fe375425c81ad1c2607ec012802b02de)) (q (ReplayFast.packedGroup 6 0x382c0f68d37029e01e470b800901b645d40588d951c2902c6350870d00f2385c01f80030072387c00480db20c2123c714407981f6002201fc003056200fc70980291c1600240f68d3701f203ec70787af1c2d00fe15880b70052382c00480db03da34dc4c28e1101f2383c0a7813f22e900e60148e0b001207b41fd83f901f2003671480b11c49000e00680291c1607b469b80f7000600a4705817f1c1a00340089314800700340018e13022201e470b80291c16002406d81ed1a6e01848798039000a010401f90ab1c3a3844158816e822300440448140800700340f68d370052382c00180f79c32053c1888e0e800700340148e0b0012036c0f68d3700c2349400186990d3e04543708e0f02f223ac3a580892589000e00480db03da34dc03a8111000603da08ac3111c31044600480291c1605e46ef40f781ee385c0148e0b03da4f3c69b40f79b22003203cc0291c16002407b8e0f02f2036c0f68d3700c24f32006c0291c16002406d81ed1a6e386c0c2800d1c2e03dc707814f022a37cc006c00901b607b469b80610052382c70d8185001a44fc376912900f2384c15a8111002647d203cc0790052382c70d818503da34dc030800901b600343a58699001e38740948039007e38440b7c1c30012030c05f80bd03da34dc00882030a9200dc73983251c42387c3ef8e26825301e40148e0b1c3606140f68d3700c2002406d800d002205bc09490f2801f07b469b80410359003603c8e1b0052382c001800f001a38440d68699222a04444c28e12835b002406d81ed1a6e00440b78075025303e4094400d8012377c0f68d37001a00a4705800901b6053c81e40799c3601e40448e0d002205bc0af4079856200a470581850012036c0f68d3700c244fc89480291c1600240f68d37002205bc07c8e0f226a057c706406581f20022014c00901f6124470b80291c260f24128800907f201940be8dde80cb002406d81ac805300440b7879d0291002601480091c3e01bc03c820b1c2609440f68d3705e601840b7840100ca389c09280d904de385404581cb227e29d434e8549247e420470e41cb80ca002470f806f080205bc713812501b209d40e540659c4e01947108e290012387c200802900f2082c709825103da34dc179806102de16e40e5924f0e0a2ab20e5ce1b030a06244ca40658012387c2dd85490416002470f80791c52019470d80291c26094417981f1039501960048e1f080200a40f68d3702de16e471340299c4600a470583f10012387c037807903da34dc0b78deb1c5207bc71283f51c420e8c89692c700ca172c8df8e0e83df00240f740298922002601480b7001100a60f68d3700f20bcc1058e1304a2353c1168e26801300a4035821107e60fe471080091c49084603c820b1c26094417981ac8013100c0f68d3702de44b40048391072a35f43568434801301e41058e1304a207b469b82f31ae638a4713826f0aa2385489b86f3222a1d1c34c837d0012236a014c0790416384c12881ed1a6e0bcc7058e19005215241088e291c4e0e5c11683f91c4a02c44b082b51c821bbc88a909f0d3247d400288da842301e41058e1304a20bcc108402980f2082c709825105e600a4714821187f612e2014ce0b00f2082c709825103da34dc0b78e27080a15441cb88a312521f7c3ee8e211c4a02c428580291c2a44dc88a8699247e388c70e83a907ce10d2014ceb71072167c014890d08425202105c20b04d638541398e2900f20bcc0f68d371c4e17b44c28e11244e08442c5858f0e12388434e8a1f247e3872105c06d02de44b471082170416387a10bc06d02de100410b420b80da05bc1058e250806085e50b80d8841701b4713807903da34dc0b7812501b21014714854d04aa1f7c1058e188423093c13e420b8e5a061c705407980f2385a09dc3e7086d01e603c8e26825336c47074079851a01e4092816f0a9e15447148e1f04d2476a03cc1ed1a6e04ec036806f0252384c70f83971c32084470881b9007e01e434c873d222a07ac05c837e8277082c714812503da05bc11a825f1c2615ac10b874101b2385409d8267011644dc70d86ed1c4611f46f58e991c49097e11a812503da34dc0b79193071a387c1028e110252097a11ac2350519097e0f68d37072e00fc1f892f0846b082c71481ed1a6e05bc12f82170e82385409d9137222a1a6411a8e1f07f608b211ac1ed1a6e37740f68d3700f2010470e8e23064a0e7c1c7421784be04940f68d3702de035c1f88217045a1eec70f422d872e19fa10bc1ed0275082e092816f016907b66a489ef1c4e085c714812500d203d40b7820b0802036470883731c4e17b412682f303da383c2a781b903d642b4376823f0e1238543ed826d1c35085e713812500d203d40b7820b080203641798277002209cc13782751c26385470d89ef1c2246ac37b822d05620ad46cb420b81ea389c09281ed1c1e01a40b78e1f0416085c714840501b209cc13782751c26385470d91370dda1c244508d84842f387c71385ed13de41ec2c4420b81ea389c092806902de15442a68e131c5209cc8ac41ef88fa387a0f4c1cd0596080a0adc51d0a89050698a8e0c827734dc094c0e31c1e0bcc70b831b1c3103f60be9318816b03ec37240b19c1e34dc0a780fd016a385c70c8db3016202dc03681158ade384a07eca1702de) (q (ReplayFast.packedGroup 6 0x43243c1934128fa140235bc5b5268104fe51a813f16fe1bbc35b940516cd1ade35b86f30dd60d8ca1b868d17351bce09f86ef16fd1ade09f8b7f0d6e1bcc377c7830ddd1bce09f90c90c362e6c8e184328ddf14144d446b78de61bbc35b8b9d164a18b46cf46b78dde4e7435b46efa53e173445488a70c760dfc377918717351bbe2178b471152229c377470b8c4e367a377d5790dde50d45c846f3a72e2e6a377c8a7115215f4abc8b908d27054c268413f827e1a4a375d4a717111a1630f932a894f07e40fe85e288c70554839413f894e1a1425384d508c62e64a459451027e15fc5c48b351152435c17782f1164a19040fe82dd27311b9620885e48d7b15fca4546b383fa460a253c6b30d6e129c3498a350d661af4a458b9c8d7b118c5cc90931736186ca28813f0afe2e248908b57156e1ad68888f908d671acc35e86b30d6a2c9431e86730b5a118c5cc84a528a23bac32646b588c62e64359918d0b5a41543e48691094a51442f746b3914e22a45454029880a00a2352c40b2319118e23186a50d6a229c45486510d66143a231c6b508c615645b3446388c61af62538b9a88c710945ab842b168e0cfc4d486a50d6a4d145c88627218e1f0c3b08463024228d22afc55f08d91ade9cd8b9a8d6b4e6c34946b3836256d2358c1531f75079e20281e68d4b10945ab86a516ce10ac97b8ab7168e0cfc5cd861b1f2228d2356c3351f211a96283844908da0cd497b8b9b084a2d5c30d8a351f222ada350c36321c91a4e97b8b9a8d0b139c5ce467f83b63caa336c5371d6214ea32bccf302aa2a8a31bc155154917b62f68d170b6e34722f6c5b10b6a34522decd1b1a4216bc68f45bb9f3e3d240a78dee8b7310144b145a18c7e12622cec5d12479166e30e861f18b9162608782a48adf16a42d1826f0bcd1596286918886230c444448e2e8abf4424287455d8932041490c454580b611acabf453b852a0ab2292d3ed1bb1140e7c58f37029e36fa27ecfc505ce3f42138c271040513b630f928089bf136486f40398c3e00e226ec2ef0cf5134e1788ad6897313c4248c4512515123e31087b70cb61e4c38c95bd0a6d11769ab927e87fb18847a543fb8b0215fc64b43f1a972318c1a08c9887db05444bb43c98c2a0a8c1509488874f0a5429d437faada45dc93a437d8c7213ac2ed867286f70d6c2a343738fca1c8c3b690dc86b33c1c7788ea31ace3b347718ee08623025c4448f31048a3ce2187c84f061e048409389a6861f27a408f8b6481d703ac05442f788ba431a17ac5c11a0d0bce31c8676857b0ffc1e842b5872a49144aa42b38456515a153c74523050a362c9933b05d109f62e09202801b003439b827d0b0615f4682427d8e6e343c297873729d909ae01a8237047a09bc1f642658afe43ba131c5c10ce9097e14295a4848755dca0b927b1c56519211ac6370cad07be2e2920683db07bc0f6862917be189c66b944319aa52bc63482118b064ea20f8c601250107be0f781ed231907be0f6862519ba18943138ce90c522fa4a5786250422338c2ff8c750b064f0c1a181ef03e108b629294d0842318943148be90c4e510c67441ef889232c20f6c6270c52189431181ed129633745f48ce9129a07bc2df8cef0422146c4ae90e500ba07f40f092f523bd085e80c8ff105ce3e0a108c62516f2338c31282110b0610ac63a42118c4a180c4688b0083df18946798b790c4e33a43148be90c0607f40f789f70c9a1f0c38882ab0232048c4a08cb083e30cd41a19545196107be312862719d2188c2bf858519c651b463a41eda75207bc31386030c3607c40f685c719ae339490d82ef18524c8c57e41f183de189c31486230afe16140f8821118d22f7c66a838903fa4df2108c6230afe085c2c28629042213b433b830503322edc1c484a50929085e9bf893a842317742c281250c36139c311867705de180c82f8c6f1826082e9918adc83e304945f18cd718da139c90d8275060a33aa0f7c6270c5217445f1936119ad07b654e8cd8839713eca8441ad835a04840918a36835b29dc08f8b68830b0614537811f16bd06160908123145905fe04a84092615003e0078e7d1cbe08fc73a416f9542047c5cf4141aab24a8a09fcb910af22e62050c0a11f3104a614a81db2b3608ac6a5816905590456149956e8223112498640f78c0e14441b19291054e11ca05cc35908e902c6149948711d901f61158ec880f30f342d440658c3e4cd201fc6150c1a0b4a01cc5b50f6500a613a930e802304bc6d1400f801e3fbc1218fbe801f09141208fb6801b1a4c71b86a5192500260df85e7081616a2002c3e90151000e0068e131bca003c158800d1c2600a470581ed1a6e0194707814f000602e400480db1c2e095412780051c52385470f8e27209a35bc2a485611c4248ec9bd8a5c801f00a470581ed1a6e0194707814f0006002406d801100f2385c12980051c36387c713839700fa4c5434c91d31c19003670c800304ba386c128830e800b000c1298e1b049e385412a8e2904a2384c54290608007002407c800303da00347108e0f0072387c0148e0b1a6e02c470980050d32447c88a8d93258e15246c087b4801b00a470581ed07ee0fd400640059c1e02c470980291c1607b469b814f001200fc00180391c3e036c03a800f000a387484085490a06560a058cd8f0052) (ReplayFast.packedGroup 6 0x51641e88023006a205c62d8c1115b6317452d80ab167a0794413c09d02aa38ea40bc59b102e31ac6388c6d29ba40fa40bc7fd0feb166c3fa435985ca126c1ac8c5918ae31442bf8eb50c4e18a46298bb30a4617440fe914e86b30b9424d87ed06b116ae314870c86b30d64006831b0ffa1162172c2e50b561fe4405cc5715b2314c628859b0f6e1e4c6ec81db16751fe62d583590b56166c3fc87fd18c62b6c62f88058f6e1e4c6ec81db16791ff61a293fa8ff3166c62e87f588821ef43b38b4320e22742389cc99183116ae29185d10b550ba6313870c85cb0ba4172863121864c842ec823685cb167400682e50c973164a1a8c5285cb0ba42ce83590b3a00341b5859b05ca11643258c1115b6055404e891f1c95192e1a28f8502aa192a172c36b0b36003422c831b08820d148178f850e2630746498c8905ca189c28991008e273264531464ba672306222cc00d190650d463e435998d6316c6388c6d29ba326218dcc65286a317a174c26d046e074c0e88908855b1c4c1564053815634b4029847282733194a6f8c82819f28ac0ed8a60819b51ac63240bf8a524612052c5c1253d01b62e892c880d74d1460c4069879a4a2c267845902bd017e31d84f10532249c45085d121f5009e31c82f30ce60bbc2d682e90c0e164a012d33f224d006e00d82e30782006e013801b004a04ac05f80a500be209c42988af023e000c04e891912261c7c497806905ba4c5c4704069819a02fc03580692ad64e3c25281b480bf017c40280cf027201b2067c05f0ff23394405405fa472017c4698843111a07c4957864b116a2264449405f80360094095805f128224342508825107d017e4219414804f006c012812b004e21d442c87f5105e047c432805f094246f4435406f863e0d2a036c4a11219017e03580692ad60c6c6d6402780da01a411082dd004e2384037806900be01b410e81d7019e0ec44138359117e24ba1acd317115d033e41388af00be01bc03584a1125e048c91787170ece1e244488945094a205c067845123361402013c06900da087402f8359094a0ea425082dd102e006c01387fd09aa3a7c29f81e48ffb14043c187850ec21f1486386010c5221f43fe907111910d66677884300360094098806d00d601a418b830906b133be0378069076201b410e88bf804e221e1ae944a80bf517c489806d00d2087402f82dd117e33744434a6f824229ba675c4b307a133a634c873d2411339642191bc99bb075c9884cd78e32213240fc335259502b60568076827312ac9108d351a5e0cd409c881e99ab05f40d44cd186ba485264cc61d207d31a6145800c985331fc9918ade97bf168c2d4826f2b212e7630d8f909737075c1bd4469aa0e11a43a54b998a42070c2a04b91860a45da1bfc37f2ada480a5c4c15524cd2dfe6238581183d2d9e6858d0d24be34725afc0911f452d5e203908a968f19cc18348db9066049c46d44c5898a1024198458d8c8612642c68617166b3fac8ef434d8e7e1ce41a644578c32116422b8036964b14744bd856e962f2e0c29d8c34960355c45c54afd97424cc46684233837a095c119481b8816206a577c0931ac12bb69ab8646881b10348464aeb83b6237a55bc451092d2ab6006902a951740b47798fdc950b000c77482411de1261e0d68987024e26aa471c8e3000529fe68d8d210ae6344a53dcb0f162615cc5834a778cea475433b4075807a038c0a88074912f022c127913e8bdb347c67a8d1b112e32aa2dec5ed0b7929d604580871cdd29be1a2938b1ec1297e30e865a8a5749e41e9941b1b39075629581d494bb075c46f4a3d852a533a51acf711121285e0cb816093e751dc5d849ef824625824f4c63b064a21b41c747ef8c361fba4f1c35b2429192630d86488877101421d49a9866a056a4d1c40b07a1265608c894112a5252e0aa894a931713a444248978a2e29ca425c84b112e29ec08f8b6c930b250408c9166881b10342c6497b8baa48f2438c0c9239a21c24bbcb17147a049c5d348718c86445c4384185830a278c09389a292d71124841846c92c716149d44961a70622424adc4412005254e4a995a70242047c5b5495393da262409389ac9117127c4458940929b05bc508494ba3e6456a4a1d27d29e524fe14a948492773b44ac58f2e925b18541519488925333f468093fd1a05249e22884f10fd618ec919849684bb097412c8fc4921b033c9ca48eba09a080c139893691b73dc415648a988a213c43f5863b0cee4be40ca926a914f43ec450c481246649da39bcebf0e6d222e7dd84e12455222622884f105321fac31d92792466127487d85d1265d21be2e082988d874e9417491e10d8644da436c4f925e51d160bb8744805303e401443ed82ee0fb213dc0e104f51ebe3d788cc909f0fcc9d7477b87461dea2dcc0fb0b7108b631f822c9093148c898483981ba56323f1c63f25e91f7e250929a8fbb0ebc42447d78c76487a3e8c0871c7d1f3e2248f2c8f930a8ca9147c78c42413a367c1810d9d1ebe9c294bc8f3b0bfca48477d8c8654023bdc4010ac91db643782208ea7186c3108b768e9f0e748fb474b80b243423a2c0df0e9d1cde095812f00b64b2a399c059006e4bbc0f2835714bd04ee1ff813a8e63132484a472f872621b2396c32522351c361a28f888de7186c87046ef89e21fc499792788dd7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152e00d91a6850f006c14340d980360362298c01b20bd00de00d803689bb006c82844cf8c624ba225dc1270242267a223c529291d06e61a289c8819b06e422380cc891f138c55f94ff099d111e278934507e318ec453892686b308ac01341b983724e0417181b885d748a426741b986b2033422381b905d613c457384510972132c64883b304563d3a175c0cd09e20d641f880cd0372111c2cd94c7178218f4247860308a212e43f584cb191e054c1d987e10fa616b436082ea891f0fc47ad8b4887e3539c22341b9888e166c0dc8c6320a631920dcc4470372324c1f8848791ea1a3a0dcc0cd0b3606e462c81391cf211de1d98f34888f03346418b43287a0b945dd437d803618e41be8db486b3304459683fd13790cee17e88cd0c923062172c4f1235d06e62cd9052819b4e1c00d81b905ca033448187d708520dfa066c2e50b3603346358c73219e1f149608c6d0b8e341c82a8bb6819b166c23b80cd0b360b9423b8441090e0d6419d8441053618a475a853127f50d6650d8aeb14550ceea53835908c61f0c2e084d52582111a066cc8315ce2d2c06681db0675121e5a1873512c111de6098a5112b62cb21acc35912b2118a1acd0cf08c61f1426a92c1268a2ef4643851506b111661d98eba888f4d14339863d17790f8e243959084db08e46e0826d0ce908a66a5929324ad01ae86782290f8a1354960806a867728d429d42e5a70e0b9218dc1db091d0b961728c6318ba319459e857f29d22b6a172c2e5001a18e418d8c73183e320c220894306762f0c57381db14d2033422381550a760bbc38793430ced0cee31c82fd235e0b741a4431b85d20cec2bf8943063631c21a4c7f3091a1aca19dcb43052a1f2c53042e9982e15fc60e42e58b360b94174833b18e6324c2208b4b052a2b9c0ed845906920f8c5e181db05de111a22cc6230c72322c28994e086930d2433a444794d203340aa853b21964e921f1c2951a0e0d260ed88d11e5632442e88c8a8677166c17282e920a631c45a4844120862f048d784d515ca299c0ed8155024e12f480b853a863727bc4eb42e9983a539c60f42e58b36320c6408eb50c522eecaad8d0684772f042bf8bc283734e1c0dc420b84da074c417958e817f484c05f890683730b942cd81b9189a313c2208c0f04164d1426a846314b1082e62c8c510c92314a0dcc2e506d6166c18d859d037218e42e39345119a341c17784dd07aa08ec6378bb70536082a11dc8cd05de171c683823b18c22ed414d833a84774d1426a8441047632441de84bb0ee21e9c23b423b88820d1446682ff06024d1426a85c71a0e0ba4092823b06920ef428a84bb1ffe1dbc1158abd06b30a6c314879a8693006c26a86f324b231e2174c5c71a0e18e41ac85ab177d06e62ce81b918b631cc9aa8c6c837316742cd80a505d231846328c5f0aea189c0dc8d07176a0a6c90182ef06774c8c56d41b998c214541de88ff120216b41cd94f106760d243d287910f324b4c2aa855703720f8c22380190e8e0de41fc8a7302aa296a1f1c45912f10ba622082e91922322c28a83e30c1616b42a58d0717862b9c14d8fe32699182e28a83bd12f253c426a87a5235e2f0c14d862f0f350f8e28a8441068a47e41ac878d0c4618f4345829b17850ba61748575190e0ef41f18ae085d30ba431d835885d30ba4643459d8b3631ac62e80a518fe167463e85c7119a341c1778bbb053630a22cec3bd0882320c28b86270b3a16b46838bbb0536182c3d3859704562b7a2cec3bd12f2164426a87a5235e1e6c14d8bba89bb148c75d849b0acd11de9a68ae687370ef47b74331803617044918e7f0f3e168c905860d04c50c6e60b8c130ffa3042172c2e5189e3134220859b219e43144e4907116750b9619882e518b6537495f882313990b96198831b07360b9222cc79b09aa0a6c8d78bb487370e6c63183bd0fc216bc6998c5e87370ef41a2844107361d943af87a70ed653c4a4a84ba85cb0cc41728c6118aa4fea198c2e508b2166c1988c5c88b3166c60d8c171822304c1de83451cf10c6e18d8c5918ae3134628857f27610c6e172831b18b6318462e83bd0fc216b48c6843285d71374175431b85ca166c18d833108b2205a1acc3bd068a0d6222cc59b05ca0c6c198834508b231cc6cc8c6e88b3166c172831b06620d1422c8b67077a39e222cc345280632443db879308ed0d6679e947d1edd0cc663f8c6b08824bb4831431b9836305c6098c1d183e11042bf888085cb0b9418d833106b219b418d82e50662116462e8c5f18c6166c4028ada88b30b9418d83310fe90d66172831b06621c4c60743318c62462c29184c7032e4b8430c431b8fda0034325800d0636003422c8359066111de7b085ff1d690cc61a28c7119124e843ca876707350b96172882f0b3a202c198871305ca20bc3fc87f518b631749a5847715b6176485b823700422cf4055882714b51fd63fa83590fea205e3fe8c7086b30d143fe835888ef11dc9ef4713982e1c4c608433185ca205c2e8859d0c26183c198849b098a035c06a914f0cf607f45a347ed8fda126c2ce4817801a192c0068817063520be3078331098a485a40bc2e5087e500422c4713868a1c4c60e47f58fea31aa1accc9918d90b9617283591a66205c405466d98ae31346288c530ae6144c56c8b3b14b2076c093866c902f) (ReplayFast.packedGroup 6 0x49e20e5c19d01b1033606683490afe15d45038a97104a53da066c3490b06191430d81cb276603320e5c2dd0396212437e41cb8abe184c0fe8389077252bc09283832ac20e1c2ee81cb1016036403f83b101f61efa424c2fd235e120435946b1a35e104468345d3877a4f421a4c5d306922a4450093611a2218945808c3a8ba70d24358857926c2174a3e6c68b2aba04aa358c7cd0b0a191435847cd869212941c18389094a486c273912f092a0b349a843838712190c09281fd0706157ca5794750a46558489780370dca01fc13483b10f7f017410e479b83661d8e16e872385120c7238dd3f7198107fe0ff93508dfb07f42af94af0a4600fc20281aa8d8750248f3445983ae1f1a1b9cb7b150620944fc434988b22a442bc8a8d03fa16145308373151e0b741a48a950b62157c01f82ef20b5116636184590c3615e43bf90cf217a2e1c854811f13fd1b0e16e83490d864abc61f46c38c3643243e186c324fe2e3a361c61b219e42f4854811f255e28121c3c3870bb64652349c2ef05190d2632082fd069246ba2cdc2fb01b10dce3228373001a166c34985850d634abc06646958d1620ba349c6410a4607f42b485ad2866344437884d509b2337c228928b0865166e63b858519f10dce1b9859b0a7215e42e9d2af1a11166e9578d108abf07f4a37453983fa148ca37437386e6341c2e884590af21dfc51e8b868a6f0464a6143739a0e174429b8579197e0dcc5c34537952233049988b8a88b31c2c68244459092369c9554373930646f215cc453101508ee29187688417012410582ed192e320c5e18c1f0c3a29a42228c7b04760ae4178956909b205541b9423b85da2f0c60f8a69169608ec632444594d2307c0248c971906111422c888b18e511660aa915b0e521b5c000c941093e488408c8000888b29a4632844518e62d2c3df870f0d821ac48ad44458536187431681550882456c39287290f361dcc289851524aa322c22c8c9087f716fc94f433b893e488217ac4491282127c2af400182da00040b842eda5fe01249578bc48417012410580cf192e320c5e18c1f0c3a29a44a582b885d356cc3f242b998e609f63e9821f85e2415c360876309aa4e940a98664819f0ba4067821f287a250a10fc2e905da033a105c0490b36087c105423b85361f2a10fc049043e319cad8948a843f087c13e82f504760ba44a1930305e20a6c31290c70f9a1a543e187c102461c8c38d86c3057108ee17a827d0476522a17acbbb05db50f45a142e9a91609f60248bc5019a410a10fcba505d2410a105cc9719262f0c60f865b0e563b2411295990b5a16d42d88c8b2b2e3242067c23b177503360248c8507f6325205fc5d30baa036202fc5c10416098a024c0cd0caa01246418853019a2d2c10f805f122a01ae214837e80bf307c5348ae718b201ac64880bf00be31ca05fc4b3017d01ae14a809d0a2a08ac125806b0dfa0bb43d0815302aa165c63983b3268d01ae28a87250e4e1e4438087a70a72352c1ee85968093228430d885310d6012413e82f5235e033c3e987b7219e1b0438090bd00d60cec2788b3f025231ba19dd1af09e22b72067c85305fa233417a8a651436298c06785750c4e419a13ec0491142186c066833b0fa61b04222829b04fa507459f844b00be04fc28a822b25320bb41d98692888b2edc58c8abd0896531219dcba5287a2cb2035c61b182a26f40d2806a84fb50f455440499142186c429833b04fa0bd417e91af1a0e233426a85ad116a05543e987b708c61dac36087930c0a182425f82ed011a012499e813f190e076ca6440498c0a218c5718ae1045e29cc2ba93a1088a012429b48b590a6341c2d682f5143625bc532427d8676228430d885304fa055445a87d30d824e9417788cd27ba2d14a0e8ae0916b2c645758abc84fb228451f8a1b283a28aa05fc5c10c76112413e86732b1e02fa19dc8a110a60cec4508ba5165a507456748a19686228453048af8c76498a449c22b2949082e10580be90a7033432a88531926299c4498b4890a7223430e88530cb61c64a7389d91696047c10f82ae914f374433a488d94c2223464148a1904a274244cc4dd08dd214e4298a60912720944eb488d93a220945a148538c3a214a1f8c4f107e122060619224904f030c1398083043913e627c80d886270c4c413487d85fa02643b248758bc619e2438d35b06dd219683790f70cf5087e4328b4a81e7087c079821a9043087c410821a81e703cc04142e985d2307a435c559019921960ed8ae690b312ec9f2437f8fae0dfa3f9c2890fe5214e534905314cd11a607680a88037006c234484380362bba41fc01b16bd163600d858c88af006c22b482f80362cd23a5c01b0e95209e00d8a769047006c4384817803624b2014c01b00511cce00d87328793006c1e4417f803605fa2f0c01b0bc1202e00d94cc83df006c0f7437f80360dfa402c01b22590cae00d832a8ffb006c81140b5803602d2197c01b065d1fe600d95268feb006c93d47f38036468a3d2c01b1b691e7e00d95948f33006c6f4478d803645923b8c01b2b691d9600d956c8ebf006caba474180363b7a39ac01b24e9090e00d82428e27006caa146f38036536a345c01b239919b600d91d08c97006c9444649803638aa318c01b0e81182e00d8df88b3b006c92c45578036490a2aac01b211d)) (q (ReplayFast.packedGroup 6 0x8062f0856883db14f442041e98aae0c7208bc93723fe175c1e840cd8402033430d81e9057e0e1c468811703da0d7425087df0e3e1bbc29f8119027e122428892990cb62ccc38c857915aa08ac59b41ed86aa045e06682010c7a0afc1c38449024a2e443eb844f2a9a0a1caa7941701b21a2c01b85f9085e051416786130656242c23584d5022e054c0f642bf83d2033409288a1057e0bdc0f087bf060614f4a87864886070c0c10080cd057e228446881e90a7e144422983b31e6a122609f88d30af22d541de8b728607080406682bf114204940f487bf0abe0c14181866c88a704fc30d92990e162cca17bc1e9019a22842a383350c361ef48648d9f0ece1f0c31382f716c90d5645081e90f7d0afe45080cd03d20804322861b024a2e443eb844f09160afc06c842f0c264a5c19a89e92a7e135427890cf21c243145b7432f89120b6a0f4c20105fa049406681e90c96049406681e90402114c19788d10dfa0d841a8868b06a9157e092855f0c970514121455f8c7a04942a381e1102e0b5225ec53d2a1d0cbe0f4832f040112665c887d7089e157a229c84d03d10d5631e82db03f2229a0f4c1e90892033437e8369024a08041ab868b257a1fd40a288a1059e11ac08b81530c7a0cac4f4886b09aa07b630d8d9f0f7a43843008773097a07b2195c4f121f50b2679a8ffb053107a606688a1040218f409286fd03d2486c27389e920360d540f086c30656114c16492a286ab406c3258355252e4a8a1aac2c3059a208215fc1250ccd07a637e8335019a22841008645024a07a425882bf03c6078429e882f0d160c9424c42bf8c8a12c419a80cd057e150428f835489331fc445a43558c8a12c406688d1040218f494b952f1e6a22d215fc3550c96115416741e98dfa2284100863d019a19140928b910fae113c2459417050e036485c80f50962126447a832b03d20afc11048f582660b1410e46fd819a11642a346138c7a04945c887d70a8e14fca3282870c2a147c3fa85f92446051480d867105a9113e18185cf26cd080606686131a5e080216bc35d0956113a100c2d70402033437e87bf8f7e15e4a2947bf969215f45c9444f824a151c227846c85af1efc2c285790c26033437e8d2f05ad238675e8547089f113422786c291431bf406647bf819a080437e93ff1141184e3df81d7019a1bf430947bf819a1bf43df48d396b204fc1de8b7491a3190c092851d11da485446494170d861ff41948bde916b22d42bc858518da4fec62f48b5916a31c49fd8c62916b15f466393fb19cd22869578d188dfb146c0fe87e32a1e04944ae86c3a82e078c01b46139b3e4abc37e443b8186035c21c41ab83560b6a116d56708750806116842b04010e1e1c38125282e1374aa78612870f007c1b483870d85080606682012a9e08b409294172a9a13744508613824a146c3fc4387aa9e049429f86130c1a0e1a450d54f0892127c4a087cf0efb0b3c09543c98892127c4c54201845a033410092af11690e36218841d2439080628d82010c860e34092842508624a5c45080d907161df2116c22d019a34bc1e448c98a3a543a1e4c22d079203323dfc547066a4abc6cf86010c4e1a3c66543c9824a090c1e482dd051610bc3df831d025e06d40c6818b2ab2045a426cd4101991d8e3fa853e8dfb213430186270e320aa45cb458d8b864daa163d2af0f8e2db2100c6410b9608042b4422d819a08b42c682c689334a5c20684990a7e0c9445042cf8c86557a163c2dd05164a7c99b9517080a462407a87632a32088428e9215220654c416382cf0dfa4daa45fc3250a7d22d67d988b50afa319c9988a6a916b332c9988a9a914314fc90285409083119430c46c3824a151c2a083690fe91636361822d019a0494a0b95510b1a0514416c0370fea1dc61aa853e8b1b5544a0b8125081a1634840853e8c9704942a383550c951b0e1168645019a0494258954f06c64f042a3853f242a488c02c90b30fea406c0a2864305aa4a7ca8c8554881b147c20644938852105c06c422d8c8a0334872895d00ba146c092822d21ca257402e812506aa1a2c02e851b024a0784417422d845a553c165c4490ff108b6320836d252e12c43f1822d07160b2c249466788621dc22d3d40b1461122e12f812517221f5c21480d8865f18f45c8812504be10bc19742d7a55e3232066c0cd05ae169c17c82fb024a4a7c202848a8b4f0b5c066812505ba0a2c2fc831d080a03e421581b101b209cca7742d7819a22842d382d70c8a0b7414582fb05f2199c2248643024a101406c80f5026608848f386c3059a008c416890a8ccf049416e828b05f60be43df8405005212c406c80ef085203d4099812f06d6088416681f51b5a079400f802302be488c33388409143169c06682dd05160c7407c81b5032206348c195591b4e031ca84486b88921272431c6650812159a429c035046d169e94f80cc88df11bc1d4847283a7074c2d34723886a462439145678896193a1c6c5c9071a159a424ca951612027465247bf85f60be42b146fd889618622eec4dd0ff1158e20d855f885e0362245c43101b10ee63e783b88597158c2ad85a1028e0b2c95c915687633c8c23742d78c82033409281fd0fc60b74145821b0c22013c34582d70762479a1dcc36f24410ec6309848b26a10e1e3a5847287070174a3343498766) (ReplayFast.packedGroup 6 0x1e8437e90e086670c0c06685e506560b1c199841386ba1164a1c43338606033430d943d219e1f4c3db82bf1592301485e86c10e0204a45d7432b86660b1c1958423083e104c16783030c36049430994f706aa15e45c38b7d21c20d6c29f84d50c1a1e921aac303019a0d52309c333058e0cac211841f08260b3c181861b024a448431c87a509aa169c2bf90e116f5169e30d90e117010cce1958333058e03342d385790afe50f440f8b9b17e9169e18182c7019a20bc2d3943d0aea075c1bd8bf886670b1c19584130846107c1819121024a0b3c31c87a509aa033430d8919287a4384a6a432b859e0c0c16381250f7e0cac066884106560ccc2bc80cd0c260cac199857f019a186c97f8b21154e1ad458d432b86560ccc1678579019a186ca1e8bd917ae2f4c560863921c2135433b8ba705de5492195c33326620cac46343598d821e841ac432b8af2033497f832b148d231e49683328f7f10644898914887703345fc857518010b3e163843b0e3e0b3c163843b06b614fc288837b03ae0c0c89080cd0c361efc2bc87d30f42207c09f8b9716663ab240fc61b0cb61c647a38a470c363e4c5eb47bf83ae186c2d3813f164e2e848139599166d169e2d385e5a87a292a2d3c61b0cb61c647a3861b1f262f6a2cac61b0b2910ee16382cf1a5e10ea2cac65b05261c649d382a8887710ec1998579123e0c0c16782c70b2a04fc25285a7037e2e5c5198ab5204e2d5404e8e948b2b0ccc2bc8303059e0b1c2d38595061e51da2cac2c706060b3c2d3843b066615e40668a4717fe165460145a7a8fe1efc13985e48b2b189430d87b70d221ef43b3875b0fa61e8482b84ff0af203342d893bb259e17cc2ca818904a6169c56088c7178e09e404e83e1076e0ef47b345a79f2e1f2c41981d70c0e0cd47569439047e2b1a21dc3030876179416782c7019a51fc92e4333819a0c0c30d90c90f864154593890b17b50b3e163890d0e3e2434199857f019a186c3e987bd20ae1d6c167813f16422d4c5c785a729060f8426a83bd0a562dc2167c90d066615fc16380cd0c36207c2559221287a0cd4167481f921a0ccc2bf82c7019a186c250943d059e207c5fe8beb17962fdc3f38be0921b186c199857f21921f0c06693d7066615fc066943d121924be4178b92925b15fc0668919a5fe2432199c0cd06060cca48ad21b24e24632489c42d0712486c273918d094a472424a490d97aa2c849988a4492174cc45254909824a183ca3a84dc8a5749e41ff852a920703345ed857f17a9179620285e49203128494e48ff80621e661c4879891ef18a43138bf491eb10bc1bf439f892e0e7c24e48db895e1544371c6e31c7a23dc7ae4735a2ee1cd49014303858e10bc181812506fd22d614d933c914311049a7484d819a2ff42ba8c0286070334181925c83830a2c11182212aaa0702410c63f07121284224855d29850c0e4108303058e033489090e5066a4bfc30d8b1b14523e445534303904225740eb82c721ca0cd48909589019a4a7c2d6884d2622186c1818a40909b4c4430d830315823e445e34841a5fe28a2410c841058e4bfc41080cd16424c045954841a5fe0b1c4208821919a0c044104841819a186c86488410f8649fc5fe4841819a4fe49578acc9043049417f85628f7f18fca36448ba92e1d7a163c7bf058e033424547bf8f7e0b1e16388210afa0334309482fa87a3002410c2c725fe15f40668a47104a26da40bc12726911fd6066943d17e91fc60668bbd0af22f023efce091efd1efe97f82c7019a4ffc5de4613a5fe2c8a17bc25f04050b1e97f82c705ee03343228613019e1a8430d8bbf157a28fc5d987bd0dae1d6c04e83e11f220ecc1de8335176e4aa422584d10232054c0b84613824a184c3d782f7058e1a844ae81d721ca0cd4066861b0f7e186c3e9865b0d821c647a3813f15522d3403e8b2c8f7f2af451f8f9117650ee64a0941b0771184e17b80cd05d90bde06685850c260bdc377cd9f0cdb2a74a7c46578cae3122199d4f91b3d0bde17b82c70a36509c3098585019a1bbc3368b0317de33fc64f8c33168227ec543822b1c72027438a8d530e02054c0aa824b19b2075c22583328cdb186c86487d30f061b043d0866d287a04fc55c8b370a021bf611584d5004d1bbe30d90c90fa61e0c36086ef0cda2fba377c61b0fa61b04a1e813f15722cdc03e8ba08cdb30145648b2714962ebcacd850102a6055426a866517c9199e27482f48c970ef4115809d1ce1184e97f8613058e439419a851b284e04943d780cd255e186c5e88a4f1f222b321c5c94107720e2c2ae4613824a1ebc06685830abf4bfc244d2af17f90b3e5628a451f222f2a163c2cf058e03345da861b167a44ac24442c7859e0b1c2c280cd17b62da466e8488859f157c06682cf0915157e16780cd058e16141aa42cf859e0cae19587c689174bfc58c432b83ae0caa244c95d059d121e097800288a7486c213876486ab4bfc593432b865650e2163c125059e1ebc4ae835503ae0b1a1aac2cf21ca0cae19a848686070c0c5d6813f06aa2922181c30306562a9c50c8355852a236a195c22b0d1e18147bf430392ee4afa167c2cf00920bde2c28583019a0bdc97f8bf885ef0b3c0248583019a186c9a294e509aa432487087c320aa2faa167c0cd255e5064066858325fe2f1215fd43d17f1))) (q (q (ReplayFast.packedGroup 6 0x2d7451d870d135d0afe1b58a8f09f60afc24f929515ca0464ae1909728ee0a543bf843a857f17541b58a8f09f60b1c252866d057e16142d580ce8cdb56b4336857927ee32fa336c71b2b5912964d28b632b862e2c5908a310c7e16143149015019e2dc4252838909c24f822eac36b09f615fc37745ab9492175425281250a6206c4adb44fb951e13ec57285aa8b9b53a4a4587ef15f6049c51345ab951e16aca7389830fde21b45b145ab86d619b227dca8f06d629ac75a436b85160dac163892307174a7c2df925c86d713ec94f85c708562a3c1c5948b06d513ee27d85ab0b9a486c218887c8b57463427d436b951e04bc42586d106d63b6c78585ab03b62d74297877684d309a44134acd81ae2c9239bc7372565231e19a833a9093231c9af47a38f46164a3b0ca95171e03343b08cc48b572b3457985ab15f51b465fe8cc5140a2a5442486290c8e1b443e14777868a0d043bb4b01ab924cca2c6c51d0b52163449b4185830a2602206c40d0a811df62db8f948763112494a83b10ef92bbe4a087cf0892127c3bed41b0ef9262e17e8d0713163742537c5c1126d04d6a0d81348ec3049c4364197832e0362386ca6f0bfe1c32368c1210da21d840b8880902a63eec6714ae590420e2a571c8ed058d2b8664d809d15f12b7e61183bd18552b762e88936846746648a1823295b727d41de89de95b34c8c4628f7e80ab015496a46fd99360ef466642ff82aa41aa136d32104d90a6617f957a84eb12e431d845109e20a6433b82750bc61bf42058f4095ab08941d991fe8f67186c3d9480b8232110e40584429593027464e4ac781f610d2562d215058d1e763ce90b69583107c15e4abf88a24be255cc4f702ba540a55ad07b043923864708a10827327ec09c4ab38c3a475a555c1f503f226d2553c3bd1e11261e4c38ca89483290468645d98b52168c2ec90b690832be464d809d14f109c61018271108112be25783971b112a760108202952f41bc87b8674952305840ca81970ced19b63368eb4929f253c7618da1029a3c9a547c8ed06b1095e12c82571fc12a364718ed290b719040fe885a950f07bc2d24a83882215ba51eca3d143129fe06693a894ef2fe42bc8bf494e7249c25083f080bf170431d886f00be19ca535c6270c522fd4313862929ce3002533c5c1231929962df8a4894c71144ae24a618c3a4ce252dc46d0762473a52ccc9118b20ef46394a4f8af23ad2524c52328e115a629185a51b4e15a2522d2c723ca168a1e1c94106d50c46188814d078528f60188d7892b7283450885b1142924ee49d895b1ad52746aa085f8939b4b1c4e680351479272e21893068373272c0dc89d092f7148c4bd90b70b51290661e822b160d238650485b514290f2e66688e1184d09ae294826b079528f629489bc8bf7323464b85750bf5280666785b119a527ee4fd8a01198528d6ad08cce943732bc0aa8a78943316a413785a294030cfc1a18ca293f70d041a18c9a92cf259c43c49f98b0a410a195c32b14fd27be2b98a1093d73fe480882411d1125664ac85850b0628024eec3c10961273e30e9144939b0e3c9b792c701ae074a4ded5150b4522d60aa88b4936f15cc58745d78c76175ca5d432b865615e42bf8d08936b08dc004498b8506250a1e5c3cb0b5113be1e784ee930f0d1466742b581ca0ad24bcc22b14ad25de4e689db09b2273a48cd0471232402a4b7c0fb0e9d24ee49d8151029e3a9a48ad18d080a245215cce7b057200da4b5d2c726de4a324add58b1b0d256650885811405251630e894a9287244c18e492f925e153c2a89024925f3f542a68fde801300242d2426f84de08da496cfab1c0e053c7ab49198b1e412a489c0c301a606d2486ce871ebd00ee01e803b0005242e1b1843290eb0bcc43a48e184562be23c9c2690bc51a3e8128fdf0aa240b229ac61f0f6e1a3c3c986050a69234e1ae88e08887110c1b18fb10d9a49b2463c03302bd21b60f88eb490c71444869485983ae092a420c2730ce920be0eb8aaa903f0b1ca45480b86c64aa23fac44b2a5219923dfc2251d911da628d87688f4b0274741479f8c4e26da27dd45b1d6906b64c381ad13d50e2e31f8449093e0e2a27cc4fb09f112ee25d885914551dde0248c668ee302741158e748e170d8c2a3440d8a361032067c645019d199e24f896a87930f2433346fd8c7621b22fdc0491909147e28f8770889b1134a6541f18bf607c2309c1830eed179630d943e856b010415a41158c520452153c2dd054d05ee073817a8b4f023474d4595ab8e1e7a2b3c9b5023e291209ac56707a6035409a88628a570d0c1a089dc88b3550410d4413a37211444054359858e4ea21aac2c71d690cce26a90e0865734442ba8d1886070c0c2bc8f3e859f033482a8b26858f0b1c167855906550c0e54b857515210b1e066861b06660b1c1aa857925fa2c8a163c33306560b1c06683030af20d6438f841288470464954441386ba186c2ca87bd148e2fb45e68ac717fe1d6c870943b09aa0ef42958be286b315fc2bc87f486070ccc06683030e1624ba199c32b058e1c7c19582c72b120c0c1958333082615fc09f82cf0c362dec55990e10fa62cc426a83588827186c5ac8ab9146e169c04e84d50f7a14ac3ad88d307c10cce19582c708260ccc2bf82cf019a186ca1e87d3158a2fdc5f58bab0d82) (ReplayFast.packedGroup 6 0xa7c33281130c6a18fc3118153086a03ec07a80ef23122bec0eb8335076617ac3fe8107021a42dc94f85ad043e24ec21e845d056e1c841b58377172a2ca4174931286d7416c2be836a856f0adc82d857d188511764bf86210e422b3c52892b1181d10f66cf8335056e0ddc1788bcf16522b2c31086ac86ef2e8c6558b15154a047c36a42b798462ec452b8ad728462ce210fc831056e087c4dd89b1137211744cd421f86ee10f42be86470f861f043888f47133a087c4d7443d93860bc45054377942a0bc44e342b795ca27ac15b89ad0e42271a15bc57d20b6282a089c6190392044c3fe429fa42a23b402e83ff26d60254193851d09ee102c2ce87130df646249cb8057103a165426484c509aa0ddc23f951d08fa11ac30c82910f0e15b40eb85f90b5a196472186e3053e1bc421e8b8526222fca14fc2b71746285414f8d02856f0adc2808c3505e22fc215bc7830f021c4482b82a90cc20adc59446598cb210f451c8aa5153218844ba443da8b610f23c3c3fb11d50dde28e809509ee0ddc2cec8370b390dde1ff921526d6147437d881d25660c9c04a88ed0036188c205939709ee165402e833509aa1c4c08c81d70bf21e1c2d689c9055e1c3c82b866119560ddc5e849c996ba1bc45ad47878232075c1d985f90b5a272415783df0eaa1d6482b87870cc214045c249c9a8f21c524bfcb4b14562cec554861b256120c64ec89c912fe2e744c846fb89ee147404a88370ac513de1ff921509e64daa205c40b0df6170420492150bf24dac27b8594881741741e99481081619e211bc067011a0fcc89f41c5838a08dc98488312a6929368ff8acd216d1ab63568a4c961b076c5944b0983b64842581c6211f192bf64cb822b138d2bee061920e91c303648d8818f2ab11f36006852d1bda40b47808f9d02a223822f3d41b0f9914b620285e685470a8c2964459aa6a1162132c983109606b4187826495e756a44cb4ae5932e416c4cc4ac98062007c0f24aa39faa0fe47ed4a9b819a43ba187c1ad109616d4187496792ce25ca54ac8b312e621e43109524936b14744da815a950f127c08842ff96ee28e455d8b5b167204fca9082fe950b2b2457f456fa6c21474464841506ce15bc1f3942488d3455423493d504452a0e90a88ed11920d443614a779a3e547c52a8d1a905b505caa8882c94df505c47688c92a5a1ff490a4a6b8a3a002252ac5171efd292e85b8a8684c718f413190bb14dd291e28e90769477254c0978a8483d3113c14582fd03d246ba45fd2a725190d9e13580370d860d9c0ad440f8a36510c0fe9351081e1f2416887f28f9307f428d86410f924d446db88bf0d8528de28e93b894671404968903894630794a259406936b51a44da4a29a17e05ca513ca9f024e3332509caf9024e2892471c00311c6091477242d185f6051c1684a05944a047c4cb477f87f610ac4e6828b0efe1e6c18e857103f21434285950c939f05545bb40d182aa03424dbc9b71625240ea358b4a8283051c0c88140913f27b465d81a514f11136a0d844c90db0a2ca9b929e909b2c144cb81a51449173606a80d30a53179c0e983d1006a14a44da457181b207bc1ff81d2817f02fc2b842a18b9a25043e788270255075615081f503924c840ea45cd8b9a2bba413c2a3020a209a417cb9f0ae62e52413c1fd27d5176e0ed85da904b01640f247f989f246ba2edc61d0bb50c1618284928eff06c4511477781a603542f4419d8b82098c339819d09251d860f281c523d1168e54185a28bb7433c95689ce89eb13d42ed92c88bf7055499645539cd2154c7464567a75217ec2b382c70a5e160c0248421088a1d822fdd3a90b06159c29787770bf51d862ba857f0ec230023bbc71f05d917ee9d482c70aea160c2bf85670c8a14bc980877715fa10841fd85fa8ec315d42bf94f7283a2c32386c5d708a5159e29785670ec21c342ba857f022a075c3fc877f058e186c8678f97217a0aa47a382910476240a3fcccd7058e0fec32282af1e8e047c44f477f8c364aec60047618e1a160c16387610cda0124ac394f68ec31c342ba857f058e4abc1b545bf9d5e16fc291820529f51c6e8f6812a8acf159c38d87610afe15d4163811503ae1ddc33688df14a91dde54d83fb15451d8638d882f02291c6e2b38a3b0e3615fc3368a368e37410c514470d822a075c92d45678c4a04540eb8567058e458c83487c30a2a4c9409f4567a9fa15fc08a81d722ba186c2b392bb148e0fec525456794660fec51b4373876608942d442bf8a461fe208aca7f151e045415f861b2192367c3c186030c520dcc2b390968ddf23dc75a46d1813a0ef4748466d80be0b1a27dc51309f51756a1a8b7c822b045454793a9058e160c02f80492b0e15d42bf95c308764f8c586452b8516171c2fc4115951e045429580cd0abd16ae0668a768a572a3c08a948b152a2a3c5c7882514090dce51883730a0a269227dc1db139d04569d482c7019a15fc2ba92af06d613ec6058aa3022a284a27dc2c7151e0fec4268a0b022a2a6a1b5cba107f62e5a0dcc52b03710afe15f936106d60afc16e8a8f09f617341dc44fb819a13ea1b5c36b057e0b742d585cd89560cec1e487cf252a0d3c095802b020a208c29845ab86d62a3c1dcc49f07710dae15f9361057e03342e6836a89f7522c3b044a5851636e21b5d48b16da)) (q (ReplayFast.packedGroup 6 0x69a0b3c4ff02ce140c7c54167810e0fe403380151dba052c2a5817d01be05ac8f781a9049a1b7c4029129032636a479b409f802a3b74021808707f2019c27f814b0202060c0b48fd90a1a3e2c06f8745013e47bc36e824d0d9205648e384b3044e0af44298fc4825b25b479b4041896e4da200acfd9002a141c02084830cce04ba020c50900823f4c02b8e6308d6016c00a85071fb614347c5814b0a8a3d5409683e71eee3afc7eb8167096e2602020c0150a1a3e2c283854b0c1636fc0718aa31faa052c1ca804119d201da284c5090029182eabe8509895604ba226c83901ba45aa00ac015025d0d2e8838fdc863f2a8c904414d8ade0532037c06f2b56280a037c57513dd00560a5854b002a01bc18f834b23ee10cc21a95131fb649e47ec87dd11ba1f5c4bb437992aa3f521a5c06f1ae10c7e00a854b07fe10d42508fd880df11ac7ec40159fb20f6c22d814b0a961f742358dbf1fa6010400a831f1faa2374037873b0d4620e48788e62863f119c23583a3080241b40da89130a12062c332844d21e24294911926d2b221b6a00acfd30fba36fc00a8f8a829b0c8c1f9939f107100562ca80e30082052c03b86990d36447c39c806f06963f5400a84830f6a3cda0a5cfd9063e398c3058dbf02963e2c2a58509029a0e441d183a91faa2a8c1bc8fd2829b182c6df814b1f16152c28681b512260c7c731949707b60c647e7814d0f5a028c1208faf216e3f120a6c14b1f16152c28681b50c1636fc0c68f37029a3b7418c8fcf025e11ac7e986a90d3a48fc7ee460b82963e2c83d8fd9075e1f742868f130a1a2774329860f08e514c6097812b021611b218fc14b1f16152c18f81b50a0714347ec431f897636fc0a58f8b031a0c7c79b44bba6e20eb61d78fd8869b127c097431f829a43c476e42a18c1608820a5c2a11b7e0c7c79b814b1fb21f7476e431f854236fc2818fd9075e3b742a580f3260e3f747d784811fa614cc02384831faa2a8c18f8393241212ec1a640f3875a0144079821329dd140e15090211b7d0a860cf80710a063f642418071033e3f642988aa31faa054476e8503020a038c1508fd311ba010492292088c270f6c08a4379863e1a5c1bc45cd88fa3f622cec16b221e38ca2cac3991fb916266df8fd50adf0e5c7ee454b81f6407a298c4810a0514a623e8fda89ef541c3a544ef82fa05e47ed84ed89023cda269d06f13a111fe2e39442881f0b742074271a7964c420f9c1f304e111960eb8ae288bb18b4178942c8813047c71c81a514510dc628e83cd08a228f203ec62d00f90d9e6208b95052a2a6484b811f14110cfe3108f7f0c0e425a195c62f0c563032188ccaf193a0cfc63942fb89924612169c0df034d072e20181ca854311ac7f64265905e2e3210cc46506e1074e18881af91c62a320d6c0211b0500d6ae38a832b8e00244648a6f006a0d9c219403585ba571c46488d10c86008401a81d5035a11ec81541ad806e1a2ca7a409b85121fe4541809a82c312c477e40bf896e184a04dc28b01361124250871f017e1fcc1c28f75210a10240e940bf8892173427988848137190c8c3828b04ee02fc04d82fb028e117205fc30f12a6212c0d680cd25f5026e3f982dd025e190c8c3828b2246026c17784ef02c23acc13b80b50a963bfc19585f50cad026e0048289036a0b7409780091d8a190c8c3828b14fe448c44f90c90cb613b43f287190c120aac5d18b9f1f4a2e52004c2d3061606bc16982f905fa0b74150847f0136147454187c9001215bc85b89b4813706bc32182d305f60be410c80d90136148c0fe80be81370b7416982ef05fa0be417d81af054211fc10c80d9013604bc13295af098909961328952843311fc16e81af054204bc16982fb05f20bf40d980c50c86026c379853101ea134c08a821903fa1f32269d0b709a647a484591e689a7007c011815f1f7614a415e897a88ff06bc16982fb05f210c42b8432d82ce3a0a169c79b05ba190c0d782d308fe06c419691832ab224440fc840701b10cb616e92331f7611fc0d881af05a64d843cd8319100a07e4a85907f0a1a3dd41968ac129dd13160068f0088ff0b740d7877f05a64d843cd831d050611740a3880488bb0b748c195470d662aaa0d7c02d05ba571c00e81e50056026c150880f02563c9476b8115035d0b4e32182d30c2e18545ef42d385ba1dfc9b0864305a607f40fc852d03a5115e5098aba887b52fc50a42e1887a0b845a48c93019a033c16388ed03ae4c445e0443d85c2324c5a48c1d052a10f40eb9064887b0b84649843d192a2a3c024443d85c2522c649440b83ae5102170c3c105c2275c5e08b4915d252cc45d94b518c50dde16e81e886d7047c0d2957285d30bc414642b784563ed4854429f83ae23b203ec07d05e23d4210fc64722c6189c646403b807601da0aec4d31595043604a83ff26ca147490a88ed053e4dac193810d085610c440e88370cca20140ae86c2821b4d9490a88ed00ba0c9c1ff936b0a3a0254389809507fe4d9490a936b021a087c90a88ed00ba14740e381e108ad071e0e38588843f087c9b292150752043414f83ff156e4daa086c21f26ca4854476829f03c20e7430783a907fe4dac3fe84cd021a125210fd3650a3a485447683ff26d6017419380950e264d9447681e108164d9428e921511da0ffc9b5881d0896) (q (ReplayFast.packedGroup 6 0x62c1c88d4d21d101de7ea803b1fae0c8c1f98f3700c601c41c080750d7e1d341e2858b109e12cc2a4806700963e2c2a5819100ee210c7e280a71fa202b450b8f76815b012c7c580151dba052c17391b50d12398a053c4110ce2483203bcfd500763f5c19183f31e6e018c0388159070101d601d8fd71faa3cdc031807106460fcc1c080151dba03fc0a5854b1afe4784adc8fdb1eee3f44048855502b101c600a8edd01fe00ec7eb832307e6052c2a5873f0e861d3484f83c5027a35fc8f095b90b160ac47ed8f771fa202442aa88d5098e457c337826c80cf3cdc7ea803b1fae005476e814b1b7e00f42c4806712a9018e00a8edd1e6e00ec7eb8fd507e6052c0318fd307ba398c25d8dbf11ba011c90480678e861d1c84f86a3015a36a2031c3db1faa012c7c5854b00ae398c0318dbf21120eac24a850b2a25018e01d8fd702960532025c07102fa00ec7eb80151dba052c0698fd3008e01d47ec804b07220ebc1d18dbf1faa038c03b869d046d012e7ec80d31fa601c401d8fd7002a3b740258e6307ba375c35486a72252019c0968fd480973f64069804b1faa029c33e88dc80973f6403a803b1fae034c7e98321002a3b74023807107ea05f4046814b0a961004241812d1e6e1afc84f806301fe1d3405d86870a32038c7e78dbf01ce012c1428174814f01d4038817d00763f5c05383c7046d019e03a803b1fae01c41fa817d011a019c35780a79fb2037c0718e630cfa36fa03ac0af002a3b740698fd3008e00ec7eb814b00ea3cdc0538dbf1fb2120c7ea88dd02f1029e1d680751e6e01c426a803b002a3b7405381011eee48d40b140a780ea3cdc0538fcf04263ebc05980af01a63f4c038817d00763f5c00a8edd0296152c05f8fc504ba096c0dd8fd11fbe169c8e485b90dc2024404784ff1c7a06a205fc0751e6e029c7e7824d01a63f4c01d8fd7002a3b7404980bf1fbe09847e881990f763f547ec867d1cc60f747ee8dd724961cba05fc03b1fae01c41fa80151dba02d42dc819309fe3ddc0b280be814f152c129824f04aa3f447e28fdf0126472203ac0151dba38cc03a8dbf014e455473140e7809606dc01d8fd704263ebc0dd8fc525aa08e41ed858b078901d684f869f00e9034e07380d320f636fc7ee80f3872e3f642418fd481a7044c7bb809101ce064c069803b1fae01c400a8edd0296152c030803d01c601dc34c873d01fa093406c840106f1039e07380f2822701c401d8fd7002a3b7425b83ed01a503ce02b8e6280e301c47ec40d3a0f636fa04fc7db02f61c12038c0711fb611f47ea809f1fa60e4c7ee409f9fb6152c038847d1faa03cc2b78dbe80e33f6c23e8fd500763f5c00a8edd090225540bb8f3680773f6401d817f0a5100ee0698e6300763e2c00a8edd02d6044c7e980471fb2052c03883db013e36fc46e844c82ff00ec7c5817d01a6398c00a8edd07fe037c7ec814b0a960e8c241812d1e6e1afc2ce86a709fe089c21a40d387d2034a0bbd0a11c65034e01d8f8b02263f4c7ec80151dba052c03883a309364b1c95490e50372260a01dc0151dba044c7e980471fb2152c01d8e6307fe0fa4286877b0aca10e47ea8391075e3f740bb80d303063f7c0bf872e83070fa41ff809503de4eac1e9417f9b7e052cadd41779fb20ffc01d8e6307d215941c8877b1faa044c7e98095002a3b740a5854b02fe1d048d88fdb15463ddc79b810102ed02de25983d88077044c7ec8015007614341d780979e1e277201dc09702263f4c7ec814b1b7e037401d847d1fb604b484f869f069500ee6df81131fa63f6400a8edd02963f5446e803b0d321cf488f9209016e2a8c6d484ec82ef35fc36387472411044e7ec81770226398a0bcd32700ed04b600a8edd0296120c09641778a960fac92641138752005476e814b0a9605dc089847d09063f6c79b81871b52427c34f883901e636fa0bbc3ff07ce01c42b28f8a82b324bc7ee411382b20e441938407214a4b1c00a854b07ce4cbc5ab8523022610d44ae83c282cf021c00a8edd0296152c07f8187221636a412686bf107e1a9c6eb8f8a82b317341f3890481cf3cdc053c179002a3b740b5814b1c6644a436f82d2813f005476e83e9044e398c35486ab0d4e021c06f86bb22521b840738f77013e120c05340e781be005476e816b02b20ebc0a58d6308b6277204fc0151dba027c24080a79c663cda04fcfd500ce005476e814b0a963f6c551817d0d5e36a41268f3703262012038cfd507fe152c04f80711b7e0ebc4a884351fb6059c1334071813e3f5400a8edd00e2038c03a86990d3e1cf437080e702d6398c053805709923f4c46e831e81cf0ffc0a5854b01ce3f4c0ac84391fba1cbc7ef85f709de069a0acc14b09fe141c0d4817d1fb5039e1ff814b0a960c9c1d482fb086a3f6c27f8cd480eb005403a8edc813f3f5400a8edd02963ddc080816502ee027c6df803d01c6039c36f86dd0d3a1b2403b815903062372073cfd5013e36fc07180151dba00f47bb817702ca0ffc0a5854b035213fc21a8391075201dc7e986990d3a1cf488f80e723c2482479b819b1545027e7bb83ff0a960ebc4a884351fb6027c133d2371cc5089e00a8edd07b60fa46eb8e6281cf152c40283ff002a3b7436591c701ce3f3c318826709f9039e0bb814b01cd069e0738fce830712cc83c40e781ce) (ReplayFast.packedGroup 6 0x26b20a8c4d921c1053e28e9426829b0b1c7c7413d8faa436a033c06701774e5c4d6407780ce01c69c389ac80cf0d64322807100ce26aa038c071027a21bc4d74071a9ce26ac038813d135e01dc3f680ba827b1af44d5948b00e315d40384067935a15fc033407180e2269a07fc0ff158a26844be8a8f03ae186c4c693411b4a1edc2d682250eb224dca1d858f027d03fe4d0897d0c360cd47c8898c81cf0d7443384ab00b214c2072c963133d027e4d0809f224202eea1a89a6813f16142bc857f133e269c89089a480c32124914402f805e01849164073a0f64c1c2a34061a0ba109405d935e805f4bdc03080e5005e49ca030c0e5005e10ac07f813d017610940a5812f12a6039c0ac809f086213fc0a681a1029e01cc6398061072e3c6475284831e2101ce37e8073077a2d6c4b08ade80e704fc4b08c4480c30fd4030808d193a33b45bb8c73062232bc26d83bb00e6205c3bc8297282105364a9812f1d9e02a405a8ae1150a12dc369880881cf03fc4a9812f0176109409e815902960234073802f01ca35546b481a103460fd409789531aba10c421280bb0bd60c2418a80a909a6357c6ad80b51ab20964120887304fd04f621280bb26ca03fc073802f01ca04f4939812f12a6359209ec42501764d9407f802f01ca04f4939812f12a63b2a09ec0bb084a00bc21580ff013e4d9409e814d01ca05440a7815d18e62d2c9398c6512c2307a0aec39724e604bc78a8f0d09063a820a6c9d9141a277c4fa8989135a28541cc949b0eae1d5486287a110664ef44f68367070e0bd209ec09f024a10c41bf409f81ca109405d9365013e3ea40738e05086203fc0548e9101be054478b834d208d027e073802f013e039405d842501fe052c0ac814d027a35aa0a6cdaf0232059449d81631b35027e05d842501fe052c073802f01ca027c08c815112763eb40b181591eda047cae0409f81ca027c768802f0279027e05d842501fe05342188309062a0564030808d0bd602a4269815d15e2329c64e8c23045627ac1df809f1fdd0576030808d02ba33b458883b5013a27ac04f8e7c82bb2b7c1de877115fd056654f8a81077a29b20a6c0e7084a02ec9b280ff005e03946f68f9d2052052c0a8813d1e01052e56d8a0c827b49cc09740f3a86a03ca096c87d2435044e7c1832d1f39039e21589cb187100be21580e501ce17e4218802f0aaa35ec97b84e701fe039c2fc843109ca13a401780d90b960d9c19580bb084a16b426a933703ae0bfc089812d1856308c5d88c45077a3d1c4f393bc825b458438a870f0f4e415c334815d05e23ef4603411399ea312c31b85ec81ff02ec1ac402f884a139c05d80e70bf20074015802f019243943d4836c81cf02ec21292f709ca13a41ea8287011e039a07ec13f0b6e2e8a072c50d0a160392079c8a511be23ba073c359024a21e442b8973123a1b444a440e5862e02ec215841d0ca2039498381b1063217e407380990f1a0702073d1af2b3e18442f440e585160c5c071c54720f6088a064c0c9019617a205dc4250175037e4ef9431131102ee28e853f0a3a1504215851d01be138444584510175037e0e2858c81bb24bc54540d3961a2fea05fd0a70ac902ee265853f07ce3fd205ac953090d02ce275876480eb174414c806d0c7201d2057ca7f0acd02b656293a8814f1a343e182cf0c99025e4d5807780ee4e7403b87fb014e171c4d389ad0c4e025a053c44f060a4d9a04bc077135a01ee0668eb480ef4e1c4d6856706b226942e08a37066241e490a407595ba0f8c9b640718a46216c2df85410ace2692033d3a91359018eae1826480972bdc5b08c2500ce018c65d82c70096410c5e9404b996e018c65d861b009632e432d8719058e207c75a8cbd0bfe180c6838b610b5a0aa47bf823f0f65018e9ce938717a632dc5b08cbd0c5a012c65c85b10c4243ac1788c248097018c5e98c2500e232dc9cb8cbb0ace32cc28e804a80e3018c5e98071197a0bc45b082930c424c8a031cb6100e232f49ce8c251976018c40f4071814a30945b08cb7124a1ebc94f8cb50b5a145c15b89e5023e29c2033c8df03ae076c4768cb280c7033414a94e91966216c65a86270c8e1f0c388829f0551012e5b082930c42521c2a0404184560a6c174403d812604944b9891d1eca25241de8967200d00ee313832a802b3f6400a83a300c500560338dbf00763f4c2ca80411fb6005476e80671b7e00f4031814b1fb201ec09640418b9a018a01dc0671b7e018c0258f8b00763f5c00a8edd080201c479b80571cc603747ec847d0ef63f6c1ed83f5030e04b40b386bf1eee1b24020407180c642042008fdd024a0c9400a8edd00ce36fc01e804b1f1600ec7eb808d0296152c0c6848d090603cc8d88fdb2b9a09341fa80711fa2062403a80b51f9e03948b840759fa23f6c03190a51fbe53ec33d865f0a460d6464b407180c610047ee812500ce012c1508f8a80cf018c0258f8b002a0e947ec850d2112025a031c06300963e2c033850d0a163f6c038803b1fae005476e814b2a664a549168f77096e0612038c04b1f16019c2858063235e005428682351dba44bc94a950d0c86203c425895305de0be41c68a9b0ada0c3a033c04b1f16018c0c6854b0369018e03380631e6e00ec7eb8fd500e2255403a86bf0e9a213c25980771fb612dc7bb804b1f16))))) (q (q (q (ReplayFast.packedGroup 6 0x77c29983ab1ded068e05d907b08e906865028aba826307dc098419b88ea014444c413184122574026820f212604c423a810a826308244ae8099009a083c84980511132042e05d8efc809b01340cd810b089204c20cdc12f20f611b20ccc475009a02c20c0c10f1cf505a65738577160d055e21d857f0b55040e03780630246040c08c94c30019040e51a95a3199101be0378a0713fe04062bf8366819311242ae405d80ba479a021d02b05620244049808f012a3e1c8058e9300863d5c16282c31fd240cca8881bd0302040c78d810102d20b640ab86cf0b162464365865d0dda03242a48810820740ac0218f570126402c16282c304ae0244a88808f1d260ac48bd8fe91f8645cc1184043811e3a4c049900b01223e1c015902b0562449435f914100863c6c08182c12066544412c823122f23f0a081c0911f0e449436290ff0126402c8cc8fe880870ac40488f87224a1b1487f86bf02060254823808f1d26024c805902b02d2010c487951105823fa46fb881106460c842a49045210240ea0c9d3970237271c033811b1382064ca74898e83270b1c2ba85830afe270c0248a651389046e4e3806703262a3c0eb87c5217a046c15489b10c06033432341938fb2271a0c8d0cf031f42f43e28f4708ca191a0c4d0cf02372a3c85e9374816314c423a404983122754024817501620b8447681e100ce063c4d982630235063e0c489d5009205d447681d700ce063c98889d8831f06244ea804902ea02c4170939d242a147441b83fb05160b8c83d876c809301244c8819100cd01264c880670a5e01244ed89d91e86191429780cd041502c603380b113b2063c0ba857f0092522c4ed418f8162276430d818f03ae433ca2090bd019a3d1c4d9418f8162276457180b127522762058c18f132234cc4e98067052618840c489d50cfe02c40ba419183b64fbc0c7d39d136506269cb858b06b227620c3c2f128c106169f68b0883070ca410c417fab8e2a0a0a0c18f02810016077800482f7149c0ff40a7814e2e7a0aec11f2851046e06b8175273a046c0ae817a82fb0334326417b983e26140bd8c1e8237046c01a815d183e0a5453487cb212e3194405843282f70a546328903212d057601a82c70c42433c40f87c5122e103c10f411ba73a188499b81d7219e237c3e28c2102ee307a06bc17501ae0b845d288df03ae4cda06bc175178a230445e8621147e05ec5d990c9219e1edc3d887e5217a43143d3811b02fe23b45df85b101ae2ed409387cb10660cfc7b186070c060d1c19c8591259e511434185f3076e062455e8279112d035e5e2817d02fe23b45df85b102f62ecc2f5862102ba2edc06b8603296d035e4768bbf178a511426a80d724f2144428b932f0a862ef481b836904d241620aec5d30fce2ef40ae8bb882ff188451f90cf217a075c157811f136505f60be8bc315c607840f185eb0fe20b1c0eb851d1186188486790bd05520a4415c417d978a18840be8f8f178505f60be8a3f07b60b8c55e84690f4905f65d9817b8c4228fc9f490cf176a42f49e08fa10e1505e631090cf08c242f419a90d3055d05de066916282eb4e5c446416b8892250424f87cf215e125a0b3c16717060b8c0b383c1170501ce07a807282cf05ac0ba80a502ce2df43138a4f170105d616381670ba905ae9578b8482cf05ac5bd856702ea0334a19816682eb05dc0b5c16b02f205d20b5c17902d648520bcc17906b217440bd8a49168105ee0bd9043163d05ee1ac85d1288505e644d87af02d643920bbc175058e186c558813f004a2dec2b3863d0cb61edc75a872b0f4e180c096416b82d605d640f8b8482d70cd4558861b0a3a28bc0ba8b51151e075c0b54175866a2e14312836306e24a145b7416b9b4a0dcc9584167a9162e1206bc7d3288a1e8426a83490b21035628e952d20ba0f4406b80c501aa292a0b2c6210f79011e0ed8515052a08ac8b090130f2e1c5438780470e021e9c3608d4b048e164c2cb91fb01c205a41ee826107ee06043744159ab92111a096c893118a54e2012c025186a0564617812d0acd00968e1802482b300940ac91c31869056654781d7025a2ea49f78b2e825b04b40668159165e059402593f7137d059629b802482b31fbc5974025965e0564012804b0c3e52b44df4159965e075c07f895d186205649ff8c3482b303fc0eb8b2f0a8e0cd4012804b273a5414a4c89be804b195461a80ff182a2cbc0128ba90c520564618857d0c8e1f0c3889375151d05661388b2e804b2cbc32a8c3501fe30540668159288625742d681d702ca30cca06802482cb03fc61a80cd08fe522c61b415981fe30c432a8c35019a189c32387c30e222a3c0eb8b2f055e26fc08f8a5281ff03fc61a8c15185e160c59794e915a103fe617939d01fd04b69ce8c3481ff4e5c2b38c3481cb154c74b40d392a63c0205dc9530ace260a030c0bb09c6034c060842701ca01b4030848e81cb034c21683f081a704b405dc0d509c61a94175409f96ee2a0471c8be6812f034c565407799ba2a3a038c35d1589019e0ac807100ee019c4d28159012e0f6c04f80e480ef056405d8077134902ee07f87fb02b202ec4d587af134e4e5ca1a89ac81ff4e5c4d68159017619b44d540bb81fe02ea0b1c44b099a4aa4a04924682bb18cc2564159a72e26b40ac80cd25fe266a0acc9af2916) (ReplayFast.packedGroup 6 0x216003807f02ee0b944b4403380fe001c01980cd02ee034c04280b1151d034e0578006810b02141bb8968806701fc00385670066031e82a88d88177191c0034033800e0214217802f151e4ed494f81e1048600cc05d82c7158a14741fd874f137a21a402340bb811a021c0458e91103639d2058c08d010e10bc9da8e911d060c2408640a39aea2272050c95d114501fe3e287d9000d013e0be80068097257400ac1d72025001e00a92f710aa001c49893051161001e42a8877009e25c4025896501120234043808b116223e4acd87270e021d643d380070496218c2cb404b809e25c443b804b1161013e458885510ee0224043808b11f235b439387290e021d6436b8d4b24de2594498800710b2056a025c0870116351200ac04b002a013c414804b002a013c4a388b110aa0dac47c404fa12601fc050804f09462032027c0a1009e424c254808d0112028c25f84c10c121804302843f250e13543109093011a022c2518635126a478c8d78f5911ca16b446582ef1ada12d4393871d0f4e0aec2cc8137125612742eb85d102b20e3a051d09301121dd436c815d09462112050d2830142019c09088348143023404492550eea1cac3b790c528f635b4400407fa126225440984a31242048c473928f1ad9012e00a89571272424c2518167009620640919282802b4e5c00a404fa126128c44740479146021c045804f008e39847328d430a9a39aa027c8a30052021c0458e751a860392023c0870a9e1544747859f14e900a604680871d16399a00ac85511620224043862110ee196c3de8f450db21c0c3ad893102e2108c003c335011a021c0458d4b12ca4edc1b1891a8007000c003800908560fec14585f90382272c21885c501062a7410d400780060fec14583c1008e00d405185f90b86001c00a89cd009e0494050857109261d7c09980f50e46088416681f5104a368a00ac28b014610842348015024a158c16880a11b4e031a00ac01520f600a403f80b10a62034a00ac2210446070c6d388250b6606847804007806a0ac41e0858b051617ac066900d009e0e442108469022a3a0c0e280e10b663fc4127914b0466001c00a8993041237b2027c04f205600a432184490446075451840a385f2250a050c1411445013e09781612752254a023c00307820fec0e0907b242a00a40cc812f021500a683d83af0fba3c4a00ec2f90b35000e06e80291076000c016801d013207942524003851617e406e828b005216b42e485cb20f603d487280d90006086ca77804f11fe0792001c0dd005241ec87280f107820a2c0018209075e1f749b880a3058e028418e81950fa20a7451c885114ae2a7c5128a93008e145415b40a183623c4a014c0dd07820a2c11182210c2207dc0fd80990f5e4a7c2e485610ab636ac014831d0f1a155c0c680a12ad6541c39940a1831a062c0d8828b014212c409783a927b249dc82490e50176357477c8eef1dee0ad477d40a1831a21aa014cde30052368c050941b025e119c27b40dd851617e406e81c12b3e439c071c28b05fa00f40f440dd8516038c06e821b075e000a06ec28b078203c4071842101d2044c04080dd083621f401e837e81bb08240798081074a10ac06e8777036903ce145831d0bf2106c90640e381e20f0414593710226038c07a930681c74dc407883c10516038c10d800301460b1c0b487ff148215dc60f822b1921028e8068e831fe216cc13d87070d4e3f040798b07014646dc55d8ae707b6047c1a08f010a8a4072089c367058e40347418ff10b66093c13d8ad316161c24383822f0dda1a9c0f58015041203ce7e08613014503c62ef84588197019c8548192817b273c59c409b8cb63ad438c81571e8e570a015c02b025502562d289a30b51012663980491696307c63d836b14d100ae04a80310056221c097402b812a051432180bd232e0e84015801f08aa20f4019812f06ba0a8c16e88230136088a05ec095094204ba04ac12f08d60ec4049c2dd104d01464ac8048809b13c40b1401786ee005c35c8013273a010e09284b1008500f6092808f0126024410b85b310c1005e05e87d7086a004e8e18013007a0bbcae38017152a23ea01ec013007a34e4009803d019602f421c40179a82005a01ec8cd0842004c8e195c7012a00f400bc125151e075c07940138932005c28e851b0c7a004a022cb6b11be309a00bc53f002e0bf4022836106a21a2c31e8649028a115416d839f03f213e2022c63d06c20d4434585210c320bf40bf954b0bbe0cbc4324017808a0bf400b817f0c7a030c453404586c20d4434583890a3605ec15c4017885e1cd2009c2dd1315002e06080c3017a158a001c20d20f6002c00183170bf20c341398405002e03c4aac88e1204211d4009401788da004c2ab88850ebd004e0978125101e3c02005c20900064e8c2fc80f504e6101416e84a5054e369c8aa8a2305fa03649068091024a162c089900d1d061bd47f84003809a083c10490930132369c09881a30406066c139929f0006014403f854701761312001c2730186083410480830006150454788ed0c1a254c0f985bd1e05000e8aa80450176002c00b801300063bbc7738f031dae1be4070822f0ded068e0988da7009a08341078209212600840db8b99008a020c0998aac808b45540d18003035e3b5c7778ee71e02011413d87090dce)) (q (ReplayFast.packedGroup 6 0x3602a800d0052191463440298052159c02a86ee801b00a42b3805511ee3ad432282c712460032014c2fd235e4d8401e805f005235ea02fd3610b72341a01ed3611a0e0bf42dc82dd007901562228358806713c4019404d8cea10a43b2403386b218ec33b830100d204540eb8033235e159c33985c100da23dc0464033806601843228927096222a428d82c9084209d2019ca8f2812211c22580610c8a013495992cb261a0d5c29e801b0c9e04ac09a873700662ae41e7866b0cde1fcc49b831d122642da026c04d00aa4aa2026c46b009901561ae83631111012e06b8b18809329744ae404780aa03b49268546802f18ec02f836306d202ac1ae8335014a00bc22480170fae1954a248a9711120264548825f0f5e0dfc04589e9051e03d40e094170e92075c29e86190522071c0258047058e24ec033811b15da18a43cf4047808e012402882a912761c542578759150229b4a4d8a9e81170c4c2fc85cf0915017e8728a7321ca0294017825f00be005c04c837f0182124c787854701ea461c02581c080bf183429f405d815e33ea022c1c900ba209423840198c7624cc00c837f018601140ce805e808b24cc00c8ccd184e0f2c02287270f4e022c3d783668117333404582ef16d60a5428b8e090519022e90188cd0b5a53641b3404596d60a54a9c959b05de22bc50d40199f4e333c3e986c10f42011400c8ccd0c762dac6138295025a0acc0458cc2808b2dac00c804503b623b466140bb8e323e9c32d401983ae0112002c005003102e66538af10456308a058cda300a102b6acb836681470b74071409b814633d404d91c318e9028e5bc861b015e338c05180cd03122fa2051c0af19c6026c63a93b11a5e32c204dd39719ea028c0eb809a81474e5c67a8b7926222fa4066864d0f861c448b08c2c81372a3c1088ce2811b186c04d40898806065a043c62d1ea502165508a9f0b622a92028c08500a2277c0468a0d00ce18843db87a7015a256c04383b31cf21f842c883351406144429f4087814627f40338621010e02241999278815b022423b8051011a28340428a1100ce18843db87a7011239b41b3863909ea3cd41728b0107a5022602889df011a019c310814b0f6e1d6406f83e0810b01444ef80a313fa023450680670c4202145018515015a285404489f5029610f43e9929920ea1dac3009287285a0b9c08d4089810a022450140ad81623cd41d980ac81630234028814b015b02b402880de815b02140468997141a280c0338afd045102164c4899700a2277c0468a0d00ce188404285170d6a0d9a042c08d141a2bf4033808d141a18843ef4051810e023450680670c42014450a808514061a841b385170b6e2bf47bf4085811a283403381930c4226241ba865b0e021c643958129132d0146043808d141a019c310899700a2110c088846703262bf4867863b052a42f407b8ad880a3021c5798a03015a019c4cb808d141a18848679099217a01441578119010902b6415806a8147046c4ca916700cd028631093d2811b023403388df023502360eb88ed15e5022e4ae83668113019c043844b298a265a043c0670c42196c38c8953019501e62918078810b128405c407fa5861a442f9404f96b628e404e8aba8097078411e93d50232075ca0d800707ae02b45818047827e2d6c51c8b771672192c55d403380b2001c29840299226155a003c12f0a7a001c02c812b2166541c1ae853d06c618fca278309062a0054086929f2a2e54b4a8c401586ba242a003c12f005e039c00a802908d60d8c29e8006805304bc0d6881500b213743d5846c802b04bc8598768800f01640978531066a0854095810722f6075c2ac8fbb277e081c83c85a3025e041c0d6941b02321fd41eb8007058e522c1d8831706121564496823d023627dc4dd899913c23cec507400786ce001c00a857b208e052c18b892c802b2c4c68e80a719e232a455082af077a4ada003c2e106ce324452c8b4b0b5e145c8188590800b001c03f90c7000e0014044808d0116180431486250c4e228c00a887f019a225445b8d07235e50cc2d684d5006604fa00ac0070c52005445c80150052001c06686250c020014044808d011623f447388f11a0e46bc2d684d50067524c2614029800e189c4518625286623f200ac089011635b4394872b0ee6005480981d70052297c00386250c020014044808d12d224f48d784d5098500a60038627014100566b687290ee6001c3148601000a022404684c1119d001600380290c360224045800510fe220c14d9264800b001c014856700fe031c0028029000e159c03f8015006618a402388f31ada063c392404780fe001c32382c70af201d445140338112022c93388b8802b001c044808b0066228ca2d86470af2257c4798015151d00ce00380330c4a458c1638523008e028c47488d912be1cac17885850fd2198ca3980ce808f001c0448087011625740eb90131172217c0c786ff049500ce044808b12d2012c47e402980fe013a002c00700fe00140bb82e5116e022404588fd2026075c99b808503b621ea002c0b100660234043808b282e00a40238f6b1cea0014803404780fe001c14583fb124653aa014d29f000e0b1c5718ac50a3a0fec4348a4500ae228c01483cd008d02c60038567006601fc0ba88d90c5202ec163857d07f6228a019c4210065) (ReplayFast.packedGroup 6 0x6600580188173002c05c404f8016013a0d0c00b034106de00588408163002c05840518016014205ec00b0179025e0058096836b002c22b40fd801603f205ac00b016906be0058366835b002c53b41a980161ee20d3c00b136d068e005882e833b002c426419b8016538a0ccc00b1409065e0058a3a832b002c7f34193801656fa0c8c00b130d04e60058138831f002c4fd418d80162dfa0c5c00b12a50626005894c830b002c2de416f801605ba0c1c00b116505fe00588ac82fb002c42b417b8016161a0bcc00b193505de0058bce82eb002c578416980162d6a0b1c00b195105860058ca082bb002c536415b80162a220acc00b1541055e0058a24829b002c59c414b80162ca20a3c00b16d505060058bdc827f002c57c413d80162c4a09bc00b160904d60058b148267002c6904131801632aa094c00b1895048e0058c0c8243002c669411b8016308a08bc00b15ad04560058c468227002c5d841118016309a086c00b11f5042e0058ba28203002c56540f780163022079c00b14ad03c60058aa481c3002c55d40af801628e2055c00b14f102560058cce807b002c54f8c45007a04fa046c00b06d60142045c57700950216005829323d60362037c00b180e30242d88c0c80cf002c1458043011601bc06c81db00ce3e5c042408b80162c4c58885b1162901be005828b00ce01bc2de851b02f2010a037c00b0516010c09380848087002c5d1808b014d00fe0058ff301c23c0a009c00b05ba01bc01f9183008635041b380350516190c0098147015606fcaa0808d0d1e0e143f9406f808600d416e81f5040a177c037854306a20d8434a808d80160244092821711f501be00580350bbe0b7414580431a820a0c30688a7037e16f47f987b91a5e01441fe83ca8087023403786a10086103a046c28b086501be005803505ba0a2c1418643114e55042de81bf1fe6259c2199549028a20b202ec4f10065002e53f8095011a026400588d301e225043e7871b0229002e046800b1a5e0252005c00b015e122402e943d0516002c057861b16622e3c59082f10c4a3e6c875405d801602bc04a861b00ba01bc5988b8f1642117413e803280df0254057808d287a2ff43128eb5104216aa02ec095011a02bc02e8beb004a33e48a4882100dd025604a80f715c6075c3e380f281ef0254079840b151d025653f80af012903ce957800b16da29fc9c440f18e3e0232076c491006503a66ff803281cf4aa401940e58766038e265803281c3115c1e587b9024e25e451340df984e459c5b540d9971a0144549811f01b103763f5803281b3459c61e40d7870608740c191e681ab076c0c240d380c200ca067cba3052a312a066c1db0a49032e387871720ae1e2433090df1549031e49490cd162d02b609f8b8d0f723d3a055c5ad21da16f204dc49f2055023604d808d03ae191402587c712c6029a04fc0c329dd0236547808c81370d6404680ab011a54c40468359002e0e2a04ac00b0abd02362b3800b29ae02342b38b210c52012ca318b8a811b159c025800b171e186c0a6861b07f604f45c3408b8b6204fa03dc57b009501de30e90cf10ba2aca03ac5ad0b6a02b2024c343009500ce03a80490016026c312807b006501d69ce8032809301241b3807519e22bfc4a48753006630ac1bb809b00ee1df46764077806630ac03b803519c101de57f8aeb16ed012657f8c2b16ee01245758ce080930124615407595fe25245bb875300661f4c03a87a119c200d4676840f06ce0acc6154075a19e42f40ed9161185500ce9cb803300a2027c85e8753219d01c67f28756806700cc03880750016026c31293970ea6432486787b70f8642f43ac91270096031c1638ac515c6147419a835b06a2075c04a822501163d1c51683e5169d01c60388aaf158628844558af480e301d4005809b0066179403840758066159c9cb875316e22f8453e82930f9632b403a871f13f2012a03ac07516e100ce019808d00ee002c2b3809b17c229f431282932ade27c2063c00b2916026a03bc033011a4e5c6709397283d017e80783e4806702349cb875300ee2f9c678829315fe00cc06380170136108461587f700be33b2063c033272e2bfc5f380c70136108494f805f0b5a33b403e8c2a818f2a04657812715fe252431d80a50f5e33b41b38c2b0a2e1f5c02685ad056d00ce9cb802f19b62bfc5f38a810066327203bc08d272e1d4c005809b0c4a01dc06381150016026c312809901aa0d52063c19117c901de04680c700ee2f92063c00b013618941aa80ab8842017e28e942700bd02369cb8753163a4bf45bb4071a91601c4025408b94862b0c6d28bc880eb44ac08a406f815e33da034c5730201019e5008ccc80ab312c62385b11889012e9cb804b00aa0bb453f80548097015453f804a80bf14742a081e1148e4a7a025c0550c361f5402a852f20aa002c0254055969629a460f803d852a425c08f8050806702742048050805330f40ed8b38801b1054229400b86b2002c01a800b151e002c0f0800b001a00a413595c708aa1b0a014c00d04d6002c03a95c70a3a18ec3228619054a071ca8392cd12d64a9438684b1232d00361ac803300162a3c3ce863b0a3a176408b80351601002e53f8359001a00a40058e7f06fd00a61ac800d2b0e159c47b86450c36433c75a90bd00de570c2d58e390605))) (q (q (ReplayFast.packedGroup 6 0x3c402f805b01b1017e00b80f10216188419a836302623e4409a405b802e042c045871f026204d402f8b08809703240d78071066a012c02d871f06ba058406c8167026e2c243ca875b07ca056a02dc04b019201c419a817506c6059c0b0862102b63e4409b404b819201c40b7817506c600540ba80570cba420419a804b010a05d4a0b805715f606bc840812502d2057494f828b011a101402d85e92a2e00d447580f502ee1db4003805111b6047c0d2815311ad012e0ba941715f606bc310804f253e0a2c69484050bd2545c0258551006a23ac07a8d22810b2bec32e87bd0eb60f7c94f808d0766101404285e882df032419a83ab06ba06bc06c851300d205bc0cd8ab282df1c7c06c816f0e3e0364289861d05163de45598a5f009e075c38c81db0446066416e88bb012d05be28981bd1565032684084a321aa52c431a80c880e30cd4038842b06ba05bc8e181af01b2068c9ed81a682df01c4215835d075205bc86a80d900d2018c0819167022905be21591c301b201a407b4071a5ee06bc0ba807b005e0d8c028833502c6029c08a8295027a05bc0ac807107c905d60d7808b01b105b60b4831b02e9000654380e1005a053408580af01b2448c52f86d902da05fc0aa800082db56640a7c00902950076057801d009e06d432d401d883e433c32d90c50db2007417a8aef0c8205aa00ec0af028e062c22f889102da10fc0a7400d815e060c00681c1014e070c2138415038a042c3e99057032e3e940a581af003a19040b5818b025e3c1c2868ec6838b10540c18452813b02740b441c3923e013c00680af0cb61b640b98119128202d20e0c0e1015e00bc212842b01b205a4027804507ca1d740dac6d902e606a608c8941031500b6021802c831f063c0a5400d801a00bc06c81a9009e05a421580451ef100360d48169001a042c07080af014e1f4c82b8fa5035e3e4419a833b066a064c87280d883530034085819f015e060c2138425014e10543db87d30d22415c7d281af032e052c00e8641035209dc6bd41a9814e17cc2d685690085065e085862d0cc605fc4a5814c801b060c04e800d02d102768d7814b01c202bc04e818f829a034c0578155274a1ca436b81710ab2062a0bfc10b014e16b402185b5035e048491e40e9824203a20a7c1530065012e1cb804a828316040254033899a00ca096c4d1006504861e68032823b13cc01940bd89c200ca052c4510065016e57d848a8057016c01540a3802e2452044c0910111023600b9336810b54b4526406b82ce01ac03ec4d509b203b2035c0a702ce01f4519806a80fb059c89190e0800b021403e808d000a12e4019408da246053c7d34005814e059c002804b28aa18ec3754005835e01f400289e300c5001603e800513c60362002c71f028e433c3c8807d014e059c6ec93a103ba076419e871f028e11040a687bd0ece1f4c3b584b30b160f6c0bf8891015e02f4231811d24aa135ca698004810b111403e4079829a1f4c3b5905700f200cc2fd80ae80f301e40d78a63207101e61e6852300f22864010803103a2104a03ec0a7029a00f403e85ad0b5e010c0d786391a0e19d40a582ef053654e436087d322461a847d3407d835200f4053814d005a059c03e8fa70fa61ef452a86c10f421e240d7802709aa140203ecf0501b21c7c025807d0d42515203ed3410bde17f43d187b0805b042c01e814d00fa00b40a540818c8605aa016c1a9007a020401e81a90306103c01640818b16010c0d781bf14aa0b74698406b8d4206ba030d4c501b10136090814105e20442022c341009500b678280d8802f028c9c38017014a00f200bc52b035e162c28b8061029605340d4829b002e18ec7d38147031e135402e852b035e18bc28b8441218202ba00bc06101c205340a5829b0b1606a404c852b035e145c016801701b21f5c31d8045031e012c2788033009a2a9c0b4404d829a14ac0d78517009a02bc2d680bd2679011600b828b0c760dfc25084490102011410e406180d6045c0ab8061026e0144046800300660c24457406b80d6005c06c80850c7604b2035c0990b1618ec54b806b032e0364042812d83b6458438a870f0f4e1b04096419791ea0a2c03084b1032e1b3402b8546825b0a54096406b8132045c03580d9027e070414a81b483830d0c1a2804b084205d20dac13f036a4d22035c295027e040429581af0a2e4a7c2d68051036a52cc9a48715066a1e9c03585470b2205d49ea83dd016903fe14a8293022502160428112805b070c295904d04be080c0e78907007a00b40e080d9035e07140e3803306fe10bc02581390aee03fa0e3c52b04be080c0e781cd157d0716295825f0406073c0e6944e838714ac12f8203005a01aa0e0c52b282e0bda0c7c6730cee16b4349417981c251dc0804061884a1564267802f01b201840b4817503b6057426781791f2e05a2030ca67099e0184019803d077a133c01e802f01b210aca72918d0096063c0d785ad0aee24320c7c03d009614bc030918d29ca156401985ad035e15dc212818f073606f60b481db02e903fe8fc87950eb61d9ca4d94a102f1037e0a680ff022603cc71c871706fe1e2426f81288017002c06f40d980160362067c00b019d06ee00589f28197002c06540ad801602b203ac00b00e9031e00580c680ab002c02a4029801600a20dcc00b14f5) (ReplayFast.packedGroup 6 0x1884026810102ee2c0c7c881d71352025a026c91f0072012600892f7009e0bd405a4043a5ee02bc079804b22cd004627392f700ce010c0278011123e141c6954011a5ee019c00882dd0296042c26a804d0091019e97b801105ba011a02bc14b009b0bc40a64049821652a40a54043884a4bdc00882dd0086052c023c04b00bd010e27392f7017a00e4000c0af021605344a580011f4d00e602594768023002c008850b0639008607f82aa8023139c97b80510006004417784d50096008408580011f4e051c0f8914680434bdc26a804b05de00e2008c4d50016004406180c103660c7417792f700a2000c025802105fa017c027818e80430bbc0258039060e0384004802c8023002c97b80510006135400882ef0042060c2aa80b3021602a40278d271d0a451c021862d029d008697b800b00220bbc26a804b004200e68b394a302510086275887c8023012c18e80a9033e004400ed26922ce045c08d93f501e50046057804f1a4e4102005d2f7009609dc144828300220c54005801d01c202a4057804f1a4e092432d86d902e605c40cf81530042394c173814c8043060c0e5401da5ee011c005828b00720a0c02594770096459c31084d5219e2c0c84b87d3217a075c3019057003a23b4372944300de1984091401d81b24f1408b400ba5ee004401c804b0c7e05ac7d3800b033e03ac00e80b5278e06da005d2f700a200e402380110c7e05ac18a802100160a2c0258009081e021401e8067005a036428a82b703b604443a8811a80174bdc01c863f02d60044144800b01520222005c0390c7e05ac97b80510096002c01fcb0303ae257404b400b80964c5c0054021a5ee01c2008c04700724bdc025805703620f2420f84e90a1e0c5403f863f05060a241458051061604bc77a804d007e148c04580110b5204ec8728ef700920362008c26f2b22008423d80830021022e291863f0b4a4db423c9590807f0a2cab2954100ce00fa03fc1fd05a101c6048808f02fa205414e405785064bdc02b86f280bf03fc84b40578096060c8b3810c807300e4023c30b243500e697b80510072015c038805f008e022c03f808481174bdc044c04f0169017e0d7805f083e01ea03fd2f70072015c038807f008e4bdc0db80b480ff00e497b828b282e06bc1418277009654ec535803d030a145c15b807f0229021609f80e1127e045a038c1af05ae01ec02fc28b027a029c0d782830096505c08a953b14d600f40c28517056d015e01c92f705060a2414580570a5a017c0c28cd1242a04ec946405f862a40b202bc0390096015c28e812f066e3c0202bc28b25ee06140df804b025e3c7a01cd2f7035e0a2c13b804b0072015c463805e80af448c06c804b03724f4c031403981b206bc0258071007206e4031806901aa107c0c84039a246012c01c932900ad00e606c8039026a0334099403981b213ec09f8039027901c60d780d902ea017c024814709f604fa02fc0d927421e3c3d88057271a04d42f8813c80af042c2f880a680974bdc0d4403782d2047c0ae40238a2a010416e814a803f195400dc0230f9e007c025851b06ae0494165801f06c6006c1ae8881291a008c01b80570ab20c1a02bc023009603ec07c831d12ba001c4a040378036007c1b1835d0096146c21b840103cd007e01b83e70766036419a861d003d00de06c803702820e740258023069e006c19a80d90282242423781190ab2106438f812502560424082805f00ae190415f81fd0356465202bc0d90c3a06f404b947701c23e440574037806e006c025871f02c60e7406c83351212029c09e819b02b20f94a558756806f012c01b872d024a4dcc2f093ad0c7e21c201bc01b014e03640258125066a0d4c09e819b20f600dc02b8523007a0624a0740578bba03dc1498797143200f201bc0d90a4e07dc0c680d9052a45843cb8715007a1c042d48761044a530410e40238036008c224801501b2050405380610279008e02583a906be0d3c1ce8125089218fc2d09295020a178401b90e31005007e3db805f0eb20f7c0de401b80360224042804b06ca1f3c00f949700ae11241b4912301b20084152823b143e008a02bc63f0892100c200942e8047007ca4b815f00460cd4038812c80370224042804b00ae18fc00d851b10e1006e042808900ae012c31f88710096555c042808900ae18fc00b85eb0a920494297802f06ae25740bd949715f6462421a8ac70d860feca9a878b060e036c07a870900360604058820700a2253c14092e704a2094c7e3405780960f9c75d836301b210a421283530112015c0428017024a18fc04581fb03ee124c01b814300a241ec145929f1ed62b246d5855b10d6541c08e81d301be04d40ab89450201022e092804b0c7e02141b1808b040217dc1b1907b0256035c94a408b85162b2455a4089810a012c092864103fa02240458353082e1a2c83d8a1c811707f409287e306de257425e86c2811307f4224836506d20e0c044896f093e296a044c56b0bee0e0a042c35d0e3e012c1af839d1212448c06c842f08360d3c092833500e211bc04283fb143d021609680e3020e02240fd879880e333ac75d803d0a2a2acc3db81bd0eb2526a02fc61d0f6e01dc3ac816901c20f94057405b81c206640bc404b819201c419a804b002a036403181af0372040c06a404b802e012c06481af066a)) (q (ReplayFast.packedGroup 6 0x4447cb80f28003005c0008025022203cc0b286d7001e046c00682de801f005c0888001004a011c3108019025243243f2802903ae0dec4ae804303e2003c0094019802e00a40eb8001004a000c0888621001618ec1bd895d293e06bc26a807b2ab619ca00bc18b22cd004e00185eb035e06140d6807b0d6d000e0c580011f4e000c0a380af02ce1ef434286d70f12029402894290026437a006c1a500a1000e01f800d00060142006c0a7022a003404a401382a61354019400da2d20562005c0071f4e005c00680a702d2051c07087b70fa61e9c34886c1002600f400591e300da16b42f7804d00c5002e00381470016135402e806502aa02ba009c0071f4e002c3de8773056608ac0d7802709aa228402e400d8016001c7d3801d003e0dd43e987a70d82003401e8013056608ac0d78b8900ba009a009c013001500360058007003a0a5400687cb027d003600580071f4e433c85e82950032049c29d81db001a036200fc017000e065400590a9000e02ea00ec00b000e02ac49f80508037036409c81410a69004e0d091668017005c08a811b029a045c310801302ca1d6c079943b00160ef406c803d283a0c6c03494330225002e024800b2875004e0a686210236034c08b80f31f220cd400d81bb1606007416e82fd0052067c009831c803704640738046801f03b409084d5117d003647681d70559001e006801b002e1954028800701b200dc007817501c2042c0a6800307f63824011803c801b195400380d9001a1124a62805a80371954003844901b200dc00781410041003e0078f0f02320cec32a800700a2036402a94a70bb60182007c00f00720cd40038655001a036400d909a801f00dc00784330caa001c06c8037003e01140b6401f81b2508401e8a6107f606ba00dc0510c3a1ef402d878903b6017a007c007006e0ee2003c007089211cc01b8655000e4f044a0801b00a2003c00f8073017e24ea007c02b0caa006c01b8007278225040068449090a0524018810f03da23b4029805b15f6007c11c8e9d062a003a015c0072782250401b949680374a54003c0370caa0104028801b005600bc0038002805f00bc8729215002e21b2015c655001a006c00b86a1035e00ec017803706c61ae4028804100b2075c08c87630a3e14fc90a810524461444306886b00564a7c26a82af0b5a032c063401b8036147c1b180370d42488c02080590d721d8c082853f0c1a21ac28892150095006e32a8041006e015c00d804e80af00dc19d8432809f001c04d84328083010401b854708d61032025c00d0caa00dc1b18a87007a06bc08c9087080603bc1f780b70e6203740c2805b00560adc0dd4041aa9a42ba01bcd2f0caa036430e871f09420034000805100b600dc0b380af009e06943de86d7285605ca01bc6550e3e03640ed804100ae00da020c0a101b100ae01e814b01c2042c0a680fd008100562898ab31932066a006cd3b00560034028800100960052006c06700d60144015864308920cec16e804b00de34bc239812b102a42cc2f381450126082416a800d045a061418685ba80df151c015406b806a00aa033d54d0055015e58180770232015a015cd3b0055012e16e80028057012c015833b00a203642248055294e5314030c78300bf059c28280ae80ab04640709167022d012e22489412962530c239805500a20cd402f80d9002e448c0258061015e042ca5381a524c2019c3c192b509aa01f407183b30159012e06c8167004a076c0254067802e448c030810b02d21edc870875909aa136407283de80970a541d38797009605d202fd4b1128204dc06c861d033a1a0202bc3351202011202ac0551282036422494c308e6050419a8057026e03840288157033214147b9878480af112423983352986036402a814100ae036430e814d002205a47bc85f5048a426a02bc44900c1015606c84490043008409e404d809202ba008c00501c200b4085861d014e01340b3801100f2051a026c61d21921f94070802d021602bc004814b05e2065a002c0e1038a0012025c85b007901263db88ed0eb2075ca1d8ad51b49011e07981270221010e30f815080435314053401180d6042a006c2dd0d62341c2f18793094e027a005c3bd0079000697b800b0072003400082ef008e012c16e831d033e0072000c011001a4bdc000805100960084001803f85ba017a010c62100962ba415590a90c06033c02a90ea8023003497b80010072010c00880510096034c8d780210e2a1c3c38b87a70d821d9c01f82ef01a2045c2ac8809003100fe01e867905e616b40d78517100e02e42c9400d80720004021801125ee003400b809d00920bbc06180c510e9003697b80e100020044028802d021600bc001912305ba015c0064039a5ee000401e8051009a00e4070810b007e00bc0018e0901b2008c0a6403f805a038201cc04d25ee000401e8067007200fa033c04d25ee0004008805100960b740018067030a06fc7818081025d019e0258b0322ce045c086840f005100fe025812300ce00fc0d740678202012c28b85b7056e044a026c0110002109c8d7809906fa028a024d1af01a6005c01e818301c2052c053837d035e145c2d788b50299000697b80110012012404c8425009a052c386814d021600040bf80e902a6021a026c00925ee011a024c00900864bdc025891f0092) (q (ReplayFast.packedGroup 2 0x2a004c001000617ac070802d029a003406c8011032600540d7800f0296002429c8432801f000400185eb01b2053407081470022529c3f2810b032600540d7802d030e16b4524801a801b00040a680e1000617ac016810b1f4e00d40a5862d05e21f4c87586c10f7e01d2000c001002e045a000c001002e) (ReplayFast.packedGroup 0 0x9cb80070002000c2f58009000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32120 : (runProg 6 (evenMask 217) (s32120,get4 s32120 0) p32120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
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
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 43] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h61 h64 h76 h84 h94 h96 h104 h107 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s32120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z3995 u76 76) u93 93),Z7667,(R u1 Z3 1)⟩,⟨Z961,(R Z4891 u76 76),Z961,Z961⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5500,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R u57 Z2940 57),Z6868,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4256 u90 90),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5034 u78 78),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u107 Z2222 107),Z5695,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3319,(R Z6994 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),Z4475,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1589 96),(R Z5291 u86 86),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),Z5848,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3531,(R (R Z7135 u28 28) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4743 u76 76) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),(R Z5400 u90 90),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2678,Z6758,Z2678,Z2678⟩,⟨Z3758,(R Z7355 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R Z4032 u76 76),(R (R Z7750 u28 28) u44 44),(R u65 Z22 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4929 u78 78) u86 86),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z2068 104),(R Z5531 u93 93),(R u104 Z2068 104),(R u104 Z2068 104)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6895,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z269,(R Z4294 u90 90),Z269,Z269⟩,⟨(R u121 Z1276 121),(R Z5054 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u107 Z2270 107),Z5736,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3357,Z7047,Z3357,Z3357⟩⟩,⟨⟨Z453,Z4559,Z453,Z453⟩,⟨(R u1 Z1666 1),(R Z5321 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z5872,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3589,Z7176,Z3589,Z3589⟩⟩,⟨⟨Z759,(R (R Z4788 u76 76) u90 90),Z759,Z759⟩,⟨Z1848,(R Z5416 u90 90),Z1848,Z1848⟩,⟨Z2764,Z6782,Z2764,Z2764⟩,⟨Z3801,Z7461,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4076 u78 78),(R Z7821 u116 116),(R u1 Z39 1)⟩,⟨Z1079,(R Z4956 u78 78),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z5579 u93 93),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3059 121),(R Z6922 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4323,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1372,(R Z5212 u86 86),Z1372,Z1372⟩,⟨(R (R Z2320 u46 46) u61 61),Z5776,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3425,Z7070,Z3425,Z3425⟩⟩,⟨⟨(R Z519 u43 43),Z4636,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1724,(R Z5356 u90 90),Z1724,Z1724⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6719,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z3645,(R Z7250 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4820 u76 76) u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1888,Z5451,Z1888,Z1888⟩,⟨Z2853,Z6810,Z2853,Z2853⟩,⟨Z3858,(R (R Z7529 u28 28) u116 116),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4200 u86 86) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),(R Z4996 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2161 u46 46),Z5668,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6959,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4362,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1429 84),(R Z5253 u86 86),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u107 Z2428 107),Z5826,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3472,(R Z7103 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4684,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1754,(R Z5375 u90 90),Z1754,Z1754⟩,⟨Z2657,Z6740,Z2657,Z2657⟩,⟨Z3708,Z7296,Z3708,Z3708⟩⟩,⟨⟨(R u84 Z894 84),(R Z4858 u76 76),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),Z5482,(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨Z2873,(R Z6839 u28 28),Z2873,Z2873⟩,⟨Z3880,(R Z7601 u44 44),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4008 u76 76),Z7677,(R u1 Z7 1)⟩,⟨(R u84 Z999 84),(R Z4896 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2018 71),Z5506,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2947 57),(R Z6883 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4268 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u96 (R u84 Z1225 84) 96),(R Z5040 u78 78),(R u96 (R u84 Z1225 84) 96),(R u96 (R u84 Z1225 84) 96)⟩,⟨(R u107 Z2228 107),Z5699,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3326,(R Z7007 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),Z4491,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z5302 u86 86),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2487,Z5856,Z2487,Z2487⟩,⟨Z3547,Z7145,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4749 u76 76) u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u107 Z1799 107),(R Z5404 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R Z2689 u20 20),Z6764,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3762,Z7404,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4043 u76 76),(R (R Z7757 u28 28) u116 116),(R u65 Z27 65)⟩,⟨Z1028,(R (R Z4937 u78 78) u90 90),Z1028,Z1028⟩,⟨(R u104 Z2072 104),(R Z5561 u93 93),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u57 Z3022 57),Z6900,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4300 u90 90),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5196 u86 86) u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u107 Z2276 107),Z5750,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3375,Z7053,Z3375,Z3375⟩⟩,⟨⟨Z462,Z4570,Z462,Z462⟩,⟨(R u65 Z1694 65),(R Z5325 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2550 121),Z6073,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3595,(R Z7192 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z780,(R (R Z4795 u76 76) u90 90),Z780,Z780⟩,⟨(R u104 Z1855 104),(R Z5424 u93 93),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6786,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3809,(R Z7477 u116 116),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4100 u78 78),(R (R Z7849 u44 44) u116 116),(R u1 Z45 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4962 u78 78),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5585 u93 93),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6928 u44 44),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),Z4330,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1379,(R Z5219 u86 86),Z1379,Z1379⟩,⟨Z2336,Z5781,Z2336,Z2336⟩,⟨Z3443,Z7075,Z3443,Z3443⟩⟩,⟨⟨(R Z540 u76 76),Z4644,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1731,(R Z5360 u90 90),Z1731,Z1731⟩,⟨Z2613,Z6725,Z2613,Z2613⟩,⟨Z3656,(R Z7256 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z847 65),(R Z4838 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1897,Z5456,Z1897,Z1897⟩,⟨Z2857,Z6818,Z2857,Z2857⟩,⟨Z3862,Z7570,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4212 u86 86),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5000 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z5680,Z2171,Z2171⟩,⟨(R Z3237 u61 61),(R Z6969 u116 116),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4399 u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5258 u86 86),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u107 Z2434 107),Z5831,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3498,(R Z7114 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z657,Z4691,Z657,Z657⟩,⟨Z1758,(R Z5379 u90 90),Z1758,Z1758⟩,⟨(R Z2661 u116 116),Z6745,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3715,Z7301,Z3715,Z3715⟩⟩,⟨⟨(R Z938 u20 20),(R Z4863 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z1954 104),Z5487,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2877,(R (R Z6844 u28 28) u44 44),Z2877,Z2877⟩,⟨Z3886,(R (R Z7628 u44 44) u116 116),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4018 u76 76),(R Z7703 u116 116),(R u1 Z14 1)⟩,⟨(R u84 Z1007 84),(R Z4901 u76 76),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u71 Z2023 71),(R Z5522 u93 93),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2957 121),Z6887,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4276 u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R Z5044 u78 78),Z1235,Z1235⟩,⟨(R u107 Z2235 107),Z5703,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3335,(R Z7025 u116 116),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z428 65),Z4504,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1638 96),(R Z5308 u86 86),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2507,Z5861,Z2507,Z2507⟩,⟨Z3564,Z7155,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4772 u76 76) u86 86),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1818,(R Z5408 u90 90),Z1818,Z1818⟩,⟨(R (R Z2740 u54 54) u61 61),Z6768,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3778,(R Z7430 u44 44),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4056 u78 78) u86 86),(R Z7778 u44 44),(R u65 Z31 65)⟩,⟨Z1044,(R (R Z4946 u78 78) u90 90),Z1044,Z1044⟩,⟨(R u104 Z2076 104),(R Z5567 u93 93),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z3045 121),Z6906,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4307 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1341,(R (R Z5201 u86 86) u90 90),Z1341,Z1341⟩,⟨(R Z2294 u76 76),Z5767,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3385,Z7057,Z3385,Z3385⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4583,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u65 Z1703 65),(R (R Z5334 u90 90) u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2563,(R Z6565 u28 28),Z2563,Z2563⟩,⟨Z3611,Z7203,Z3611,Z3611⟩⟩,⟨⟨(R u96 Z794 96),(R (R Z4799 u76 76) u93 93),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R Z1868 u116 116),(R Z5429 u93 93),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2827,Z6794,Z2827,Z2827⟩,⟨Z3827,(R Z7502 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4113 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R (R Z4967 u78 78) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5657,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z6936 u28 28),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z4340,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1388,(R (R Z5228 u86 86) u93 93),Z1388,Z1388⟩,⟨(R (R Z2346 u110 110) u125 125),Z5787,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3452,(R Z7080 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z557,Z4654,Z557,Z557⟩,⟨Z1741,(R Z5366 u90 90),Z1741,Z1741⟩,⟨Z2623,Z6731,Z2623,Z2623⟩,⟨Z3668,(R Z7270 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z854 65),(R Z4843 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1919,Z5463,Z1919,Z1919⟩,⟨Z2862,(R Z6825 u44 44),Z2862,Z2862⟩,⟨Z3868,(R Z7588 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨Z141,(R Z4244 u86 86),Z141,Z141⟩,⟨(R u71 Z1172 71),(R Z5014 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2186 u122 122),Z5684,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3257,Z6976,Z3257,Z3257⟩⟩,⟨⟨(R u71 Z365 71),(R Z4407 u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1566,(R Z5266 u86 86),Z1566,Z1566⟩,⟨(R u107 Z2439 107),Z5835,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3505,(R Z7124 u44 44),Z3505,Z3505⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4715,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1762,(R Z5391 u90 90),Z1762,Z1762⟩,⟨Z2665,Z6749,Z2665,Z2665⟩,⟨Z3738,Z7309,Z3738,Z3738⟩⟩,⟨⟨Z943,(R Z4877 u76 76),Z943,Z943⟩,⟨Z1977,Z5492,Z1977,Z1977⟩,⟨(R (R Z2900 u54 54) u64 64),Z6849,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,⟨(R (R Z3974 u76 76) u78 78),(R (R Z7650 u28 28) u116 116),(R (R Z3974 u76 76) u78 78),(R (R Z3974 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4023 u76 76),(R (R Z7739 u28 28) u116 116),(R u1 Z18 1)⟩,⟨(R u84 Z1017 84),(R (R Z4922 u78 78) u86 86),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z2061 104),(R Z5527 u93 93),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6891 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z261,(R Z4286 u90 90),Z261,Z261⟩,⟨(R u57 Z1245 57),(R Z5049 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2239 107),Z5714,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3351,Z7040,Z3351,Z3351⟩⟩,⟨⟨Z440,Z4546,Z440,Z440⟩,⟨(R u96 (R u94 Z1646 94) 96),(R Z5315 u90 90),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨(R u57 Z2522 57),Z5867,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3570,(R Z7167 u44 44),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4783 u76 76) u86 86),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1834,(R Z5412 u90 90),Z1834,Z1834⟩,⟨(R Z2745 u61 61),(R Z6775 u44 44),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3787,(R (R Z7449 u28 28) u44 44),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z35,(R Z4062 u78 78),(R Z7801 u116 116),Z35⟩,⟨(R Z1072 u86 86),(R (R Z4950 u78 78) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2080 104),(R Z5572 u93 93),(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u121 Z3055 121),Z6917,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4315 u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1363 u28 28),(R (R Z5205 u86 86) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2313,Z5771,Z2313,Z2313⟩,⟨Z3413,Z7062,Z3413,Z3413⟩⟩,⟨⟨Z514,Z4623,Z514,Z514⟩,⟨Z1717,(R (R Z5338 u90 90) u93 93),Z1717,Z1717⟩,⟨(R Z2585 u54 54),Z6714,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3633,Z7227,Z3633,Z3633⟩⟩,⟨⟨(R u1 Z814 1),(R Z4811 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1876,Z5447,Z1876,Z1876⟩,⟨Z2848,(R Z6802 u44 44),Z2848,Z2848⟩,⟨Z3835,Z7511,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4190 u86 86) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R Z4991 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z5661,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z6942 u44 44),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4347,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1392,(R Z5247 u86 86),Z1392,Z1392⟩,⟨Z2404,Z5820,Z2404,Z2404⟩,⟨Z3458,(R Z7091 u44 44),Z3458,Z3458⟩⟩,⟨⟨Z621,Z4668,Z621,Z621⟩,⟨Z1749,(R Z5370 u90 90),Z1749,Z1749⟩,⟨Z2651,Z6736,Z2651,Z2651⟩,⟨Z3675,(R Z7290 u116 116),Z3675,Z3675⟩⟩,⟨⟨Z871,(R Z4847 u76 76),Z871,Z871⟩,⟨Z1923,Z5469,Z1923,Z1923⟩,⟨Z2866,Z6832,Z2866,Z2866⟩,⟨Z3876,(R (R Z7593 u28 28) u44 44),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4248 u86 86),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1198,(R Z5019 u78 78),Z1198,Z1198⟩,⟨(R u107 Z2217 107),Z5689,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R Z3261 u125 125) u128 128),Z6983,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4415 u93 93),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u96 Z1584 96),(R Z5275 u86 86),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u107 Z2444 107),Z5840,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3521,(R Z7130 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z710 7),Z4732,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u43 43),(R Z5396 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2671,Z6753,Z2671,Z2671⟩,⟨Z3753,(R Z7333 u28 28),Z3753,Z3753⟩⟩,⟨⟨(R u84 Z948 84),(R Z4883 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1995 7),Z5496,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6862,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7658 u116 116),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3996 u76 76) u93 93),(R Z7671 u116 116),(R u1 Z4 1)⟩,⟨Z969,(R Z4892 u76 76),Z969,Z969⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5502,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R u57 Z2941 57),Z6871,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4259 u90 90) u93 93),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u96 (R u84 Z1213 84) 96),(R Z5036 u78 78),(R u96 (R u84 Z1213 84) 96),(R u96 (R u84 Z1213 84) 96)⟩,⟨(R u107 Z2224 107),Z5696,(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3321,(R (R Z6999 u28 28) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),Z4476,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1597,(R Z5295 u86 86),Z1597,Z1597⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5852,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3534,(R Z7136 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4745 u76 76) u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1794,(R Z5401 u90 90),Z1794,Z1794⟩,⟨Z2680,(R Z6760 u44 44),Z2680,Z2680⟩,⟨Z3759,(R (R Z7360 u28 28) u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4036 u76 76),(R (R Z7752 u28 28) u116 116),(R u65 Z23 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4930 u78 78) u86 86),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z2069 104),(R Z5540 u93 93),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨Z3018,(R Z6897 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z270,(R Z4295 u90 90),Z270,Z270⟩,⟨(R u121 Z1277 121),(R Z5055 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 Z2271 107),Z5741,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3359,(R Z7049 u44 44),Z3359,Z3359⟩⟩,⟨⟨Z456,Z4562,Z456,Z456⟩,⟨(R u1 Z1672 1),(R Z5322 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2544 121),Z5977,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3591,(R Z7184 u44 44),Z3591,Z3591⟩⟩,⟨⟨Z769,(R (R Z4791 u76 76) u90 90),Z769,Z769⟩,⟨(R u104 Z1849 104),(R Z5417 u90 90),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6783 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3803,(R Z7466 u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4082 u78 78),(R Z7827 u44 44),(R u1 Z40 1)⟩,⟨Z1082,(R Z4958 u78 78),Z1082,Z1082⟩,⟨(R u57 Z2093 57),(R Z5580 u93 93),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6923,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4324,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1373,(R Z5214 u86 86),Z1373,Z1373⟩,⟨(R Z2321 u61 61),Z5777,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3427,Z7071,Z3427,Z3427⟩⟩,⟨⟨(R u107 Z532 107),Z4640,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1726,(R Z5357 u90 90),Z1726,Z1726⟩,⟨(R (R Z2610 u116 116) u122 122),Z6720,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3647,(R (R Z7253 u28 28) u44 44),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4821 u76 76) u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1893,Z5452,Z1893,Z1893⟩,⟨Z2854,Z6811,Z2854,Z2854⟩,⟨Z3859,(R (R Z7562 u44 44) u116 116),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4205 u86 86),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R Z4997 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5669,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6961 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4364,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5254 u86 86),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2430,Z5827,Z2430,Z2430⟩,⟨Z3473,(R Z7105 u116 116),Z3473,Z3473⟩⟩,⟨⟨(R Z651 u93 93),Z4686,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1755,(R Z5376 u90 90),Z1755,Z1755⟩,⟨Z2658,Z6741,Z2658,Z2658⟩,⟨Z3710,(R Z7297 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u84 Z906 84),(R Z4860 u76 76),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5483,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2874,(R Z6840 u28 28),Z2874,Z2874⟩,⟨Z3881,(R Z7610 u116 116),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4010 u76 76),(R (R Z7683 u44 44) u116 116),(R u1 Z10 1)⟩,⟨(R u84 Z1001 84),(R Z4897 u76 76),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2019 71),Z5507,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6884,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4272 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u96 (R u84 Z1226 84) 96),(R Z5041 u78 78),(R u96 (R u84 Z1226 84) 96),(R u96 (R u84 Z1226 84) 96)⟩,⟨(R u107 Z2230 107),Z5700,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3327,Z7016,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z422 65),Z4492,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 (R u94 Z1634 94) 96),(R Z5303 u86 86),(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R u104 Z2489 104),Z5857,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3548,(R Z7150 u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4750 u76 76) u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u107 Z1805 107),(R Z5405 u90 90),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2719,Z6765,Z2719,Z2719⟩,⟨Z3763,(R Z7413 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4044 u76 76),(R (R (R Z7764 u28 28) u44 44) u116 116),(R u65 Z28 65)⟩,⟨Z1032,(R (R Z4940 u78 78) u90 90),Z1032,Z1032⟩,⟨(R u104 Z2073 104),(R Z5564 u93 93),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R u57 Z3029 57),Z6901,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4304 u90 90),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5197 u86 86) u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2279,Z5752,Z2279,Z2279⟩,⟨Z3376,Z7054,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4575,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1695 65),(R Z5326 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2551 121),(R Z6085 u44 44),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3596,Z7195,Z3596,Z3596⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4796 u76 76) u90 90),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u104 Z1857 104),(R Z5425 u93 93),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R Z2771 u125 125),Z6787,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3823,(R (R Z7484 u44 44) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4104 u78 78),(R (R Z7851 u44 44) u116 116),(R u65 Z62 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4963 u78 78),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),(R Z5586 u93 93),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6930 u116 116),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z326 71),Z4331,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1381,(R Z5220 u86 86),Z1381,Z1381⟩,⟨(R (R Z2342 u110 110) u125 125),Z5782,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3445,Z7076,Z3445,Z3445⟩⟩,⟨⟨Z547,Z4646,Z547,Z547⟩,⟨Z1734,(R Z5361 u90 90),Z1734,Z1734⟩,⟨Z2618,(R Z6727 u44 44),Z2618,Z2618⟩,⟨Z3661,Z7258,Z3661,Z3661⟩⟩,⟨⟨(R u65 Z849 65),(R Z4839 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1903,Z5458,Z1903,Z1903⟩,⟨Z2858,(R Z6819 u28 28),Z2858,Z2858⟩,⟨Z3863,Z7572,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4214 u86 86),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5001 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2177,Z5681,Z2177,Z2177⟩,⟨Z3254,Z6970,Z3254,Z3254⟩⟩,⟨⟨(R u71 Z362 71),(R Z4400 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5262 u86 86),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2435,Z5832,Z2435,Z2435⟩,⟨Z3500,(R Z7116 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z663,Z4700,Z663,Z663⟩,⟨Z1759,(R Z5380 u90 90),Z1759,Z1759⟩,⟨(R Z2662 u116 116),(R Z6746 u116 116),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3733,(R Z7303 u44 44),Z3733,Z3733⟩⟩,⟨⟨(R Z940 u20 20),(R Z4865 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1957,Z5488,Z1957,Z1957⟩,⟨Z2878,(R Z6845 u28 28),Z2878,Z2878⟩,⟨(R Z3895 u76 76),(R Z7633 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4019 u76 76),(R Z7710 u116 116),(R u1 Z15 1)⟩,⟨(R u84 Z1008 84),(R Z4902 u76 76),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z2057 104),(R Z5524 u93 93),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨(R u121 Z2961 121),Z6888,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4282 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5045 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2236 107),Z5705,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3337,(R (R Z7032 u44 44) u116 116),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z430 65),Z4506,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1640 96),(R Z5310 u86 86),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u57 Z2509 57),Z5862,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3566,(R Z7156 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4773 u76 76) u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1821,(R Z5409 u90 90),Z1821,Z1821⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6769 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3780,Z7437,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4058 u78 78) u90 90),(R (R Z7792 u44 44) u116 116),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z4947 u78 78) u90 90),Z1046,Z1046⟩,⟨(R u104 Z2077 104),(R Z5569 u93 93),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨(R u121 Z3046 121),(R Z6907 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4308 u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1352,(R (R Z5202 u86 86) u90 90),Z1352,Z1352⟩,⟨Z2295,Z5768,Z2295,Z2295⟩,⟨Z3386,(R Z7058 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4584,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1704 65),(R (R Z5335 u90 90) u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,(R Z6621 u116 116),Z2576,Z2576⟩,⟨Z3613,Z7204,Z3613,Z3613⟩⟩,⟨⟨(R u96 Z804 96),(R Z4801 u76 76),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1871,Z5443,Z1871,Z1871⟩,⟨Z2829,Z6795,Z2829,Z2829⟩,⟨Z3829,Z7506,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4114 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R (R Z4972 u78 78) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5658,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z6937,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4342,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1389,(R (R Z5230 u86 86) u93 93),Z1389,Z1389⟩,⟨(R Z2347 u125 125),Z5788,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3454,Z7083,Z3454,Z3454⟩⟩,⟨⟨Z599,Z4662,Z599,Z599⟩,⟨Z1743,(R Z5367 u90 90),Z1743,Z1743⟩,⟨Z2632,Z6732,Z2632,Z2632⟩,⟨Z3670,(R Z7274 u44 44),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z856 65),(R Z4844 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1920,Z5466,Z1920,Z1920⟩,⟨Z2863,Z6826,Z2863,Z2863⟩,⟨Z3873,(R Z7589 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z156,(R Z4245 u86 86),Z156,Z156⟩,⟨(R u71 Z1174 71),(R Z5015 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2187 u110 110) u122 122),Z5685,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z6978 u44 44),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4411 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1574 u32 32),(R Z5267 u86 86),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u107 Z2440 107),Z5836,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3506,(R Z7126 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4716,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1763,(R Z5392 u90 90),Z1763,Z1763⟩,⟨Z2667,Z6750,Z2667,Z2667⟩,⟨Z3739,(R Z7310 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u84 Z944 84),(R Z4878 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1990 7),Z5493,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2902 u40 40) u54 54) u64 64),Z6856,(R (R (R Z2902 u40 40) u54 54) u64 64),(R (R (R Z2902 u40 40) u54 54) u64 64)⟩,⟨(R (R Z3976 u76 76) u78 78),(R Z7651 u28 28),(R (R Z3976 u76 76) u78 78),(R (R Z3976 u76 76) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4026 u76 76),(R Z7741 u28 28),(R u65 Z19 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z4925 u78 78) u86 86),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z2062 104),(R Z5528 u93 93),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6892,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z264,(R Z4288 u90 90),Z264,Z264⟩,⟨(R u57 Z1248 57),(R Z5050 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2240 107),Z5715,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3352,Z7042,Z3352,Z3352⟩⟩,⟨⟨Z446,Z4547,Z446,Z446⟩,⟨(R u96 Z1649 96),(R Z5316 u90 90),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u121 Z2535 121),Z5868,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3572,(R (R Z7168 u44 44) u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4784 u76 76) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5413 u90 90),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨Z2757,(R Z6777 u116 116),Z2757,Z2757⟩,⟨Z3795,(R Z7450 u28 28),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4064 u78 78),(R (R Z7813 u44 44) u116 116),(R u1 Z36 1)⟩,⟨(R (R Z1073 u86 86) u93 93),(R (R Z4951 u78 78) u90 90),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨(R u104 Z2081 104),(R Z5574 u93 93),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z6918,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4316 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),(R (R Z5206 u86 86) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5772,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3415,(R Z7064 u44 44),Z3415,Z3415⟩⟩,⟨⟨(R Z515 u43 43),Z4626,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1718,(R Z5352 u90 90),Z1718,Z1718⟩,⟨(R Z2586 u54 54),Z6715,(R Z2586 u54 54),(R Z2586 u54 54)⟩,⟨Z3641,Z7232,Z3641,Z3641⟩⟩,⟨⟨(R u1 Z817 1),(R Z4812 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1877,Z5448,Z1877,Z1877⟩,⟨Z2850,Z6803,Z2850,Z2850⟩,⟨Z3837,Z7516,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4192 u86 86) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R Z4992 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z5664,Z2136,Z2136⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6953,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z334,Z4350,Z334,Z334⟩,⟨Z1393,(R Z5248 u86 86),Z1393,Z1393⟩,⟨(R Z2423 u43 43),Z5821,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3469,(R Z7093 u116 116),Z3469,Z3469⟩⟩,⟨⟨Z625,Z4670,Z625,Z625⟩,⟨Z1750,(R Z5371 u90 90),Z1750,Z1750⟩,⟨Z2652,Z6737,Z2652,Z2652⟩,⟨Z3677,Z7293,Z3677,Z3677⟩⟩,⟨⟨Z882,(R Z4848 u76 76),Z882,Z882⟩,⟨Z1924,Z5470,Z1924,Z1924⟩,⟨Z2868,(R Z6835 u44 44),Z2868,Z2868⟩,⟨Z3877,(R Z7594 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4251 u86 86),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z5020 u78 78),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u107 Z2219 107),Z5691,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R Z3263 u125 125),(R Z6988 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4416 u93 93),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u96 Z1585 96),(R Z5276 u86 86),(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u107 Z2446 107),Z5842,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3522,(R Z7131 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z4734 u76 76) u78 78) u86 86),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,(R Z5397 u90 90),Z1788,Z1788⟩,⟨Z2672,(R Z6754 u28 28),Z2672,Z2672⟩,⟨Z3754,Z7334,Z3754,Z3754⟩⟩,⟨⟨(R u84 Z950 84),(R Z4886 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1996 7),Z5497,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2933 57),Z6863,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7659,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4002 u76 76),Z7672,(R u1 Z5 1)⟩,⟨(R u84 Z997 84),(R Z4893 u76 76),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5503,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u57 Z2945 57),(R Z6872 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z194,(R (R Z4260 u90 90) u93 93),Z194,Z194⟩,⟨(R u84 Z1215 84),(R Z5037 u78 78),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2225 107),Z5697,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3322,(R Z7000 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z415 65),Z4484,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1598,(R Z5296 u86 86),Z1598,Z1598⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),Z5854,(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3545,Z7138,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4746 u76 76) u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1796 107),(R Z5402 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2683,Z6761,Z2683,Z2683⟩,⟨Z3760,(R Z7375 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4040 u76 76),(R Z7753 u28 28),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z4935 u78 78) u86 86),Z1023,Z1023⟩,⟨(R u104 Z2070 104),(R Z5544 u93 93),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z3019 57),Z6898,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4296 u90 90),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5056 u78 78),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u107 Z2273 107),Z5742,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3372,Z7050,Z3372,Z3372⟩⟩,⟨⟨Z458,Z4564,Z458,Z458⟩,⟨(R u65 Z1689 65),(R Z5323 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2547 121),Z6029,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3593,Z7190,Z3593,Z3593⟩⟩,⟨⟨Z771,(R (R Z4793 u76 76) u90 90),Z771,Z771⟩,⟨(R u104 Z1851 104),(R Z5419 u93 93),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6784,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3805,(R Z7470 u44 44),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4083 u78 78),(R (R Z7828 u44 44) u116 116),(R u1 Z41 1)⟩,⟨Z1088,(R Z4960 u78 78),Z1088,Z1088⟩,⟨(R u57 Z2100 57),(R Z5582 u93 93),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,Z6925,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),Z4328,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1375,(R Z5216 u86 86),Z1375,Z1375⟩,⟨Z2332,Z5778,Z2332,Z2332⟩,⟨Z3428,(R Z7072 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u107 Z535 107),Z4642,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1729,(R Z5358 u90 90),Z1729,Z1729⟩,⟨(R (R Z2611 u118 118) u122 122),(R Z6721 u28 28),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3649,(R Z7254 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4823 u76 76) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1894,Z5453,Z1894,Z1894⟩,⟨Z2855,Z6812,Z2855,Z2855⟩,⟨Z3860,(R Z7568 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4206 u86 86),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),(R Z4998 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2164,Z5670,Z2164,Z2164⟩,⟨(R (R Z3234 u61 61) u64 64),Z6964,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4383 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1459,(R Z5255 u86 86),Z1459,Z1459⟩,⟨(R u107 Z2432 107),Z5828,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3489,Z7107,Z3489,Z3489⟩⟩,⟨⟨Z653,Z4687,Z653,Z653⟩,⟨Z1756,(R Z5377 u90 90),Z1756,Z1756⟩,⟨Z2659,Z6742,Z2659,Z2659⟩,⟨Z3712,Z7298,Z3712,Z3712⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z4861 u76 76),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),Z5485,(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨Z2875,(R Z6841 u28 28),Z2875,Z2875⟩,⟨Z3882,(R Z7614 u44 44),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4011 u76 76),(R (R Z7695 u28 28) u116 116),(R u1 Z12 1)⟩,⟨(R u84 Z1002 84),(R Z4899 u76 76),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2021 71),Z5508,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2955 121),Z6885,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4274 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1227 84),(R Z5042 u78 78),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2233 107),Z5701,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3331,(R Z7020 u116 116),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z424 65),Z4494,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R Z5304 u86 86),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R u104 Z2498 104),Z5858,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3550,Z7152,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z4768 u76 76) u86 86) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u107 Z1808 107),(R Z5406 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2731,Z6766,Z2731,Z2731⟩,⟨Z3775,Z7416,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4046 u76 76),(R (R Z7768 u28 28) u116 116),(R u65 Z29 65)⟩,⟨Z1038,(R (R Z4944 u78 78) u90 90),Z1038,Z1038⟩,⟨(R u104 Z2074 104),(R Z5565 u93 93),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u57 Z3031 57),Z6903,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4305 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1312 u28 28),(R (R Z5198 u86 86) u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2280,Z5762,Z2280,Z2280⟩,⟨Z3382,Z7055,Z3382,Z3382⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4580,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u65 Z1698 65),(R (R Z5328 u90 90) u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2556,Z6245,Z2556,Z2556⟩,⟨Z3609,(R Z7198 u44 44),Z3609,Z3609⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4797 u76 76) u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1859,(R Z5427 u93 93),Z1859,Z1859⟩,⟨Z2825,(R Z6789 u44 44),Z2825,Z2825⟩,⟨Z3824,(R Z7486 u116 116),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4108 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R Z4964 u78 78),Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z5653,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6933,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z4332,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1384,(R Z5221 u86 86),Z1384,Z1384⟩,⟨(R (R Z2344 u110 110) u125 125),Z5784,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3446,(R Z7078 u44 44),Z3446,Z3446⟩⟩,⟨⟨Z548,Z4648,Z548,Z548⟩,⟨Z1736,(R Z5362 u90 90),Z1736,Z1736⟩,⟨Z2619,Z6728,Z2619,Z2619⟩,⟨Z3663,(R Z7261 u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z851 65),(R Z4841 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1905,Z5459,Z1905,Z1905⟩,⟨Z2859,Z6822,Z2859,Z2859⟩,⟨Z3864,Z7577,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4224 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5010 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5682,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨Z3255,(R Z6972 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z363 71),(R Z4403 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5263 u86 86),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2437,Z5833,Z2437,Z2437⟩,⟨Z3501,Z7117,Z3501,Z3501⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4702,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1760,(R Z5381 u90 90),Z1760,Z1760⟩,⟨(R Z2663 u116 116),Z6747,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3735,(R Z7305 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R Z941 u20 20),(R Z4866 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u104 Z1963 104),Z5489,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2885,(R (R Z6846 u28 28) u116 116),Z2885,Z2885⟩,⟨Z3914,(R Z7639 u44 44),Z3914,Z3914⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4020 u76 76),(R Z7714 u44 44),(R u1 Z16 1)⟩,⟨(R u84 Z1010 84),(R Z4903 u76 76),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2058 104),(R Z5525 u93 93),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R u121 Z2962 121),Z6889,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),(R Z5046 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2237 107),Z5706,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3339,(R Z7033 u44 44),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),Z4508,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5312 u86 86),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨(R u57 Z2512 57),Z5864,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3568,(R Z7159 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4774 u76 76) u86 86),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,(R Z5410 u90 90),Z1822,Z1822⟩,⟨(R (R Z2743 u54 54) u61 61),Z6772,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3782,(R Z7444 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4059 u78 78) u90 90),(R Z7799 u44 44),(R u65 Z33 65)⟩,⟨Z1049,(R (R Z4948 u78 78) u90 90),Z1049,Z1049⟩,⟨(R u104 Z2078 104),(R Z5570 u93 93),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6910,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4310 u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R (R Z5203 u86 86) u90 90),Z1358,Z1358⟩,⟨Z2308,Z5769,Z2308,Z2308⟩,⟨Z3388,Z7059,Z3388,Z3388⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),Z4587,(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1712,(R (R Z5336 u90 90) u93 93),Z1712,Z1712⟩,⟨(R Z2581 u54 54),(R Z6645 u116 116),(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3620,(R Z7211 u44 44),Z3620,Z3620⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R Z4807 u76 76),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1873,Z5444,Z1873,Z1873⟩,⟨Z2830,Z6799,Z2830,Z2830⟩,⟨Z3830,(R Z7508 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4115 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R (R Z4976 u78 78) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5659,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6939,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z4344,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1390,(R (R Z5232 u86 86) u93 93),Z1390,Z1390⟩,⟨Z2401,Z5817,Z2401,Z2401⟩,⟨Z3455,Z7084,Z3455,Z3455⟩⟩,⟨⟨Z609,Z4666,Z609,Z609⟩,⟨Z1744,(R Z5368 u90 90),Z1744,Z1744⟩,⟨Z2634,Z6733,Z2634,Z2634⟩,⟨Z3671,(R Z7276 u116 116),Z3671,Z3671⟩⟩,⟨⟨Z859,(R Z4845 u76 76),Z859,Z859⟩,⟨Z1921,Z5467,Z1921,Z1921⟩,⟨Z2864,Z6828,Z2864,Z2864⟩,⟨Z3874,(R Z7590 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4246 u86 86),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u71 Z1175 71),(R Z5016 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z5686,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z6980 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4412 u93 93),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1578 u32 32),(R Z5269 u86 86),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨Z2441,Z5837,Z2441,Z2441⟩,⟨Z3517,(R Z7128 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z705,Z4724,Z705,Z705⟩,⟨Z1764,(R Z5394 u90 90),Z1764,Z1764⟩,⟨Z2668,Z6751,Z2668,Z2668⟩,⟨Z3741,(R Z7318 u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u84 Z945 84),(R Z4881 u76 76),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1992 7),Z5494,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z2904 u40 40) u54 54) u64 64),(R Z6859 u44 44),(R (R (R Z2904 u40 40) u54 54) u64 64),(R (R (R Z2904 u40 40) u54 54) u64 64)⟩,⟨(R (R Z3982 u76 76) u86 86),Z7652,(R (R Z3982 u76 76) u86 86),(R (R Z3982 u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4028 u76 76),(R (R Z7746 u28 28) u116 116),(R u65 Z20 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z4926 u78 78) u86 86),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z2064 104),(R Z5529 u93 93),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6893,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z267,(R Z4291 u90 90),Z267,Z267⟩,⟨(R u57 Z1253 57),(R Z5051 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u107 Z2241 107),Z5730,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3353,(R Z7043 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z447,Z4548,Z447,Z447⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5319 u90 90),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u121 Z2538 121),Z5869,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3574,(R Z7170 u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1845 104),(R Z5414 u90 90),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z2758,Z6780,Z2758,Z2758⟩,⟨Z3799,(R (R Z7451 u28 28) u116 116),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4068 u78 78) u93 93),(R Z7815 u116 116),(R u1 Z37 1)⟩,⟨(R (R Z1074 u86 86) u93 93),(R (R Z4952 u78 78) u93 93),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨(R u104 Z2082 104),(R Z5575 u93 93),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨(R u121 Z3057 121),Z6919,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4321,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1369,(R Z5210 u86 86),Z1369,Z1369⟩,⟨(R (R Z2318 u46 46) u61 61),Z5773,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3422,Z7068,Z3422,Z3422⟩⟩,⟨⟨(R Z517 u43 43),Z4627,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1720,(R Z5353 u90 90),Z1720,Z1720⟩,⟨Z2596,Z6716,Z2596,Z2596⟩,⟨Z3642,(R Z7234 u44 44),Z3642,Z3642⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4814 u76 76) u93 93),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,Z5449,Z1879,Z1879⟩,⟨Z2851,Z6805,Z2851,Z2851⟩,⟨Z3839,(R Z7518 u44 44),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4196 u86 86),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),(R Z4994 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5666,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3211,(R Z6955 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z335 7),Z4356,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5250 u86 86),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R Z2426 u43 43),Z5822,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3470,(R Z7097 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z638,Z4674,Z638,Z638⟩,⟨Z1752,(R Z5372 u90 90),Z1752,Z1752⟩,⟨Z2655,(R Z6738 u28 28),Z2655,Z2655⟩,⟨Z3679,Z7294,Z3679,Z3679⟩⟩,⟨⟨Z883,(R Z4849 u76 76),Z883,Z883⟩,⟨Z1931,Z5471,Z1931,Z1931⟩,⟨Z2869,Z6836,Z2869,Z2869⟩,⟨Z3878,(R (R Z7595 u28 28) u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4254 u90 90),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1205 u20 20),(R Z5030 u78 78),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u107 Z2220 107),Z5693,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3317,(R Z6990 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z387,(R Z4419 u93 93),Z387,Z387⟩,⟨(R u96 Z1586 96),(R Z5287 u86 86),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2451,Z5845,Z2451,Z2451⟩,⟨Z3527,(R (R Z7133 u28 28) u44 44),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4735 u76 76) u78 78) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1789 u43 43),(R Z5398 u90 90),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2674,Z6756,Z2674,Z2674⟩,⟨Z3756,Z7342,Z3756,Z3756⟩⟩,⟨⟨(R u84 Z952 84),(R Z4887 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1997 7),Z5498,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2935 57),(R Z6865 u44 44),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z3990 u76 76),Z7660,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4004 u76 76),(R Z7676 u116 116),(R u1 Z6 1)⟩,⟨(R u84 Z998 84),(R Z4895 u76 76),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2016 71),Z5504,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2946 57),(R (R Z6879 u44 44) u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4266 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u96 Z1217 96),(R Z5039 u78 78),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u107 Z2226 107),Z5698,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3323,Z7001,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z418 65),Z4486,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1605 u93 93),(R Z5301 u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u104 Z2485 104),Z5855,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3546,(R Z7141 u44 44),Z3546,Z3546⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4748 u76 76) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1797,(R Z5403 u90 90),Z1797,Z1797⟩,⟨(R Z2688 u20 20),(R Z6762 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3761,(R (R Z7393 u44 44) u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4042 u76 76),(R (R Z7755 u28 28) u44 44),(R u65 Z26 65)⟩,⟨Z1025,(R (R Z4936 u78 78) u86 86),Z1025,Z1025⟩,⟨(R u104 Z2071 104),(R Z5549 u93 93),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z3020 57),(R Z6899 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4298 u90 90),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R Z5193 u86 86) u90 90),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u107 Z2274 107),Z5748,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3373,(R Z7051 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z459,Z4568,Z459,Z459⟩,⟨(R u65 Z1692 65),(R Z5324 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2548 121),(R Z6061 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3594,Z7191,Z3594,Z3594⟩⟩,⟨⟨(R Z779 u32 32),(R (R Z4794 u76 76) u90 90),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1853,(R Z5421 u93 93),Z1853,Z1853⟩,⟨(R (R Z2769 u118 118) u125 125),Z6785,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3806,(R Z7472 u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4084 u78 78),(R (R Z7838 u44 44) u116 116),(R u1 Z44 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4961 u78 78),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u57 Z2102 57),(R Z5584 u93 93),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6926,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4329,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1378,(R Z5217 u86 86),Z1378,Z1378⟩,⟨Z2334,Z5780,Z2334,Z2334⟩,⟨Z3430,Z7073,Z3430,Z3430⟩⟩,⟨⟨(R u107 Z538 107),Z4643,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1730,(R Z5359 u90 90),Z1730,Z1730⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6724,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨Z3651,(R (R Z7255 u28 28) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4824 u76 76) u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1895,Z5454,Z1895,Z1895⟩,⟨Z2856,Z6815,Z2856,Z2856⟩,⟨Z3861,Z7569,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4210 u86 86),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),(R Z4999 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2166,Z5671,Z2166,Z2166⟩,⟨(R (R Z3235 u61 61) u64 64),Z6965,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4391 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1461,(R Z5256 u86 86),Z1461,Z1461⟩,⟨(R u107 Z2433 107),Z5829,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3491,(R Z7108 u28 28),Z3491,Z3491⟩⟩,⟨⟨Z654,Z4688,Z654,Z654⟩,⟨Z1757,(R Z5378 u90 90),Z1757,Z1757⟩,⟨(R Z2660 u116 116),(R Z6744 u44 44),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3713,Z7300,Z3713,Z3713⟩⟩,⟨⟨Z928,(R Z4862 u76 76),Z928,Z928⟩,⟨(R u104 Z1951 104),Z5486,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2876,(R Z6842 u28 28),Z2876,Z2876⟩,⟨Z3885,(R Z7616 u116 116),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4012 u76 76),Z7697,(R u1 Z13 1)⟩,⟨(R u84 Z1004 84),(R Z4900 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u71 Z2022 71),(R Z5521 u93 93),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2956 121),Z6886,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4275 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u96 Z1228 96),(R Z5043 u78 78),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u107 Z2234 107),Z5702,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3333,Z7021,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z427 65),Z4496,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1637 96),(R Z5305 u86 86),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2503 u110 110) u128 128),Z5860,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3563,(R Z7154 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4770 u76 76) u86 86) u93 93),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1814,(R Z5407 u90 90),Z1814,Z1814⟩,⟨Z2735,Z6767,Z2735,Z2735⟩,⟨Z3776,(R Z7419 u44 44),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4054 u78 78) u86 86),(R Z7774 u116 116),(R u65 Z30 65)⟩,⟨Z1041,(R (R Z4945 u78 78) u90 90),Z1041,Z1041⟩,⟨(R u104 Z2075 104),(R Z5566 u93 93),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u57 Z3033 57),Z6905,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4306 u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5200 u86 86) u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2282,Z5766,Z2282,Z2282⟩,⟨Z3384,Z7056,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4582,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R u65 Z1701 65),(R (R Z5333 u90 90) u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2560,Z6489,Z2560,Z2560⟩,⟨Z3610,(R Z7200 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R Z784 u32 32),(R (R Z4798 u76 76) u90 90),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u104 Z1862 104),(R Z5428 u93 93),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z2826,(R Z6791 u116 116),Z2826,Z2826⟩,⟨Z3825,(R Z7491 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4112 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),(R Z4965 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z5655,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3107,Z6934,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z328 71),Z4339,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1385,(R (R Z5223 u86 86) u93 93),Z1385,Z1385⟩,⟨(R (R Z2345 u110 110) u125 125),Z5786,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3447,Z7079,Z3447,Z3447⟩⟩,⟨⟨Z551,Z4650,Z551,Z551⟩,⟨Z1740,(R Z5365 u90 90),Z1740,Z1740⟩,⟨Z2620,Z6730,Z2620,Z2620⟩,⟨Z3665,Z7265,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z853 65),(R Z4842 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1911,Z5462,Z1911,Z1911⟩,⟨Z2860,Z6823,Z2860,Z2860⟩,⟨Z3866,(R Z7578 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4240 u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5013 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2185 u110 110) u122 122),Z5683,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3256,Z6975,Z3256,Z3256⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4404 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1553,(R Z5265 u86 86),Z1553,Z1553⟩,⟨(R u107 Z2438 107),Z5834,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3503,(R Z7118 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4704,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1761,(R Z5390 u90 90),Z1761,Z1761⟩,⟨(R Z2664 u116 116),Z6748,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3737,Z7308,Z3737,Z3737⟩⟩,⟨⟨(R Z942 u20 20),(R Z4867 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5491,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R (R (R Z2899 u40 40) u54 54) u64 64),(R Z6847 u28 28),(R (R (R Z2899 u40 40) u54 54) u64 64),(R (R (R Z2899 u40 40) u54 54) u64 64)⟩,⟨Z3947,(R Z7641 u116 116),Z3947,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4022 u76 76),(R Z7716 u116 116),(R u1 Z17 1)⟩,⟨(R u84 Z1013 84),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z2059 104),(R Z5526 u93 93),(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨(R u121 Z2963 121),Z6890,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z247,(R Z4284 u90 90),Z247,Z247⟩,⟨(R u57 Z1244 57),(R Z5048 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2238 107),Z5707,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3341,(R Z7036 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z436,Z4512,Z436,Z436⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z5313 u90 90) u93 93),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨(R u57 Z2518 57),Z5866,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3569,(R Z7161 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4782 u76 76) u86 86),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1828,(R Z5411 u90 90),Z1828,Z1828⟩,⟨(R (R Z2744 u54 54) u61 61),Z6773,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3783,(R Z7446 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4060 u78 78) u90 90),Z7800,(R u65 Z34 65)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z4949 u78 78) u90 90),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨(R u104 Z2079 104),(R Z5571 u93 93),(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨(R u121 Z3048 121),(R Z6915 u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4311 u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1359,(R (R Z5204 u86 86) u90 90),Z1359,Z1359⟩,⟨Z2310,Z5770,Z2310,Z2310⟩,⟨Z3390,Z7061,Z3390,Z3390⟩⟩,⟨⟨Z493,Z4622,Z493,Z493⟩,⟨Z1713,(R (R Z5337 u90 90) u93 93),Z1713,Z1713⟩,⟨(R Z2582 u54 54),Z6713,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3632,(R Z7217 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z811,(R Z4808 u76 76),Z811,Z811⟩,⟨Z1874,Z5446,Z1874,Z1874⟩,⟨Z2836,Z6800,Z2836,Z2836⟩,⟨Z3833,(R Z7510 u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4116 u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R (R Z4977 u78 78) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z5660,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6940,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z4346,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1391,(R (R Z5233 u86 86) u93 93),Z1391,Z1391⟩,⟨Z2403,Z5818,Z2403,Z2403⟩,⟨Z3456,(R Z7085 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z620,Z4667,Z620,Z620⟩,⟨Z1746,(R Z5369 u90 90),Z1746,Z1746⟩,⟨Z2635,Z6735,Z2635,Z2635⟩,⟨Z3674,(R (R Z7288 u44 44) u116 116),Z3674,Z3674⟩⟩,⟨⟨Z864,(R Z4846 u76 76),Z864,Z864⟩,⟨Z1922,Z5468,Z1922,Z1922⟩,⟨Z2865,Z6831,Z2865,Z2865⟩,⟨Z3875,(R Z7591 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z163,(R Z4247 u86 86),Z163,Z163⟩,⟨Z1182,(R Z5018 u78 78),Z1182,Z1182⟩,⟨(R u107 Z2216 107),Z5687,(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R (R Z3260 u125 125) u128 128),Z6981,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4414 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1579,(R Z5270 u86 86),Z1579,Z1579⟩,⟨Z2443,Z5838,Z2443,Z2443⟩,⟨Z3519,(R Z7129 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u7 Z707 7),Z4730,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,(R Z5395 u90 90),Z1771,Z1771⟩,⟨Z2669,Z6752,Z2669,Z2669⟩,⟨Z3752,(R Z7322 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R u84 Z947 84),(R Z4882 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1993 7),Z5495,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u104 Z2914 104),(R Z6861 u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩,⟨(R (R Z3984 u76 76) u86 86),Z7654,(R (R Z3984 u76 76) u86 86),(R (R Z3984 u76 76) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4030 u76 76),(R Z7748 u28 28),(R u65 Z21 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4927 u78 78) u86 86),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z2067 104),(R Z5530 u93 93),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6894,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z268,(R Z4292 u90 90),Z268,Z268⟩,⟨(R u57 Z1254 57),(R Z5052 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u107 Z2269 107),Z5735,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3355,Z7046,Z3355,Z3355⟩⟩,⟨⟨Z452,Z4558,Z452,Z452⟩,⟨(R u1 Z1663 1),(R Z5320 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z5871,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R Z7172 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z758,(R (R Z4787 u76 76) u90 90),Z758,Z758⟩,⟨Z1846,(R Z5415 u90 90),Z1846,Z1846⟩,⟨Z2761,Z6781,Z2761,Z2761⟩,⟨Z3800,(R Z7452 u28 28),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4074 u78 78),(R Z7817 u116 116),(R u1 Z38 1)⟩,⟨Z1077,(R Z4954 u78 78),Z1077,Z1077⟩,⟨Z2083,(R Z5576 u93 93),Z2083,Z2083⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6920,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4322,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1370,(R Z5211 u86 86),Z1370,Z1370⟩,⟨(R (R Z2319 u46 46) u61 61),Z5774,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3424,Z7069,Z3424,Z3424⟩⟩,⟨⟨(R Z518 u43 43),Z4628,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1723,(R Z5355 u90 90),Z1723,Z1723⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6717,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3644,(R Z7244 u44 44),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4819 u76 76) u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1885,Z5450,Z1885,Z1885⟩,⟨Z2852,(R Z6808 u28 28),Z2852,Z2852⟩,⟨Z3854,(R Z7520 u116 116),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4199 u86 86) u93 93),Z88,Z88⟩,⟨(R u7 Z1148 7),(R Z4995 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5667,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3231,(R Z6957 u116 116),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z336 7),Z4360,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u96 Z1427 96),(R Z5252 u86 86),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2427 u43 43),Z5825,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3471,Z7098,Z3471,Z3471⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4683,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1753,(R Z5374 u90 90),Z1753,Z1753⟩,⟨Z2656,Z6739,Z2656,Z2656⟩,⟨Z3707,Z7295,Z3707,Z3707⟩⟩,⟨⟨(R Z887 u20 20),(R Z4857 u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5481,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨Z2872,Z6838,Z2872,Z2872⟩,⟨Z3879,(R Z7596 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4255 u90 90),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1206 u32 32),(R Z5031 u78 78),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u107 Z2221 107),Z5694,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3318,(R Z6992 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),Z4473,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1588 96),(R Z5290 u86 86),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2454,Z5847,Z2454,Z2454⟩,⟨Z3530,(R Z7134 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4739 u76 76) u78 78),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u43 43),(R Z5399 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2677,Z6757,Z2677,Z2677⟩,⟨Z3757,(R Z7353 u28 28),Z3757,Z3757⟩⟩,⟨⟨Z958,(R Z4889 u76 76),Z958,Z958⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5499,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R u57 Z2939 57),Z6866,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3992 u76 76),Z7661,(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32120 ok32120)
