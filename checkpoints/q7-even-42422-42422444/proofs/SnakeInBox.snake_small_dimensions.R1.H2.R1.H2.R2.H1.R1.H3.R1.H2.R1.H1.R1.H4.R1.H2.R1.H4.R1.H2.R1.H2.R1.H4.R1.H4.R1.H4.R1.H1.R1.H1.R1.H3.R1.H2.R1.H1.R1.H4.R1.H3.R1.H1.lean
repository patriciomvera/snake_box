import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s39691 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 140753999085790) (lf 101165807435798) (lf 90117)) (node (lf 6375858207) (lf 1035930175722176523) (lf 6375858207) (lf 6375858207)) (node (lf 106115288703129) (lf 819749697698054188) (lf 106115288703129) (lf 106115288703129)) (node (lf 117112082825364) (lf 8265096220299510841420) (lf 117112082825364) (lf 117112082825364))) (node (node (lf 352267) (lf 3211559) (lf 828755800930730020) (lf 352267)) (node (lf 12148056227) (lf 1117012563415990362) (lf 12148056227) (lf 12148056227)) (node (lf 1581121) (lf 8265006135112823734324) (lf 1581121) (lf 1581121)) (node (lf 14832738461) (lf 1035951067114553440) (lf 14832738461) (lf 14832738461))) (node (node (lf 7674638256168252833928) (lf 3318163) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129205167055019) (lf 8265006119719660945432) (lf 129205167055019) (lf 129205167055019)) (node (lf 8486466157489704943750) (lf 8265096208204882935862) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 6493992579054663139336) (lf 1892455) (lf 1892455))) (node (node (lf 101165808427156) (lf 1116978478555529244) (lf 101165808427156) (lf 101165808427156)) (node (lf 11879686289) (lf 837755297430192156) (lf 11879686289) (lf 11879686289)) (node (lf 990904631520952460) (lf 1053947873035092032) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 131407411994831) (lf 792710503452557324) (lf 131407411994831) (lf 131407411994831)))) (node (node (node (lf 1335431) (lf 3293443) (lf 6272613645666841002010) (lf 1335431)) (node (lf 87045020344130017658339344) (lf 1116998268757737483) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105016045559979) (lf 981879282807144492) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510272597) (lf 9150593979034708475980) (lf 6510272597) (lf 6510272597))) (node (node (lf 918820095555379332) (lf 3391797) (lf 1044936280029069354) (lf 918820095555379332)) (node (lf 10847144912192639614982) (lf 6346382606463792283672) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 106115557105825) (lf 8265060178308352278580) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321423) (lf 828739306377019400) (lf 15101321423) (lf 15101321423))) (node (node (lf 29139004465157) (lf 3342703) (lf 29139004465157) (lf 29139004465157)) (node (lf 3020201997) (lf 8265060162915189489688) (lf 3020201997) (lf 3020201997)) (node (lf 57729259970569) (lf 8634085132875273601078) (lf 57729259970569) (lf 57729259970569)) (node (lf 127008828350631) (lf 7231916385199915925512) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 120407194820755) (lf 981879282806915083) (lf 120407194820755) (lf 120407194820755)) (node (lf 12550824099) (lf 1035913683047874588) (lf 12550824099) (lf 12550824099)) (node (lf 16040730831) (lf 9150539929242110165056) (lf 16040730831) (lf 16040730831)) (node (lf 811059) (lf 828755799320117260) (lf 811059) (lf 811059)))) (node (node (node (lf 4630814725) (lf 3244303) (lf 7453250302382673575962) (lf 4630814725)) (node (lf 123705863905425) (lf 112157702848523) (lf 123705863905425) (lf 123705863905425)) (node (lf 12953559221) (lf 8486457131592242069548) (lf 12953559221) (lf 12953559221)) (node (lf 8120967241) (lf 8634085149367948017748) (lf 8120967241) (lf 8120967241))) (node (node (lf 1187975) (lf 3350935) (lf 936857586492899398) (lf 1187975)) (node (lf 15637815463) (lf 9150359763266782461976) (lf 15637815463) (lf 15637815463)) (node (lf 14161584323) (lf 8634058110177997701172) (lf 14161584323) (lf 14161584323)) (node (lf 123710025113761) (lf 7674512142180183867400) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 117108525670533) (lf 94567060045835) (lf 117108525670533) (lf 117108525670533)) (node (lf 1433647) (lf 8265123213309972791320) (lf 1433647) (lf 1433647)) (node (lf 120410416439491) (lf 102262098165818) (lf 120410416439491) (lf 120410416439491)) (node (lf 1621357445551800392) (lf 7674728314962298044424) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1279039888305586188) (lf 963869285364187188) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 846777897163571348) (lf 9150539909450900865052) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 101553901350691461298454544) (lf 1116998268758130752) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986667575) (lf 7674737324360576057356) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 581639) (lf 3326235) (lf 8191264180520473935898) (lf 581639)) (node (lf 15235063971) (lf 981902375571374166) (lf 15235063971) (lf 15235063971)) (node (lf 106115691405495) (lf 1035922479812231212) (lf 106115691405495) (lf 106115691405495)) (node (lf 122610245001371) (lf 8634112172065223917654) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 2214731785) (lf 3342667) (lf 2214731785) (lf 2214731785)) (node (lf 1044936279761125512) (lf 7822239225953552613400) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 117111747289221) (lf 7822284278442500816950) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859779) (lf 6493947543058389352456) (lf 1859779) (lf 1859779))) (node (node (lf 1253401) (lf 1008889885857349643) (lf 1253401) (lf 1253401)) (node (lf 12819226795) (lf 7822194192156302082076) (lf 12819226795) (lf 12819226795)) (node (lf 44535388872717) (lf 9150548933142830039098) (lf 44535388872717) (lf 44535388872717)) (node (lf 129207784521898) (lf 6051198665889813790732) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 6936696433977169445004) (lf 963870381587218443) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 855785096552530086) (lf 1116978477548830748) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14295916739) (lf 1008923970718318664) (lf 14295916739) (lf 14295916739)) (node (lf 140754200477880) (lf 8560009907512451268628) (lf 140754200477880) (lf 140754200477880))))) (node (node (node (node (lf 155659) (lf 135255903944894) (lf 891802890870751254) (lf 155659)) (node (lf 12819095707) (lf 1116994970222805003) (lf 12819095707) (lf 12819095707)) (node (lf 136901614280857) (lf 8486340038001930223660) (lf 136901614280857) (lf 136901614280857)) (node (lf 6376054855) (lf 8265105227498765598796) (lf 6376054855) (lf 6376054855))) (node (node (lf 80999653353768227677749252) (lf 3326247) (lf 891813892295540772) (lf 80999653353768227677749252)) (node (lf 12148056197) (lf 123152819290123) (lf 12148056197) (lf 12148056197)) (node (lf 175926222913568) (lf 9150449850652492824628) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690034767) (lf 1117015860944175200) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064430763) (lf 9150449835259330035736) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 40136939708425) (lf 9150539923744552026166) (lf 40136939708425) (lf 40136939708425)) (node (lf 61029808136231) (lf 8560027915313891016712) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1269787) (lf 819749699241558060) (lf 1269787) (lf 1269787)) (node (lf 1466419) (lf 9150422815860589019164) (lf 1466419) (lf 1466419)) (node (lf 5436465223) (lf 7896125303430559924288) (lf 5436465223) (lf 5436465223)) (node (lf 16040911055) (lf 828747003226963980) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1597603) (lf 3383707) (lf 7453205266386399789082) (lf 1597603)) (node (lf 106113677910173) (lf 117656804573256) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015911276699) (lf 94565516771372) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510272585) (lf 1053954470507790412) (lf 6510272585) (lf 6510272585))) (node (node (lf 139275) (lf 3359031) (lf 8560199070791429079082) (lf 139275)) (node (lf 12282290339) (lf 8264843990133075312664) (lf 12282290339) (lf 12282290339)) (node (lf 7121298999747529801888) (lf 7896161325630509187124) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 14967038159) (lf 7674476113383164837896) (lf 14967038159) (lf 14967038159))) (node (node (lf 86321931657363) (lf 3473779) (lf 86321931657363) (lf 86321931657363)) (node (lf 103915460059301) (lf 7896161310237346398232) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047028745) (lf 1053942375879884854) (lf 7047028745) (lf 7047028745)) (node (lf 135805189808295) (lf 8560081958509419560968) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 981871590655615122) (lf 1053936877918584843) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 169328347856932) (lf 7896125283639350624284) (lf 169328347856932) (lf 169328347856932)) (node (lf 14966972615) (lf 9150548936441364922432) (lf 14966972615) (lf 14966972615)) (node (lf 2023635) (lf 7305703363693911605260) (lf 2023635) (lf 2023635)))) (node (node (node (lf 13221568645) (lf 3178773) (lf 8781415875692177211418) (lf 13221568645)) (node (lf 8264866511433774596240) (lf 963886874261880843) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 12685058205) (lf 8043744281021662281772) (lf 12685058205) (lf 12685058205)) (node (lf 12691792315561036808216) (lf 9150621005030519259220) (lf 12691792315561036808216) (lf 12691792315561036808216))) (node (node (lf 1302663) (lf 3506497) (lf 7305793463174249873470) (lf 1302663)) (node (lf 12416589989) (lf 7527082313574408159256) (lf 12416589989) (lf 12416589989)) (node (lf 15235342531) (lf 8634085131775761973300) (lf 15235342531) (lf 15235342531)) (node (lf 1153045214564942032) (lf 720650709317632008) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7822122132367603810436) (lf 702645113813434392) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449485359) (lf 8486511163792654336024) (lf 7449485359) (lf 7449485359)) (node (lf 981897982156300482) (lf 8265060181606887161914) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1925227) (lf 7674737322161552801800) (lf 1925227) (lf 1925227))) (node (node (lf 121506840682651) (lf 1053941277911760948) (lf 121506840682651) (lf 121506840682651)) (node (lf 1499191) (lf 9150548916650155622428) (lf 1499191) (lf 1499191)) (node (lf 1008921229322190992) (lf 1008918473160097864) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16712130743) (lf 891794094777614356) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1122313) (lf 3490077) (lf 7305703374689027883040) (lf 1122313)) (node (lf 12013887651) (lf 1035945568885194763) (lf 12013887651) (lf 12013887651)) (node (lf 106115691372703) (lf 1116987273641852972) (lf 106115691372703) (lf 106115691372703)) (node (lf 999920078253801626) (lf 9150639020528540401750) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 5436088337) (lf 3391829) (lf 5436088337) (lf 5436088337)) (node (lf 58827831877675) (lf 837753098406936600) (lf 58827831877675) (lf 58827831877675)) (node (lf 56630687899719) (lf 954863182198407222) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007331) (lf 7453178234893030866952) (lf 15504007331) (lf 15504007331))) (node (node (lf 18143619768329) (lf 1116976279532273688) (lf 18143619768329) (lf 18143619768329)) (node (lf 16040583343) (lf 810733699665920028) (lf 16040583343) (lf 16040583343)) (node (lf 121510062301387) (lf 8634085135074296856634) (lf 121510062301387) (lf 121510062301387)) (node (lf 876589) (lf 828743704692031500) (lf 876589) (lf 876589))) (node (node (lf 8117414155484147122316) (lf 1053942375476805643) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1107989974287311014) (lf 8043591158634331406380) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14430134419) (lf 1117010363385823304) (lf 14430134419) (lf 14430134419)) (node (lf 1810621) (lf 936849887495585812) (lf 1810621) (lf 1810621))))) (node (node (node (node (lf 548883) (lf 17249018081) (lf 891809487940616214) (lf 548883)) (node (lf 1318945) (lf 954868679756480523) (lf 1318945) (lf 1318945)) (node (lf 16711622809) (lf 7822284272944942678060) (lf 16711622809) (lf 16711622809)) (node (lf 122609976631495) (lf 9150548943038434689100) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 95118293082253) (lf 3309867) (lf 7305703377987562766374) (lf 95118293082253)) (node (lf 12148121765) (lf 126452897808486) (lf 12148121765) (lf 12148121765)) (node (lf 106115691389105) (lf 981883680853655604) (lf 106115691389105) (lf 106115691389105)) (node (lf 12913153249393488019486) (lf 1117021358502314090) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 12013756563) (lf 3228009) (lf 12013756563) (lf 12013756563)) (node (lf 26941055131685) (lf 981868287690866712) (lf 26941055131685) (lf 26941055131685)) (node (lf 7047028807) (lf 8634040096878999814198) (lf 7047028807) (lf 7047028807)) (node (lf 128108608643271) (lf 7231871349203642138632) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 85232590831888008332066826) (lf 94567060275244) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3959873587) (lf 8265006121918684200988) (lf 3959873587) (lf 3959873587)) (node (lf 6375989323) (lf 918839884616663104) (lf 6375989323) (lf 6375989323)) (node (lf 62129856913457) (lf 8781343810401557757964) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1409359877) (lf 3260681) (lf 6272640667264605274138) (lf 1409359877)) (node (lf 123708011454623) (lf 128651921014856) (lf 123708011454623) (lf 123708011454623)) (node (lf 855787295844221082) (lf 8043699245025388494892) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5839069209) (lf 8486466160781729382484) (lf 5839069209) (lf 5839069209))) (node (node (lf 253963) (lf 3359035) (lf 7305793455477668479024) (lf 253963)) (node (lf 15503646887) (lf 9150287705672744402968) (lf 15503646887) (lf 15503646887)) (node (lf 9445602264933327044768) (lf 8634031088580233429044) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6510338129) (lf 5903624711100845686792) (lf 6510338129) (lf 6510338129))) (node (node (lf 117108525670547) (lf 3424633) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318390243469) (lf 8634031073187070640152) (lf 97318390243469) (lf 97318390243469)) (node (lf 99740291233317385855918090) (lf 7822284280641524072506) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076843046387410583718) (lf 999900281473581064) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1286173) (lf 1116987273641295883) (lf 1286173) (lf 1286173)) (node (lf 103916265447603) (lf 918820093407363100) (lf 103916265447603) (lf 103916265447603)) (node (lf 1712209) (lf 9150566950839874437184) (lf 1712209) (lf 1712209)) (node (lf 1728691) (lf 891813890684928012) (lf 1728691) (lf 1728691)))) (node (node (node (lf 11074183301) (lf 3211543) (lf 855785094605422618) (lf 11074183301)) (node (lf 8265006124671490523280) (lf 1008922873824018516) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 35738356244535) (lf 8265123224305089069100) (lf 35738356244535) (lf 35738356244535)) (node (lf 1558297154224275482) (lf 8486484176279750525014) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 1695903) (lf 3162439) (lf 8191246189211708604484) (lf 1695903)) (node (lf 15637880997) (lf 8264952076524132401176) (lf 15637880997) (lf 15637880997)) (node (lf 1613893) (lf 9150620987438333214772) (lf 1613893) (lf 1613893)) (node (lf 1153045214564843680) (lf 882780298318888968) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 7822230220957885309060) (lf 810731499300257803) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4228243495) (lf 1035911484695953432) (lf 4228243495) (lf 4228243495)) (node (lf 1053962173398212802) (lf 8043735281518988918842) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 13355938164155175485482) (lf 7674755336560062316552) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 121506572230797) (lf 1116991671687872523) (lf 121506572230797) (lf 121506572230797)) (node (lf 11437512784544503578662) (lf 8486511165991677591580) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123159329734800) (lf 963886874261880904) (lf 123159329734800) (lf 123159329734800)) (node (lf 16577781975) (lf 7010456383720266088468) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9740205138888510980100) (lf 3244321) (lf 936849888300892192) (lf 9740205138888510980100)) (node (lf 10773132750418740527108) (lf 1117010364392734806) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 105015911309487) (lf 837768491569725492) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853205) (lf 1008926170815397978) (lf 14832853205) (lf 14832853205))) (node (node (lf 11879456909) (lf 3293529) (lf 11879456909) (lf 11879456909)) (node (lf 90068884532267569981440010) (lf 8264979098121896673304) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 98531217821735768226848774) (lf 1035927976699035702) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638225061) (lf 6493974564656153624584) (lf 15638225061) (lf 15638225061))) (node (node (lf 2214797333) (lf 837755296490422283) (lf 2214797333) (lf 2214797333)) (node (lf 11215908654132681342992) (lf 8486313007608072929308) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 121509793849485) (lf 1053944574903140410) (lf 121509793849485) (lf 121509793849485)) (node (lf 1957999) (lf 7453151215494289850380) (lf 1957999) (lf 1957999))) (node (node (lf 2214846487) (lf 864793387331960843) (lf 2214846487) (lf 2214846487)) (node (lf 101717107974297) (lf 810742498443296812) (lf 101717107974297) (lf 101717107974297)) (node (lf 1744981) (lf 123152819290184) (lf 1744981) (lf 1744981)) (node (lf 17249001663) (lf 8560181044298291658772) (lf 17249001663) (lf 17249001663))))) (node (node (node (node (lf 1204357) (lf 3187075) (lf 909835981346619414) (lf 1204357)) (node (lf 35736342732817) (lf 1035933474257109003) (lf 35736342732817) (lf 35736342732817)) (node (lf 1414164371814629418) (lf 9150449846254446313516) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 135254830145746) (lf 981896876469731404) (lf 135254830145746) (lf 135254830145746))) (node (node (lf 112710479093893) (lf 3260721) (lf 8560181054193896308774) (lf 112710479093893)) (node (lf 56628540137507) (lf 128650377510923) (lf 56628540137507) (lf 56628540137507)) (node (lf 141300197744817) (lf 98963563282484) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321435) (lf 5903588682303826657288) (lf 15101321435) (lf 15101321435))) (node (node (lf 29139004465171) (lf 3162479) (lf 29139004465171) (lf 29139004465171)) (node (lf 3020251173) (lf 1116976278525247512) (lf 3020251173) (lf 3020251173)) (node (lf 57729796874309) (lf 8634058111277509328950) (lf 57729796874309) (lf 57729796874309)) (node (lf 135805324288199) (lf 6494019600652427411464) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 102814874558611) (lf 954857688062918700) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170899) (lf 9150449837458353291292) (lf 12148170899) (lf 12148170899)) (node (lf 7449862223) (lf 8265096213702441074752) (lf 7449862223) (lf 7449862223)) (node (lf 7583965233) (lf 828752500785184780) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 2483134469) (lf 3195149) (lf 828755800259641370) (lf 2483134469)) (node (lf 106113677893777) (lf 981896874993221643) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953559227) (lf 9150503889449974857772) (lf 12953559227) (lf 12953559227)) (node (lf 6510256153) (lf 8265123246295321624660) (lf 6510256153) (lf 6510256153))) (node (node (lf 385055) (lf 3522875) (lf 909831590682116158) (lf 385055)) (node (lf 11208532105) (lf 7822194189957278826520) (lf 11208532105) (lf 11208532105)) (node (lf 5033730115) (lf 8634040095779488186420) (lf 5033730115) (lf 5033730115)) (node (lf 1585320401457250336) (lf 828743704423596040) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 99516071190661) (lf 3187075) (lf 99516071190661) (lf 99516071190661)) (node (lf 792728653582860428) (lf 8486466127796380549144) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 129206509478091) (lf 963872580610621498) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642343) (lf 7305766411889671651336) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 18143888187405) (lf 864790088797028363) (lf 18143888187405) (lf 18143888187405)) (node (lf 99517816152213) (lf 8265096193911231774748) (lf 99517816152213) (lf 99517816152213)) (node (lf 62128917192781) (lf 9150593972437638709312) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 1071957875780075532) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1105927) (lf 3326231) (lf 8191210137324945391642) (lf 1105927)) (node (lf 2886000675) (lf 116557293158484) (lf 2886000675) (lf 2886000675)) (node (lf 96111964126363120197550110) (lf 8634085127377715462188) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610379350171) (lf 8486511197877514797142) (lf 122610379350171) (lf 122610379350171))) (node (node (lf 1140957193) (lf 3293511) (lf 8560226107782356140102) (lf 1140957193)) (node (lf 15637815433) (lf 9150395792063801491480) (lf 15637815433) (lf 15637815433)) (node (lf 117111747289283) (lf 837769591081353270) (lf 117111747289283) (lf 117111747289283)) (node (lf 6913024067) (lf 999873890375352328) (lf 6913024067) (lf 6913024067))) (node (node (lf 84023517438318590189256710) (lf 954846689523597323) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11879702695) (lf 1116976278525575192) (lf 11879702695) (lf 11879702695)) (node (lf 44535388921869) (lf 9150539925943575281722) (lf 44535388921869) (lf 44535388921869)) (node (lf 129207851638955) (lf 8560289124092278980616) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 103914654638221) (lf 100060390408203) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015777091751) (lf 1035913683719208988) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107619411) (lf 1053958868151468104) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161192) (lf 828750302298767380) (lf 206716307161192) (lf 206716307161192)))) (node (node (node (lf 10268844169) (lf 3195173) (lf 7453376406470775062560) (lf 10268844169)) (node (lf 1315079681447600132) (lf 1035947767908483083) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12819325087) (lf 9150422829054728552500) (lf 12819325087) (lf 12819325087)) (node (lf 15101305037) (lf 9150621008329054142554) (lf 15101305037) (lf 15101305037))) (node (node (lf 14026940553) (lf 3490139) (lf 14026940553) (lf 14026940553)) (node (lf 102815948431523) (lf 864774696171208728) (lf 102815948431523) (lf 102815948431523)) (node (lf 963883583311200390) (lf 8633995060882726027318) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15571108004) (lf 7674566185375712411656) (lf 15571108004) (lf 15571108004))) (node (node (lf 101715631349909) (lf 963856091224653852) (lf 101715631349909) (lf 101715631349909)) (node (lf 11879702701) (lf 819740898920677404) (lf 11879702701) (lf 11879702701)) (node (lf 121509793800333) (lf 954868679756546112) (lf 121509793800333) (lf 121509793800333)) (node (lf 110620845065368920025317422) (lf 8781316788803793485836) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 4228112411) (lf 954865381221548043) (lf 4228112411) (lf 4228112411)) (node (lf 12416639129) (lf 7527091331768779194412) (lf 12416639129) (lf 12416639129)) (node (lf 117112149942421) (lf 128650377510984) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577847519) (lf 855768595756695574) (lf 16577847519) (lf 16577847519)))))) (node (node (node (node (node (lf 155653) (lf 140753999085758) (lf 891800691847462934) (lf 155653)) (node (lf 10805829787) (lf 1053944574500093963) (lf 10805829787) (lf 10805829787)) (node (lf 136902151184565) (lf 9150404810258172526636) (lf 136902151184565) (lf 136902151184565)) (node (lf 990909030104334484) (lf 8634031101774372962380) (lf 990909030104334484) (lf 990909030104334484))) (node (node (lf 614411) (lf 3227943) (lf 7305676355290286866468) (lf 614411)) (node (lf 12148121765) (lf 1117012562409111563) (lf 12148121765) (lf 12148121765)) (node (lf 35738356162593) (lf 8486367063997741006900) (lf 35738356162593) (lf 35738356162593)) (node (lf 8265136760400524181660) (lf 9150621011627589025888) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1204243) (lf 3342687) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 8486367048604578218008) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535120453701) (lf 8486457137089800208438) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029942616135) (lf 7231862342004387381256) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 101165338624136) (lf 1116978477548142603) (lf 101165338624136) (lf 101165338624136)) (node (lf 106114751766673) (lf 8043618171436002656284) (lf 106114751766673) (lf 106114751766673)) (node (lf 990906280989720716) (lf 105560633049152) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 131407411994799) (lf 891789696731103244) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 1597575) (lf 3318163) (lf 828750302701420570) (lf 1597575)) (node (lf 87046200935750735069642768) (lf 112159246352456) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105016045559963) (lf 1008900880974020652) (lf 105016045559963) (lf 105016045559963)) (node (lf 5839167561) (lf 8634112166567665778764) (lf 5839167561) (lf 5839167561))) (node (node (lf 918828891648401540) (lf 3424565) (lf 7305793452179133595690) (lf 918828891648401540)) (node (lf 10847144912193109417990) (lf 702645109585575960) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 106115288670369) (lf 8633995059783214399540) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321375) (lf 7231754255613330292744) (lf 15101321375) (lf 15101321375))) (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390292645) (lf 8633995044390051610648) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047094345) (lf 9150593966940080570422) (lf 7047094345) (lf 7047094345)) (node (lf 135805726941383) (lf 7305703361494888349704) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 120409073901723) (lf 1008900880973791243) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824083) (lf 85769423749148) (lf 12550824083) (lf 12550824083)) (node (lf 13893198023) (lf 8043744292016778559552) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 7305676342096147333132) (lf 679987) (lf 679987)))) (node (node (node (lf 9463472261) (lf 3260687) (lf 7674611231267590848538) (lf 9463472261)) (node (lf 123708011454617) (lf 1117004866834595916) (lf 123708011454617) (lf 123708011454617)) (node (lf 12953559213) (lf 8634031084182186917932) (lf 12953559213) (lf 12953559213)) (node (lf 6510157849) (lf 1008922872280514644) (lf 6510157849) (lf 6510157849))) (node (node (lf 1302673) (lf 3375425) (lf 999907981276201030) (lf 1302673)) (node (lf 12416508041) (lf 6862999526919656341528) (lf 12416508041) (lf 12416508041)) (node (lf 15235326147) (lf 981883682330198068) (lf 15235326147) (lf 15235326147)) (node (lf 141302345490593) (lf 8191020976244990836744) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 117110136348821) (lf 112159246352395) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719403) (lf 8634058094784834912280) (lf 3288719403) (lf 3288719403)) (node (lf 129206509461699) (lf 1116994970222919738) (lf 129206509461699) (lf 129206509461699)) (node (lf 16712016103) (lf 8191237149027105013768) (lf 16712016103) (lf 16712016103))) (node (node (lf 88521223397525) (lf 963869282075574283) (lf 88521223397525) (lf 88521223397525)) (node (lf 828761849185206420) (lf 8486466129995403804700) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 123709085573325) (lf 954875276826345544) (lf 123709085573325) (lf 123709085573325)) (node (lf 2040055) (lf 8191246158425383026700) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1122439) (lf 3375389) (lf 7305649331493499338784) (lf 1122439)) (node (lf 11476983971) (lf 1008923973335646294) (lf 11476983971) (lf 11476983971)) (node (lf 106115691405471) (lf 9150620983040286703660) (lf 106115691405471) (lf 106115691405471)) (node (lf 120410684874907) (lf 1035945569556414550) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 3288473609) (lf 3178833) (lf 3288473609) (lf 3288473609)) (node (lf 1044936280432230536) (lf 8633895965198249279512) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 13758931077) (lf 8265006136212335362102) (lf 13758931077) (lf 13758931077)) (node (lf 1859747) (lf 828747002958528520) (lf 1859747) (lf 1859747))) (node (node (lf 18143619768341) (lf 1035911484024225803) (lf 18143619768341) (lf 18143619768341)) (node (lf 16040452267) (lf 8486276978811053899804) (lf 16040452267) (lf 16040452267)) (node (lf 5436448781) (lf 981886980865081402) (lf 5436448781) (lf 5436448781)) (node (lf 1071985919098699946) (lf 6124985642184786214924) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 8117288054694580748428) (lf 981884780365135883) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 9076653869361651925158) (lf 810742495758942252) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14295916691) (lf 1035945568885194824) (lf 14295916691) (lf 14295916691)) (node (lf 140754200363192) (lf 7305658332095684329492) (lf 140754200363192) (lf 140754200363192))))) (node (node (node (node (lf 286731) (lf 2105593) (lf 891803990382395414) (lf 286731)) (node (lf 14966579355) (lf 105562176553024) (lf 14966579355) (lf 14966579355)) (node (lf 12953526425) (lf 8633913990591875072044) (lf 12953526425) (lf 12953526425)) (node (lf 6376054807) (lf 8486466156383682871372) (lf 6376054807) (lf 6376054807))) (node (node (lf 81000833945388945089052676) (lf 3162411) (lf 7305766427282834440228) (lf 81000833945388945089052676)) (node (lf 1482917) (lf 1117015861950873696) (lf 1482917) (lf 1482917)) (node (lf 106115691421881) (lf 918833285130944564) (lf 106115691421881) (lf 106115691421881)) (node (lf 52232909938767) (lf 1053968764158951526) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 10403094675) (lf 3539297) (lf 10403094675) (lf 10403094675)) (node (lf 1053944578930204834) (lf 918817891968155672) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5436416071) (lf 8043744286519220420662) (lf 5436416071) (lf 5436416071)) (node (lf 108203214782563847118798918) (lf 6272640657369000624136) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 50031738724379) (lf 819749693805658123) (lf 50031738724379) (lf 50031738724379)) (node (lf 3691421747) (lf 864776895194464284) (lf 3691421747) (lf 3691421747)) (node (lf 6376005711) (lf 8043699256020504772672) (lf 6376005711) (lf 6376005711)) (node (lf 16040911023) (lf 7010456379322219577356) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 873787397950718084) (lf 3178761) (lf 6493992588950267789338) (lf 873787397950718084)) (node (lf 123705863954589) (lf 119855827861576) (lf 123705863954589) (lf 123705863954589)) (node (lf 105015911211163) (lf 1116987273641525292) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120967255) (lf 9150639015030982262860) (lf 8120967255) (lf 8120967255))) (node (node (lf 253969) (lf 3408183) (lf 891813893100847152) (lf 253969)) (node (lf 15503515811) (lf 8486204919017992585240) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545776) (lf 8043735278220454035508) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14967038111) (lf 8559919828922833928200) (lf 14967038111) (lf 14967038111))) (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (node (lf 95119232770189) (lf 8043735262827291246616) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 9150639002936354357302) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394310) (lf 882806691161735176) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 981886983952629915) (lf 94567060602924) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 169328347856916) (lf 8265060165114212745244) (lf 169328347856916) (lf 169328347856916)) (node (lf 16040714439) (lf 8265123235300205346880) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 7674638245168773726220) (lf 2023603) (lf 2023603)))) (node (node (node (lf 10000375941) (lf 3195157) (lf 828759098794573850) (lf 10000375941)) (node (lf 8265006124671624773784) (lf 981901276059746388) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 12684992669) (lf 8486466138791496826924) (lf 12684992669) (lf 12684992669)) (node (lf 1794139) (lf 1053958868554301524) (lf 1794139) (lf 1794139))) (node (node (lf 1433735) (lf 3522881) (lf 7674737351848366751806) (lf 1433735)) (node (lf 11879620745) (lf 7822230218754297856024) (lf 11879620745) (lf 11879620745)) (node (lf 14161633475) (lf 1008905280094470196) (lf 14161633475) (lf 14161633475)) (node (lf 1013431976714698912) (lf 738665108095549448) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7822230220957885309074) (lf 774702707851493400) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3154468903) (lf 8634085116382599184408) (lf 3154468903) (lf 3154468903)) (node (lf 1053955576194228418) (lf 8633995063081749282874) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 7181459499) (lf 8191246156226359771144) (lf 7181459499) (lf 7181459499))) (node (node (lf 86322065875085) (lf 98963563118599) (lf 86322065875085) (lf 86322065875085)) (node (lf 30239992635415) (lf 8265123215508996046876) (lf 30239992635415) (lf 30239992635415)) (node (lf 114912791199888) (lf 1053954470104891464) (lf 114912791199888) (lf 114912791199888)) (node (lf 2023655) (lf 5903651739295679725588) (lf 2023655) (lf 2023655)))) (node (node (node (lf 40133852209157) (lf 3522845) (lf 855785095008075808) (lf 40133852209157)) (node (lf 15235113123) (lf 1053959969609433174) (lf 15235113123) (lf 15235113123)) (node (lf 12953575607) (lf 7084369478396991160372) (lf 12953575607) (lf 12953575607)) (node (lf 990912328639266970) (lf 1117010363386036310) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 5436219409) (lf 3424597) (lf 5436219409) (lf 5436219409)) (node (lf 58827831894059) (lf 7527109335172172431384) (lf 58827831894059) (lf 58827831894059)) (node (lf 98530627489893313900199942) (lf 963870381587365942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442819) (lf 7674539163777948139528) (lf 15772442819) (lf 15772442819))) (node (node (lf 2214797335) (lf 1116976278524854283) (lf 2214797335) (lf 2214797335)) (node (lf 1450033) (lf 7822230220953321111580) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 1008908578629353530) (lf 114912724082829) (lf 114912724082829)) (node (lf 925773) (lf 7010429357724455305228) (lf 925773) (lf 925773))) (node (node (lf 8117414157133615890572) (lf 100064618741814) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1107989974220161190) (lf 8264952087519248678956) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14698569923) (lf 1008926169741606984) (lf 14698569923) (lf 14698569923)) (node (lf 17181671612) (lf 7305793440084505690132) (lf 17181671612) (lf 17181671612))))) (node (node (node (node (lf 548899) (lf 17249018049) (lf 108863999754262) (lf 548899)) (node (lf 35736342749213) (lf 963875882433953856) (lf 35736342749213) (lf 35736342749213)) (node (lf 9150449853405433594008) (lf 8043645201829859950636) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 135804653068487) (lf 8265123241897275113548) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 112710479126669) (lf 3178801) (lf 891813892429758502) (lf 112710479126669)) (node (lf 11611185285) (lf 126451354222603) (lf 11611185285) (lf 11611185285)) (node (lf 106115691389089) (lf 1008905279020531764) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913148743045081579550) (lf 5460866824533992112136) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 14161240211) (lf 3309929) (lf 14161240211) (lf 14161240211)) (node (lf 26941055131661) (lf 1008889885857742872) (lf 26941055131661) (lf 26941055131661)) (node (lf 4899528713) (lf 963870383332311094) (lf 4899528713) (lf 4899528713)) (node (lf 135805726957799) (lf 7305658325498614562824) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 85232590957989897410068490) (lf 94562832187403) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12282405043) (lf 8486367050803601473564) (lf 12282405043) (lf 12282405043)) (node (lf 7449731147) (lf 9150503900445091135552) (lf 7449731147) (lf 7449731147)) (node (lf 62129856716849) (lf 828750301761896460) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 2483101701) (lf 3293449) (lf 7305658335394219212826) (lf 2483101701)) (node (lf 88521223381137) (lf 9060614216) (lf 88521223381137) (lf 88521223381137)) (node (lf 855787295844155546) (lf 8265060173910305767468) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120885273) (lf 8634040113371674230868) (lf 8120885273) (lf 8120885273))) (node (node (lf 385035) (lf 3391803) (lf 7674737344151785357360) (lf 385035)) (node (lf 8486322024707295297670) (lf 6641602569237720039448) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9445602263833815416992) (lf 954862084565925940) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6510338081) (lf 6051198663690790535176) (lf 6510338081) (lf 6510338081))) (node (node (lf 117110136283283) (lf 3449251) (lf 117110136283283) (lf 117110136283283)) (node (lf 103915728511117) (lf 954846691403137048) (lf 103915728511117) (lf 103915728511117)) (node (lf 99740291233317385788735498) (lf 8265006138411358617658) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9076870068535266164902) (lf 1044936277747367944) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 18143888236565) (lf 819754091852234763) (lf 18143888236565) (lf 18143888236565)) (node (lf 101716973740181) (lf 9150503880653881835548) (lf 101716973740181) (lf 101716973740181)) (node (lf 53331750412361) (lf 8486511185782886891584) (lf 53331750412361) (lf 53331750412361)) (node (lf 135255098540210) (lf 909828289194442764) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 13221666949) (lf 3227927) (lf 891813891624452122) (lf 13221666949)) (node (lf 1335331) (lf 1008922871206674443) (lf 1335331) (lf 1335331)) (node (lf 35738356244527) (lf 8634058105779951190060) (lf 35738356244527) (lf 35738356244527)) (node (lf 1558297154224209946) (lf 8634058128869695373398) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 1695919) (lf 3211591) (lf 8560181070686570725444) (lf 1695919)) (node (lf 15637717129) (lf 8486313005409049673752) (lf 15637717129) (lf 15637717129)) (node (lf 46734143692867) (lf 1053941276368257076) (lf 46734143692867) (lf 46734143692867)) (node (lf 1153045214430625952) (lf 891787497707847688) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 30238650343447) (lf 83571943997464) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449468967) (lf 9150620972045170425880) (lf 7449468967) (lf 7449468967)) (node (lf 1679437) (lf 8265096210403906191418) (lf 1679437) (lf 1679437)) (node (lf 131407411962059) (lf 8560199052099731406856) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 88521223348365) (lf 837769590141796363) (lf 88521223348365) (lf 88521223348365)) (node (lf 11437512784544503578646) (lf 8634085118581622439964) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728595) (lf 981901273039798344) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 7305604288900155785236) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9740205143286557491204) (lf 3277089) (lf 7305766425083811184672) (lf 9740205143286557491204)) (node (lf 1315079681447600162) (lf 1117010363385823243) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 105015911309471) (lf 8264979113515059462196) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853197) (lf 9150593986731289870426) (lf 14832853197) (lf 14832853197))) (node (node (lf 14026940557) (lf 3359067) (lf 14026940557) (lf 14026940557)) (node (lf 96218878664867) (lf 8633913979596758794264) (lf 96218878664867) (lf 96218878664867)) (node (lf 98531217821735768159698950) (lf 1053942375476953142) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15235326117) (lf 828750301493461000) (lf 15235326117) (lf 15235326117))) (node (node (lf 1677893641) (lf 864776894657298443) (lf 1677893641) (lf 1677893641)) (node (lf 11216124826914795126800) (lf 8633886960198017777692) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510062301381) (lf 9150639005135377612858) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129856929895) (lf 7674512144379207122956) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 4228128799) (lf 102259413696523) (lf 4228128799) (lf 4228128799)) (node (lf 12953526455) (lf 9150395803058917769260) (lf 12953526455) (lf 12953526455)) (node (lf 5704933397) (lf 1117015860944044104) (lf 5704933397) (lf 5704933397)) (node (lf 17248936159) (lf 7674755343157132083220) (lf 17248936159) (lf 17248936159))))) (node (node (node (node (lf 1335429) (lf 3195139) (lf 936857579513495574) (lf 1335429)) (node (lf 53330676293661) (lf 1053947873035026443) (lf 53330676293661) (lf 53330676293661)) (node (lf 1414164371814629402) (lf 918828887084433452) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 135254360342726) (lf 9150566957436944203852) (lf 135254360342726) (lf 135254360342726))) (node (node (lf 112711552835717) (lf 3309873) (lf 828759099868315690) (lf 112711552835717)) (node (lf 56628540203047) (lf 1117021358502264843) (lf 56628540203047) (lf 56628540203047)) (node (lf 141300197744801) (lf 1116991671688036404) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025195679) (lf 6051162634893771505672) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 29139004497941) (lf 3244399) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941055082509) (lf 7822338305145354944536) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535120437257) (lf 981884781841825846) (lf 44535120437257) (lf 44535120437257)) (node (lf 128108608413863) (lf 7305676339897124077576) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 120407060603027) (lf 954857684640038923) (lf 120407060603027) (lf 120407060603027)) (node (lf 12550856883) (lf 954848888547246108) (lf 12550856883) (lf 12550856883)) (node (lf 14027448523) (lf 8486457142587358347328) (lf 14027448523) (lf 14027448523)) (node (lf 62129454063665) (lf 6272640659568023879692) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 4630618117) (lf 3244301) (lf 7010528444612839030810) (lf 4630618117)) (node (lf 123705863938193) (lf 1035940071326973963) (lf 123705863938193) (lf 123705863938193)) (node (lf 12685107381) (lf 7896161321232462676012) (lf 12685107381) (lf 12685107381)) (node (lf 8120868937) (lf 981901274516242516) (lf 8120868937) (lf 8120868937))) (node (node (lf 647199) (lf 3162431) (lf 891820490707484740) (lf 647199)) (node (lf 15637733541) (lf 7895981166252251250712) (lf 15637733541) (lf 15637733541)) (node (lf 5033746499) (lf 963869283820683316) (lf 5033746499) (lf 5033746499)) (node (lf 123710025212113) (lf 7231790284410349322248) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 117108257235077) (lf 3219847) (lf 117108257235077) (lf 117108257235077)) (node (lf 846773498580123788) (lf 8634040080386325397528) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 120410282221763) (lf 981886979388538938) (lf 120410282221763) (lf 120410282221763)) (node (lf 62129454243913) (lf 8191210127429340741640) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1279039888305635348) (lf 98965106786356) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 103916265447573) (lf 8486457122796149047324) (lf 103916265447573) (lf 103916265447573)) (node (lf 62128917192777) (lf 9150620994035402981440) (lf 62128917192777) (lf 62128917192777)) (node (lf 8121147447) (lf 7305766414088694906892) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 73735) (lf 3162395) (lf 7305793443383040573466) (lf 73735)) (node (lf 11208532131) (lf 116555749425163) (lf 11208532131) (lf 11208532131)) (node (lf 11732417495893935505438) (lf 1008900882047959084) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 121510733373595) (lf 8634085150467459645526) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 2214731789) (lf 3342663) (lf 8560289158177139441734) (lf 2214731789)) (node (lf 15637880969) (lf 6863008534118911098904) (lf 15637880969) (lf 15637880969)) (node (lf 13758931139) (lf 8264979114614571089974) (lf 13758931139) (lf 13758931139)) (node (lf 6913024035) (lf 1044909887320145928) (lf 6913024035) (lf 6913024035))) (node (node (lf 84023517546404981246148614) (lf 963853892201398296) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12819243183) (lf 6641602571436743295004) (lf 12819243183) (lf 12819243183)) (node (lf 5167996997) (lf 8265105217603160948794) (lf 5167996997) (lf 5167996997)) (node (lf 130857656139978) (lf 666609712141336588) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 121506840682637) (lf 918834384642424843) (lf 121506840682637) (lf 121506840682637)) (node (lf 135802102669479) (lf 9150620974244193681436) (lf 135802102669479) (lf 135802102669479)) (node (lf 6107586627) (lf 116555749425224) (lf 6107586627) (lf 6107586627)) (node (lf 141303956185273) (lf 7010483405318030360596) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 684626317392527492) (lf 3227941) (lf 7674737335355692335136) (lf 684626317392527492)) (node (lf 11611185315) (lf 1053962168632688730) (lf 11611185315) (lf 11611185315)) (node (lf 12819292335) (lf 864790089333997620) (lf 12819292335) (lf 12819292335)) (node (lf 15101304989) (lf 1053962167089184858) (lf 15101304989) (lf 15101304989))) (node (node (lf 11879587985) (lf 3539291) (lf 11879587985) (lf 11879587985)) (node (lf 129204227498147) (lf 7527136356769936703512) (lf 129204227498147) (lf 129204227498147)) (node (lf 1035941177349128326) (lf 918834387058524214) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127558517031076) (lf 8191075019440519381000) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 101715631349897) (lf 1035913683047514123) (lf 101715631349897) (lf 101715631349897)) (node (lf 106114751783085) (lf 8043600157037493141532) (lf 106114751783085) (lf 106114751783085)) (node (lf 990906280989769924) (lf 963875879145504832) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13503521126143666798638) (lf 693631310174011404) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 6375596059) (lf 963872583899070522) (lf 6375596059) (lf 6375596059)) (node (lf 16711622839) (lf 7822239236948668891180) (lf 16711622839) (lf 16711622839)) (node (lf 121510330671253) (lf 1117021358502264904) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577847487) (lf 891797393312530454) (lf 16577847487) (lf 16577847487)))))) (node (node (node (node (node (lf 286725) (lf 140753998954686) (lf 765702099425329174) (lf 286725)) (node (lf 12819112095) (lf 102262098051083) (lf 12819112095) (lf 12819112095)) (node (lf 12416622745) (lf 7527109346167288709164) (lf 12416622745) (lf 12416622745)) (node (lf 120960574849172) (lf 954875278705459276) (lf 120960574849172) (lf 120960574849172))) (node (node (lf 1155085) (lf 3260711) (lf 828759099465662500) (lf 1155085)) (node (lf 11611185285) (lf 1035951066443415563) (lf 11611185285) (lf 11611185285)) (node (lf 175926223028272) (lf 8633941016587685855284) (lf 175926223028272) (lf 175926223028272)) (node (lf 1826911) (lf 1053965465624068192) (lf 1826911) (lf 1826911))) (node (node (lf 1543675923) (lf 3408225) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 8633941001194523066392) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 4899528773) (lf 8634031089679745056822) (lf 4899528773) (lf 4899528773)) (node (lf 61029942616103) (lf 7305649318299359805448) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 101165808427144) (lf 810742499986800684) (lf 101165808427144) (lf 101165808427144)) (node (lf 12953460881) (lf 8633913981795782049820) (lf 12953460881) (lf 12953460881)) (node (lf 1695823) (lf 1116998268757803072) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 6125012663782550487052) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 1335443) (lf 3449251) (lf 7010483408616565243930) (lf 1335443)) (node (lf 87046201075363972919787536) (lf 116553870278663) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 103916399583387) (lf 1035922479140896812) (lf 103916399583387) (lf 103916399583387)) (node (lf 8120885333) (lf 1035940071998275660) (lf 8120885333) (lf 8120885333))) (node (node (lf 918828892453732493) (lf 3506485) (lf 7674737340853250474026) (lf 918828892453732493)) (node (lf 88859811120685952352403462) (lf 7822122132363240767512) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197695649) (lf 918833287546896436) (lf 141300197695649) (lf 141300197695649)) (node (lf 14967070935) (lf 7305541231908302716936) (lf 14967070935) (lf 14967070935))) (node (node (lf 83417800140907063963435012) (lf 3359091) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915728511147) (lf 918817894384107544) (lf 103915728511147) (lf 103915728511147)) (node (lf 5436416009) (lf 1035927977370370102) (lf 5436416009) (lf 5436416009)) (node (lf 135805726941351) (lf 7453277314084833198088) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 120409073868947) (lf 1035922479140667403) (lf 120409073868947) (lf 120409073868947)) (node (lf 6863008549520194945170) (lf 1116978477548503068) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966972619) (lf 8265105220901695832128) (lf 14966972619) (lf 14966972619)) (node (lf 1666396739890462770) (lf 7453250294686092181516) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 10000343173) (lf 3293455) (lf 8191120065332397817882) (lf 10000343173)) (node (lf 123708011454609) (lf 1117004865827602443) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953559197) (lf 954857686519414828) (lf 12953559197) (lf 12953559197)) (node (lf 8120967193) (lf 9150593983432754987092) (lf 8120967193) (lf 8120967193))) (node (node (lf 1433745) (lf 3408193) (lf 1044943977549987910) (lf 1433745)) (node (lf 15637880999) (lf 7084360455804573614104) (lf 15637880999) (lf 15637880999)) (node (lf 13624729795) (lf 9150566944242804670516) (lf 13624729795) (lf 13624729795)) (node (lf 123709890896033) (lf 8559955857719852957704) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 117110136283269) (lf 117656804573195) (lf 117110136283269) (lf 117110136283269)) (node (lf 3288719399) (lf 981868289167409176) (lf 3288719399) (lf 3288719399)) (node (lf 129207314800843) (lf 7822338323837052616762) (lf 129207314800843) (lf 129207314800843)) (node (lf 1908967) (lf 8560172030501967134728) (lf 1908967) (lf 1908967))) (node (node (lf 88521223397517) (lf 981883680853491723) (lf 88521223397517) (lf 88521223397517)) (node (lf 846776247694688404) (lf 8634040082585348653084) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 123709085556881) (lf 963882476215304264) (lf 123709085556881) (lf 123709085556881)) (node (lf 16712130791) (lf 8560181039900245147660) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1368199) (lf 3391773) (lf 7305658338692754096160) (lf 1368199)) (node (lf 12013854883) (lf 1008923970718318603) (lf 12013854883) (lf 12013854883)) (node (lf 12953575611) (lf 1053936878321745964) (lf 12953575611) (lf 12953575611)) (node (lf 999920078253867210) (lf 9150621006130030886998) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 5435957257) (lf 3244369) (lf 5435957257) (lf 5435957257)) (node (lf 1044936280432214152) (lf 819738702581776408) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 14295801989) (lf 9150449851752004452406) (lf 14295801989) (lf 14295801989)) (node (lf 15772475619) (lf 7231817306008113594376) (lf 15772475619) (lf 15772475619))) (node (node (lf 13745439023113) (lf 1053925882802143243) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819226791) (lf 8633850931400998748188) (lf 12819226791) (lf 12819226791)) (node (lf 5167947789) (lf 9150566947541339553850) (lf 5167947789) (lf 5167947789)) (node (lf 925803) (lf 6272559594774731063308) (lf 925803) (lf 925803))) (node (node (lf 8117414157133615939732) (lf 1008906378532012043) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1107989974287311026) (lf 7527082324569524437036) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14698602707) (lf 1053959967663112264) (lf 14698602707) (lf 14698602707)) (node (lf 2105565) (lf 7305703368091958116372) (lf 2105565) (lf 2105565))))) (node (node (node (node (lf 548875) (lf 2105569) (lf 792726996127137814) (lf 548875)) (node (lf 14966841503) (lf 918839882200645643) (lf 14966841503) (lf 14966841503)) (node (lf 16711688377) (lf 837764096207568940) (lf 16711688377) (lf 16711688377)) (node (lf 5839052823) (lf 8634040108973627719756) (lf 5839052823) (lf 5839052823))) (node (node (lf 81000834017446539126980612) (lf 3195179) (lf 7674737337554715590692) (lf 81000834017446539126980612)) (node (lf 1351813) (lf 1117015860944044043) (lf 1351813) (lf 1351813)) (node (lf 106115691421873) (lf 954862082686779444) (lf 106115691421873) (lf 106115691421873)) (node (lf 105784551419033653416149022) (lf 9150639029324633423974) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 12013707411) (lf 3359079) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064422562) (lf 954846689523990552) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 57729796874311) (lf 8265105215404137693238) (lf 57729796874311) (lf 57729796874311)) (node (lf 108203214782563847118798886) (lf 6494001586253917896712) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 50031738740763) (lf 837764092583575563) (lf 50031738740763) (lf 50031738740763)) (node (lf 3959857203) (lf 7822284264148849655836) (lf 3959857203) (lf 3959857203)) (node (lf 7449747535) (lf 8265060184905422045248) (lf 7449747535) (lf 7449747535)) (node (lf 1076488969238724782) (lf 7305604284502109274124) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 1089541) (lf 3211529) (lf 7305649328194964455450) (lf 1089541)) (node (lf 106113677910169) (lf 123154362794056) (lf 106113677910169) (lf 106113677910169)) (node (lf 102816351084699) (lf 7822338316140471222316) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510272537) (lf 1117004865827897420) (lf 6510272537) (lf 6510272537))) (node (node (lf 385041) (lf 3424567) (lf 909828291610361904) (lf 385041)) (node (lf 12282355879) (lf 8633778871607937433624) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933595545760) (lf 8265096207105371308084) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 8265145767599913156766) (lf 666607513118081032) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 117108257235091) (lf 3375481) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915460059277) (lf 8265096191712208519192) (lf 103915460059277) (lf 103915460059277)) (node (lf 58829979623499) (lf 1116992771199991862) (lf 58829979623499) (lf 58829979623499)) (node (lf 9076870068535266394278) (lf 891813890416492552) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 981886983818403986) (lf 94565516541963) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1387137825643986964) (lf 8486421093999130017820) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16040845519) (lf 8634058116775067467840) (lf 16040845519) (lf 16040845519)) (node (lf 1859795) (lf 855785093665898508) (lf 1859795) (lf 1859795)))) (node (node (node (lf 11074117765) (lf 3227925) (lf 7305703371390492999706) (lf 11074117765)) (node (lf 8265006124671624773776) (lf 981901273039798283) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 7084401006900703232156) (lf 963864885774172204) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 52232909840411) (lf 9150639019429028773972) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1695879) (lf 3547567) (lf 8560181067388035842110) (lf 1695879)) (node (lf 15637815461) (lf 7896017195049270280216) (lf 15637815461) (lf 15637815461)) (node (lf 15235375299) (lf 9150593965840568942644) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214564941984) (lf 792708304429301768) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 7822230218758660702340) (lf 774702701744422923) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228243499) (lf 1008889886931681304) (lf 4228243499) (lf 4228243499)) (node (lf 1053962173398221003) (lf 918836586081779770) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 7181262891) (lf 8560181037701221892104) (lf 7181262891) (lf 7181262891))) (node (node (lf 103914386186389) (lf 98963563118603) (lf 103914386186389) (lf 103914386186389)) (node (lf 34638307581975) (lf 981870488190664732) (lf 34638307581975) (lf 34638307581975)) (node (lf 1008921229322190992) (lf 112157702848584) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023639) (lf 6272586620770541846548) (lf 2023639) (lf 2023639)))) (node (node (node (lf 9739988966106397196292) (lf 3178785) (lf 891813892027105312) (lf 9739988966106397196292)) (node (lf 8338730055520019054755) (lf 1053959967663112203) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12953575599) (lf 8264961099116549947444) (lf 12953575599) (lf 12953575599)) (node (lf 999919527894007962) (lf 8486511200076538052698) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 9731940489) (lf 3490133) (lf 9731940489) (lf 9731940489)) (node (lf 90067113590792198824411146) (lf 7822257240352062128152) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217785703672605851654) (lf 981884780365283382) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442787) (lf 8559982879317617229832) (lf 15772442787) (lf 15772442787))) (node (node (lf 1677910025) (lf 774704900767711243) (lf 1677910025) (lf 1677910025)) (node (lf 62126769446957) (lf 8043591149838238384156) (lf 62126769446957) (lf 62126769446957)) (node (lf 121509793849541) (lf 9150593969139103825978) (lf 121509793849541) (lf 121509793849541)) (node (lf 925741) (lf 7231790286609372577804) (lf 925741) (lf 925741))) (node (node (lf 1302559) (lf 100063074762763) (lf 1302559) (lf 1302559)) (node (lf 106115288719541) (lf 8486313016404165951532) (lf 106115288719541) (lf 106115288719541)) (node (lf 14698569875) (lf 1117012562409111624) (lf 14698569875) (lf 14698569875)) (node (lf 17249001711) (lf 7674737328758622568468) (lf 17249001711) (lf 17249001711))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17248821441) (lf 999903577189629974) (lf 77978150488493595035746308)) (node (lf 35736342732825) (lf 963875879145439243) (lf 35736342732825) (lf 35736342732825)) (node (lf 1531963) (lf 8633941012189639344172) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951430) (lf 8486484170782192386124) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 112711552868493) (lf 3211569) (lf 7305793449980110340134) (lf 112711552868493)) (node (lf 12148056197) (lf 1117019159478976523) (lf 12148056197) (lf 12148056197)) (node (lf 141300197744825) (lf 1035926877187407924) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025195735) (lf 630578716099051528) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 945853788618653843) (lf 3342697) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 3288703019) (lf 1053925882802536472) (lf 3288703019) (lf 3288703019)) (node (lf 57729259986953) (lf 8265123229802647207990) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407277777095) (lf 8191102041038283653128) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 102815008792731) (lf 918828887084204043) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550840499) (lf 8633941003393546321948) (lf 12550840499) (lf 12550840499)) (node (lf 6375989319) (lf 7896161332227578953792) (lf 6375989319) (lf 6375989319)) (node (lf 7584161873) (lf 7010483400919983849484) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 4630585349) (lf 3326217) (lf 7453232287984164061210) (lf 4630585349)) (node (lf 106113677893785) (lf 136348502523976) (lf 106113677893785) (lf 106113677893785)) (node (lf 846779546229620890) (lf 8633995055385167888428) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510256201) (lf 963886876006727764) (lf 6510256201) (lf 6510256201))) (node (node (lf 647179) (lf 3440955) (lf 8560181059691454447664) (lf 647179)) (node (lf 11879637157) (lf 6862963498122637312024) (lf 11879637157) (lf 11879637157)) (node (lf 1597507) (lf 9150539922645040398388) (lf 1597507) (lf 1597507)) (node (lf 53332689952801) (lf 6124985639985762959368) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 99516339658901) (lf 3473785) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915460010125) (lf 9150539907251877609496) (lf 103915460010125) (lf 103915460010125)) (node (lf 113813212455107) (lf 918836583665827898) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870067985174806694) (lf 1071957875511640072) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 18143888236557) (lf 837768490630152203) (lf 18143888236557) (lf 18143888236557)) (node (lf 103915996995749) (lf 7896161312436369653788) (lf 103915996995749) (lf 103915996995749)) (node (lf 53331750395977) (lf 8634085138372831739968) (lf 53331750395977) (lf 53331750395977)) (node (lf 2023543) (lf 936849886958714892) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221798021) (lf 3277079) (lf 909828290133966874) (lf 13221798021)) (node (lf 2617548835) (lf 1035944469373550603) (lf 2617548835) (lf 2617548835)) (node (lf 35738356244511) (lf 981879284283686956) (lf 35738356244511) (lf 35738356244511)) (node (lf 1558295504352788506) (lf 981902374027870294) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 927837191354318982) (lf 3227975) (lf 8560199086184591867974) (lf 927837191354318982)) (node (lf 12416589961) (lf 8633886957998994522136) (lf 12416589961) (lf 12416589961)) (node (lf 46734412161093) (lf 9150639001836842729524) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 909801896485765128) (lf 1859683) (lf 1859683))) (node (node (lf 47832447000599) (lf 918817891967762443) (lf 47832447000599) (lf 47832447000599)) (node (lf 7449600047) (lf 1053925883205468184) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921925) (lf 8634031091878768312378) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407411962027) (lf 8191291192222633558024) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 103914654638229) (lf 864791188308672523) (lf 103914654638229) (lf 103914654638229)) (node (lf 105015777091763) (lf 1008892085954936860) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839167571) (lf 1008922871206674504) (lf 5839167571) (lf 5839167571)) (node (lf 16577650871) (lf 6051252713483388846100) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 9740205143287027277830) (lf 3326241) (lf 7305793446681575456800) (lf 9740205143287027277830)) (node (lf 1315075282931302404) (lf 1008926169741606923) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 12819325111) (lf 8633913994989921583156) (lf 12819325111) (lf 12819325111)) (node (lf 14832853149) (lf 8634112174264247173210) (lf 14832853149) (lf 14832853149))) (node (node (lf 10805715081) (lf 3391835) (lf 10805715081) (lf 10805715081)) (node (lf 102816082665643) (lf 837753101091291160) (lf 102816082665643) (lf 102816082665643)) (node (lf 127007486173379) (lf 100063074910262) (lf 127007486173379) (lf 127007486173379)) (node (lf 15637979301) (lf 7231844327605877866504) (lf 15637979301) (lf 15637979301))) (node (node (lf 2214797321) (lf 85770967253020) (lf 2214797321) (lf 2214797321)) (node (lf 11216124835161333678096) (lf 810733702350274588) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 114912724033677) (lf 1116994970223247418) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129856929871) (lf 8191020978444014092300) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 6375612447) (lf 918836583665713163) (lf 6375612447) (lf 6375612447)) (node (lf 106115288719513) (lf 6863008545114027376684) (lf 106115288719513) (lf 106115288719513)) (node (lf 5704818709) (lf 1053968763756265544) (lf 5704818709) (lf 5704818709)) (node (lf 17248936127) (lf 765696601867108374) (lf 17248936127) (lf 17248936127))))) (node (node (node (node (lf 1597573) (lf 3227907) (lf 999907975236206614) (lf 1597573)) (node (lf 53330676293657) (lf 105560632983563) (lf 53330676293657) (lf 53330676293657)) (node (lf 1414164371814563866) (lf 954857684640268332) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 135254830145734) (lf 8634085144969901506636) (lf 135254830145734) (lf 135254830145734))) (node (node (lf 112711552966797) (lf 3326257) (lf 7305703380186586021930) (lf 112711552966797)) (node (lf 10846928735012479320070) (lf 136348502524016) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115557171377) (lf 7822338320538517733428) (lf 106115557171377) (lf 106115557171377)) (node (lf 15101321431) (lf 6272523563778688778248) (lf 15101321431) (lf 15101321431))) (node (node (lf 46731190542357) (lf 3285391) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703013) (lf 7896125281440327368728) (lf 3288703013) (lf 3288703013)) (node (lf 7047028805) (lf 9150566945342316298294) (lf 7047028805) (lf 7047028805)) (node (lf 131407143526599) (lf 828759097586614280) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 120409073885339) (lf 963864887317676076) (lf 120409073885339) (lf 120409073885339)) (node (lf 12282388643) (lf 963856087936204828) (lf 12282388643) (lf 12282388643)) (node (lf 14027448519) (lf 8634031095177303195712) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 828753600296828940) (lf 974931) (lf 974931)))) (node (node (node (lf 2483200005) (lf 3162383) (lf 7231889373497756303386) (lf 2483200005)) (node (lf 123708011454621) (lf 1053954470104891403) (lf 123708011454621) (lf 123708011454621)) (node (lf 12685107373) (lf 8043735273822407524396) (lf 12685107373) (lf 12685107373)) (node (lf 5704851481) (lf 9150566961834990714964) (lf 5704851481) (lf 5704851481))) (node (node (lf 647215) (lf 3244351) (lf 909834889216999492) (lf 647215)) (node (lf 12416589991) (lf 8043555118842196099096) (lf 12416589991) (lf 12416589991)) (node (lf 13356277955) (lf 9150548929844295155764) (lf 13356277955) (lf 13356277955)) (node (lf 123710025212065) (lf 7305577260705321746440) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 117110136316053) (lf 3416479) (lf 117110136316053) (lf 117110136316053)) (node (lf 846771849111306380) (lf 963853890657894424) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 129206375243971) (lf 1008908577555415098) (lf 129206375243971) (lf 129206375243971)) (node (lf 66527500755017) (lf 8560145008904202862600) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1279039888305635340) (lf 918833285130780683) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 101716973625493) (lf 8634031075386093895708) (lf 101716973625493) (lf 101716973625493)) (node (lf 101553310987325458780586000) (lf 1053947873438023744) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798679) (lf 7305793435686459179020) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 188423) (lf 3195163) (lf 7453376403172240179226) (lf 188423)) (node (lf 11476967587) (lf 1117009264881107028) (lf 11476967587) (lf 11476967587)) (node (lf 11732417495893667069982) (lf 9150593961442522431532) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 122610245066955) (lf 1008923971792142422) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 3288473613) (lf 3195211) (lf 8781695123058330501190) (lf 3288473613)) (node (lf 828759099600830600) (lf 819738699897421848) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14295802051) (lf 837769593765707830) (lf 14295802051) (lf 14295802051)) (node (lf 1892579) (lf 5903651732698609958920) (lf 1892579) (lf 1892579))) (node (node (lf 84023517546408279848181766) (lf 981868287690473483) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 16040468655) (lf 6715389547731715719196) (lf 16040468655) (lf 16040468655)) (node (lf 42336231399437) (lf 8634040099078023069754) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857656139946) (lf 5682263784414951669772) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 103914386137229) (lf 954863182198259723) (lf 103914386137229) (lf 103914386137229)) (node (lf 105015642841255) (lf 1053928082228723740) (lf 105015642841255) (lf 105015642841255)) (node (lf 14430150867) (lf 1117009263874179144) (lf 14430150867) (lf 14430150867)) (node (lf 140754200477928) (lf 7305631310497920057364) (lf 140754200477928) (lf 140754200477928)))) (node (node (node (lf 106507) (lf 3309861) (lf 8560181050895361425440) (lf 106507)) (node (lf 1351843) (lf 1053962166686400523) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 7822284277342989189172) (lf 12819292319) (lf 12819292319)) (node (lf 14832804045) (lf 9150639022727563657306) (lf 14832804045) (lf 14832804045))) (node (node (lf 14027071633) (lf 3162463) (lf 14027071633) (lf 14027071633)) (node (lf 129205167038635) (lf 7822284261949826400280) (lf 129205167038635) (lf 129205167038635)) (node (lf 1035945575395639430) (lf 9150503894947532996662) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15168209060) (lf 8560009900915381501960) (lf 15168209060) (lf 15168209060))) (node (node (lf 828750302635262088) (lf 1053928081825431563) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 12953460911) (lf 8264961085922410414108) (lf 12953460911) (lf 12953460911)) (node (lf 936861435992506508) (lf 981890277923422272) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13503521126143398363182) (lf 738667307118805004) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 4228112407) (lf 963872580610506763) (lf 4228112407) (lf 4228112407)) (node (lf 136901614297241) (lf 7896026213243641315372) (lf 136901614297241) (lf 136901614297241)) (node (lf 120960574963908) (lf 136347495825480) (lf 120960574963908) (lf 120960574963908)) (node (lf 16577716415) (lf 909811792090447894) (lf 16577716415) (lf 16577716415)))))) (node (node (node (node (node (lf 548869) (lf 140753462083774) (lf 792723697592205334) (lf 548869)) (node (lf 14966595743) (lf 1116994971229945914) (lf 14966595743) (lf 14966595743)) (node (lf 16711622837) (lf 7822257251347178405932) (lf 16711622837) (lf 16711622837)) (node (lf 1761367) (lf 9150539935839179931724) (lf 1761367) (lf 1761367))) (node (node (lf 42334217805837) (lf 3309863) (lf 7305703376888051138596) (lf 42334217805837)) (node (lf 1417381) (lf 1053965465221333003) (lf 1417381) (lf 1417381)) (node (lf 175926223028256) (lf 864790092018352180) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690034775) (lf 9150639026026098540640) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1812111379) (lf 3490145) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 864774698855563288) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 57729259987013) (lf 954863184077553718) (lf 57729259987013) (lf 57729259987013)) (node (lf 57731273252903) (lf 7453223270889304653832) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 828750302635262088) (lf 810742494416699403) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 864788446912544912) (lf 837755300114546716) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5436465227) (lf 7822338327135587500096) (lf 5436465227) (lf 5436465227)) (node (lf 16040943791) (lf 6272586616372495335436) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 1597587) (lf 3547567) (lf 7305631313796454940698) (lf 1597587)) (node (lf 88521357631641) (lf 116557292929096) (lf 88521357631641) (lf 88521357631641)) (node (lf 105015911276715) (lf 1053936877918814252) (lf 105015911276715) (lf 105015911276715)) (node (lf 5839167513) (lf 9150621000632472748108) (lf 5839167513) (lf 5839167513))) (node (node (lf 918828892453707908) (lf 3522869) (lf 8560181056392919564330) (lf 918828892453707908)) (node (lf 11745419427) (lf 8043483061248158040088) (lf 11745419427) (lf 11745419427)) (node (lf 141300197630113) (lf 9150503893848021368884) (lf 141300197630113) (lf 141300197630113)) (node (lf 14967070879) (lf 7453115184498247565320) (lf 14967070879) (lf 14967070879))) (node (node (lf 83418980732527781374738436) (lf 3391859) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318390292621) (lf 9150503878454858579992) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 9150620988537844842550) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407143297191) (lf 8191147077034557440008) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 837756402579759250) (lf 1053936879865249836) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 7822338307344378200092) (lf 1482805) (lf 1482805)) (node (lf 16040714443) (lf 8634040102376557953088) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 828759097855049740) (lf 2023651) (lf 2023651)))) (node (node (node (lf 11074084997) (lf 3326223) (lf 8560054946807259938842) (lf 11074084997)) (node (lf 7084274890716363292816) (lf 963886877550231636) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 12685058221) (lf 9150539918246993887276) (lf 12685058221) (lf 12685058221)) (node (lf 8120770585) (lf 1035944470044786772) (lf 8120770585) (lf 8120770585))) (node (node (lf 1695889) (lf 3440961) (lf 936859785516154954) (lf 1695889)) (node (lf 15637733513) (lf 810731500642664472) (lf 15637733513) (lf 15637733513)) (node (lf 14161600707) (lf 8486511179185817124916) (lf 14161600707) (lf 14161600707)) (node (lf 141302345375905) (lf 693629111150755848) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 6641530511650192507012) (lf 126452897726475) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259887) (lf 9150566928849641881624) (lf 4228259887) (lf 4228259887)) (node (lf 129207314768067) (lf 7896125300132025040954) (lf 129207314768067) (lf 129207314768067)) (node (lf 2040041) (lf 7453376393276635529224) (lf 2040041) (lf 2040041))) (node (node (lf 103914654638235) (lf 1035926877187244043) (lf 103914654638235) (lf 103914654638235)) (node (lf 846777897163456660) (lf 963856089681149980) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 123159329751244) (lf 981896874993221704) (lf 123159329751244) (lf 123159329751244)) (node (lf 16712130775) (lf 101165002047508) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1630343) (lf 3440925) (lf 7305676353091263610912) (lf 1630343)) (node (lf 15235080355) (lf 1035945571099918422) (lf 15235080355) (lf 15235080355)) (node (lf 106115691372719) (lf 9150638997438796218412) (lf 106115691372719) (lf 106115691372719)) (node (lf 999920078253867162) (lf 1053959968065929302) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 3288604689) (lf 3342673) (lf 3288604689) (lf 3288604689)) (node (lf 1400875) (lf 9150404799263056248856) (lf 1400875) (lf 1400875)) (node (lf 954875284410613892) (lf 918834384642572342) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504007363) (lf 7305604282303086018568) (lf 15504007363) (lf 15504007363))) (node (node (lf 1677910037) (lf 83570400100363) (lf 1677910037) (lf 1677910037)) (node (lf 16040452263) (lf 9150359765465805717532) (lf 16040452263) (lf 16040452263)) (node (lf 114912724082885) (lf 8486511182484352008250) (lf 114912724082885) (lf 114912724082885)) (node (lf 876621) (lf 6493920523659648335884) (lf 876621) (lf 876621))) (node (node (lf 8117414157133615939724) (lf 1035927978913873974) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1107986675685277862) (lf 7822230229749414133804) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 14430134467) (lf 117655261069384) (lf 14430134467) (lf 14430134467)) (node (lf 2105533) (lf 891813891221798932) (lf 2105533) (lf 2105533))))) (node (node (node (node (lf 286739) (lf 2105537) (lf 909820588183601174) (lf 286739)) (node (lf 999903581619609754) (lf 954868683179196480) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 136902151184537) (lf 9150422824656682041388) (lf 136902151184537) (lf 136902151184537)) (node (lf 52232641372183) (lf 963882477960216652) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 81000834017453136196747268) (lf 3244331) (lf 7453250308979743342630) (lf 81000834017453136196747268)) (node (lf 99517413499013) (lf 1053968763756265483) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115691421857) (lf 963869282075738164) (lf 106115691421857) (lf 106115691421857)) (node (lf 12913153249393756454942) (lf 1117019159479058534) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 14161191059) (lf 3457383) (lf 14161191059) (lf 14161191059)) (node (lf 1417261) (lf 963853888912949272) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 8486466144289054965814) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777123) (lf 828753600028393480) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 85231410240267290920763402) (lf 864785690750451723) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557187603) (lf 7896071240443822080028) (lf 3557187603) (lf 3557187603)) (node (lf 5302214727) (lf 8633995066380284166208) (lf 5302214727) (lf 5302214727)) (node (lf 62129856913489) (lf 7453178237092054122508) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 872488965) (lf 3227913) (lf 7453223280784909303834) (lf 872488965)) (node (lf 123705863954585) (lf 126452897726536) (lf 123705863954585) (lf 123705863954585)) (node (lf 855787295844221098) (lf 7896125292435443646508) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120885321) (lf 8265105231896812109908) (lf 8120885321) (lf 8120885321))) (node (node (lf 647185) (lf 3522871) (lf 7305766433879904206896) (lf 647185)) (node (lf 15503581351) (lf 702645112269930520) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933595480224) (lf 8486457135990288580660) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1843297) (lf 5682263782215928414216) (lf 1843297) (lf 1843297))) (node (node (lf 99516339626131) (lf 3408249) (lf 99516339626131) (lf 99516339626131)) (node (lf 103915728511141) (lf 8486457120597125791768) (lf 103915728511141) (lf 103915728511141)) (node (lf 99740291179273090748661770) (lf 864793387868880954) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8781695141208057757862) (lf 936849886690279432) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 981886983952621714) (lf 1116987274648551468) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 169328347742228) (lf 8633995046589074866204) (lf 169328347742228) (lf 169328347742228)) (node (lf 8781650092566125297862) (lf 981890279399964736) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1859763) (lf 882806691430170636) (lf 1859763) (lf 1859763)))) (node (node (node (lf 13221601413) (lf 3162391) (lf 7453277323980437848090) (lf 13221601413)) (node (lf 8265006124671624741008) (lf 1008922871206674439) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1564735) (lf 9150548925446248644652) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 1117009263874408532) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 1433759) (lf 3227973) (lf 7674737355146901635140) (lf 1433759)) (node (lf 12416491657) (lf 8043591147639215128600) (lf 12416491657) (lf 12416491657)) (node (lf 8338874188302428700867) (lf 8634112153373526245428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9445746397716005126304) (lf 101164196741128) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7822230220957683957892) (lf 810731499300257799) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468971) (lf 9150593950447406153752) (lf 7449468971) (lf 7449468971)) (node (lf 1053962173263995074) (lf 9150503897146556252218) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61030076604459) (lf 8781541966586139164680) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 103914386186381) (lf 1116991672695062580) (lf 103914386186381) (lf 103914386186381)) (node (lf 65424633159703) (lf 9150566931048665137180) (lf 65424633159703) (lf 65424633159703)) (node (lf 123159329751184) (lf 1117004865827602504) (lf 123159329751184) (lf 123159329751184)) (node (lf 2023607) (lf 828747003763834900) (lf 2023607) (lf 2023607)))) (node (node (node (lf 79791760533807327459983364) (lf 3211553) (lf 909828290536620064) (lf 79791760533807327459983364)) (node (lf 1351717) (lf 117656804786262) (lf 1351717) (lf 1351717)) (node (lf 12953575583) (lf 8633895980591412068404) (lf 12953575583) (lf 12953575583)) (node (lf 15101305051) (lf 8634085152666482901082) (lf 15101305051) (lf 15101305051))) (node (node (lf 10805715085) (lf 3539285) (lf 10805715085) (lf 10805715085)) (node (lf 90068884478223274941366282) (lf 7896044216647034552344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821732469624815622) (lf 1008906378532159542) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638225093) (lf 6051252706886319079432) (lf 15638225093) (lf 15638225093))) (node (node (lf 18143619751945) (lf 819740897712504843) (lf 18143619751945) (lf 18143619751945)) (node (lf 62126769446929) (lf 8264952078723155656732) (lf 62126769446929) (lf 62126769446929)) (node (lf 112713566560397) (lf 9150620990736868098106) (lf 112713566560397) (lf 112713566560397)) (node (lf 630829) (lf 7305577262904345001996) (lf 630829) (lf 630829))) (node (node (lf 2214846491) (lf 1116992771199516683) (lf 2214846491) (lf 2214846491)) (node (lf 12416639157) (lf 8633886968994110799916) (lf 12416639157) (lf 12416639157)) (node (lf 8043744303020015894674) (lf 1053965465221333064) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 17249001695) (lf 8191246162823429537812) (lf 17249001695) (lf 17249001695))))) (node (node (node (node (lf 1106053) (lf 3162371) (lf 891820483057057814) (lf 1106053)) (node (lf 53328528777241) (lf 1008911876090232843) (lf 53328528777241) (lf 53328528777241)) (node (lf 34638576050203) (lf 864785693971841068) (lf 34638576050203) (lf 34638576050203)) (node (lf 122060220809414) (lf 8634058123372137234508) (lf 122060220809414) (lf 122060220809414))) (node (node (lf 95118293049477) (lf 3244337) (lf 7674737338654227218470) (lf 95118293049477)) (node (lf 1368103) (lf 128651921064042) (lf 1368103) (lf 1368103)) (node (lf 106115691323553) (lf 1053941275965325364) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195727) (lf 5682227753418909384712) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 1220629) (lf 3391851) (lf 1220629) (lf 1220629)) (node (lf 24741897609229) (lf 83570400493592) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416069) (lf 8486484158687564480566) (lf 5436416069) (lf 5436416069)) (node (lf 131407277777063) (lf 8560036922513145774088) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 120407194837147) (lf 954857684640038919) (lf 120407194837147) (lf 120407194837147)) (node (lf 12148170915) (lf 864776897878818844) (lf 12148170915) (lf 12148170915)) (node (lf 7449731143) (lf 8043735284817523802176) (lf 7449731143) (lf 7449731143)) (node (lf 7584161841) (lf 7305631306099873546252) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1409392645) (lf 3178765) (lf 6494019610548032061466) (lf 1409392645)) (node (lf 123705863938201) (lf 954875276826345483) (lf 123705863938201) (lf 123705863938201)) (node (lf 855786745484361882) (lf 918828889500385324) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120967253) (lf 9150548947436481200212) (lf 8120967253) (lf 8120967253))) (node (node (lf 385031) (lf 3506491) (lf 891817192172601406) (lf 385031)) (node (lf 12416508069) (lf 774702703623634968) (lf 12416508069) (lf 12416508069)) (node (lf 4765294659) (lf 8265105214304626065460) (lf 4765294659) (lf 4765294659)) (node (lf 6510223393) (lf 6493920521460625080328) (lf 6510223393) (lf 6510223393))) (node (node (lf 117108525703317) (lf 3539321) (lf 117108525703317) (lf 117108525703317)) (node (lf 846773498580123812) (lf 8265105198911463276568) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 120410416455883) (lf 954865381221662778) (lf 120410416455883) (lf 120410416455883)) (node (lf 1908841) (lf 7231979435594699227144) (lf 1908841) (lf 1908841))) (node (node (lf 15944730714125) (lf 864790093561856052) (lf 15944730714125) (lf 15944730714125)) (node (lf 103915996995733) (lf 8043735265026314502172) (lf 103915996995733) (lf 103915996995733)) (node (lf 62127843418185) (lf 1008911877164236864) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147495) (lf 1044936278015803404) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 7231862348606289805445) (lf 3293463) (lf 936849887898239002) (lf 7231862348606289805445)) (node (lf 2885984291) (lf 1053958868151468043) (lf 2885984291) (lf 2885984291)) (node (lf 35738356211759) (lf 9150566939844758159404) (lf 35738356211759) (lf 35738356211759)) (node (lf 12765570287405265141786) (lf 9150566962934502342742) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 1187857) (lf 3260743) (lf 8191291226307494019142) (lf 1187857)) (node (lf 15637881009) (lf 810731503327019032) (lf 15637881009) (lf 15637881009)) (node (lf 11953832472922519257092) (lf 1116991671688364084) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7181492323) (lf 936823494652641288) (lf 7181492323) (lf 7181492323))) (node (node (lf 84022336846697872777953286) (lf 954846692946640920) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11879702699) (lf 9150638986443679940632) (lf 11879702699) (lf 11879702699)) (node (lf 5436448843) (lf 954865383100809274) (lf 5436448843) (lf 5436448843)) (node (lf 131407411765419) (lf 8560226073697495678984) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 121506840682645) (lf 100064618414134) (lf 121506840682645) (lf 121506840682645)) (node (lf 101717107957927) (lf 9150593952646429409308) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107603027) (lf 1035944469373550664) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 6125039689778361270292) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10268778629) (lf 3178789) (lf 7674728328156437577760) (lf 10268778629)) (node (lf 1315079680977813508) (lf 1035947770123173978) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 12819325103) (lf 837768494254080052) (lf 12819325103) (lf 12819325103)) (node (lf 15101305045) (lf 1035947768579670106) (lf 15101305045) (lf 15101305045))) (node (node (lf 11879456905) (lf 3440987) (lf 11879456905) (lf 11879456905)) (node (lf 129204361732267) (lf 9150422813661565763608) (lf 129204361732267) (lf 129204361732267)) (node (lf 127008023044291) (lf 1116992771199664182) (lf 127008023044291) (lf 127008023044291)) (node (lf 15571108036) (lf 7305631303900850290696) (lf 15571108036) (lf 15571108036))) (node (node (lf 88520954912905) (lf 954848891969896476) (lf 88520954912905) (lf 88520954912905)) (node (lf 11216124835161333661712) (lf 9150395794262824747036) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 121510062301325) (lf 918839882200711232) (lf 121510062301325) (lf 121510062301325)) (node (lf 13503521126143666995246) (lf 8559955859918876213260) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 2080595991) (lf 954865384644313146) (lf 2080595991) (lf 2080595991)) (node (lf 136902151184567) (lf 819749695013699628) (lf 136902151184567) (lf 136902151184567)) (node (lf 1531270608053633044) (lf 126451354222664) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17248805055) (lf 101165404733462) (lf 17248805055) (lf 17248805055))))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1044943972181000214) (lf 1204359)) (node (lf 53330676293649) (lf 1116998269764829248) (lf 53330676293649) (lf 53330676293649)) (node (lf 1414162721943142426) (lf 963864884029227052) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1108007568553951430) (lf 1008918474234003532) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 774704907479523460) (lf 3375413) (lf 891813892698193962) (lf 774704907479523460)) (node (lf 10847144907794593103878) (lf 136347495825419) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115557171361) (lf 7896125296833490157620) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025162911) (lf 6493884492663606050824) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288702989) (lf 8043699234030272217112) (lf 3288702989) (lf 3288702989)) (node (lf 4899512329) (lf 8486511180285328752694) (lf 4899512329) (lf 4899512329)) (node (lf 131407143526567) (lf 7010555456314998652936) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 102815008776339) (lf 963864884028997643) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282388627) (lf 1008892084880998428) (lf 12282388627) (lf 12282388627)) (node (lf 14966989007) (lf 954868681635692608) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 7305658327697637818380) (lf 974899) (lf 974899)))) (node (node (node (lf 4630683653) (lf 3211535) (lf 7305676349792728727578) (lf 4630683653)) (node (lf 106113677861009) (lf 112159246647372) (lf 106113677861009) (lf 106113677861009)) (node (lf 12685107357) (lf 8265096202707324796972) (lf 12685107357) (lf 12685107357)) (node (lf 8120868889) (lf 8486511196778003169364) (lf 8120868889) (lf 8120868889))) (node (node (lf 81605370723245044590002182) (lf 3309887) (lf 936856486981271620) (lf 81605370723245044590002182)) (node (lf 11879637129) (lf 774702706307989528) (lf 11879637129) (lf 11879637129)) (node (lf 13624713411) (lf 8265123228703135580212) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490641) (lf 7453151213295266594824) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 99516339626117) (lf 3383707) (lf 99516339626117) (lf 99516339626117)) (node (lf 846773498580074636) (lf 9150548914451132366872) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 129207314784459) (lf 1053944574500208698) (lf 129207314784459) (lf 129207314784459)) (node (lf 66528037642313) (lf 7305793433487435923464) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1279038238836817932) (lf 954862082686615563) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 846777897163571364) (lf 954848890426392604) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 101553901283135817486237712) (lf 9150639008433912496192) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798647) (lf 7453376395475658784780) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 319495) (lf 3244315) (lf 7674737332057157451802) (lf 319495)) (node (lf 12013838499) (lf 1117009263874179083) (lf 12013838499) (lf 12013838499)) (node (lf 11732412989545260630046) (lf 8634112148975479734316) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 122610245066907) (lf 9150593984532266614870) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 5435957261) (lf 3244363) (lf 5435957261) (lf 5435957261)) (node (lf 1044931881714614408) (lf 7527091320773662916632) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 14295867589) (lf 9150422830154240180278) (lf 14295867589) (lf 14295867589)) (node (lf 1925347) (lf 6272586614173472079880) (lf 1925347) (lf 1925347))) (node (node (lf 84023517546408279781031942) (lf 1008889888475185176) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11745452199) (lf 774704902646890524) (lf 11745452199) (lf 11745452199)) (node (lf 5167996941) (lf 963872582355566650) (lf 5167996941) (lf 5167996941)) (node (lf 130857655943338) (lf 5903624713299868942348) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 121506572181645) (lf 963870384875814966) (lf 121506572181645) (lf 121506572181645)) (node (lf 135802505322663) (lf 9150638988642703196188) (lf 135802505322663) (lf 135802505322663)) (node (lf 14698586323) (lf 981902372551442504) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315186360) (lf 7674566191972782178324) (lf 1153058410315186360) (lf 1153058410315186360)))) (node (node (node (lf 221195) (lf 3162407) (lf 7305658340891777351716) (lf 221195)) (node (lf 11611185315) (lf 119854284357643) (lf 11611185315) (lf 11611185315)) (node (lf 7084410014100092207262) (lf 7896071253637961613364) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832803997) (lf 1117012562409291866) (lf 14832803997) (lf 14832803997))) (node (node (lf 14027202705) (lf 3277151) (lf 14027202705) (lf 14027202705)) (node (lf 129204361715875) (lf 7896071238244798824472) (lf 129204361715875) (lf 129204361715875)) (node (lf 1035945575865442438) (lf 8043735279319965663286) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15570862244) (lf 6272631650169745866760) (lf 15570862244) (lf 15570862244))) (node (node (lf 87971199090824) (lf 85769423388683) (lf 87971199090824) (lf 87971199090824)) (node (lf 12953460909) (lf 9150404801462079504412) (lf 12953460909) (lf 12953460909)) (node (lf 990906280989769868) (lf 1008911876090298432) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040943847) (lf 765688905285681164) (lf 16040943847) (lf 16040943847))) (node (node (lf 6375596055) (lf 981886979388424203) (lf 6375596055) (lf 6375596055)) (node (lf 12953526453) (lf 8043600165833586163756) (lf 12953526453) (lf 12953526453)) (node (lf 120960574963860) (lf 7896161338824648720460) (lf 120960574963860) (lf 120960574963860)) (node (lf 16040845503) (lf 999883785980035094) (lf 16040845503) (lf 16040845503)))))))
set_option maxRecDepth 524288 in
private def p39691 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47e41125259897648ca8edd1db017d495e1a591b6a4ab03fc928525391a6237649d88dca4a30d5c06a524f80b602fc41e8939105601c400291baa3bb03ec12448d5817e47740ac4841817e20f44208939125620ac46a806f000e13aa925c0bf107a210449c892b1056235492584eaa49b01941ac80d4a48f07e403f9246a497001c0385249879a221a923c109248b0f349025243805e0232920d209111d48fe071858f245d48ee2c3805b097648ea91ec05b2477143c276523991c616fa423c847017d48de05f883d127220ac038523580b605a40ac52338e9e14ca918c6b5222d48be28a881f80b6207a90bc169242d48b641e80bea37746ec14f4927927a249c3d2522980b648a2915d209112d01d602d8074a45300cc036522782d203841a28886a44b016c8d8522389060dd28e2c6b50b81221e02d91e51202221c14e800f000a47128f2c05b1066215c8f251dba3b60a8a910c10903ee020420b83cd031e486c90fc85310bd22464808890919f24ac46748db9182236a8ebd1d7017d20fe41f80bea22f02fc2e09117107908869058220a43b482441d521b8212055a176c41705d9486604082ec916724f4459521780b603840f8822102ae47e64298870866303c419891f8a42b24c446348f591ea2b54658811d16e523d647a811b023e2ef247acb3102462ab2458c93d11e920a641488b0926324cc4984845908a02fa474c93d11d1453e1c683aa9117222c8a78370a4270e341d451af81de46ba908c5a101a921fe076887ea4030e34900520f9272222a906c92b1105482e4389209925620ba8fdc05f23f5481e0b48220a40b017405f91dd02bd480e07580bea4030ea4133841aa3ff24fc45851a7a34e1f628fec88d112a0dca89fc045227d47ee018806ca35346a43ec4839927620e28d9d1b306e547e6026809ea3ef24ec44651dba3b6220a8fac23d096547a602f91e8a3e707bc0da80bf0116475e41e8939106d21fe021809e9047010c02281e8903321fc4438819104620ac46c91d6a3e3210405f481f817e20f44208819103e20ac46a91d7a3ae01c28f7c92b11a947b6443890111b147ae44d8372a3d3096414f51e78976183c27951e580da000c0ab51e386e220e444ac93b112947862cd80d4a3bf477405f51d9a3b202fa429c92b10a5477642991db925621028ecc8432276055a44dc8231135475e00384eca35f074c8d7484f9272213a8eac05d006603840b491b180da02fc8d8882aa3a745441b851c1a38221fa8e8c1f702ad473e49c887e90bb24ec42e51cd86c2472e12e830c91a324e446851c9903221b411151c7817e46c4436485590aa247444251c582ae01b48e1c84f238324e441551bf90de212e49d884aa37b208c4434917927a245a8ddc887017e208c42251b986c20c228dbc259053946d61b891b3817e224c8d8c939107946be025809ea3171d946344abb957618bc55b515985164562457c67d0bf9209e41388ae84cf462c458426584ca099c3d951ad8126160a8d5c18b037546a61d591a7925e228649e88a0a34b0e4c1e051a38f92204c1fb87e0a3431e8c1d5519f84c200aa8cec8c9090d466e2eb8650a333087424348299052230c2435197890e0f4c8cac8c3115324fc45451938436121a8c8c233026e07928c7c5d90ca146362ee88a38cfe04dc2ff48259146121c41288c6a31724fc44f518987160eaa8c3c6730fd546160aa83d291d724cc47548f391e624fc43151838f86200a8c0c11322ff04443d9517d91f2242445b517b927e23ca8bcc43108660e84183517790ce45d649988a2a2e71a04049823b03cd45c61358363060d45be22287eaa2db0d84182516b86be0c1a2e8c67d09be15ea2e3c5c7018e17428b4c019004e139a8b3c25f04ba10d28b2c431086a09748b1c361060d0ca612e8329060945862328430a2bf1f943f486790496092410284aaa2bb0ee408681468c3b131430e515b8b4613142a8515987fe455e22083bea2ab450c7ab85111e91454e1b9915190fe453e49c8892a29b10f421a514b8f9a186a45dc93911754526407914788861faa8a2c0c701a209228a1c5230a163d328a0c06709f61f4427c513f80c603d40bb807aa27b235c89dc91d10a944e627d87110e321eca89bc43b072a0efa89ac0cd0055098612f82610f6544ce03385a309f144c62d28550a25f31a421e8d74a25b16b406a512b8cf215fa894c7a70f5a1862893c59f224b081c35647e390261f8a47ec93911f9448e33c858284a30304064824c84970944061824aa2431f0c3f0511f8d8244762cf85cea237128488cc0fb070d445e49c88e28c3b168c2a446178c3a1ea430b51158d8e1b143f551138d7e1aec3f5511185161bfa35ec207048e092440a86bd0fd5442625f9108a21f1674886c067097a13ea885c06301f201ea884c567220f166c2a451058b3a13e2881c5e70bd21ec4880c3bf05030a54140802aa1ff1a0487ec44b0fd543ee22290f98d021faa87bc363061143d61318304a1e719e43f550f18f621ea41fc82b107cd43be2968654a1db1c9c87050eb821e044c0f250e9822606a2873d0e71c86189472e50e78c5618dc71a50e58bc2178c01550e38722114420c50e184c60d7c15946878d0e17643274da59b4a18ac3178d7e9b4b35ec3208da49a1b438467586411a194386315862f19dd437e2db85bb1c41) (ReplayFast.packedGroup 6 0x1952998c05f11b247bc8de91f100160a7a997c0ef01a94cb63f4857aa0b319cc33547a5921e1e9280ac04f01413ffe2a68551097e448a7fccff903ee40527fccfff1ff207fc82c4fff83fa07e41008ffea5a703f4969501583f607e480a532b81ca03640718faaa65312ec28a932789da4c9692f8070a64716a410186112616197c11d86aca643081c07e9264a63f01743078939227a057a22cc3470906116298ec03501c61484038531b8dca1d6a98cc3470906211445f8458a62f19ec0f55315806a14242769313a4be01ba858c5130a3e42c2988c04301414c3e1ae85a10f194c362f28664a617197c87453098f1e1c0c3bc46d18da21f9436552c781124b1c1115307890607cc110530583fa0f340ab53038bca19bc34a8664a603042c10181c3034d4bfe0d381ab022619928fec31104ae47f297ec60b02bd4a1e3769286a5f34be48aa52fb8e3a1c8c3d952f98ed616f297bc67f0fd54bd63e78800a5e71a7436452f18992131c3d952ef88920efa90dc3cd2436215414e52ed879a041492b885502ad4bae19987eaa5d348f427344a7894e12843f552e78b3a13ea24cc5dd0bf9123624684990fd54b963058158a5c7095491491c105394b863d387dea5bf0e4c1df52dd8f9a203434e8804a5b71e1440052d9892211fa950c6df0ded22461a582590102017c8f88845241a224495052d78aa6022a96ac0d9005e01b2969c6c104994b464078802a59f083423f52cd8cfa1faa965c35b041a499a896c20d22594b260a48151021a0efa963c83910dd44b61b4912ca58b213441d52c390aa0a8a905d20b04454b061c68418a57f0f2423f52bd8cfa17fa95dd12b09cd47268e4883aa5731adc11152b78b3a172295ac0ef07d1193e45b88f90c9d4ace108817e892b12543f552b18a4a01d2957c52900e947e6359860b044647e40ac5153868a1c143c89153053d4ab60ac884f10914aae307815ea473242491c52a98bea049a949d29308fd4a9e36f8760a54b12f428052a384b2473c90792a1853a0bc41e4929f882a11fa94ec7010a014a6e9048070a53316ac88652978f861f7294ac47f0f9a4a4e1b48800a52312dc276527b8f9a200293ac5ab01a947f61a191fd05dd49ae02680ef066a49660ec809ea48f213c8e85243882a120423f523fa41201b2445c0810622095c445522384ae488a91ec4c309821eca91ac06d23864742919c80b224148b640687cd0d3a2002913c8a9113d488e93d82eea3e7095418d8274a3db05a48e843e9a22a173a1f0c3e10f560fa28f3c2a323da13b2174c05f05d1222e1a1888aa3af01f48eb51bb80be46ea8edc05f23b5475606d91f2a273019c89c51c5810648fa40cc0611031457e0f891d48963017c25842ed81020bb28aac58b2389450e1a39222927f020c919493d8106496249dc351248d24e62c891e692671cdc8aa492b8d02457a494c1f124e92496033926a924707c491a492183e2489a48fc5892479247603e9242923314948a1407180b601c2036c05b00d901ce02d807280df016c037418f80fe063a14ec05f0539023603e808c811f01f404742ef81020bba0c8c07f0321064e03f819289df018427744ed80c213b2044c07d011114be041852e89d7018427544f380c213ca278c06109e10a8602f82a0854b017c15242a380be0a8a0afc05d02bd056602e815882b701740ad415d80ba05720abc05d02ad14c60418530811701f404542f181020bc2299c0830a6522b649988ac90cb24f4432481d92562072488c92b122121ee495887a909b24ac4264909927248b240bc939102d233649c89189197233446548b9919a22e2453c8cd114d21ae466886a920f242448348f9921223e2476c90911d921a64848868921f248c4874821927e2082486c93f121923064608920922b230448a49039182240a473c8c111cd2406480891e92272404489487d920221f247fc91d11fd21ce48e8872903724ec40d4879927621e23d2c9290f49208649287a4802b208400a481d903a005240dc81b0029205e40b80148443038402d8220a4af017c92b51d1821201748e851918cfe4642944c1ef25114a3e3e387e0a2bb01448ae510580ce441288fc0fd223d43b603290ec8567019415944fb80ce13ea03dc06300f513f603384fc89ff019c27f44f980ce13e2899c4c52265438603290e0a51b20343f5488b91160bba945c6e1099d0886110806ca51301fc08381b3031d4a1e375802aa50b15d42e5482f905e24ac44b83710eda0dd2941c315112947ee07191fa83c7205487941e183c61fa40f05281a392225a93fc81124fb1f1c3ee527ba392223a44ac34701ce120c1b8488d912a223293cc815088643ca90dc1f900be0f3490d51278d82449a280c0670a0149de42988bca3a703f42e551b7a3ca22fe48088be91071f943f484aa89630d440fc8417236e117c441892b117912a625887e70951238646088e090b724e442d42e9a36e0ba48e952038b4215fa8e4c92b10f609d241ec0e70106480c35b91c9107949d6082816302ad49ce1059266a4e31b342e7526f821600aa421c04922150a7e02f829e817f210c05f52038b0e480a910c05f244149b602f83cd23b549ae07f92698b3a0352933c0ff24cb167c06a51d7a3ae02321bec37d01a9498e3c985bea4c30204902525f91a220aa469c85d11a549761fc83e2a4b7)) (q (ReplayFast.packedGroup 6 0x354a0c8d5ea87729bc40687b510021e24a1d464fa6361d7429582e70c9e1062a0cce670ece383ca0c841b286b50d445b543d8f721ed43db8e6314de203440288030d461a843c5943b8efe035473387671c1e1714733864b0ed2313404a8fff225550662e2864b03162f1c0498fff28314e5621c9394a873018ca1bc24302fd50d647c865091e723cc0de543388721faaa18c7cb100150be2ee942d8faa1ecaa15c815228d50a63e483fb0fc1509e33d86cea6531f3c2359328a84b179433293810c3d508e2ef86c10cce4c049b95421840a4ed29c1c6df254e4e0c3ad541f8a7e16029bbc6f90dee01549bb541d8dbe0bdc3ae541b873204cc1e254198cf21714049857ea82f013c053541585060f1aa09c31b1f4150462ee869d2699503e12184b2a81b1a042bf4fcf9fb23f3c0da8f68a8170e2c08d83aaa81319dc9af51858e6e1be23e0c7c12309500e45388eea653203c40250518d0a1942387c70f0f6540964058fdb88224a3a7d6c58f26513e567d690509f173e2ca018fdb036e3e527c5cf8b2049501e34e86cca44f1eec1c883ab244e0f4aa02c7bb072211448cb4fd18fd212ca7c5cfd103723e2aa01c1b3036a3daaa00c7c710161f827d6cfad036a41aa9ffc7cd10094ff68e18156a7f7013c05153f991420c841d7426984d209ac3d953f781020d0c42253f5a6f6112c05052538b1e12ec27992530a65205e02f8255102d4fce2c984bb0e1213ca9f8c10911a94fbe2a585510ce64e229f6c0830b2224229f5c351040247c29f4c0dd01ce3a629f3c6b30d6e3d529f2c139078d4f8e3588690a7c3082421581a6a7bf03ec9eec20501a94f6e07d93d9840e03529ebc5ab09fd4f561ab8323216f097418250aba0da42ac85b820506b6125c23f53d3808e01ea9e8c80d0d914f3e2ac85551ed94e969d28413040a091c224824f279b19ec94653a5840a091c127867b0f8e20449d2843f0fd54c4e98984eaa79705b47ad53c980ce185a9e3c5ab10014f1607e80ef1ee54c962c4850f264a13c29e1c74f23f93e6e1a183451f354f0639382b2a77f19ec40887eaa74b081423f93a5018a093a9dec69d0c31063e0fb8109031d4eee1ad847ea77348fc41d52d781b200bc96986c10b9206c496b52a9807e4aa29dbc74f0ef54ed61b080d4a76704140848f5ca76304440d753af83b2076c3f553ad918a121a46ac05d11a9487e08281b703ee063c90f8158a483490490c53ab86264ea612c9218a74f015401553a588fe0da434e93a3901a20029d0c7d30f6522361a18371111a48629cfc34304ae0c44177539d8b2e1c0c27653818b464e028efc1f123be05729cdc20908560d8423f5399885645b29cbd175118d4e56230839b085d4e4e340809d03d54e4614183bea71f04f420083c0a71b19dc3f5538b8cee17f29c4c5e50ccd054608581a68297054400c814aa70f1eb437b53858bbe17f29c1c3630651173607985cca703131427d537f8e8e1f729bec09d067d4dee07980a2a6f3013c2b79377897e139a9bac7af0df94dce33893718bbe17fa9b7c53f26054db62ef8602a6d70a441e2536988020f1a9b3c28b07854d963ea861ea6c717743005361902a1b229afc5dd0bfd4d0e26f8604952711043f54a8f87260f0a542c4df0df929e645a9175229d29a63ea83e494ab0bf48a64a3b91d622d250cc6df0eb5271e339853f0cc925ee33a897a934b1f5430c497b833a199a4b1c6e30055251e5498a3b12c6203c50c880d150a29a445b8869267625ec54987e5128e01fc041807d0eda1d944d28a8f013a271c53c853f254e16047c782fb09b6138c0cd802a938f258c4078a19101a2a1453488b710d24cec4bd88f9116a45d43f2807f01064d0c32a93330f46295426f8603022e050c1d589c6a69705043014a958dc61b840154a6992c629a43f787f3152601fc04093430eda1d944d28a8f0dbe1ecc3ae838905fa4d2a534d34312c6202c54a880d150a18ac534934d8f9a18629a1c963101a2a144058a950c6e29542ee862b14d128062ef866492c74d345498a0111f622e44b18a850cf21db44d287eb00fe020421e844726854d7610886cca6b710f43f55359a42a121a115c23b045603529a7c14307894d1e1b4878c94032a4c4b18a8514024d1c53c934f14754d5e09181bea6a30a2c1df534f9526258c54286990eda1d944d28a8f0a7e1fac3348665089610f497f87a90412201251dc76b14754d1e4b18a85140201fc04193330ca6195452a86850ba6176453487cd0c2a1b2488785fc940301fc041866f0cee4d1a4b1c07f010628044b188b711f24d3a4b1ca0112c625ec340934c92c7280403f808312c6286499d886322f64d3e549876b147619cc33e934794f24ccc52a5339889e121a4b1ca01267201fc0419347100a1a144b1886322f6194c53c86732699258e3f4807f00fa06fc0de8211042e12b44b18401138e048c52a867d269b28ec3b58a9294034d3c500935112f601fc04087eb269a26942239149138e28641c6933b083e4d568ff8862a69f1fac21e934ea6a70bf43ae53518fd6112c9a7c9a5269b1db4549534b883e28029a4c6df0df14d1e03f8081089e10742328a00a68b0bf421753439402271c9a0c38d083d4cfe1bf84aaa67b1ff4218533b80fe01f499b53398f9a29a43e1862b15294cde10d81bca66b169c3c653338bae) (q (ReplayFast.packedGroup 6 0x425a7e9c52521193afe292852921b13abe757806700c63af475f8ec38a4a3fb275fc06300ce3abc75e8fef1f92033406094790d8205fc0b6851f1fd64acc4ad862312ae4dcc761928500ce3f4c75f8fdca567018c0338ebd1f9205b4360817f1fba008c00b94090d2a139c76185751fa63afe0f08ebf1edd3abe2898eae9d87033406480c1003e06bc0d4843f250a4c5a760c0cd0182172a75fc1b512913abe0318eb91d864acc75f94910f8e20443ee850b0a0a532c7608eaf1d753afe39980631d864acc75f94c728f25312a63c063298e05fa75fc0631d72142c28885051d823b1475d94cb1d5e257c3238a8a9d5f018c02c8023002e1a54a0494c70d7e442437a84e71d623afc75985530aea5294041858f1d26475475752b380c63b0c959949700c63ab4a6394c91d61532e03180651d6a0d1416b8eb6a99305ac306895aa98f1b04a62c50b1d814ace0318ec31d5a1ccc9598eb10a16183476086c114c54ace03192b28e671abc39951d580724752a61c7ad0f4e186a87cc01f002e053487c8148a9830d449244733a922190431a862914ba3b74538472f8e661e9c39754bf9ebe52f60f88f5aa18b14a428990c4a977003427954b983ba027a521c06700c6142c52185251e594b160dc92c4a04f52e481381b71f2d52e60dc81b31f1952de42781569487149452154b580ce400c0b28fdca5d715e497554b38bba4af2a58c53f0eb552be1e6835123bd290e28585b52922019c03186410c6a190c35b8629148629c452e89691dee19f40bc935ea95b019403380631e260d4c1a88f4f0ffe3ce2a55c09d0b0552a612a9196a94f07dc9f854a58192007c0d4944b035d3b763e694949d2f3a5c74c81b71db93a5e0dc81b31d2d4b1604592c5024d528e412914ea64f004c0029326a91310fca4454a1944e048c4ba549f90562344275549da45220ac14d8908a62b12dc98a549b80ce0194031850b0a4a3c4aa4cd4990c4218d45145499945a188c5315491a46610443e19499292e5254a48549992be525c4a994950c6a255aa4bd4972932298c3218a28a93318b43188a2ca92f257c4a9862912b5525603394938bba186aa48d4910c7a18e4516549194a2190c5134f3b881a48ca77dc4112465277e03380631db218347a543f780c63b6420783f712b6277c0b58f3b09263beaa47c16b1d9d5236a46816902de3f1aa46cfd902ca4002a45c2a510aa057a79dc0631db20f3479d539388964e4aa44c675033a0792a43c36b05bd43e622490f8a90b119421c84aea90719d43f5548185224dd41df492b88822a4c49584b2a8ff01941c983e6a8fb019c032947b8dba1cc2a3cc0cd0182173aa3bc46b07c151d641888d70a1e13ac003806ea8e71d5c3ac872a88b307cc22c5197868a46ea40cc819053d07e60fb81f9232d46568ca8486a8e31eb43d8826ca8df0c34183946d873651ae21e8430a8d312dc28284eaa8cf0954a32c353053d518e0a6814728c319fc2fe545f8b7a4a6e94d88e4a8bb010c076807aa8b7233c46f5459a26a13eaa2bc5ab09f551562b79453897e1522a28c7cf1005223e40e888f05dd513e32f81aea89b027c051944b887e43e2a22c64d03255106100835508bd50fe0fb810902bd50ee02e81ff10894ef607781c5013d4d762f38e29899a1eca712c6610c3934961a582a498cb072c0a84bd98c9606c420a818b03563baa54bc1fd02bd2a4627280510df9193e0e681508abf193c2af94111522355c31d8d409523193c3dd92dd282211d4683863b19e927ae3b38cfa8abf105432792dd245a0da434e880d0f6e1eec9de89eb287611f454b8a911d161e1406a855f17b219ec11586cf0b8a5104712876f18c1157e32792dd245a0da43db8a970f7627aca1d847d15223a2c3c280d5277a39dc227869d101a1e7c3ce818b083622dc43488f90caa14ac632855f1a4a3892632c7b70cee391c31d8df6952f193c96e87bb0f6e48b44f5943b08fa4ef420a844f0f3e1e743c4877f1cf631945ee818b083622dc43488f90caa2a5c33b8e4b0c7637e254bc52b25ba48b41b48a9701aa1a74406855f1c5234962e286cf265e44aa2afc55f26ba06f2632d2dd245a0da43c4877f152e035434e880d0cf608ac36785c5288228fe714876f18c927ae20a864f25ba48b41b4869d101a1edc3dd8a3f1a4a27ac3c4876719f619e4a1f82050d9950fe33c847f01aa50f612285c50d9d28fe9de864f25ba48b41b4844f0d3a1edc23e943d0cf251243c48a3f0ece386251fc6790cf650fc51f879f0ed251143f48749082a062c20d80d5116e21a4a2586d101e603fc19d833f04fe0c32a25c6790cf650fc33b9443042209040dd811d164951263b38e24a87b193c916869d101a50f42d086c8a87b203432792dd0d3a48b41b4847d287a1b2432792dd245a0da451f80d50d3a2034a23c0fd0d9928fe3b38a3ea883035411580f3288151163b38c36a8871d9c70254418896079c98b810b035d2c963b38b24a87f1d9c5d8543d8d9217149e480d4a77b193c3da85e5277950ee692877f1a5150662d38753099a152a327c80d0f6e1ee43dd87b51a2629bc731864f1caa1a64402880108f611f43c4877f01aa399c33787b90ece383c2e286c88c9f1edc3dc8e630f76344c3cf879d287a113c23d847d08ea357ca1d86850d421ffca0c86e50f3e1e74327541994de) (ReplayFast.packedGroup 6 0x29660c28a1fa9923bca4d7c3f70d0a4f2406680c100ce018c2e785132026182c0b6895b222a06121fbc06707ee26262898525218125064a081cc930b019c03185131266142c7ab49418fd60334060880d0b9d224628f852921a51aee34293c900ce018c77b93e71da6182c53141cd86d6019c03182d7123207347768f48839b14442898f56836b073428981b48c9f09648dd41b59d5e3fb40e6880d00ce06d428f8525219e3a64860449d869647a20dacfed1d5e073477286c1101a019c031851f036a42ec0c28ea309be3b020dac1cd0a52147c7f68eaf1dca1b0435d880d00ce06d483e901f21a603840f8849d0fd62244866864f0d32442486a489180ce407c0f8816901c20194a6090988c9f0194033909901960324245847f0ffe108486e90a70b261d3c448449d80ce407c03290990196030400f80170792248485a83f90fd60eec24e814708960e1a0dac1cd0a52147c7f68eaf1dca1b0435d880d00ce06d483a864f05ae42c2327c067202e019484a892107920f34864864f09161faa327c0cb019211fc3f58067003e005c1dd843f087a10840a38941130a428c1898fbc836b030406685cb0aa63fb475781cd1dca1b0435d880d05a215d43f581b50c9e26242258eab026e287c4cc84110c7626ba50fca0f0c761d1c50f4a0f941e0db452c4a9d8c5e188c52e49899d5e0eec00f80171311287e54e836d143d3bbe3bf931a9dc3038c033806520fe3e7c019831b27722472327c3bb003e005c77041b58fd60eec064806700ca007c00b81b528661114245849d0c9e051c8579091202241a47d4904d02c20f34070802f246906d603382d7202241a47d4908702da03840179229105a20e448e808b061e0c5c0d881b5213a1134212904c9dcb203403390c30a3e149486890d71e2a3b943664eed80ce3afc16b8525216507367f68eaf00ce018c0e683f71dde3d2428b8eed1e7d3bbe1fb80630a1614147a08eed901a3a6674c86d31dcb1fac753c179003e005c1dd81d5028d3a8e011801721b13a6601180170bf626ae33c84e687ef019c0318f2d0a163cba0e6ceaf1fda0fdc03380630d8207347968ecf1de6061434e94c8839b033406081cd0b95269e773843d034d2506060801729711cce906829e839b1ccc7578fed07ee07344a086c10d7e1aec0338063134e3b4c77b8f051e7e05ac020851d0fd6018c0338f4d05ae3c8c07380651e260d1476981f11e0a09541dd89ab1d3206c40ee843f1d4a3d0c9634e9980c6019c7a682d71e46030400f8017028e027c752831b130926ae1dd806500ce018c7898ed30196032400f8017285610f4225864f028e3b9c1fc921b08fe3ce24d3c6c10d76032c064806500c6007c00b85050a223c447688ef51e063d1412a860d02d60b5c790834522260eec4d3942b087a112c32781471dca0fe490d847f1e6d269e0608063002e269c18d94b91d45269e34e899c92830b4435d80cd0046444c4a081dd0b021bdc36f86990aa1250616883bd003e005c0a79387271507367f685531d5e0fdc36086bf0e66007c00b85670aea269c88983bb128226ac1648e991d56262406580210896073421f83051d4d3aae26f90f89d4f018c9f480cb019205841fc847f1d4e3bb24d5c7331d5e3fb41fb85530ace15d44d3894122260eec36080cb0192030400f80171de226ac3278e99070e0c942258147019603240b083f908fe3aac776c06700ca018c7698f131dee3a947738f1b1e7206d49104eab80ca018c02c85111e2e3bf47a98eab1e123bb479e83511ddd3a6603380631d3126ae06580c1003e005c21f843d028e0e1c0b089aa9de3269c0328063290d3bbe041858f23a93a9e03280630a223b6c78b8efd1ea63bb4306834503e2020c2c793f092831b0435f86bb28663a9c4a083bd003e005c8898ee1888a102c0a34ea780ce018c889849d1d333ca42888f22934f15d42b385531fda3abc1fb86c10d7e1aec39980c900ce019403182d1134e50cc4a09113091612743278f1f1e463c347788ecd1e4a3a7c770860d0b1e036c49d494189020dac4a08443067d25067a1806327d2032c033805900420c144a08e991d4e3d647828ecb1dde3c1c0f88f0b0b1e471a7acc03923c60232785c16b03e20892753c06500c60d141a18f0a9d33018c9f4806700ca01647528e991d4e3a547cd81f10b1e46d27a1c0cb00c6008418783051e863a6c1888e9c934f3abc7f683f7003e005c88983bb134e10fc4c4c4df029d26164c2841107f226bc4c48f278f76277e8d391889357019c032806300b23c8c7868ef11d9a3c9474f81f10c1a020c2c780db295e3c7c21184211dc23c641a593f0934f3abc7f683f70ace444c1dd80cb05ae0084168857500c6007c00b869d09be053c2258305254e269c4ef80631e4e3d0c7ac49a793561d944d34f5980ce018c752860d1d293d0e189831b1dfd3c9e5378a1306da26724efce9f1e020c5c78c43f7819a030403380631e623d2c9e489df0a1614442828f551eb23d0c1688f1507ee1f9c40a82d71426172c5378f270aea0db419f899c9e2b008c00b85730bf6139a1fbc06313be4f240328f1501920304366817912b6191c53883f7048e07543f552b3833a0e6c2185077a0ea143c83b50d9a1f2139a7f7c73329222a2c31d8a509fdb1ccca488a8b0c7618bc5288edd14c53f7603380652936)))) (q (q (ReplayFast.packedGroup 6 0x3d2c36191248fb7019c30b94b31496062c4fb843d0fd6129436182508aef019c03185770af23d2428b8f3e83b325e4a5989768323018c0338ed302ce045c77b817f0366252201fc06300ce3b4c0b3810503ee0564428884b10ba02247528117019a06c40938191007e00f479f8f0528aa3d1c3268f4b03b205fc4ab895b0cfe4d7a0ecc06300ce03340648023002e076c0ec87eb094a1b0c16486ad1e464d7c50784e7013a2662044c06300ce3b4c08280891dce07dc9568ee4811300dc03180671da604140328f130192007c0d481af0362049c424884d109e20ec98281591e7202ac21580891d5e3c6a176c06726e6291c30b8695292229443208a5c831f06d403180671da604140328f131e5a045c06480c10046007c00b8eb51d7a3d240b389190c1618bc31185171e963cfc49487db0da6269c0c78f39260a21444258ec505da3b9c20481a726e6198421e944d25750bb603180671da604140328f13260a21444258ec523ee0d4406080171dca3a94935809f065a3c141878f1b04aa0bb2772c037036e049a762c06300ce3b4c08281b103b2049c01b8ea4831f3b0c24f806300ce3b4c08280cb019201644d58ee700fe063c23f83c90d3252b43ff8f4f1d8a16340ec91d901be3a92762c0c90182091c1fe8a811302062c503418f80c6019c76981050182005c20a843d289a3a9401b81b7031e049c426885e9357032400f89aa9d87018c0338ed30192007c0fe81f71e723b9c4d5c1c70846069a4d3c9290fd51f6e03187db0d8605fc4b449298046005c33b89aa90df018c0338ed303e204140328f130196032402c89a7044621c4437885310ba24a498283c91e72122c23f841508464a2477349a780ce018c0dc8ea5019203040338063003e005c0d881b3134e027a75ec1b500c6019c7698eb51d7a3bdc0b18105022e033406085cb0aa619e40bf862312ae18142ba8ea5006e036c9624ebd80c6019c76986c10c163d2a75dc6f71d6f1eb43014eb58c5218bca488a8a9d671c1c1a280e7266213cc0068013232d3abe1898ead862e3c8c1648f049d570d141a58f189d4f0f344904ea382d22a76905806c94b320ac0364945863602324a0c6dd0ded1b2e22582468d77095414e44a780ce1eb43d3861e8813032400f81af079f10fc0d4432f9d723f9c2878fe883ab1ec43d5861e836b03340608023002e075419781b5079e15cc27386770b910f3e033806307970dbc796851f21750dbe28985051e5506d60ea81b50d0a4f24011801706de19e433d867709ce007c00b83cb029e05242048a9d148e18ec53843cb80ce018c1e58ebd0a3e3faa1e5c5130a0a3aea1b7c32f03aa06d434293c9019a030403185c90cfa1a041e5949706de05fc20782508797075419780cd018217243f286810cfa06d434293c9003e005c87c814f08120dbea4c8a9d148d0cbe0ea81b50d0a4f241fb8941065e0dbc1e586bb00ce526428f8525219e406c2fd860b148d0f2e342832f2792018ca4c85130a1618242828a470bf63d021b7c0c90182075c0bc8248865f007c00b86d10cf619dc0bc814883ab06d40ea83f712820cbc1e589850d0a4f24031850b0c120dbca4b8a6302f2129a1b7d3c906dd0f2e033806312661a149e48f491da63d34358860b14c60dbe36486cb0fb605e4538864712b50cbe1fb86852792019c2898525203605b4305895b082205e453886d10c82298a0eac1d50a2606d419781d506de51e434293c9019a0304033806507963f8c805851f0a52182c7539095079e42621e5c1b5065e07541b794790d0a0334060806700b20f2c7e490110a3e14a475380e3068a405c80f82d1222a172c80490030ace00cc0ba81f5203201b49f6882a879706d419781d506de51e434293c9019a030403383cb1fca42c475385290c1642d41e7c5cb1d5629ba1e5c1d502da0d140ea80e3036a07fc1b786852792221c1e783cb0a52182c4ad8411080a29c48d489c09257038c1a2890911aa20ac001806c86df07541978067218a0194031851f0a2642ec37a82dc83ab0cbc0da868527920334060806700ca018c7518ead1e3a3cb47878ecf0b2a1824282834503fe3caca3c85cb14de15d47508a590aa60324060801f002e1b1c88a81d506de091c495814686df251402c81610486284c1b6836f23ae000c46a4eada8f206d43428ea31d4e4a32755c2d10aea0cfc3b6899c9d4f1f9c75386cc9d470cbc0da868527920334060806700ca018c02c8eb71d7a3ae47568eb50b2a07fc30783450a2214147628ebb1d32284c2e58a6f0aa615d41b7836d1d26475c16880391d653a6606680c10b9e26be40a87eb093e1b32197c06700c60cbc4d78ebd1d72144416b8ec4935f0cbc28980671fce14a416b8ff09283019c4a085131d8525060338063298a3af2197c1b512820cbc0e683f6894f1acc77c432f8fce0dac34280cd01960324060806700ca26bc74c85cf0d9a08440ea84a72236091c192843d065e0ccc0b093010a26404c8499089213e3ec4829803304aa0d2c06c923524360f248554e998fce1a1406680c11d3126be3f38685019a03044d78e999d4e49c24d7c7e70d0a4f2406680cb0182019c031801f002e3cb4767860f0b9e1b340ea911b12f2111c21e814f28464c044fd8a6103163b8a4a0c1b50d0a4f2406680c100ce018c4a083f7135e3cb476785cf222a) (q (ReplayFast.packedGroup 6 0x45c4c4818328f21b049e48191218500c6092803f036a03340608067031e073402c81730a4a14a485990b50b96019c2128fa901b200c42a9808b105a01b2045c0d900ce404403290910062007c41c808b011a0b440d881b7210e413418b8409213a4b8c9f083cd215d01660e68125036a00fc018806708be059402c816f084a3f748fd882d10f20b447e98255063a09d20b7c067019a030400b816f1d7e17249fa911480b3117c082816501c6045c06680c90182019c032805907d23afc25285770a52426486a834523f620ac416884f10724c14866849325ae128c86d45778046005c2b3910909a74dcc27344a58a523f121f4c45f02ca00c403383e91fba47ec416887905a23f4c8f985251f810fa606680c10b96159c2a9816501c600c4036882b105a213c41c82d11dc20d141f4911f09490fa60338021011602340db8945061e0c4c1f4902d2732420a252c06700b23f0c7df84a383fe4fb222fc0e30062019c29281730a52406c036901f105a20e42128f831d82154c046831b05a24022212c0cd0182005c95a857527e90fa603390092116041498241cd824a00fc0da806707d20732207c36d09110fa60c780672162019c06680c100ca05cc28f9017212a04148fd882b109e173c033901700ca425498290c9222a1b044d590d120b607ec97241d985921be20e6c5250a3e433a0c7c2d70946019c06580c90182019400f8ebf039a063c12392d302c2446c192843d07f2069c23f8ff90a52426480f90a725da43320c7c44b031d073606680c107d1063e25180cb01820e1a0b7cebf0aea2242092c03f00ce0494836816f20d214a416b907c82df06d4033812520060414032906520da045c01f94b50192007c8fd83451056483c427930520e605bc0d8818f1f2e409c9f081a720ce10549d5418f836a00fc092806720da05bc0d88117296a019483291fb105a21e401880c1002e027c050818f20fa149c290907b0aea41d20c7c06500ce41940c782d120c5063e187825504e905be0339003020a045ca5a806520ca47ec415884f260a41cc4168879109620e40718031024e17c40b7907b031e41d429084d509a641f40458f9705a2418c40b8083128615ac83c418f80ce008c00b84e70aa615d40458f9682df0194033906501c6032c0608023002e00842d8851b0a4e41dc83e86f509ce418c2a98255011609d47cb830f062215e404f9067060a4e6421f81e4824b00fc0338125031e07340b781f10a4a406a0b7c03f036a05bc070803100ce01940ec9097203642cc08291fb10563a8c42786af1d6a248a0ecc03f036a05bc0708031084a2a720e6c18f007e03840da803100ce0734212840f03b2404a207c1cd084a00fc293818f036a038401881d9081d10963578a42881f019c16b901e839b049403381cd2181063e092803f036a05bc07080c90182019c032801f002e06c40dc81b3031e425c80d8fc120be07c404f81a7061e10542078331064e4234852922904aa0d2c920440f803e03240d3841500ce406c0329097216610248fd92491056432c90793e127524292204c067003e0d141a8834b215e4f8484e41d983e23a8a0c7c525007d049606680c100ce04940f881ef03ea3fec80e818f08121a642e7418f824a07c403381f5203a444ca3c4125819a03042e7803f036a05bc0708031024a48fc43841258d5e00fc0da816f01c203240338065003e088c0d881b9024a3e7c8138f83034e063c21184251f764bb47d1418f836a00fc09281b902de045c0338f8300c6444c7e1817f27920642092c1b3036205bc0338063022e0324060801f002e02842ba856b024a063c0d493030a3e405c88990d102fe0646305895a831f019c28f905a824b03040d88017013e06cc0b780e100620324033806500b2007c1968335087a069c82e902d207e416c8198ffb097248a40828125105900fe0338063036a3cb40c7803e811f06e404741258102096440d408f81b6022a044c7d507d500fe03180671da603240608023002e059c01f85f10c6a17d431d8f3f09ce0224092808f0cf20934124840f1515049603180671da6059c08b80c9003e05fc0c8895b12be3b9c30b86950351023e04787eb094a09443618811279229c2047c06300ce3b4c08280651e26032400f849f1d86056442b88bf011e3b9c0d389ab082a3ce41a883cd08bd023e03180671da604140ac8851109620e4011801709ce154c0328f13018201fc0478ea526f215d404f8f471e920cb419985871e463aac07593f0811f041401b921f036e023c0928415061e0e9c2264089807e17c4011801700ce018c2fa8f3f09ce154c31d86351da6059c0828117019600840d8868101123a9401b857703b23b9c0f481f7087e112c0ac830510a23c6c41c808b011e0374756457780c6019c75281171dee07ac06d886e83b3071c3f584a503b21a149e4895b046e52620ecc0c90182019c0318f4b0d86093c77d8a8a8113008c00b84e700ca019c0318f131da64de42ba809d1e8e3d2404189190b0e0b5c791834501d623540f881f71dee4ef4773403f80c6019c7698167022e032400f82ed01123a9401f8ee7035207440e2817f12ae4d7c4ad403f80c6019c7698167022e0bb40448ea5020a0334060801703ee0564428885d007e028404f819103b215dc3ed8a4714c218140c5945513f63d1c21e94450fd6) (ReplayFast.packedGroup 6 0x1d945185011804628d2505c023141528c60118a30a017033c0688fd2a013009c00e814ca0071d9473f4ffb889e0f427fcc44b013a3c327f8c5e700553fbe11380d49fdb13342a84feb901e20027f4c26725813f9e2d383631fa53f963e587349fc7133425f86f69fbb09ac12e86f89fa70c3401485509f9318dc31d8dee9f8b18dc31d8df09f7b1b747de4fc38eca393a7e0c5831f7f03f42e74fbd8e8a1caa782c4651e093eee9ae85509f4713442fb4f9f84360702786c37f1e193bd631c8ef49f3718ac3208dd09f07048c7c14f9780560e8c494c5e90f65246649489189f07086c7acd1891eaf4e5c2444f5581d648e27a9c4891ea348543ec4f4fa2ea23da7a6c2d109553c164078f049e974d0413392129e8f1d946cf4f4589d21c2a7a1c4f90e693cf61bf833e9e731d1437c4f3780aa160a798c4e31e5f0a4c37e4f2b97c2048c7274f2984060352792c4e30b053c8e02a833e9e431d946b54f1f80ba477a78ec76519653c6e3b28e6a9e2f0a1c37e49bb804626ea78ac6350c6e2e92789c6350c6e37ea788c2870df13c36143833e92eb008c4ba4f0b8046289a784c21b03753c1e131835f06193c1640388050f962622781c0c501860c3401281a69dfb1f0c4024ef98436370277bc6350c6e18846f44ef58c6a18845874ef18c562ca2776c381067d3b9e31b862119793b9631a863719353b86072945e9db707d48fc487181ca21c276cc0e528e93b5e2f289a49dab017c9f54ed38b164f8a768c0e526493b2e0ff931e9d93165c9844ec786a2486a4a2c03912893b160fd94449d8719cca0f4ec18cee508a75fc1ff25f93af61ad93de9d6b2034a034eaf81d24552756c0e7228524fe2c9893e927b163c49e493980c224e2540c67515010fa610583e89d571a04a554ea988824e3a752c36727813a8e07993f4923b036448e4ea18872458274cc709128d284e4078a12941f0e545074891841622420e6c36103993a5e40592969d2b082c9854d258eaa45c25ecc80b23052a761af90f495171c2440c4a81833a19a2538c6670f6210d2537c07f01024d02535c0c5018e0c1c014854a94cf16b4531c36301a929863d5842e94bb08f4a134a51a2f61952525c7430fb9290e1cd83e2943f11944014a1388d65142507c43b085d21064208001001a4c4a503c7cd25a127ee077925893ef1ebc39849cf82d253024d5c7b107cd269e24993a4933b0e5421d843089df12dc2774999862222524c4c5a706c61d5c3c64819a64e20624c2c2591a4926063e685e50d4a18524bcc6a5271125de406880492d301440a7495f98861db4725494b954a2a8c31d8ab0929319dc2ff4933a91a3b3ca46816b1de524a64948932928710d41919164923324a448c8f569253144c75f48918226513a438c5250d6e1702437c85502b9212e12a83510539212607693109037177c3334817841605423edc7b3247a1ba401546cb897a4412363c71528ad1b16131916a8d87010428c84d68d7f4bd423f45f5888e52022bbc6eb0a7a1d6a252c25b0565128e17e833688bf08d4222880f095910961a380eb0f36445a176c879110106d6027809e82cb189c31686331c8900de024807a80631c24a324023836a00c401b80230a26018c08b80c90182142c28285111dae3b4476d857702ca0b5c76a8e951d9a51e4494842527923a6476c860905da29c440886cd0fd60b44765831b133a104436542ed80c6032400f863b0c8e0bb44ad8a6102fe193411b81a91d8d109603181170d82444c0bf8ec905a205c40dc8ecb12920c6c225894a88131a040f543f78cfa180a0ecc2d703b10fa633081a8839b1084194419183e2039c46a418f87924e6a065c0cb0182102c1c3416f8bde1eca011c0310a2600c40da811700c6142c282860d02de3d040c7802314c619040e640238046005c0c88edd09cd073601b81cd292d063e01885050a16018c0b78f41130a06d40b3860d031e1d1c4948063022e0324033896914e205fc11b861728121a54361898114ba2a043f58bd90246281c21d89ce831f00c4282850b00c605bc7a081b502ce183408b80670c760bb40c7836f8d3a185a0c7c117019a03240608063003e005c4ad8a6102fe08dc4bc81a917b23bac4fd921f1d52515404f80a11ea210f432690f30d863d520b7c1b502ce00c4288860d006e045c0b78211031e0dbc36386c50d8250e49e48a13082229c431d8a470bfe1ea41f48487089e20121f4c8c712621f643db8a6710021dfc535876514dd0dbe06680c10b9206445318641039b10445384191a9663fba0c7c06712b6185c360819082df059c306811700ce018c0bf895b0c2e064435f94090d2a05bc011801702ca063ca5284e68323257ca48864112d1063e08b80631d2e07844a4416f80ce256c30b811726c6255c31a869d12bd023e40686d2807f1ea43d883ea806f06d401b81670062018c2898ece806f0fdc031803106de033406085cf0322154c0da8063007e059475080371d9e04140c78ef302de07c404786071076214c0ac418f807e00c40da811700c61b040c193c9031d064601f8031036a045c06680c100c6008c00b85c909ce50240b786c10306063e798860912b505be031803f1d9e00c40da811702fa287a0b2c0cd01824a12092c87d04e9022e0ff80598c1e056201fc513006300fc0da80670062404c0b2812500c6))) (q (ReplayFast.packedGroup 6 0x1d742d390750a915346a6e8da095ff534431294d10c7e2bfaa71c5eb0a95538665d862f1931537e3198b32a9a336543198afca99f5344a67863d0c4e37a229ac535225553766d4862716113ffe2bf85359ffe14d489854db9596191c64654d9a9b218ec31f8ab6a9b330743238ab8a9af535c31d863f1629535e6ec864716612ca631d8647165130ee61d863b0c4a307a61dcc3b0c5e3072a6ad4d50c7618946f254d59bb218bc71954d39af218bc6ca54d19c6e2cd43188ddca99f2c643118b3ea99b008c4c854cb833a19aaa64c2a907cd531e33d843f2519531636486d30d4208aaa5cc4bd09f9368e2eb85d51b4552d611b8eb49e8b1dcc7a252f388ca4b728b9c80d25e5269e11b89a688e311c4239843f1cf6067487c91730042035429b8697150152b621f8479032a10c2865c5d7219552ae2eb85d91c6d490623b9241085d52962e285c301a9526e0ce8430a933136430153bd8faa4ef2a48d17b233552363548800966f18fc3128b36a807500c2fb53eba7d6227aa40c80b1dfa520435654878716047c1d55397a3324e5c1d5548190162f642d68efca8eb1694356545f8b4e38a42a8527580ce49d2962c19d258951669788500a61300a498453e7a7ce37443168b0ca7d34fa46f086271625458e5f7876d19a539ee73d895f28be51648b1545f9cf6517c4af54658c863772a2fd1b528b328fca25880b0c6e425a7d1c5d7078a1bf408b8fa2a89f03442e4544d8c7a324aa22c5e70501508e0698363284550e62d686aca847203c50386ad100d507e3e58802a80f179c83253fb804628ca9fac5a50a994fc62f387b2a7d745ec32853e98c4618f459b53e78c52190c59453e3a7124f7e02781e88fbf10443ef5089871242228bcc46522f14f062d2854aa77b0fe41f353b98ca24eae3428804a7531eac40153a58816061a9d0c21d09114e3e3e6922088bf102c22f538983ca07a407780a2a70f006c01484e6a3bf1b749d05155a3be45529c2c4db0df94d7631b8a2ca64f4c9c976534b8c6e18ec31f8b1292bf257c3b287691889340e3dd87b71a053c9634080991e494ce6340801d0132138c81353278c7218f46f953259a4618d467b531f87161eec1e8530ba6163662988ce730bae3912772cee51936333431a8cb49dcb4c44772864119194c46649863b19594c2e3208d78a5eb340431d8ceea5db2d3c58c8635166939be3b28e6e9f37008c4a94ef7a5ea3bdc7cd92eca61300942f7918aa60749c421752f5a6124c0c97a53099c5e39143178dd4a60b390c3b28e40a607189431d8de0a5fb03f486252f59be6188c72f52ed9c6e18a46ee52e58eca2d628b2c6e304fa1bf273dce7b22c9464633f813723224fec0f452d78c56323a969c54d25a316942d390a2a2cb19fc9c29164a58f12b416484aea58b10fc8b58431040a079295dc67f0c094ad69388430a55b16b489252978c8a18ac3208b0ea51317748325285a50a18cc3238de0a50b2c4c3178b36a4e30e841d1802aa4df1b8c136517988621eac8bc5083a1064882935c4650959459633f91650bf945ae0f281e901de093a8b2ca3f0bc21ec43d6843f0cfe2a148b2916b204f409c2c052598e8e3a5a8bcc80f08ca45e4219924186c6200a91fc42f1a4a1eca910c80f08ca201290fc7b10f52486e23a83e4a42b12fc2a5518b87421b8c3d94e7b89be28fe51f87670ed21d9461b4c5398a639ec3b48c5498a71d946295097a1661da48c55091a12e4242905c2cd0df947ee3b48765180147e63e982b10dba1d1439651f387120ea28f4d1b522c5478e37186dd28b1477e3b4876718654756398872d238f16ac27c51b58ed21d9462d51ad873611d421851a1873611d4217519d918a12228c1cdbd0eda30528b8c671270930d625f854e947f28fc3b5876d186942ce748876d18cd428e40590a29e0b10e4782880f2165314e3b68c52a2d7072c302516398b21db47425161842e06ea8aace1d0ede31628a1c62b0c82379288dc7d30dd21eca88bc04b01e2027a889c4e10b0543e621a9163086143d61cd942e9ea7086c7a950dd8f5e10ba86dc6e304fa1be286cc7d10f65435e1fc8a42a1ab21a48ce47db8fa61f6a869c6710bbe434602a80510c0543361cd87c90f65432e2ec8c3aa1930e6c21b50a586d6429272bc5d51cad431634091ac94870ac452150c385ce0cf2860c025060d42ee077809ea16b183c7ba50b388ca2982489c91311b142c60d184790cce1ea440250af921a24b2855c2112671258e37f86f909c6258a853c6630f6542961088488a1471f0c400509f809a029a84ec2430d9942661c583a89c53132c71450978ece1da461c50958b4e0352849c439073611842184a438fa6290a848cc670ede38aa846c36b066d422e2cd86c8a11309bc1d450878bda069433350838f563a8283fc59b0a9541f623a87cf100941ee09191a10bed41e626285a30a9541de1438336a0eb12fc78b4a6194c22012839c6251cb541b68a6842f041206a2516c023145941a62658113226a1542833c67d0ace166c2fe85e10bbe1542832c7cd0f65418e2cd85ce9fa703140638fd2a0b7031c2a8504d8fa21cd279ec4431e7940ce098802aa05b06640f450278aa2166c2c14aad84362ab280fc5fd0bfe12fc937501d804e154280dc67d09c24d2a80cd3010d99405e320862f1cb5404e4058efc9463) (q (ReplayFast.packedGroup 6 0x5d40b58eccabf700940a355f982120562afbd4ef028d57d65498146abe711140f355f184d20c12af7c20908564bfaaf6c5a528a557ae33b86ccabd309a48b6522ba4560dc2af3c8150fd557963068158abc730ac3b68dfcabc3030c06885caa42b166c90a55df8722106aaeec20b034d576e0438cfcabb30154aebc4dd00555756040807f1f0d223612b83111119222e7b38f6111163d92ae9c029004e0e9491e525b83e2496c0ab416382c63da2ae8c34306e9573e2b385ca97272f44555821d17254ae607492b8ab9b168c2628500922b1c14a338889122a1d02ae5d33109da572600680132375571e3b687690ef13ce636e8f38ab8b14fc82c55c38cde1a64333508b8d2e422c33255c1a2ee46aaadfc67112f155ae121869d2ad61b42adec5870b7d4b86203828b2b7a0efc3f392e10df156f63d786f8ab6b1014ada55bb855e0352adcd4ff005604ac1e055b788760f12373c6e709ee1cc2adac28b21b6444437c83c30986014c095802aab671eb4333866b099a4f02ad8c5a50a911e963d887ab0c311c2e3d2870aab5f0dac171446988d212a2ad3c4412b4d56b636f8f38ab57151c33255a98bd2186a8d2c3ed2349569e1f692deab4b0154a8745cd8ad61732ad1c8110fb90c0618082f51cf5568610180fd23c1567e10181a6a4c703ac931559d839606a291bc05b246d566e38d910ca8d316243069468ab3303e4031820d24c9565e07a86d2ab2b0d7c06a55938b1e12ec275426b86120c14135875aab2307dc0ac449b8936123c3f552ab83fe4aaaac7c6df1e21563636f875caaff55fc462481b8ce2206aac5c80f2b13111497b53ab889e4eaaac3c0e300e15616137873705c1560e3729352ab0345dc0dd533d8f561ea40ce897b087e4cf2962c675258955fe459951aa8fb28b4a3e87cd2af318acabc557d82464622abdc67522dd55e60118a28aa370e3420d547d8f864042796c7cb28f93c3e78787091e5953ce33887eaa9d3183c76c54cb872211441e85345887a4d12a57ceb70df93c362218f0c820b058c082526b901e49aaa53c09d29d1527622494f29fcf19d4a654a5d902a29724a2c7571fcd128e21e84a281bb03744a24efd90163bf29fcc6752a354c6602f949ca3b3017ca5741f980ba47620f7c1ef03f14a8e0f9931885d70d2c95142e985d60ba2525c7c5149504160f88104a6272214418806d000a0a7a76cc1691db2143c89d89230022000c989519d80fe529a7abcf57229d0c7e18f93f923390dee1c1837b01a955de33b86d2aaab20343379554aaeb014c8b481489dfb1f0c40083691df955ce22593bea723111c9c855718f961e2c401556f8bb2062c328556d84de0b9c19c556b901a4b749168eb508de11b42d087e901aa03fc25955698246453a890c80d2241559e22387eaaacb014c27355638d461b3aab0c20506d21b24aafc0fd242155768d5955ba2ee453aaacc80306c64904219811103514d6612295569a534d643ec4cf999f21dac694538d901a4e329edc35d27b5555e237846d01a9555634c86cea4d710e49354fc99f9237643208e40aaa7554c748876b1c55554e3b287671c5955463ae8a9d0e694b9e9c092e70af5553e30d95090c3155361f282b707d5552ea328928aa931ea43d58114aa8f137c37b554581da028aaa1c6e109ba1bdaaa0c6ff0df21b84273553f87c20ad437c87af0f4e0f92a9ec2a904d9217642e882caa771da461d55398e4a1eca98bc445047a4c5a992c6850d9933a66749324aa6f1b8c13f86f8aa6b3f741865533840606baa98c053029954be0cd812903d154b61cf81aeaa5700ac0cc92b4a7e31f549f85507826e08dc36681e1112217fa14ac2952a0d3ffe7ff86c8a6bb4d7478555298c8a3802a69d4d30c4a18ec6bd552789be160aa92c3110909548e26e85e10c0554863b787691a95547e3b787691b1d504e3f381eaa137426ca099080aa3b04d4127551b833641d2a8cc35706ba1d72a8bc3570609513e061944eaa2b015437b551384ba0c2aa88c209035d543e25f802aaa0b541469e863b1aa5541631b9504aa1b05640048908820b04140ac550b8c6e2bb2a22c36106194bd6265854899d34bd43208ce8a85b50b44949444904b20941d455078892541aa84c5a909f5539e30794a6a957185c77b542d872650b272bc6750bda066c72b93c10cd5395e33a94e70cce152c0cd913499ef52ac72b8e3c99df065c3334ce999d233bc31b8cf6aa0f0a04a7f95068fa71f4ca3287b2aa0f04bc1e05297897a53fa942d297250954163208d3692531f544945503825e00aaa80cc230c6e3072a7fc397073200aaa32c39d28c953ae6158c5d0c6a311aa32c39f00554c9e9938b0d0c8a3752993c63f0c6e2c4a495c05f125545aea75916aa5db4c9c97694651c895346a0d83c5072e00aa57fcaff29a153f63ea85e9073e1ecaa7dc67f21ca00ac09885fea9f307ac0f48227035d47ce45091f2a9ef1f541f354f5813a5032a79c135078d4c969928d08a7cf4c2c6c28da10c6a36e2985d30b0c7618dc6bf4ef59dea4f9a420c061108153c63ff83e0a9df043408787b2a9db031c068824e9fdf08cc7f754eb840e0792a74c6810b01539e33a8664a0eb17b43334a7188961b7c17e875d20ea067433a8a710ffe10ca83ad07505fa5396225809d050e0cf2a6ec7fb0f6541d617e86df0ec2) (ReplayFast.packedGroup 6 0x4f84781939b0032009c37287d2ad9301749c095091ee2009c9f0816b036220f22e4c60706a603e42e48f6f0b3a09c4b6487052d7109c60318881110a47dc43c913b02ba05641e6800302124ecc7b48f6b059e08249da8f6101aa3d941ad82711ecd5b26a3396c7ad2e3d82008c0110026056442a829e8b93181c07c83530e12165cb6293f32d0a13cc7b88f6d096a166c2b3804909ce50242e456c591ae236489d91bd02b25436007829e91c7239447188532a195b0e03180f701a95b0620a96bf8362069ab5ec081069a47c292ac34506963d9c92a8f64a74f48f49d356bb80ca48a40368f61005a096c01a802b247a3db2b5cd6871eed5ade1888f64ad6b03d49e28e932d67142c01986b0a16b44b485a51b38b2a46cc7ba491385b23d9a304c6091ee91ac6072807082f705ec7b4442581ea142c031858900c25acc00684bb1ee25ad448985a72d6e1c1c7b1836701aa07b410382051eea3dac35884252d5d5ade28585892d6213c2b59d6b32d6b3de448896aead67142c2c4891309d65ac63068f5a922703d428580630b1223648f791bd11ca5ac4b568f6712265aaab58d1ef11ca142c2c485ad1eea1ac4b5596af9ece5ab616a8f68ad5703ac3cd85c092271ac47ba820701aa0d041b183671eca3d8c12c8707053d1d0618883728a0f1c0c7b68507273a244c3a056a9a8b23dbab53c2031ebd5a961ec8f68ad47031c1b08323070d193e040864ead433d94b4fd39b1eb95a66b4c969d81d60d4c2878a8aad373db490ac567242946ce2c495991ee51de63c88705068a43e4040807f00163d947ae9153053e10ac1b0830f11120c2446087490ef143e61a2805f23762114a5491b304a609644808f61061e3d943bc81cd273245b43a4842721f15a667499697859e3da2b4acf752d2707fc7ad56918106161c92752499eb64f2c924568f8ffe5a367b595c783fa3d6a48dc6b10b8124463c9834901d65a341b987030b12244448d95c692231e4c381850d12221d02b46c70306921e4c2c48893119a1df2764cf67069203ac2878a8b1ec63b24931c2b71ed13b267b3968d1eee143c1a4858901d63d840198071105620d446688e71d921d9c931568d869203ac2878a8b1ec65a2e1628f68ad131ffc7bc568785b63da2b42c709096e165c279427184ae0c4413892192c3f29e4a8d47138842112c8b6470f8e261c3a993c44b012207aa976d2ed240f4c9c9a586470c822cb28a6c6412c3d401e5528aa90c6e2ac27e7c5dd0c3106de0db8fcea003184430982649de73bcc0b690009f0303849034f7d887a45325adcb5b062e0c447c04b5b9efa0c4c8034ab9a8ca29a2550caa115722d8408f8b5a9573046c08e8be695432ae45508123156533be33a8ceeab7b1a042bd4ff3ab7a3fcc2ae8f72ab7b15842aa8f70a537039494d95bcad0705a40ae568183e218340ae567f8b121adc28585c0acfb014c0a755bd8aaa56f29dbc34f276d45368a68209085d2eee11786d096e308bc3664aab95562eec08f8b708cb3082c32c81aaacf704440d3567985020f0ab3bc27d269159d610d91aaace7177486c567185163ce2780d17d0ca93a763d587af0e553a6e74e8f011d360c4474f4f0186260c5c78049f78f5627da99fc3111ecd49f63f2927c9dff110c99f48d39272234c7624e9d9d3a3bfc18d8f18ac5b1f2c372962cacdf00a401383a4acdb0a0ca4e4eb78cfa137c75b8a84acd7009c2f590592bba1992889c095087a0cf419f82f901fe444c01556698a6e1a5c33256678dbe009c17e83a326a64a9c8a685a7034a1522797c4e51e5d128e17e843d0946599619e80f10141598e371827f1509419e26f8eab20ce529ab30c2871509597e2238283066d49ee352927a871f0e3c08c83aaa43b487448e565d81ea4f4ab2dc5390eb50a8612a82a0acb31eec8d39098acaf0bf49ca56559baa048c5cf56538aea4052b28c2b305b9593e07d833e8d3f08bc34f86cc9a531eec694564d82fe0b6c0c0564b97ae048c722564987f2060ab23ce3f0c8a2cbab22c6370c7e2d22b21cbc1023e2ddab20c6370c7e2d329d2c235274958fe07881eaac7b1b943ae563b840e080c8415639885a3a5491f490d921a227ab1bc6e50efe1d72846c45121c61214173908cac6b112c97b5633899619742a85631a9de00aab17c80f088611ac99f562188ca12aa40bd059102e1992b0fd61f0c765882b16c77f0e5558ae0719228ac531dfc509562781ea0922b12c11726bd588e33e84df0bf958862fe8b2caa97552c01553db8b5a4f6ab0fc63b250a17745964a818a7e2a02b0ec7cd0d562012b0dc5ad0b4a4c6ab0cc7cb0efe1cb23edd4650fb5585e2f292f49e8b1cec7a255d181c61e6cae856158052008400d843f260548ae9159228ac271774b08c7d50c35516e337867b0351135e3f4833a897312e4297945b09ad55160219544a14f17744d24f9380a617f21f4d0a7086906e617e8433085e1ebc08883e90ec106de0dc81b71f25583e085810f0ccd583633f8602ac170fbc96f560986c6557a0dcc1b91f25581e1a882a2ac0b1c1cae551e78e0e0d448f35047810201fc8234a8b8b2e2a2a06cc0d900e1580e3c685ad100958061b1830cabff203caab8804a88f19f430251c9a88e1b227c9cf9303663e220dbc1b72045037601c831b23920372afec03300dd523e0ba948e9d9b))))) (q (q (q (ReplayFast.packedGroup 6 0x2f41a78f6303da492242dd3cb1d250d3ea1d93cb2db20d3c345c0e701c6115e7af84b11d250d3e7ad8f6905861a2c7b583471d2658ac419889b058a3ddcb6d8f752412016cb5382b71ec25b8c42d884f069e46dc7bc8f5f0406115c9d9837101160c447b790ed1ec91a2eb71884f2d4e07b410480591eb64ecc7b7834f02b23de485a8ea488af07b4101820523a23d6c7ae93b31ed6115c228815900fe064c34591f080b307b4104820d1eb64ecc02c8f74adc720aca1d962badc63ddc16082bb1ece58ac7b056e3adb2038c95756a7a4c65a9ab70c06d00e6039429085151ee65b7e7b6910f1edd5a9e7b096a72db147461018f5b23a23d72b53c4251d2600cc1e480e300da20ac42796d11ed20b147bb8f5b246a46dcb538f5cada308141048f5f2da23d6ab6ed6a51ed5244e4898f76adb708341038f5b236e3d7a277c4ef1ed95b5e1628f628d77183c278434f8d7608147af834f02d250ee2128e928d77109474986bb00fe3d741018f5f02d25b5a35dce931ed60d540f686bb02d23da47af82bd058a0adc1038f671eee3d847ba80e30f2200cc2cc943b246e240428a85210a4e1df47b78f6d1ee61c0488746bb9d263dac1aa96d71ebe080c1038f5d1eea1664b6d80331ec20ad435d80e31ecd5b6e1038f750b320d5402e81ed2362038cb6cd2251ecd5b5e8db96d5ad163dda1a7c425041a3dd42cc82091eba3a4c070834f28b146de91291b6ada347b47ae51b7ada23de47498f6b03da033c7b383472da60f248db56d39d263dac241834701c2498c7b0803324560c3c1888f6504c643b487083071ede1c043ab8fad1ee15b4674980e11ed648947b387911d5a225c93192092d3348a47b05225857a3da28dbc0e1090646dc22e46bb80fe07b435d9224869f034406180c91d2602b41a7835506923d947b58f67284208241068f5f1eb64ecc7ba8169056a3d84019806d1056213cb19c60b12455166305919ca67f0d4c2c2877ca5031d74b1950b584c63d9412d8f6100424a043938871216a3dba940c607005214043068f6e8a0316ac28051e7869e3de41a18f6710e2516248ac515017a02b41a080650976245438090e1094a3d947b0834300663d9c038882b11a213ac7ad860f28b244b47ba4915815a3eb435dc0331e05141e1a383551ece3de407f85a1249912de7b684b70a0d147615f82c71ece24447bb44b182f610961618f6882f724547b196871eee03d403196991eda14742128f730b4205ec7b784b709623d94a1083631ed64c847ba8f5b0b2a0f348f344b19ec65a1c7bb817b1ede1c1c48a84251ee65a647b6851d00c612c41b48f6b1eb60f3492b888911b6183427744b19ec612c4aaf4425ad3224547b196871eee03d403184251ede16ac35d8f6525020354258c20504063d6c7b58f5d079a12c2940c9151ec65a1c7bb835d1ece03ac3cd969704b20d2c7b68f6100820c44940874082f73d8c48a86bb1eca096407a817b27a601ec7b0801d005a515c380849d110221e47b4827505aa4cfa48ac9152d3305ec02480f500f52456b438f771ec63de47b696990a3a5a5c48a5699ad0e3ddc3c896ae922b24547b0563d85ae3da2961d2c302b957f62908ebf89f612f47b646bb8b5603d4031942106c63dac06a8351040e080c7ad8f75079a4ecc75f8857237a1aecb63548b9ef21e4c2c680eb0e020d043038f5b00ba07f4a1f8f6306be3d949fb89010ef950fe0fe805d079a465c8f89205241a003c15251978012002ca4551518f2603ac1a0836506c23d8c7b296991ec212748a88740a23b020412c91969eab0d041ac835b1ec63dac12c83cd054a2154a1f4ed18f263d5244ecf79018a16342cb85990b263dcc7b78f751ee258f48ad8695223921c63938f6f0e2e3ddc06b80c7018603144388e9301f203d4b618f731ebe3d9c3cd834306220dcc44e88e72cfd21c612b87271ede1c5c7bb80d700661454038882d10e221e47b3831104e921c607f8f7310e216242c68f6f0e4e3de2438c0fb1ebe03fc7b980330e0202044388f6f1da257f41a6834f1ed63de47ad96cf8c1e5a0e3ff8f74abfb457c7ad487181f63d7c07f8f7300661c6c7bb85270d621c044158835239e239cafe8f630e4e1c6c7bc8f770f1e21c2afec25706960a7a8e0d1c100e1516607b8e93006603ec7af80ff1ee6035c06281f102d25b3c7b194590b0e16248008f711ede0accae683c90c0e01b48e19682a8b3035c07b8e9301fe3dcc07d8f5f2d9e3d8c0b481f10066020406380c52bfa3dbcb6882b3079201b48af882b069a213c7b5815d07ba0f7c3039458abfb03ec7af80f71d2605a40f8808100b603fc7b980d70a1e3b6430795fd1eea20ac90489092d7a0d3cb448f6aada300a406384faa003161c2c4858b1ee23dbc7ba90012b995b3e040816903e20d2c8af94c10b1616347b596891ee95b360b48f5aa4870d0c188922b24864862b65c60f1eb55b2646896a521da43847b787010e2e13c428a8f76a463162c91852d982ea01d27e9c58d1ee520f62158067041a16a49da80d706c220f47b380f727aa3a4c7b081691fa63d8c97183c922ff4b647b44fd387022a72781cf69056e3d8241ec42b112216a410693b5107a3dc489986611fa6184c0d7875922fd20f6b64842b112216a410693b501ae01742c38083017e21cc215816b0d6e20f411281b10902) (ReplayFast.packedGroup 6 0x131c7b980e51ec63dbc12a80311112239c2588f5f2cfe1e4c3c789128a23165c1a9870902c2017c27984f1001a14447ba84c70a163dca288c4b11ebe07d48f880e71ece0b642888f768a330d7490840079112473c46d882b09da001c03944c781f2167c05f8f6f09623d7c03180592d0e3ddc28880d52d5a3d9c07384c70ffe0d9c1b18f6b1ec63d940f984830e0e12744428873044a1abc2e744c79eee3dbc7bc87031ece018c07c805901aa0d04263959505720abc7b283391ec20c4461244c79eee3dbc7bc87030b2e12c47af8f6701ce3d8ca5e95ca817f5ae405f84c51ee212f47b684b5098e3dcc2be8ff30b0e3dcc28c80e509623d7c35b85bd11ca233c3618f6105963d9c3cd8dcc898f02fc25e80f9003a01ec39b84c90962060416786fa817f16a42588f5f00c60164a8484f90c0e3d6c05f8f630e4e1c6c7bc8f770b66131c7b980f92b75131e2c684c68b6701641a083490b91131e0f8805d01ca1adc3c7852311c6170205fc4c7017e3dcc2d484b11ebe01642d98341068a1726b618f668b67542438085a909f2181c7ad81f103da3dac072864f233a3d9441e8f5c898f02fc7b984b11ebe16a427c8f5b03e2181ca8487010b1a3de40f6834f8ffe3daa0f6c3cd10de581a05fc4b11ebe16a427c8f5b03e2181ca84870100c6016407c80bf1ef21ffc7b583cd01aa05741b188571eca03a68de8984817f12c47af8f5b03e2172202cc1ed069e3d8c05f8f7301ca03a44258e9309623d7c02c8f75041a082c7ad8f6b1eba4ecc1a883cd00fe24ec0fc85b3098d24ee7ad884b1d261e56258845782d63d7a02cc84b1d2603a405f8f7301ca01647b7834f1ec607b406880c30b161e540b093d300f63d8400e804909f63db4380851908ae52a448947959eb602fc7b9858b10963a4c2588f5f01ca01647b7834f1ec6034449d82091ed60d441e687950e0213fc9c086071ee2020c78f493b90963a4c1a78f6312760d14b57493b9eba02fc7b9858b01ca5162425c0e9017e14947b940e9817e3dcc07280e90b163dd442589cf1d25212e1a78f63017e3dcc074858b1eea08347b58f5b079a081c7af820b2766039435b816b098f212c92d40e9817e3dcc07281ed01d23d7c2638f6b041208347ad93b31eea1ad40b5860b02b2216447392f8898f02fc7b980e5098e1e547ad484b89065aba3cac34f1ec602fc7b980e508ae07b41a8926c88af02fc7b980e5069e3d8c03f80b31eba08241058f5b1ed63dd4305943e82f71e5475740e9817e3dcc07284c7069e3d8c0f6817b040608147498f5d1ed601fc1a8924e81cb039407484568cdb12c47af44c78e02212c74984b11ebe01647b780bf1ee60d3c7b180d1018613ec27f9381003a12f426386071ee215f403d8083279e05847ad91d91ed608241068f5d0cda3dd43268dc69097212c1a78f6306a20a6c7b596db2dca5b42425c70100b23dbc0688ebf006a58aa151c9891ee1016602c8f5a84e30b6c0b14059817e3dcc2c4834f1ec6183402c8f5f02f6080c1028e931eba3dac072893a80b302fc7b9850b0b1203a435b805910b2239c2de876b2cfd01660b5834f1ec65a0402c90b4817f09c47b380bf2d5a3a4a138c0bf1d260d3c7b180d10186173caf086af0cf20a8c13891d11ed63da41678f611eb60f3442551d1841a12c4763c80d0d9909c60b084b11ebe039c1a78f63068a07b406880c3110a21cc11284831ed608347ad8f750c1609c2151c0c3054602fc749884327a61bfa151c0bf2d0e3a4a05fc34f1ec6017c0f682a31eee47447b5820504120834b6d8f5f1eb63d749d98f7501c201fcb708f6f289e02fc89d89231ed2181c16b86cb1ece3db41a28035236102fe1518f7723a23dac1068f752db608241028f5f01c25b847b7944f1eba01fc1a78f6300be07b441892291ec23b1c05f544f8b3216447bc944f1ee13b1e1a78f63068a3b1ab70d1d11ed608247ae807f040a3d7c070820d1eea3d6c9d996db05463ddc1a78f6303da1654307808b125644ec7b3883124525b9aa27c4c50d8d47468e88f5a912b22543b68eaca3a34f2c1a78f63079a0d441518f772dc247447af80e11d4e4b8ca2756e7859a3d82b70c857237a0d3c7b183cd05463ddc0f694c11096038ca27cf611d8f0b347b342a3869e3d8c15180e11ebe080c1028f5b1eba3dac1e693cb23a23b1c42b913b000a46f441896e10e02581a151c2a3069e3d8c0f6944f1ede1c1c28a95cb06a23dacb6d80592dcb470c03a544fa796513ab6dc2052b235b347af544fa89e3dc404182a3069e3d8c4e78f750a5201d44159209109e3b547b582091eb63d7430593b32b2158ae9e5834f1ec6017c0f691b100fe3d74104962aa89f13141a78f63139e1cdc06880cf270244cc8a08701289e3db401a852100e220ac8e7849d1eca5b6c8ad93ef0bca068cb71c26906195b6e37287570e59513e89993810ace513c83c94090dca4dda151c0d1018602bc4e78f750b223dc415185212b9e3db2151c0af139e3dd42ca8f6f05465a9e4159633a79601d24e7c34f1ec607b410682071eb6273c7b5562ba4923daa8dbcf5b216b0f347b542a3a39e213c05e834f1ec642d4380829f0546003c7ad83cd1ed608141068f5f2c663dd285ac84f236e42d47b549cf939e3d7a8dbc205041208347af8f5b27663dd449185910c0e57347b850b5815e)) (q (ReplayFast.packedGroup 6 0xb5416782db1ece3d847bb94a90ef201fc7bc8f5d0e461c748c048c18e020d6c15783611ece3d8c7b2868b223902fe4608e9302b63d6c75f80bf1e3f3dac1e68ee1884a3d8a05fc8c11d2616143058027003e016405f80d5276a0da444e8f79220a3f4a05fc0f9017e3dcc2c58f749d7f230474984b11ebe05ac7ad48c1a7963afc05780bb0b0a182c3808f5b016e040c013807509f2181c0ac913b26263d8c38d88c09d8b0f341a74ebf804e161408180bb1eb620ac4278ebd82b2181c27c4ea59ed64ed47b24e259eb6007c02c8e248c17009c30584fa9c4b4b2c07f8f6b249a0f347b14dc78f265a2249dc03501ca4a6c2df8f710aa638923cac0b721c23d9404092368c173d6c05b81030b0a16a42d1859d1eea3dc47b981ff0106039430588d50e1f1e547ad460b9eb616a43058f7482b73d6c05b810302b616142d485a30b3a3dd47b88f7303fe020c072860b2409056e7ad80b7004e006402c84f909f6181c380870f1ee6056c74984b10e3e03e47af807b03e20abc0b092c31ec5056e49d8f670d16009c27d870109f202dc9e5815b227620c49898f630e364abc7bb493b8e1e3dcc01384fb09f2007c02c893b01fe249428c925111391c3e01384fb0e0213e47ad80b701ca371c7ba84571d263a940ad93cb0a4a3d9c42b913b0e1e46f44188f6300de001415244578962115c05f4ea5804e13e40ad913b279614944188a8a9b8f039401384fb0e0213e42f486071eb602dc08181ff0b16481403f91971eba3d8c088835495171a2c03a49cfab363dda387c05912760d6449286090e1e3dca42dd587000a0a720adcf5b0206181c9e5815a8f2b1e5442d493b9eb6040c013893b06b20d6c1ab8f631ed63d9427c84fb0c0e1c0454b898590aa261249dcf5b016e040c013801f00b2035449296c301ae03ec7b98e931ebe05a40f8815703f244ec03f800110623d7403781110226149c89c8f76925348947b1470f8b0e3de47b887270e1e1e3242fc85f241a096448fc3cd0539244e345870929525b1a467d139118314a47bb48bda49e48dc38080351d7d21c62898a8a90df142c5458e9290c31d4c40fc5510a9619cc333481d8ea61ca63fc87b28e43007c02c80d701ca03542d08f728d1b165c28e8e931d92143c160881f0e063dda1aac7210e521eca183c2bb1ec102de7ad8341003e0164183868d1ef2009405b881d05661e0406a87171eee1c041aa8f6f017a02e4081886110de21c474985152bca05540b484f11ed23d7c46d82b7106a5ad47b0487189620b0c15f80f900f23d7c7b38f7302c61e6c2868b1690df18340af48618682007c02c83070d1a3de401280b7103a0acc3c080d50e2e3ddc38083551ede02f405688592276236c418885d0a1a1834278485d9ee64f1407c8f5f1d2605a428a8074903b02dc9128f67068e5b721aac307016e0d547b8870f0d1a3de2387c027004a3a943938753073e2072346c68d016d0d5605b870f2dba0e7c18380b7004e0d541a68f791eca1c9c3aa881d9252140238fc01f01f249a2387c52b060e02dc1a0802505663a9498d4307816e0c1c7bc868d86925b62336c68d02bd0c1e05b83410206009418385a10b5616b42d38f731ede3dd47b8866d05660f242858f5b0c1e4aac346d13d2b2519b63c48307816e0d0400f802500b20354183830d1eca1e344388f02860f0d0400f80b7004e006493883070f1a14ce38f9538860f009c00f801924e2105405b8341020600942f681131eb615447ae8f71060e1c043938f6f0706234cb414383a8d61b1421b4307856611d4a3790c8816f02b41a08103004e006400f80591ec60d4c1a8834506963de47b58f671eca212c7b980b71d7a5b0c7af8e93060e1054938842b08423d741c189431ec21ffc3c680331eea1fec35a85330bda3d6c2a881691ee248a442e8ec48a671c0405e80ad0f664bec3878f6f1eee143c7d68ee11ee2154ca0c43839ec60d447b583531ef25a0c7b1834b1eca0d4c7bc87571ee21d241a88f6b060e10ac7ae8415068a3d9c05b801f1d7a3d7c4258f73017a02e408180270d6a1934762886111c2240c299868d0976181c8e38f6e860f3d8c1a28f6700b20d0405b96c31d260d447b5801f1d7a3d7c06a884b1ee60d2c7b283531ef202f40568027004a0c348b68755070611fc1cf89290ffe1dfc7ba85011eb653a47b740b79ec60d4c7bc85a71ee216ac7b784bb0b5a3dd400f884b1ee60d2c7b283451ece0d447b580bd017202dc0598341020600943c28307061a0c8c20a842b1ec23d7412a864d1d8a217c430881d120600cc3478e930d6a19b2425c3531ef201642d09254907b1fec3aa87b28df720043d3875a8d871c141a9829f1112230499f40219eb61c0401082ab1ec5008636180e504a6008402c83530df602040418f651ee20d5c12e85a31ec25b0c06a8e9301f63d7c14f8169239e20ac91446fb86a61634072825323751b0e01081ff03e207f47ba8f5f1ed616a475e46098b1a165c7b989251edd141e7af81f10792035c7b3805900d205a40808f6907b23dac283848308ba22f490482b72d3108860b481f10206000c9d996bf044117260fe805d01ca20ac004890906a20d1cb6c8f628b831c04393891f1edd16f601985b3856a3d822bec58d06aa47c2288c70705b63dda263cf6304aa3dbc0188889241a236c288860902c2) (q (ReplayFast.packedGroup 6 0x5b12326c0bf1ede125c7bc87091eb607fc30780b70325125e1388f671eb607fc05f8f6f0c1e056c7ae80b7020601641ae87210d262354902864d02c20f241e68f5f1ed6125c07d847f0332091a349c15b1eba009c012808101063d943498f708c9b09c47b3835d0e423d6c0ff80bf1ede183c05b810311aa05a40b182d585aa3a4a138cf5b03fe02fc7b7860f016e040c345864d1d2612c47af8eb31eee1cac7bc871904e2235238cc0250102020c7b28f710e321d5cb00472b8d163d6c0ff80bf1ede183c05b871f8e12064a38cc15b1eba02fc7b78f5b020610542158f6b079a4aac93b84588c9b1a2c7ad81ff017e3dbc307815b1eba02dc013802503261c247bc864d0102020c7b28f7106c61a4e2d38757061a06942a8464d9eb602dc0ff80bf1ede183c2b4c103279623520c9d3312b9213ca0adc1930e323de40ad8f631eb607dc03f80bf1ede02dc081801f00b20d74390856901aa5b0c07d80ff1d263d7c7b981690b12539c0fc8ec51ee915a638c8f791eb607dc03f80bf1ede017405b85850b4e16b42d088471ee23dd47b988db0ad1064e38c8f791eb607dc03f80bf1ede017405b8f670d161cac42388db0326169c2d685a11ee23dd47b985698976183c28584ea83273d9c3458f5b03ee02dc03f805d0e56211c481883f23ee056c7b1871f1ed20f347b583c903261c647bc87ff1eea1de47b2815b1ec6096405f8f6f1eb6183c38c8f7903ee02dc01380590fea1a4c348864b0c9a3dc42a885490e920bc420a847f0926122c7af87eb0d6a15a47b94779817e3dbc7ad87191ef23d9c38f815b1ec60f347b587ff1eea183c34581f7016e01fc02e872b108e240c01386930c9619347b887570aa11cae7ad815b1ec61c7c1e68f6b0e323de405f8f6f0b2a5a0a38fcf670326056c7b180bf1ede3d6c00f80590e3e3dac39585850b1246cc06a93c51d2624847af472b9ece1c7c7b5868b0e323de47ad81f700fe02fc7b780b702065b3c902471f83261a2c0ad8f630e3e02fc7b78f5b003e01642c2858901aa3dcc07c93c51d263a9c7af41938d161c647bc815b1ec63d6c0fb80bf1ede02dc081802701a60da41b18f6b1eca0f3420b885f0e3e064c2c7864b1ee21e1c2a8471982b63d8c7ad81f7017e3dbc05b87090b2e1c643bc8f670d161cac1e688c11ed51de638c80bf1ede056c7b187091eb60d5c7b2860d1ea91c6605f8f6f02b63d8c3848f5b0206007c02c87190ef2035c072868b0c1603547b98f67079a167c2cd8f6b1ed23dd47b88491253e234a3bcc0bf1ede165c0ad8f630e123d6c0fb807f00ba02dc4228847237a236c39587791ece244c0188e9300260014279815523611de67ad815b1ec63da405f8f6f0b2e07dc05b807f00ba21148de87090592519c7b0472b817e3dbc2cb8f5b03ee02dc03f815b1ec61c248ed4719817e3dbc2cb815b1ec61c247ad81f700fe02dc1e491db0c1702fc7b78f5b0206007c02c80d701ca03547b9859f0b363dd47658f7082b702fc7b78f5b0206007c012805902b6182c06b80e50d163dcc7b38359249a146493382b30b363de47ba83c905823dc47bb87031d95182e0ad860b1eb607dc03f80bf1ede02dc38c8f791ed20b141618f771d261c0c917471980fe3d6c0fb80b702b6182c05f8f6f020600941b382b307921c62305c0bf1ede3d6c00f802500b216142cb85950b123de47ba8f7306ce557c93382b301aa03e42838e9282b7062405f860b2d16056a305c7791ee6062430583650e563d6c0fb80bf1ede040c00f80590e2e1684aaf8f7701aa3d7c42e80f910563a4c42781692bc91de60c4860b06ca1cac3808f5b03ee01fc05f8f6f00ba02dc2c4868d108e3de446d87171eee1434399c6bb2d051cae05f868b0e423d9c160815a8c17182cb6a471f817e3dbc7ad807f03ee040c05b87198c1a4812305c189017e3dbc7ad801f00b21cdc0ad83670e42182c2c2858901aa3dcc9e2885d01fe03e47af882b1ece3a4c42791ed02d20f24b69460b817e062439b815b06ce1c843808f5b03ee01fc05f8f6f016e3da4161922f1d25056eaa48e9d0e561eb408a40bf9eb6017405b860b0e0202fc0ad8f630e4e1c6c7bc8f770e323d7403f81f70e3e211448092251ece1e443be471f8c16056c7b182af003e016406b80e501aa16747b947198222044c1aa415b8e3e3a4c305870102b60f247ad8027079a1c647b58f69015607fc0f881f702a63dd47af8f5d0b52124c088811327363d9424e91cf1056233c03a4719804e007c00c8f5b02b60f347b580b70c161c0405f88c1079201647b487191ece124423f9271124a3dcc072864f1eca4e6c7ae811500fe17a48dd82551ec25a8c27c47199eb6056c7b483cd1ed61c7c749860b0e0202dc08180270d161c642d5873309263d7c0b4931322763af2399c60b0e321c7439185ab016e02fc3808f5b02b60f347b588c10792009c00c801f004a016423f8f9709f11c6605b868b017e182c380864f1eca3d6c0ad83cd1ed623041e48f790ef23ddc38c90f90e6601fc240969e8e33182c38c87111ef2056c1e480270032007c01280590f263dcc88285e91f2e11fcaf4830d245a45242e3856926351cce34590f906ea002c399889691830d6c1b08f671eca1a2c327471f82b63d6c78f8ee100b2182c05f8f5b09623d7c0f888c10e3e3dcc07287011ed2) (ReplayFast.packedGroup 6 0x3d820f6c51f0a263db47b787152219057e02c91cf093a495c3808f5b079a3dac1b484930f1a1d2417540af89623a4c02c960900ce008c7ad8f6f2796183403a925f2b263dc44c487570e02485427740ad80b2019438b959505761e347b28f610e924e7a055c4bd0d8d022eb1e8f7680d3172c33c85ce80231a2c7b380e51ee601640348007124a3dbc7ad860d27963d6c3458f6701ca3dcc02c8069000e24947b78515015e02ac056808b1eea499c0328f630e0e0044b6284ec81174f2c7ad868b1ece03947b9805900d2001c4928f6f0a2a02bc039815f0d7601943838f6280e7145446b88db227620d4045800300e5001e749868b1ece02bc1ae835906ae3de47b18f650e0a12740f68f6f0a2a4f2c00341ed9d263d6c9e5868b1ece0d647b1835b1ed60f341ae8f790e0a0d5c7b2849d239e20ac442913b01ca3dcc05581ed02ae181c00180730a421b2c7b6415f80b2035c0728f730d163d9c28c8f79124a03547b7859b02be12ec7b8419380b643842528f651ec202041a68033236106469f093990e260cfa0b1c1af1eb9057e28a939c82b7016403295951eca20ac46680d5249a0d9c7b38f790f22164c9db410383ea4fb2074c3cd1eb5038607f8518816f3d7c7498169016e0d3c05780bb00ca02fea608f62816f016405b835d24cd02de7af8e931ece02dc2c2805901aa02fc7b187ff0a0e3dac2418e93016e05a405780bd2da6498c7bb8f610e2e48ac87096b6817f3a9c1a740b786ce0da47b18ea71ed5017601380bf1ede056c7ae8111022601742c285970b2a163c7bc8f751ee2198440e855080bb056c7ae8f5b016e040c00f805901c23dd427980e902be3de434985ad01aa01747b993c524e603e47af8f671d2605a40c8405d81d203847ba815f1ef21a4c13884f3044a3d8c05f8f6f1eb602dc081805d1ebe07c476c819311aa3a4c288816280bb02fc7b7850b02be3de40708f7509623a4c7ad80b700ba13cc07482710d265a3c925415f81d203847ba801f02b63d740af8f6724e63dcc05f8f6f044a3d8c384827109e63d6c05b819303e23d7c258886e82bf02fc7b782251ec61c240708f7501d209c42798f5b016e007c0c981f11ebe12c49908e932d3a3dca074c4f3044a3d8c05f8f6f1eb602dc15e80e905863de4384943f1ed60d6c1b08f671eca454424e8f731112236c9f996851ee244247b640e981a613cc1128f6301c23dd405f8f6f1eb6040c05580e50d163dcc7b38e2506ba0d5c0af8f791eca215c38480e8858713cc1128f631eb602dc081836906c63dac7b281fd079a498215ec4f3044a3d8c0708f7502b63d747ad80b7020619847b88083057a0b0c7bc83691ed607f492242c3857a056c7ae80e11eea19847b8864b09e608947b180bf1ede3d6c05b8709287e494c7b5874f06c23d9215ec0d309e603847ba8f5b020602ac072868b1ee63d9c712835d06ae057c7bc8f6510a22374284422581c23dd415e835f1eca0d9c7bc8081016e0d647b3868b1eb601741b28f6b03fa211c4708509121221b442288bf23e2214c069810300b20b547af8483044a2354491816305863a4a112c1fd0c0e1ab4357822502aa1172284c15b1eba02fc7b7864b0cc224f47b842d59eb602fc7b7860d09623a4c15e83591ece1a2c7ad83651ed607f41af8f65010202dc2b442bd81c23dd40ad8f5d022604447ad80b70206009413884f3057a3de4299869305660f2490281fd069d0af615e82d51d2602fc7b792251d9113ce05f96b11edd0b5605f851d1edd0af60708f7504e202fc7b78f5b003e01647b993210b3e3d7c06a81f101f23a4c0b4860d01c23dd40ad8f5d017e3dbc7ad80b70206235442080830a123dc47b68661221109c600f805901ae039406a859f1ee503860708f6304e21a2cb6c427182b63d7434282bd05aa0f2401280e11ec60d941598113022214cc2798f6501023de43808f5b03fe02fc7b7860f00ba02dc081801f11aa211c34688db1ee61aec49c82711ee2058cad08f5e89e74e6c407943085ab03847b182bd06ca3d6c0ff80bf1ede183c0ad8f5d0226044405b8103004a4aac42c88db05aa48140408083001a3d947b884f308561c0478382b30eb20f7c3d942d5817e3dbc34587210c163d9c3268f78857b03847b180bf1ede007c02c82d5057a035c072868b1ee63d9c28c83591ef2182c326c70305823dda15ecf6b057a02fc7b781031eb60b54955885911b6214c0708f6303fe183c0ad8f5d0222017405b8025240a5af40068f6509e60d7c38082b3092f1f3c1f242bd85aa02fc7b781031eb64aac42c88db01c23d8c0ff860f016e0af41388f6709d61a2c006920485ab03847b18f5b03fe02fc7b7860f016e0f249128f671ed21a2c16182b704e23a4c7b0803300e220d43ca923711b61c04a5d4271858a0b0c7bb85151d2503863268f5f04e23d9c05f8f6f092e3de43848f5b016e3da438c80e105a91c660ff860f032519361388f67017e3dbc24b8f790e121cac7ad80590e32193430583c9079a45fc7b5472b817e3dbc7ad810306ae0d6c7b28f6b079a26149554719892e3de41388f6702b63d7405f8f6f1eb6040c20a81990e320d6c7b583cd288249dc955471984e23d9c07d80bf1ede125c7bc87091eb607fc307815b1eba02dc00f80590c9a03943058f73079a56847b58f691ee2124449c824702c2)))) (q (q (ReplayFast.packedGroup 6 0x47c4925882b241a01d414e81551eb501ce0308f6304b202042c4805f1d26001c1a2868b00b6571c8f8920d01d20a72030c00706d6017c749806106ce3de40458f7300e63b247b74073ad1601841b38f79000e022c7b983651ed60d7c7b283410d16017c7498f770a4e03941578f61270201ca072c08100b600cc188825700e220ac419920f11364e7c90c802106e211543ba8908811701841af8f6506ce3de4003868b00be3a4cb458f770f22498c7b091fd00421d243a788971ee2482490a931d1ed901ce12d800700be3a4c030835f1eca0d9c7bc80d300ca01747b8874f02b64c747b68055005612f42618f6f0ec6145438182af1be90186032805900c23dcc8f08f71011601cc7b7408b80c23dcc032805924d101ce0308f7300ca016403992651ee901ce02f8e930a26163c04180611ee60194003868b00be3a4c0398f77015a3de41a49693246e00cc1834073800e017c749805901aa16847bc870306925a4c8e2406180ca001c1b5805f1d260164b458f770a4e035403982d51ede24447bc80610b5a169c1598f751ee20f24b498f5b0c1e19b4ac9800311b620d4009407380be3a4c7bb80070d1601740398f6f0e4e16a42d18f791eea3dc41559693058501ce380858500be3a4c29380070f361a2c02c89111ef216b42d387811eea3dc491d88d923de236c44d88e5106a5aac75780750d5e3d7c0b0824f090257441bb8f65061e1b12010c3430e81001e0038f668027143c3584007800e022a008c25500661ac413a887d1065001e494800700b21c143838f791ede0d7493a400780be3a4c003806500ce3d6c0088f631ede1454010807313ce0f347b58f6905923d8412a803300e220ac46891cf00260a7c7bc80bd0e6501ce003805f1d26019c7b7851500ca3d8c00883c900e63d841648f6880e70a8401991c08043001c010806700ca1cdc397805f1d263dbc28a8f5b0ffe3dd42ca86bb2d9607fc3fd88d700e61cc447f8161094e1a4435794968043017c74980651ec600447b5835104e1001e0e68f7900be3a4c02c80211ec60ba492880d51eca001c24e91cf105658cc02f85291d25008621281cd1ef2017c7498059249a00847b782b51ec2004422b40218b0a0d6402e8059124a16a427a8f731eea039401680212269039602f8e9306b201644928f730a4e1e3c07286b1106a239c48d4425884a24a222bc05f1d26145401985851f5a01c47b8882b0b4a23447ba96cb09e110960e68f7900be3a4c02c835305d2494406a8f65000e12748e7882b084a3dbc2cb834c884b017c74995fd00be58cc74942e986a6017c749805901a61614174834d1ede24942d485a31ee63dd47b8878f0a4e5a4436181fb040209647ae8f6b1eca10ac9ea82551ec10d3628a881885d3017c0088e92839b017c749805901c20d747b980d501ca16142d585a70b5a3dbc7b88f752476020c46c91ef237a3eb40198f61056a3d8c76a849d1ed63d943c293d5039a10ac213894280bf5abcb4b82e91ef2018c02f8f7301f201641a6859d01aa3d8477096871eee1e441a0868b09623d7c3828255053e454c9068311112e3d9475683611ed50ba6031805f1ee603e402c834d0b3a0354345836b09623d7c1b3836306d23d8c7b28f6b09065a5c7b0888b111a03a417442218442069a1a6c05f1ee603e42588f5f00c601647b7834d084a3de42d080d506ce0d8c1b48f631eca3dac24e920d112e2664b6344259ede017c7b996871eee1e44b4b8f61096e210c21284c6869b03e4b438f7700c6016438387031ec63de41b3921080bf3b847ad83450d165a1c7bb84b11ebe07c402f8f6f0b121434b02405f869a11642588f5f03e20d1402f96871eee1e6c34585232462115c7ba445989623d7c0f8834500be1a2cb438f77010602d40058f71098a168c291816b2d562394471920d0c0e4a7414f434d89621adc7af42eb8b12140c94840619ef2169c7b885ad1eea142c25d808300c203942c282631eca0d0cb4991f123de5b2c27542d59ece1e6c34585ab0b463de47b882d504b6098c7b093c31ec90b562d18f710b523dd42d58f790d160174b49943b0587149c02d8083069216147689237279e00b425e91348063489429285a900ca016c02c8f671eb64f2c5459209058600c406a42c381ca0d941af83671ed63d947bc81fd010215f2110c41508b1064eb6694bd07923d9c345805d00b25a947b5848303263da41ed83d71eb65aec11093fc83275b34a5e83c90d16105422c88bf23ca3d6a018c0311ece3da49e58f5b1056483c1618f6b056e3d84419889b109e031c0fe819307920f6c1eb815d0c0e1834b54419381ae03140c982b321c240047b293c513323d7a161c0c5056e3d8406b805907b20acc870825324863d92018cf030066035c0384013a39e2344018801327390af67b680350a4a371c94d82a3a7023dc2138cf5b03fa4922112c5130a3e5b7a0f6d10f1ed905d636f86fc820726240418f70815f1c5488686c709921bf2056cf691eee5b5c7bb808b1ece3da40568f5f0d16016402f834505b60b447498f6104aa05d49719229079220ac419920f239e226c14f80af112a1c047b587ff24863dd47b281030545057e9f08f5c815f0da41b18f6b25063d92056c0fd0d16168405781ed1eca20ac907815f1ec60d9c05641ed89623a4c2d081ed00e200d40198f6d0dea) (q (ReplayFast.packedGroup 6 0x30402f8e9300ba0acc380802b2a1e12f47b882bb1ede47147bb40e59eb63dac0fe805f1d26016c00380d700e2242441580731eda46c4b668f5f1ed24f1415b80e51ec101ce02f8e93006a01ca038cf6b1eb6001c060805d0102020c000800b1eca3dc40388f6104ba56947b680731056473c48f92631ec501ce00380d700be3a4c0ad806d278a5642038cf6b000e035c02f8e9300e209c47b14071800e3dac03780731ebe4f1402f8e9301023d94006800101ae43843808f69058a3ddc3cd852700e220ac46888cd0b821df47bc407380be3a4c03f8f5d00023d6c0fe800701ae017402c816909064c1c91481b11056069c45d841508b501be7b580731ec603a40378f6d00ba02047b2826301063dc400380c12b4a3d8400483c91eb607f406b805f1d264f2c0e640e580be3a4c00380d7018e01c4b5a80e4839b055c8e1922880df03a4004800107923d6c0fe800701ae017c74981cd1ece03fc07d8f731ebe146c0b493fd00dd0736074807f1eba020c7b880811eca00241e48f5b03fa001c02f8e9300ba01640e693c51ebe05a42418157242e215c0d888bf044107361b583c91eb6001c06b80c700be3a4c2d8851b02020734427815702c23da41eb83db03da20cc41a889b11ce0b147bb879b2d560dd42df83730d5e12042a9830f049629ac54e92c50eb24bd43d941ed80be056c74941cd80be3a4c415815a81d30f247ad81fd000e035c02f8e9300b624248f8882b10da214c0b180e902b63db20b1cf5b03fa001c06b805f1d26016c02e80591ee64f1407f8f5f1ece47b424192a31eba5b047c040e99eb607f402f8e9300b6001c06b89091056031c060805d0b6248940808f6907ae0f6c0458f6100665ad491b80e59ede149c4e7408b84b64e9a039cf5b1ed607f400380d700be3a4c38794c080c3149496c400780e63dbc04580070b525a52003c0e51ee601cc7b7806700be3a4c00380611ec61a2c02c80e91ed64ed47b281630e0212748e7882b27964ac20b1c0e91ed6022c0728f7300e63dbc02f8e93000e3d6c0ff8f75221a0af2074d5c7011703947b9808b00e63dbc033800700c23d8c1a2805f1d261a2c02c81631eca03a47b680350a36056c91b882b0106002c8e78f71053a168c9da91b681d301cc7b784bd02c63d940728f7300e63dbc033800700b203a427d93b501aa13e47b58363291503a60728f73011601cc7b7800700c23d8c34585ab0b463de47b887930106073427e870101d243e47b541cd8c0e001c0308f63068a1a2c02f8e9300b6022c0398f6f0b463dc40418847120616a47ba80e51da63dca0b1c0e51ee6022c0398f6f000e01847b1834500be3a4c345805b0102193c9fb91f10e022404904815b1eda12f49c094571ee23de43a787930ef5056e01a851b0d61039604580731ede019c00380611ec60d1402f8e930d16016c02c859d01ca02b406a83631eca02040ad91f10c9e4824380931d03d9056e07280731ede019c2ce805901aa0da4b4640e580e63dbc2ce806700be3a4c00380611ec61a2c02c81cd02b64ed47b281630e02443c7b6803501ca237c904920d00da054c92b40e580e63dbc2ce81630e0213ec25a80e51ee23de402c8067039a056c9da8f650e9e022c02e893f0a5e192c2a992b703e63dd40fa81fb1ebe3d7488a81c7035107ce36094be831b07c47af416381ca3dc47bc80731ede167402c8067039a056c9da8f650e9e01847b182590116001c1a2805d093a22048fb88dd05e210542e585530a62192c0c68162839b03947b8808300e63dbc2ce808b00ce001c0308f63068a1a2c02c81cd0c9e03a475241cd800e01847b183450d1603947b8808300be3a4c04580731ede167445e8701044903a6045800700c23d8c1a2868b01d2476a0adcf6b040207cc7ba911f1ebd0396030800701ca3dac7b1834500be3a4c345827081cb01cc7b7859d00ce017c749800700c23d8c02c93b51eca4e0438095cf093a3db48e780351056147cac3408b80e63dbc0458f7301ca056c7bc85930545022e0458f75000e01847b183450d16017c74982711ed601cc7b780670b1a44b47bc415b80b201cc7b7806701ca3de42c98f7123c2161400380611ec60d14345805f1d2609c47b593b5113a44ca072c08b1eea001c0308f63068a1a2c02f8e9304e23dac0398f6f00ce44b2045c00700c23d8c1a2868b00be3a4c1388f6b00e63dbc03380590b1616642c88f731ef23dc41b491e080e701cc05d808a80e701847b180731ee60394003834500be3a4c34585131031054e0a98f5a8207166cae740e58e121c1c0568f78811701cc7b9800700c23d8c1a2805f1d261a2c7ad808b0e0203947bc80ad0a2a0d342ca8f750c1a0d3c1e69607110a473c89d882b152e000cac340e580be3a4c00380611ec60d14345887081173d6c00380611ec60d1402f8e930d16016c0458f790e12165c38f89472376476c484800502aa2962045c0731ee6001c0308f63068a017c749868b015a1c1c28a91c51ee226247b2849d239e5a9a039c00700c23d8c1a2805f1d261a2cb4e850f0b123de440c870100e63d947ad808b0206016c48491f1246e492c415920d000a01d40aa829c811707f40728f6a80e701847b1805f1d26001cb4e8f7900e63dac0458f5b01cb07fcb41408b80c23d8c12c80810b12017c749850f000e0d14345805b1212) (ReplayFast.packedGroup 6 0x188459f4163841651d20afc20b035d056e1cd952c82af055c7e381731d9d055e0b681671d71054e0a98b371659054e31b8ef081d32c6c5908637164d03963d487b107c9036616084a8817f333c39c8cd2817b20dc4158893123a03642db83728177523c77940b98bba588a05bc4dd09ca17eca6840ad91464a12045c449269d01d67908d6880e7151c3ad407184de2a12037c2fd0ec101b629f876080d70a3c0a283c480c303cc04f405f887e4bda02ec2871e71016e1b493dc80b315bc61a403582165672018c445095d00b63f29412801f15ac9bd801d20fd001e22091a48007000c0188f63000e3dac1a396d8800f00c47b19225006a0f240188f631eb6017c749802d1ebe05a400180bd000e035c7b3810106920d0c0078f791eca3dbc05690e1122a1cdc38087251ee24c54a39969a806b00c47b18f5b00be3a4c0168f5f02d2000c00380d700ba016402d8f6702020d241a18347001e3de47b28f6b1ede02b4131851500ea00d441592471eb9016e0188f6300063d6c003805b1eca479c2d9405b80b63dac0188f631eb6017c749802d1ebe05a400380d700ba016413180351eba16f491a405b800e03fc7b980311ec63d6c02f8e93005a3d7c0b48003017a02e406b85bd00da20ac2e494b6806b10ac9f09399035e19d499340319ed2000c1a88f6b06a63de400380c110963dcc1a28f671eb6017c749802d1ebe05a406b80311ec248a441a88e705ae3ddc29387ff02f63dd2018c003068a0b247b3402d8006001c07d8f67068e3dac1a18f6506923de41a28f63017a017c749800f1ede00b441596b12d9100b600380fb1ece003c7b78003068a3d8cb5a8f02801f000c1a38f6b06863d941a48f79068a3d8cb5290ec8007001c06b805f1d26003c00193c50b1616340188f751ef23d8c138834e8007003c02f806b000e04040168f711ebe016c7b78f5b1d2600d47b180031056213c8e791332702181c380950d124500b67ad805f0b26164401640039ebe00d47b18f5b00be3a4c0b4806b000e0404007805b1ede035c036807300063db488786cb0e02181c989913b124500d67818f5b00be3a4c0b4806b1ece018400380d7018a0164914882b1066483c44d806f1eca266401a8f6a80df20cc44d882b119a01ac7b38061001e016c7b7800701ae438487687010e363de47bb879106e60c3c36287490eed01ae00780bb1eb6001c06b80c500be3a4c02c80ff01f618247b98f5f1ef2162c01881691eea3d8c3ff94c11ed5018600783c900c23d8c05d8f5b000e035c02f8e932796221a030c00700be3a4c0188f73278a03fc0c98f5e8063016c7b7805f1d26162c2c68f751ef21c9c018405b9eb6001c02f85890b2e16547b993c5005b3de405b8f7480430e54adb400f8e1e3d6c016818d005a02fc419889b105623447ad81ff1eea07dc7ae800f00d63d8c03780611ece001c02e93c500b60f741ef80711ede022c7b080211eca098c0c84021800e035c6e380208117001c9e28f5b0182017404594691ed901c600393c51eb607fc7ba81f71eba017c749803126460d5202dc007005a02fc415920f1eb607dc7ae800f00d63d8c03780611ece035c062805f1d26017402c805b1eca00d4781405ba7c208e49cd403584ae490a016c00f00d63d8c03780611ece3d6c00380d700be3a4c02d91b1005a000c01a803303f23db47b083c901d101be7ad800701ae031402f8e9300ba0164040808300fe02c400080091eca3dc47ae806d04c610ac9f0882b273206bc427865b02ae4c9c24d92be80d7003c7ad800701ae031402f8e9300ba01640388f6104aa056c4158831241e473c439829d07923da4072806b1ece490c7b2806f0902124c7af81f11f02457c0d8807f02bd01be02f8e9300b201c47b08255000e035c062800f02b620ac8e7829d07920394907806b1ece490c7b2829f1eb601bc9cd931903ee3d72072cf5b00e23d8412a815b1056473c14e8f69001e001c06b805f1d26016c0b481531ebe242424980e482b701c47b0805f1d2600cc00380d7279601b2038c05f1d264f2c03840e5810201fc0058f651eba063c14e4071800e035c0358f6701ca1204417800701ae017c749806d017e000403840e580d63d9c0078f5b000e017c749806f00e207fc0f88f751ebe4f1405f882b106a473c47380e51ede5a74b4440e5800e3d6c0f88f5f278a07fc7ba81f71eba003c06380c100be3a4c02e932301ca056c7b68dc71275056e02a84bd0056094c130829f0c261c0495240e5800e3d6c0f88f5f278a017c2928e92817f001c7ad81f11ebe4f1406b805f25623a4a038c06b1ece3d6c00380d7018e017c749805b121247c48d8892b10564834002860700ea0a7c274870109fe3dba037cf5b000e035c02f8e93010201fc0588f651eba063c443406b801e3d6c00380d700be3a4c07d8f5f03e2221c7b483c909220184040807f2d4101867ad800701f63d7c0f880ff1ee6035c02f8e9300b624244158060801f3d6c00380d700be3a4c7b581fd001e3d9c07d8f5f02d202fcb6c800f800e035c02f8e9300b63d6c7b581fd00e247c49068853121221b441580c700e63db40378f63079a53048ed885b123e058c380806b001e004c54b8f6f0c0e4a92037c06f1eb63dac0fe805f1d26016c00380d700e2242441580731eda039401680331ec203a612d8007018a))) (q (ReplayFast.packedGroup 6 0x86c557477b9d123be45f0477990920b723bbd0e105660d9cac647758f56186a3b1c7c726fd1d3e1a192228e83179435289790f9a201483282092cf51cce35285e526991cc62f286a524f61f341a6861f284a1dfc83c449d8f561ec4b714419abbe10640fb885509391cbe35493c68e5b1ebc3d587b104d23c1cb00872c8927124c335472b822206b2393c7651bcd1c9606880d324e2519423f4721825a04ec015471f8eda31422c4c6710b111c6e29d966a837310f40dc47198cde422a34dc0250d351a2e067868a81ff03fc28e4531902a14c212dc6af04b501ae223806a8e2f19f4a4c47138cde59a2387c4052cd91c1e1f9962e8e0b1b94b0c46e78fa21b9a2e6c59b0b991c0603295948c2719e430944b1901a12c21a6c6711401074e0e9834c869f070c1a746e980fa5752365c74725c11b1607996528d8719dc30246bb88ee556235bc43f2a551ac61cf83e68d3f1f147a1469b8032395a349c67b2a0d1a3611d89a68d1711b4a11466d8a32533a331c43922f1196e37091e28c9f1a9c858464d873a446a309c8152879183e33190688c1b44cc365857e8c171d6c3b085ab14c516fe077901482c719840b1452580a2467a28fc1470296014c8b841f783ee57e228bc16b1db5142e3d489aa8a0b145c289850b0a0a3d0228bc5250a3e145c7a44525a19e149479f44ff902613fa2cec59d042e08745ca459d955a2c122bec13d26bd02fe66980bf1992167466a857d0c6e32c22bec5bf197202e42be46098d4a19c44c09079140116fe2ce85bf19a9172622885988b83137caa186f70f5a1b8cb06901b206516762e08ad508221674a008cb88b8302fc6648643192d167605f8cc90c5a2b54208859c8b7f02fc3158cc88b7b102c93545b787e6129a2d4c6732291129e40784a68b3b02fc664862b24663352175c8db05d502fe64b80bf19aa16a42db84110b3a2b522dbc0bf0b6633522d4c5a9017e335440887e08b671d1c93f45b1882244822d4c0bf0f8633522cec631197116661c887c08b2f0ab4158878c8b2b19e494643f78f9e0e6c90d40bfa2c60fdc34c8cc10d3a32e42ec87b9101a334c34280bf0fb224bc45886510ed6328c33c935b21fe31d40c58b728b271b7454240bf80ba02fa1fbc80d07ed163e143858d950a1eb4b11458b8cf24d6a2c4d171242a28022c2c237284d0fde2c283f7190a334c3b6942b17dd0fde2c286cd0422334c2c49013100a0fdc66a87cf017e1db4637928d17de10f4694845118e916262c286c90d9a47244e4858b0b12428c66a4589939216148e486cd0d92162c40087b52862162405f8f508b17168402d45898b0a42ac366458599a619e42bec76b194515a696e805b245914ce3db87d88a6319dc84e452f88860dfc83b4529a392172c364452386ca438421741bb824606ea290c6730a76136c2c0451d8b42173a28dc6e50dd20c3228cc5190c5e2ca228cc5190c6618fc6e84519961a189458745159dea4fa46ea8b2d0c6238ba18dc31b16b63dfa288c6dd21b1143607d824e8a130c0c1364507871a0eb21b2c365056513fe220840309fd140e0c5821508a246ac9aa95de89ff0efc3d587e089f3062caef44a7894e201227ac393285913ce23284a7244113c640784392c41132626486370e8e1abca7544ef8d4a3b5a276c6a509d717944e344c9983a1abc320874729d5131e03687ad2b8912ee1fe928e896f0e1425944b58bbe14fc40b860289631f2c35087891001129e40784ad09564f6c40142018b4a0802252c067252d124e0d381ad0416199218dc08516b6401418d900c89230214189909a88cf4bc427c445d803600940a4445b86ca4b3a22ccaab08b204740918ad288b32cbc08d8cae88af2054a1944258802455a1fbc7cb10090fc6949880487bf05c495c91bf2551004e0098589293d0f760f3804b03c90f3e028804d03d10f3615494f686ef043c7f8437587f20ab423383e086e3101433b813d0bfe1ec42f085e32cf10d7e21e82fd2cce29c48364359952a0a4437e4353888e0a44a684351821606a21a7c10b040606a21a6c0ef0693012c0504347852202de3f480b726ea0f121a0c761067a169ca2a43078d3633ba178c029060a0c2c1b1857685d310ac44842d5880a5272161c2fd087a0cf215ed45b25190ade09f8020856b111ca7f83c4854713841fb42a188824da214fc39307e204e41e1429d842a046c7ab42718bba4d7cb0985fd027604b427b87da83eb096c3db8e6d03ea1eec8fc8d1484c7112c0f2425b8f761ee40fa922d1a161edc8fc8e5084ab1f9c3f4869e844b0e4c1f894f683ff111c9b541fb888e0a0cb0541f986720cfc3f4843d128a15fa0fac1fb03ea07e40ff8e6e8443160c2bf8201897e15420ffc1ff0cf21d943b58e1683ff20343c4878b0f721eec3b28a7b1ca6346434e92dd08fa472406a41fd879e10ba0fdc1f90f6e39d43b281f483f31ee43db87bb0efe1e1c3c28e771a2e39b453b8e510d3a203496e847d01aa07e43b58e150cf21b220fcc7b70b8a1dac70a41f58abe39c20f9c027003a051a0f8c1f1023a047c5ba41f1977e046c659418d831a2edc08d8caa831b047408f8b6c82cb05940c6863f0c8a38ba0f6c06506ce42520c9c59b0ad615320c8d6452c8d063e2d293d8831b059472f81650c7238da0bdc439095905ce5ac876b164d05b60a98b4f166a) (q (ReplayFast.packedGroup 6 0x22848c4810591023362075c44f0bba1fa42fe935f087a02ac06f808901d6070404287cd025a111c21e95d30a4a1c84134833881d7219c8ba918919b102ae12a8447087a02ac639864118e102ae223825504b20d2c12a8733088e02ac65f818b08863204516835502c2037c30387e9061e17c42ee935f025a17f409d80eb04ca08641a188ab118a24bc242841910de31b43dd839107a21f641a281050f2e19241b9889b11e110665168a94868722cc45895df083631b43d190511349099686a91aa81d728b42278451011231b2055c733088e02ac3208c9081570d2c223844301be1f9c075821b015618dc63e40ab8fce110c22380df069603ac10d85dd04ca1f3430d85dd0f9a110c22383550fd24d7c4db85fd089e022421e95d30e421f9c40180ab2a6d022609d85dd0faa584c43784bd0f5e022439042658bba1fa41aa85fd26be04ec2218447136e1f3430d84bd0e4209941a18c6b28ca4ef21a1c34b03161eecaef88b512620d0c3ec40eba356218c435886922f6242c46480eb0c8231ea075c18b090e1224227845508a64ffc34286410ca61ae404185570b0e03ac3cc89cb24710d561a582550e66111c22180df087a1f9c1aa8ac3129e25445678ad1158a062c10d8f0910c621ac434917b121623242438489089e115422987cd100a1a1432986b90c82155c2c380eb0f3248e21aac44704aa10f41aa864518e50d561a582550e66111c22180df0fce19146408cbf042a140c0c591ab18da219c43188690faa24c48bd88c9090e122422788050d0a19443ce87d90f2e332a0f7c1ef1f950d2e12a844708962dbc3208b688687111c2218c7b0e7a017464141058e7a017466340df820a095422380df04b31f5c77241ef835a044c01381ee84af1cac0d5820914d107be3ea872b03560344105936504120d5427d40df822e1fa49af82550886037c98541678a560b9c3a692a71b3904869d586508233510c72541078e7a01745e840e7a54e390206fc7e9022e059c9af810701ce1f5c12a8733089633a406f96550c7638e45dc818b0232095c0b8411981be1fa408b816726be112c12a96550c762ee408c8121020e039c3eb8ce90faa1f9c227845328a207bc12bc21107f206020f7c30f0e6609542258e39149e294c5dc818b0fce20143428257071a06f404282590912231445088b3116207ba12cc36b0fce2014342844b04aa2ee43998e39031610f412c93411e9622d445b826f126223e419c865106c6174c3ce96e30fb21dfc3cb873d1d0109661b582e7067209bc909889f114e45ec49b86510f3a1f643cb8e4284af0e34433886322ea45ec8ff81efa4261944329841f0bb61d3412b888e81bf039c3eb82550fd2045c9af8ce90faa1ccc2258107071a1f9c18786370c822e6c6e98a250242086c0c58171089e114c22a88050d0a037c24481ef266e219c431917522f647fc9098653083e1d3491141ef86d61a142258b9b0e66374c0c5838d010a07bc35c8905114222cc909956d083d07be3cc8dda81bf086c46288c910ca22c448393370ca61ae406f856282e355fc2434167822e1f5c12a87e926be4bb2093c7d51009041e3f4843d020d039e3f4843d01ce041e08b825526be5412073c0e7022e1fa422187d704aa4d7c9f341058fd25892073c45107221eec08b82550c0e112c22387e9061e4d7c20c88b321c6577c0738487280a231c461816703ee22b442883d123ee0d2c12c82ef0eca1d2c41085f30e6604140c58e3a820b112c5df40e787221eec22884191166577c0f7810721c622843eb8171036604141e98827115a24dc46387d9090a039c3cb834306e6225c44c884d10e6088c31b8b6b024e00f484c41059142041442888791dca426401e825704e9106622883910f7622ac462892f07a20f4c24384850fb20414073834510ae226c3cb837284ab10f422187e90fce095444541598b4e1522084c7bb08a20e4491383ab2352227c45088a923fe231498f95df090e12141a281ef021205ac07381590832215c39c91ea91171f3434e88051d6a211610283f084ab211412a87d50fd21f9c34e8805245a45cc75a847b23924f244d28617225258242d591e11115224e3b287671949223666291ab16ed222e3b090f10f19221e3b280be910b1d9c6a64881952a21ba42ac017003e018c42a486fa85e21bca32487d83ea46a2438d509298521be25e961290db1d946ce485f8ed6361a42ec18b0fb7048c3ed485b83164fac8a748598316175ca1a95de90ab053c0c1428584f60a140154853a2d259f20c6c18d1656048c567484b8bba4e2a2b1c5630b0e475a423d1c9048e1b32422c44b08861fa43f3869d23921b341238841840a587241fc211264920d68a782152b8120ce8a782152b0104764199643023a046c65a4833966a2ac40918ad88113099404440db81b602323cac4512bbd1c763f487e70d4a25e43e688050e3a1e52418cd8d09aa35fa417cb8b0c6a2e4240ece030eca381240cc63f2a51205e81b902120623fd44908ede8e830fec947435586aa0faa38ec7d50bca1fa43f386a524f620143a0847b0cca169c3a9871d26c91f6eaad81ba8f8b1b7c3a38f108f371e6c05f47c1970e048c63b479b970a048c6aa471d8e3a1e323cac20907e11e463e3861a8f1f112c2238f2f2bed1e26a3e94948b3b16746da8bd3042a2d2a3becb4d160e) (ReplayFast.packedGroup 6 0x22205ed0031cf90106020808900ea00ec21e818b0c6a350a020c3550112048c1e8821b00ea1ccc01d843d0fce06ec433886310d245d4475917b23fe23248c48487089e02f48cd86850082049c66f40418a0e01049a040bdaad23592044c3d1043601d4399803b06aa10f40448e3d1ab2062c0c6843d08961ccc03a803b166a110c1e88d5901b60fe412b83c906aa095430387e7061e05c48118ff708aa114c420824d01ea03bc07e815d01ae0e047718f8920ae213c825802f0179036e0848d08811301743f487e70bba1f340b3403b87a20d5402e82550e66112c223843d08861fa43f384190076036c04487e71fb6092c0a580eb0c7206343218d36831b046c19a40eb8fce3f6c10d80eb031a048c31a8ae915ba062c0f7418d9fb650a457040eb843603ac24c8aec81d7217431a8ae8811300ec22587e70fd210f4223805d08323f6c0758089154903ae31c86431735036e1e8803b0e66095422587e70fd210f4223805d08320d5422180db17060e345db8fdb0496052c553821d023e4e5c7ec845107f62dea06dc7e70fd210f4223844b00ba10641e8835504aa1ccc06d8d510fce3f6c3a0818d01d5036e1aa812300760f4410d87e70fd210f4223844b00ba106412a873308863f6c125814b01b634ec588838d272e3f6422883fb19d9036e31a803b8e66095422587e70fd210f4223805d08320f441aa830f007638e46f5863d1fb62d0201dc7e70fd2106401d8fdb1aa62bc431e8d3c80771f9c01d8bb91fb62aa431e8b9e80771f9c0c5803b01b6046c7ed8b2c81b71f9c1338d01097620cc596403b8316181c2eb812310ba55a4109889f114a45ec43488ed266619449ab85f70b22157401d80db0d2223f441b43d186aa017403a82550e66112c223843d08861fa43f383d11a6636ac5c88db9031610646cc95690246175c44f88a522f621a4476933326ae17dc295808509a2160441843d18e66110c225805d00ea111c21e87e90fce0f446d884191b2e18d46be43d180ea110c20d8dc1088601d41e8841b1b421d943b58dbf1b261b7cb30441b80ba0f4422187e70fd210f4223844b0832106c3e2886c8aaf53bcb3e441b8fce1fa4221843d088e112c02e83d10832367a1e8c2550886112c1aa843d0c6a34bc417818b10ba55a43599491113d0d563f387e9087a111c225805d06aa106412a83d08833106420d43d18fce4a3c20883d08933062c08443d189320f44a268cac89332b1c56886351595106625d87c70bba12643c884192ba6542225cc18b0f29106e2ee935f0f2210640f9950888331f1c7e743d18c8618e4646435584aa1ccc223844b00ea10f422187e906aa0f4466b42218fd208821e8cb771912333410d83d1120a1ae42dd8c9a87a331e45bb8cc503163224666821b10ca22c4446919b022e4d7c65a4355888e110c12a86850fce01d43998cc5199a1f34402844f08962ddc644821b275a111c21e8c7908962ddc0c588b31162106c20e87a305ce1954295874d254e02fa1a5c20b03550d1645b886911f206ec359919a86871d946df4335aab659d2133d18904ce1e52020c5d723364ccc2fb86350d121d342ad804109710cb651d85f684cb546c784844f1ce64c449dc4219a6be3912084c45110521e52075c38d165638e467f8451272d037e19683350dfa4de43b040898c7218d455140758112190403a40ab8bba042203ac0eb011201d405580df04aa110c10c873d00ba36ca10cca2d071a1f5c3f487e704324f9c3238b0104e2338c3dd91a884331f5c3e693e70bba059e2fe861b02431f3425e872f09f504262fe8107ac26041485340eb811202ac03a838d01be1ccc3f3914f113e45ec8ff80eb0c82042408391a88213037c055807501121904011830f0c0e042412a87e90e6e1cf431d864700ba38fc68f8b492a6e0862083c79d0f6a07d40c58121083503ae0448255089603ac320863b177103ae05580df00ea0224011830f0c0e04241c6825508961fa4075810716fa46a43db864717a209c455440eb8c820226055807501be1ccc303844b0fd20c3c075816702120d0c1a285dd229e2284462897516f202248cc8265154502264ba844f0bba19149af85fd01122a8a1a2c5dd229e228446288a510d21fa48c99675089e28ac676864526be17f40448b10868702ac06f807502ce453c452886901d61ccc22583452cea0d0a1a2c0eb089618dc5cd43438fce18dc8a788a1118a22944838bb70436464c7ab844f0f9a201434286b90f3238ea132d613214e08642fe84bd0c9a54220b3c7330886112c07580ab00ea037c0b385dd2c4635dc3b58d8282cf18dc6cb914f114a21a444f91ff22f618dc5c6818b23564d040b382598d66194a075c25500ea1ccc0758259031637aa12cc25508962e7a075c0eb04aa1ccc6f540eb8156037c03a914f113e47fc1c6841b089e4d048bd82550fce0b9c3e688050d0a194c295874d254e37ba03ac259087a09540758d6b00ea1dac36f96611a91096621e825881d710f4075825984aa5412082c4bd2a1103ae21e844301d6041210cc5dd26be584c39084bd0bf904163208d2e81d710f422580eb0c822e02075c7e926be10f4322864115d204b412a87890bba17f410d80ab01be03ac1b58f5900a60412075c7e926be10f4322864115d204b412a87890bba17f4029821b0156037c0759193118a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6940d182bc881b1dfca1841cd881612a2071c6991d8d0336a9981ea8193136445740c181c60732033c017027e540a032c02505f254ca00bc0c9002e1034919801680471b5c7a24017802e0324011837f14661db44c840638802110440a82430959007e40790fa802f40440648017088a019c00f88d10cfe579ca3c401f8192033406088cd0b9d005e8088067002e032406680c1081622fc2e7401780ca018c00f8017028e1dd4468815712ae18ec4a94775803e005c0a38edd0eea525a032c06301920ffc032828b05b921ce40784b290df0a4419f414d902a19dc549406780ce053443790110eeb502403180c9286e1dd2437c067029a19dc0648815003e005c3698243047a57d23bac7750c8e18bc4ad477590de254a0a7c80f2c69053680880671dba55e45164067a02221cc80888d1119e032400f801700ce233445f814880cf404451680670c6e289a033c0c920222344467814d0882019c031850512321bd41df87b10ee9053646880c900c6007c00b814f029a08d40c248d181923c2c205863f1f35233e031818300ce0194031815712a60b8c16e86f50a09233640a844523e9230e06583c49183046c8d448bf8192018c45ec243030922ee338936c913b568c3d48948913710fc959488f8f1a2002446c64b0a910b26041807f1ff9032e3d886028193008c06480cb0e8a28ba065cf2d0192008c51740c98192032c3a390108197032474b90108193032c06487b727f61ce43ec893711963e6c446888f05920a1c44d94cc911b0324168888d0046163444e488d8196223244dca0b00c60db4766840e90e31144a9290e285bf079475181e0819703241fc80c90046032c2088a34819721c44dd80231466275c033806501960b7c39c965904de223e9a48a308197008c4eb887113760e2c0658f0b0f761cdc3ec91a9125e223ca5040cb8192008c51989d700ce019420289bb019609bc16896590e720b7e44d8a2e8197032401189d7146610144dd838b0f7622ec0118a3300ca018c39b873905be032c51748bb804646a408b8eb7113b1dac511489b8f9651ea065c05d019522664059634911f2284447489588964df2447c0630c6e189451682370cf605fc08b91891d6a2702440c80d283d21c620280c890ab113c96e450b88a2121a128c67b08924a32064ca0b24664044011806700ca03241f0850b089e094443888552c2628a43dc88810c5628b2440c21100ca018c4a48117027a26ec24388c5118e228449883af2b0a1f6242ac871246603241288855202121c691980c920223e6c440802300ce18ccb098a2890df18cc514485590e221bc42a425180c60942064c063019209460c280bb1f35032691990110046032406082511f36093c4468633282228a2446cf9b110318fc78542518422008c4eb92332022018c0c1888104a221be11b935c84a3008c4eb821100c6060c4409233202221bc1284881822e48cc80887bb14160194031813d13760e2c8d48f590e6e56ba437c86f10e721cc31d862f148d21ce5148625144d21c63e7947e90df1a749e4486d8dca1dfc7f248578f6217b4428c3030869213602993de89e710e42794841aaae129a418c13d080220c40318182906304f41508ea90f62180402a83991062575a41bc75b0ec20d8caf8483386c21272418c3971d5120be26f867d1d7520a68c58f96904f53bc2fc852490433a247e28e4286230c447cc479d9fd611fa3cccdf70eca37d23c8c7651bf51e2603e80831f1d1d3632e85a525e907f60fe81ae8e9710f421747418faa186ca6187b102d91cae040807d01063e92359d0e50c0505b69f8954a82cb05940b646918e421802344c5d91b2d176e2ed86ac8c9b2034ab846498f6617b62f685eb005517ce6968dc108a235d22edc80d100516ee36982070d91164640689772ac21b322c3c9692cfa1bf22b1c06f0b4e4d4a2adc0d10a9112ee36f8f1688cf01e422ac2410201114e323862f1679106e8738e891cd6188472744198dda0bec3ae43e3887a0bf419d43d1888e50520fec1fd086d0d5654e91b907c50cd631294de85df17b408a429b841210a4b3d4299818603442e7426790e244a2132c63b0c6e308a12bc063008a58c212ac1f1155e048c56b421f8f9e0f9a10cc607250a37cc3168b188427203c232803083df0bf4ac641bb8f6217842f18281011506d69428b3f1bd2190c72f418d8afe06d42bd4167813a409a020c44b00762f240208bc100eb188c5d24041889601d4020415d85f61bb4a9e41278f9e1a644bb40eb80f20b7206dc2fb04d90226233873480eb137c21e844b1712111c5bb803b179201741438bdb150a3adc0ba8ba517c21ef436a811717be453c4868f4480832ecc3b58be08077112c21e87e9061e181c12a807500ba0d541e8803b00822f5c5c48bdb071a02245e0935f022e453c44f88a1115247fc46280db043a087c0558b7f0f7e11443ca90e307a6532c24281f705320a6c428885723ee226c177876506e5036e08b914f11422314452890717ae1f9c7ab8487089e1f3440286850d721e645f0408980ea00ec225804104aa3c545eb404184aa01d4399803b07a20d5402e843d008235b43f480891c8a036c08b821881b739cc0c582670156348a044ce7303161f9c2f881232ad2099c44f88a51a4645ec8ff88690faa0992020c733007601d40208ded0c6a) (ReplayFast.packedGroup 6 0x582a62fc7650eda317a55fcb550ed22afa66fc7650ed6388a66cd6411c8619145994a4f8faa1cdc36f9349254232e478890db148f33545238a4f09820e6c41b4c2599b21ce439f8c2499b3318439e8cd39bf21da461446e78e6e1b7415886e729fa334a66ac28d04fa00aa669c7371e72436c146802a999f170c3674ccd821e54c2664c7370dfd331e37086e317013186745876918c1125636e91848917122c24a48218c8220821a9cb8106a530966fa876918493306117817c997f04c4b064cb98dbe53f2658c6370c4a38243b38e5a995f1cdc86d83ef07260a2c88886f907861b845c0956496932e4c10a821b16912eb65b1876f1759280639b8393140126964d295092c2132ae26d86f699471cdc4b1c6ff09b6258a417d54309be20bc37b86e30e41325e370826696731f3c23e86a310092cbe59c8e310c662cba5c3c117170d2ce631f862516712e1e5c3889a992319bc3f540a38032028a30fc5dd0c3d322640d85a518ed0f761ee80a32be509ae135875e990b090cabb4c81a28637ba63bc5df0ce231d6249810b0cd531c62ef87b298df25443e94c6d88f60352635c03b067926665db8998984718cc3238d38970305145c04c218cfa2fbc2ff85fd09b21c825f7c67d0bc2254439084e10c092f4604980d4976f3e4c2ff4b9f8c7e18ec5634b9b97362b2c3198ca89737189431f8acc9723083406a4b8b821606b25c3d0ab29112e1699485ad14252cf671a863f16792e0e34e8590970304cc0154b7d92a22dee390894896f309145bac3f3070a12a245fc66f117d05ee230817a8b2320342c84a5d8282272a2a0c6970cca1c4c52e85410a8a41fa5b9c47511350bbe0cd82ee96df406c098802a87eb11ac1fa4b6d82621aca521c46107e6290a5b5c4390b6d0a7e144829e96d31c1454e9636922b1a0448a4b5ba31202fa59bc5d72806453a0e6c24303992cb633c86d29657027434081e6965319dca154b21824646a23c1c815281d1e063c0878301a91cd639a931a961f0e6c105838387060faa582c46508721f3c9948a132c724e52570c6a316e123ce479865495bb1cbc30a4ad588163bfa1fac7cf07ea129a138d603100502ae13880aa8b2316444004ad39bce18cc58b4acf8cee20342ef93732b861a6480c4ac5ac1e147a561c18b21dd2ae61bc838101a92abe40686cf2bc20fc22b0c807040a1afa2aec0c701a2091a2acc6a901a915562ae85610ab215547d74561a17a15847d9455d9f6a431c2ae90be955b54440d786a312ed033606681e8955711142db4aa9900a4ab44014aa7aa2258740d74aa5835e57ca54bc43f073611d4a56949b29012a5664d8ac70c66323a548d099231209bc545c11714f5193623d864c8b33114410e91950b312a0658b86451be129ee9c990a5112929de225809d29f129ae17d876091fb112c47e41bb8cfe050c0dd85fe81131eb43d880888d271db455b42df8cfe1a4c4518137046e4aec36986cd009e15d444882de94cf119440792212872200a1bec38506f9298e12286d292473a540d483a3247d068e34c81a290af19ec4914017802e215a413c017104d1ace00b86b294b3005c5334a53802e3ca23a0c0170e81210600b88408c93005c32445ed802e17b2279c01709e5164600b859082db005c0b64691802e1a42414c0171051149600b85248377005c0dd4285802e0a12390c0170e411c9600b87248c17005c3054569802e15a2253c017094d170600b85c086e3005c1b84271802e09c21a9c01706a50d1e00b8346856b005c15a4359802e0d620c7c017031d0dde00b8376816f005c05b4a4f802e4e9a523c0172b49038600b80e080b7005c02d4a3b802e2ae23e9c0170fa528d600b8a949467005c8894a31802e3e5a1bec01706f928be00b95fe945b005caec4a2b802e5822514c01726050dee00b837a944f005caab4a25802e4d62511c0172ad5282e00b95a09403005cada49e7802e56e235bc0170d6d275e00b8fee939f005ca874295802e0a5227ac01709e9272e00b94fa9393005ca7f49c1802e52924ddc01729a126de00b94649357005c93849a7802e4ad24b1c01712c5266600b901e9323005ca104985802e49424bac0172769256e00b932e8457005c1154957802e499a140c0170501254e00b910281ab005c06a402b802e00aa4a8c01721c9253e23a92dc92871baca03493f873611d4534493d872a10149c8493b8ed6373a49cc8cd26a524ae34c89c692530fe41fb4923802e2034a6249218eda30aa48fc6992b86538c3344735a2661cd248ec2150236528a48dd2ff0cd1245600b809d27263aaca5395a103d116de3e785b6922719bc34c88bf0a521ea438c4911826a4e4a486c30d2c020d84401490b8dca5542484c403246524163b68c2092030fec91945b7802e11ac2db48ff809e27ea47ec09d067923c6ad8875a91d758b430e8eee91cf1ea497a874d25b5239617e90dd00dd238e2728a910c0523860539417009a05d246fd51901e20e1a46ec405226d236e46d842b2b89236e29f87ff0ebd23664e38a810f5a235246bc43f29052356339853f00da57bc33448d3802e17b4ad5802a91a319bc34c87ad0f4e19943a984ac919f11d486b48cd802e4a1a45fc0170d32164425647758efe560a256c69927450af600b9100843311dc3c38802836b19cca1941a5843206d20d1c4392106)) (q (ReplayFast.packedGroup 6 0x232c58393cd0c8a18fc6568a910ece20620b5c7bb0fb224b4454839108a20f4c0b58d28960f1eec25387d9125e2284225867f279a2bfa580c27f0df92bfe32286470c66324c7408de095f7321c3eb8afb15fa2bfc31b8e7516012bee6438b0720ce1dac57d4eb3822e46a2643c647190d3abe36e96729d5b2a2499d897e9d5308545cb4ea789be45c2752c4dd13913a8e75b8a851d3b05040988a349d2f1ea44bb4e939d56273ca7a4e8b8076339c96e8595018e113c1a4848506d621ba740d625231109564e4906483e309540f88b32910b1d944424c178eca1da460b4e7789ca0b9273ac67b170515663558558957f1d9455f49eb8eca27aa5fec76d17f939be3b28e349cdb1d9459940239b36367c0118d789afb1d946be4d898ece36226c1c95105f251c252ec67f0dfa52bc8b286e114b93376625876d1cc5321e3b28d8299071dac6e54b5596461dac5aa4bf599ba1db45fa4c7f98fe320c0118c86998f331c5424e5baa42302a663ccc71d6d2e5e5cb821d17a901ae223941b06b21bf43d7806a86a7550ca9b86ff09ca0d4a72bc4472719325e323914c896f0e8c25b4b0f8dba325a239c473161d2b864068ae097071f345c14121824252e2430c0b310c133362d29280899b1eb4266429b8f560a6a655c5f91999321640a8c8491cb10f4472472f8f9a1cba38dc6730e351a6e013869a9673203459c48338dc232aa3c4c07f0f111c5e21388328b57178438b434186821d72057c5ab015d1aee06786ba8027143c009449186d6124225ac673096921860589196899b13344304e5384ca53aa011c7bd00450bb617682749ca310f49c64265aa0209943208c3e9c97014c9644af99c9618fc31d8af89c972bf43238d7881131ea40444b3b8c8e18bc59d4e33812a3bb2717c01d0136014c8134e258136388e19f8c770679322647e889518ef0de4186415198ee152c0688151191138562ca816485371ec414d95c29c1f1ecc91e85f92ac920863eb88209c1327043674df78c76191c5994df58fae4a144a4866c9baf0a2402983c685032e0414083c6999313dc6644dd5901a222a6e3c47908ee0352344c6891b29211640686992aaa21144bb42bd880a272415e4d8d940e1aa45134d7f88ca09c24f3c23d0cf64c5c08595f2857b279c01282bc9afb1d9c6c84d65827a50226a8c1e929da294a170c7cb09620b82572cae51a0d22f620288bc85430a2409c82a095cb18fc5724d3b8f9622fa697c391083d343e4af8637236933d6689863315c9339e96e93472459337e66586371965283e70787671ccd26764ce8a0f032a0c0406a4cd38c6e18ac719428f851e04e40104437ac7647720cfc3a308f2067c21b47998f6e1e6265fc7ad197e28d2561c5d71585328e2f2866520f2185a14ac295194533262f3861a995f1ec430d4ca388924bbc1e3813f1391317e10686168f331ee43dd8d0e894f129c39b879918be0a1c66f86fe8f33129c39b8c5f1946309478884a70c4a1e6439c8c971bcd328e253873f0e7a18ec7234c5f866a1cf42538c5e97432e8439c8ba2984f0ae4678873919e930966eb87391bb52f463b38c8a894f01742534b4d8ece339a59ec4e509ba00aa597c18b083d291e63b93729403280460d8767184d28063b4876f1b950a6e34c829b12ed129e2538a3e9247082c49144a78e6e129c36e954693f70a2c16a49418c8e19045a646e789ba0e5c5c045858bba19f406485358e424d7a25bc19f0229129e02e845d88ba257a24ad2dd0d3a184c513445d8c760cd666987650eda309a170c4a71082289425b42b98e6e1f3c15c82e10dbe4a84aa184e5136e1ecc86d895085c3250415c82e104fa0a344a8962318490b9626e89ca85c30ae466484df092a309215cc6e70e6e0b8436f934925423c4486d85190dbe1f3c17294ef07f21ac415c818285cb1b7c52342e18e6e0b8414583ef0f9e0e4c1e18a0125de444402983e505ca250423d845d066a0fbc3e7839305160f0c39b8ce32222014c1f2847d08f61fa43f381fb195e27042c886d313f614d2172c2e114020b9219ac699095a19bc2f693350cc9056e0ad83ea85c30b844a086e7165e1ce419a8b3c85df19ec225928c85cb1b9c3eb816485c334ec17082e512823092172c28d050e0fe43e7859505ca1bcc26d89b719aa1ecc35894ef243e0f9415c817d08d608dc22642e58cf216544068b3907f21f3c39b86f70f5e1b8451a86b107ca0ab42358475138211342bd858502520bbc89842e19a76203459c83f912821f3c39b91850f5e1b8417082ad04e211ac23a8cc917a20b9406a86a1184a19e42c84bd1901a2ce439b8d2f0b2a2704651844d046e509c09482ef0d422f4429a42e187f21cdc35882e100ee28d269dc7d70dce3bda172c38100f20b92630c47d07c9250639b87cf05621b9c63089409a6f56349538d338f0a152240ed4ef0291046640e876b02313426026805103d5318636e947b097a475262fcc5f18c1337e26f8c25984a1cf439c8d08984b337ca248e8a949f1a9433894248dcf293c3738d33050e3092699c737192e1be2697c3f909ce5594024817d05c20b9415691189a471a9498649418e6e2502684cd091bf1347e2f08d198bc633525f6c76d17d932963b78ca49a2f04ac51a4d0b989a1dbc7074cff8cf633fa684c7671b9933fe40a916e99db17b43324ce38516) (q (ReplayFast.packedGroup 6 0x224c4428a91056a02fa442c2ef01d2008c442918d1222387431b8e029223008c3b58e8501d2221431b918d0231224e08b813516b5221601183d387a638743158e0c87a71dac507862b1d090d6601187bb01d2129c1ac823707a61f060118d8f0ed636f21acc02301d20d648c68d9d0c6e36d21e9c91107a64e4a1acc0231b4e18ac1778db4851f3adc26f966305261aca011c023051e0d64285c67917050d6614780230172343c147802301d200ec1ac84a7004622141478b4b112602e401d8b4d0eca142c66f87bb0fb224dc465892f11662284b2c918904de42343e0450b8f761f6449b88cb162e2efc2858d56969b1d945a680b919be1eec3ec892f114255f431b8bd4969b02e401d87650f761f6449b88cb125e21947218bbf1966086cb2c91931ea609bc227836b067e021404d81bd15f30624a358af9134d2d2e011803b051e03a45a5813505692d2e442828f004602e401d84a70b2a1eec3ec8937119624bc4508a911e3a1d9431b8cca8a17086c2854b178f761f6449b88cb125e22cc6568d53162e59621acc2b5027204ac1ac84db05790ad614883c5056a2be63d79384856b0a441e282b50f5e3cc22bec67d0af9221660b8023051e2214449c03b0b292216011828f01723d1c3b286371b6d1a562ee88ae851f28fc01180e916961eec253803b1afa1f644978937116623a446588851aca0a4434a908d0eca1d9c08c8e191a9a0e5414780211a2e3e8a442c7bb094e1f6449788a100462d2c5a688930f76129c3ec892f11422214a0448938eca1d9c57c8892969b008c01d93cd16951a56337869519452d2e3b287671c3e1d9c3b286411b99221608b91891125008e0748023110a2d2c598953b088e1652488c23712212d2e3eb8ef7166304f4592c4df288d2c763178c2e963710149b348dd8516237258bc26f21192bfe3d78399072e1bf457dc4db09c600aa461c7ab2c021c5c4014371aa46230c27289ba804703a40118afb15be0dc4312863b191d2bee44980238f76129c3ec892f114259641378023110a16343b28ae52afa18ec5d14af9823255f45d848858eca1d9c22eca0f0c5e3732011c7bb0046129c3ec892f114259641378937119622142c68a9108b92b463eb8ef6910b1eec01184a70fb224bc4509189022e596413780e9110a2b4451f4ae59c6a18bc6ed4ad18cf608dc16f844b03d6025cb269540910b28fc2538885152b1d9487348858f761f6449788b32cb209bc49b88cb089642344509189022e0e2c49688a911464aec2728b07110924d621e8594921f1db45f34819887e16521b8cca90c5e32320d9c4510f2a06cc69440239b4a008c1b894d2804720642538ad10046017460b40238f761f6449a890f125e228454a8ae52afa008c6ca4ae598fe31ea571d66318412b465688c1695bf137cb11916517dd2b4625382870b1a1eec3ec892f15a218bc6c4437186e203a2568c8a118f642643b3826f0b1a35da344cda30d110d1e26f88ba80d70d1c148806b03fe548c27289c8959704f455fc40507a12a565c786251719252e26d89c890ab335479c48199b4a03a4a6982df90321f9c21f82de903319ec11b88a3026e07ac95d84e509be05fc4a895452c9a54da12ac9fb01d303a412a8ae30c8e33ca12ac0e904aa206442a8b310c6e2d2c5c1867916a9215640c80e904aa50445a5864116292066074825516762c5212ac0e9094e18fc32282551032252c6ce8bbd1c82085442a8d2892970954322864701d250446f7481984aa191431f80e9103239d4720481984aa03a43dd84a70bba19fc0dd85ff07a702fc08b89de84ab191c3198de501d303a440c80e907a6095405c876715bd0956074825487a703a41e988198eca2b921e9c64701d2095405c8b4c84ab1d9467a40e981d209543b494d884ab03a455f80e90c8e095405c8a0084ab03a431987690eca3132074c0e904aa1d941a9cdf7162d09561e98447271a0f4c148835300d61bbc942816b89ba13942ee825481d30f4c148894b103218fc319844701d21eec25387d9126e232c57c816b152a0084b388e8b1cdd2a563b385951a89252e40c8e5707a5206690386450c8e0f4c1488cc70ece37221e9c0e9094e0f4c40c8a9512962e7c565494b8f761f6449788a10fae252c3b3957d163619e45c1866c92971f5c4a54a95952a1d9c5648ac70c5e2b3605c8acc952b1eec2538677071646a408b94090c0a137c3b388c1963a18bc585481987a61f5c07487bb094e1f6449788a11032401c736957d15a1206640c867d16490f4e07487bb094e18fc4608a950fb224bc45083d30cf21d9c5d3940b19390f4e319863f17061eec65483d317692a5646086470c6603a43dd84a70fae1f6449788a1152a502405c811723122f4254aca9528162e72460c6450c7e03a43dd84a711822ee41e98cac9183191407487bb094e1f6449788a115fe19f43b38ca128162eaa1e9c38b118103a622593cd01d206ec90340e9894e2bec1e98c8701d219ec6c18b831735360e2538afb07a61eec3ec892f114224dc4658a91164b1d9459240e981d22b2c568c63715a103a63dd87d9126e232c49788a10fae2a443b380e8990f129c225867f279a2062583c9510f62360c17c82971ff61d2a40cc81915a2190456348198f761f6449788a12312045c9af928487a7112c57d87bb094e1f6449788a1126e) (ReplayFast.packedGroup 6 0x4d42439c7af0dce1bf23d2c4fd2a121e92420c4fb28ae4e04069826a9027009c338854709251f8e5a48b028fc30e1cb284087810e062c7bd47838f0a201a2dcc785164111062b687ea88071f343c2948c87ff14f43b0402d87fe00b422091590516254c3d587af0806186a27fc4dd0df91296978861a88071bf41e0cdd709490dc658786f8846b48b42d08ce683af4e04a2b8a18826b1b94b394063816e0dc2016c13507fe075c0318441078e0b2c11a84b3005a0604a2e4235846a597209ac3ff03ae018c2208135027e44fc03d838510e5075e2dc881308061f843f184ff059a2c1c22087ab0782018c0eb849b095516e603181bb0cda04d49d245439bfa373c2dc8df28063076c018442582aa0c6a170c9510c010abe3d5883684af0a2c0ba414da2664f5c50c406380c6053414584ff00c620c40d2c25703490a864a888ae84af4a1417040f78cfa1602031c2a107fe110415783c722ae1ebc03187ab227e03dc1cb8257084a150c4204425884a0ffc15791570f5e018c3d591370f6220da212c3ff08820abc1e382a1227e0dfc43942af85420ffc22082cb055e597443942af855e0a82200c53d05790abe22082cb07fe1e0c2008ef685430a841ff806308820a2c49e817485430a8414595a7084a27241cb83ff00c62d5416e8a01047e08b4157877696ab0a841458425072e0e641ff913700c60dfca8b878182ea273c95342af8f020abc98d8b4d8a8603525a5d1330e2a2862590c5430eb52c5e1b18304960f110420188130965252e029881c899f4f5c26744018802252c3f14af9a9aa39a472686231bf50526013801d02912b2e96483c6952303140678248940310040c240f7888203dc439495f878e04e489b835910de0cdc05080c52dc5252e16984fe92132b043188c4e917b167c36642e185c2190c3148b3e85c32d3c3188e5e80c7018c484866c80c7252c22084010f06018c1ad8815048611bc45e82cb22ae1eac17096c30d421b449878fea9297252c77b45b58b6a38b24a5c401246517d61ae878c852317d4148893d9c960f1a410cfc51042376a48fc7cf117d244651a89b7285d22a626f8cbe910b42bc3ec48199d6e137c33e9523204e01343599663013e031c07985510ba1069e6ed876b1b8503a659c87cf0cde03a434c84ad1236169c2a5891f004e069a074c475024d021644a88fd06ae5b8a011c023010a03a440c8adf11090c56011808501d20c5416f88859a0a18ec6794819810a008c67c4315810a008c69080e9062a34448c686371a090c5601180850c563482042c023010a0c544f54085804602143b28d070c4a344a3e0c36710050c5628583148e9f3adc542812d027628d21e9c28b26ea2c6a1acc447056a0a442fa83bf0272252a18ac085004609563eb8ce8810b008c8fd80e915c627ac011c0e9004609540428315166219e45c194d4810b021401187bb094e02fc1c58359062a59643ec91a904de24bc08b8eb711420f4c3b6895f2afa2f721e9cb650246310a1acc023017e021412a84a7062a460c3a7881911090c560428a3e84ab021401183d30f7603a42538255062a1f6449789371166232c59888dd0f8235a41ac8c588f8318dc4af4315810a008c8c14255810a008c12a87bb094e1f043ec892f126e22cc46588a91cb6455422890e3090e121410d831516c922a61e988dd01d1095612a83d387a6008c04280bf094e460c3a7888598161db46b8474f8f761f6449788a1213224dc46588b310e21d3a1e9c023010a02fc3dd84a70fb20e2c8d48117125e228484c826f1cf60f4c442876f063a1db44548eb717ba55f47a98e409153129c8aa8f53175d221662c863718863adc3cdc64114010f4e60a8db50c6e367475b951e86b3114487183150909021601187bb01d2129c042844705222b2c49e83590fb224bc49b88b3119642346aa863b1a7d0d665658d9d0c763602042c3d306b20c3c01187bb01d2129c05f838b15c622148d480850e9e24d43cd474f8f761f6449b88cb125e22ccb2c838b235200f422890e30e9e1212042c7bb0046129c44287d9126e232c4978865017e5964137838b235203a41e98ae31152048c72091931ea6113c228836b1aaa10f419f808501362be499b48a980460d6407483d315c62ef431b8bd2910b03a401183d3017e0d64571838b0f76129c5ca8b211b390f4e01180e907a62b2c4428e030c76372a442c0230f761f0425387d9125e0f4c4598447126e232c148908d0ed635c4074893d07a512e6337928c81c719bc07143d38f76129c3ec892f1142008c05f83d31522008c1ac83d30f76129c3ec892f1142221405f43d387a61eec3e084a70fb224bc4508023017e462408b965904de0e2c1ac892d115222cc33b940926e6252430284e512222c5c3b58b071c2e12e46a54b179cce269e3178df8922324445d743d3894e008c05f87bb0fb224bc45083d3134e2a46abe8118934f008c1ac87bb094e1f6449788a1017e0f4c442c88512231dac5ee43d380460f4c449ce1d0c82372a1e9c023094e02fc3dd87d9125e22848c4811707a64d8c27284dd00761dac4498e850f761f0425387d9125e22cc01180bf2cb209bc49b88cb211a21948c98f53089e0dac19f8085266e06244d38d7091271dac011835917b922165d7957d1c050d6601187bb01d2129c22583590fb224bc49b88a11196)))) (q (q (ReplayFast.packedGroup 6 0x3fe1bc82fb062604fc03385770a7a03fca5343138d02354420442f18d4e33ba129c7850eb50896251804b0585083e3f687ef0fe21d6c1078b4c83ff2c843b0875d003a34ca017c005005a07ec01184470506095c9a486df005e0ad466384db09c60af44e4939105ae21bc44a85790ade089440e402f800a0a0c01681fb00461b7c12b8bb5088e07fc0298253077e22bc3d887ab072e0e643bb89cf14321e1401789fb127a09dc55c82f10d561852178c7d705ab3bdc3518bba84ef111c141877910dd00be016800503f6008c12b8447050607fc1298053115e1f5c0178aca84a700b400281fb00461b7c141934904ae111c20282d7076621bcb2f8e0f05f62304aba937903be089650c87ed0fd507fe002802d03f6008c12b8abf004607fc3d587b10dbe2ed430d806b0a310016b388004811b2be401cc76515c90016145808d198e00141f78a8f00721bf48b286e1044a0a7c095802a844b1f5c587866c816f409c0258061013e15ec0638fec80730a2c00283ef151e1f5c01c808d226e0e4c3e78355016e04ac26d8053146a54f401541f785160fbc547812b044a0aa401540b789b60a2c1f78a8f07261f3c66392ef129602dc06ec28b01af331c33640b78f5a2692046ca3f00730a2c00283ef151e0e4c89b82570dbe00cc3e7805329de5324178403387260a2c1f78a8f04ae1b7c3e78e0e800b0a2c016802304ae4d2436f80b709b6138c4e48005087644dc01082c50a1200ac08594ef08621fec3f884410eb5001605b828b198e1f5c002844905aa00be9e692ec800b00b40118257016e136c27189c90516331c36f8bb526920e9c5818405057a2c6c3f387e902560bc462c84ed08062e2c445800500f20b1c30b826d0d560bfc06a40058046138c17882530aa61b7c5da93490e9200cc87082a705824a9c2b3856f0c0e058430b8185031e035c06e80051f3200bc74d8264800b001443b887b10f2483c41d882d273e07dc18b8039011907de7d58e9f2d663ea206ed081000a21dc43c884f105a07dc06e92d51e3107de7c381f71efd00ce13682ff184500be995802f25aa20ac416884f1072023418d831303ee40aa002c277000a00cc74d4c59805a008c12b80b709c62c0c26d89c9163604ac17882bd0fd21f9c202828b198e1b7c62c875d0eb6438417f85670fae308c0bb8c778da63bda62cc0230dbe1f5c62c85670a7e05bc3fc86c91ded31663c28787254e438462c8079184531660c680d515c2173a611cc5903092c0e016802304ae02dc26d84e313920a2c66386df16061f3440e83c50fce1fa43eb888b25d92c0e14580b7198e146205bc28b005a008c36f934904ae02dc21d8395226e237401082d7058a0b6c0298509118245a4aba92e9139e4f3450c85c70f0a04063fd8100918313745c040b7805a008c36f8257176a02dc0b5938702a7054c3e6875d0eb60c1430d80d32c2d054e9c387cd0f0e1e1418292a72c2e186a05bc153080a1f5c05b81bb0cd902de016802302a6101412b80b7077655d42fd928d250902de01680230f320a2c9a48153058a101439b82570fae1b9c5d184e5016e09b417387d9125e22cc46086470c66308c67590e31af502de14587d702a61b9c05b85e30bfd1b9e202866c82df48f40b745f9901a1ec43d58837097e0a6c2a495ed01a20fc20a9c02d00461b7c1458257052a054c3e682af078e1b9c2fc9064878f014c36f938722d20ddc58142af8f9a0f0c1e387b10fce1c7441b840328a50a5636f829525de12fc26082ae82a70a2c01680230dbe095c0a98ba309ba0f0c1df813d0bf217ec3f387b3250a244c423c8f10a52034442348f18ff223c23c1c5492bda1e0a0a9c28b005a008c12b938722d2054c1e180530f02255e4e787e1860a1e1c50c4153805a008c1458257270e1ddc8b486df0f621eac41b8b03097e014c6eb80490fce1f8416e83f12a3244644ab893302fa56c4422815288ab115406a42f1919a0bc40154073919a01cc01540eb81d60352572cae50c4a18ec6f34c59a2320b721f3c7cf119a1ecc1f382a912a1310e030857a985f234460bc80d12252fbe14d80e3117e0f0c495c7a92602570a46ac44f0fca2012468c69911a224ac46a8e96802f4cf40ce80170f6528066078ac10b32313a10eca0117de08745eb4c158c8230ca605c6170cd910d64668c7086a310d45de835097df2c245008b9884db1b7c136878097bb1db46314bd58eda30625e9d2e516ad2f4610a8b66977f15243b04307860e03525dec42f041210d25dad38125321d6a5d7c447067d2eae3b68e4e82ab05545ac47918f2237f24a9c95315612e9ea8c83869747139475240cb81960f0a5cdd0630b012e563bb8b0300ee0b72212cce5161230642128da8971f2d644cec76d158104061ca8431133a072c0e1810084f30c5c633427385063222002c273000a09e2261c1af019a54740f340ff8052009c2618b0705063a4c07f889496cb0a545adc6eb05e30bc41ff4b5580f2061a4afc33d03be559a144c28905060d645909391072e1eac3d88c7712bd2c86b32833685130a249f24b078ec22c5c3ad4543a1be150a200c401212d2c0e0ba89cf106d100620088368503204c1404abb8cde421a500c217042a36e23f0c0cf01861f824a9cb4f04362c220aacd2d02aa39aa460cabb0ede230249ec6c52bc2038419f48af8dce) (q (ReplayFast.packedGroup 6 0x23f202bc02d002e00cc2248595000a2d942028056827306ec019412b8516331a06ec5670b75035e3e78c6080d738a42c040698d4e068483a4033806601a400b83590506005c2238cc7052101a603580d700d20a7c1c981f7010f1b84a03406981ae01ac00b802d010e04e40a4806b010e005c06b8005025604e408b857d005a01a43e680dd0f621ebc1db840081bb0a2c002802d146a1bf483284d10ba605ac727832d01b905ae3b68e52810f021c03541498e361c7415e410382de1bf206ecbe11aea17cc69684f91cfd035e03580171662001406b876d1cd6393c3118dfc81af30ac6238623189d021e00b8b1b07a60e5c1cc8afa80d701ac01987cf002e001406b909680d700b400b828b198e01ac04340d78516331c12b86df09b6138c40e83c30f5e2724045c4e30df9021e06e801680670a2c0198017198e10141f7802d00d74bb4034c6791ba9015e1aa8bd50eda021a019c017080a035a00bc01700d201ac0198449002e022c141939107a20e5c02b880b1186257a02bc06b00ad022e00b9233000a4244035c06b0f9a005c04593910066005c03584490f62095c1e0861a8117005c019828b052a095a035c08b00d600cc36589fb02c9022e128803280d706ec019c033002e01a61459136806700cc399806b002e01a408184470512022a081c3d127220a0c439406b80d207ec223801727221ebc14181ff21c20bdc019801727221ebc3d887cd04ae09dc5da83810ab21852034ca3f0066005c03487cd005a0a2c36f8257078e0aba034c0330dbe05ac12b4033802e48cc02b8017246601a40358033027a3bda034c103088e4a3400b939100d600cc09e87af072e04ac09c802b0b7207ec1418b2121c209dc1c08ab900d20b52081c103002e48ca081c10300d600cc09e8143982e3bda081c06b006604f4095813904ae040c9c38956825f169c4004033802e0f4451f8033025e005c1e8806b005a0a2c36f825726922c6c9c391690f621eac5ca8ba705b203ec0bf412f825e01aa09fc7610eb61e1c85b412f84ae2e8c58d408b888e0a42035c06b000a1b2caa9406b81160524045806b002e04bc14d923302c904be00b83d100d60e5c3d581530207095c065cd37097e4a9a045c06b07320e5c3d8801701160a0433883b5076e2e8c065408b80d60e5c045806b072e1eac00b83d102a60eec69b406b80d6005c365828b17de0692035c06b002e4e4408b802d000a1b2c019810280d7005c9b34021901a0082033c0671cf5005e00284072aa601ac14180172691040615983650f81021e6018a0118b901ae2038005002e0a2c9a4909080cf203496e869d046a1a34a134063a1ee46e44014017802e101c02bc0052aa5008667392dd0d3a034494a401785ae0b4400b965f175e0bec17b80570122025c01083b303a6077c0e58143025e019cab388cd041e021a02bc405002e0b5cb2f82fb01160082029c7a70fda1d6a017c31b161100861688017088e0f143d787ab0f621014203825700d62ed430d866c802f0b44017805300420ecc0318057056e04bc46680168117095c460957480c700841d982c505a2015c045813f04d9015e168802f00a600841d9805700c610142038c2f0e660592031d41b028a10d202bc0210f9a101c017840500ae4a340d2402185a2008401783c50f56018a029c2d100a60e541a882b70116021c168805300420e541a882d705b600bc16282b7025e23342848067056e008409788cd04ae12fc9e685b91432171c080435185a2014c010840506a205260a4956504ad0d460298395005e0b44010835106062e041ddc4dd04ad0ec6a88889110110d566ba8b591b8234b473585991d11054e182916d019e034c3c385db1011014e0298063805e095c36f8bb500c60ecc70740638dbe0b4412b8407078a018c373839702a5014e01782d10f560f141aa805302e90d56168802f0f560f141628355028609b6097825704da55949c384bf0fc10d56016800507de101c20282d1005e1eac1e2811702070c4c60c8c0f1582300c5b3850318ad015e12b85fb2ae900be1aa802f08761f9c00d8057100602968b6958c80af0d54017801907de101421d802d0892101c16882db0fce1fa41dd84090e3a006c1d88787060a10943d685df0ec219741f880c3014a015c081884502c910963d994190925102600e801b0812109440088032b6245b43af44258dbe0552204c01d0f4e23c40aa86fb0eba0efc4034155803a006c3c38785060a2efa017c3bb0fd200bc9b88405087600b4224871d080e30bc0b2402f86aa10ec3f383ef005a00bc4008803041a11fc0698361014f1d743af86eb0a9100be3c287e7087611241aa81ad07760ec401789430a92029c3b087ad022a2332053c02f0f0e10ec1aa83b12be21774043d2e904ad00be1f787e7087611241aa81ad014e0b5c1688405080e00140168087084a055401741ad835608241058804810f10ec1f78787060a009422481ad07761fa42028407000a00b404387ff08fe081455781a4810f00bc10880870eda242461543bfa2da0d8423f80290ab50d563e687a907761fa420385ff0dcd05560aa835486372bdc2288ae682ab0c6c3b6815486ab2f44560408797c217cc7c5402f805e30646078c0316ce126462b402f805e1db45f08e7f02aa021c6ba43138ede00be3b68e2c800b00141418f39005d) (ReplayFast.packedGroup 6 0x12c43bf87cb1dde12b4a2943538ed61db45f241bb83e6054206ec0dd0fae06ec79e852f00ba0dfc42490e105ba102c22a835325d912664078465095e4514b1d895a86a7115406e81bb1e7a21241bf805d0a5e438416e840b06a6001406e81bb1e7a14bc02e837f1092438422a849905ba102c3b294d68933110c40a817505fa013c2df937909ce12bc50c87fb2ba5115622a80dd03763cf4424837f00ba14bc8708b2905ba102c249c9411501115606e81bb16521154246c7650ed6224a22ac0dd03763cf4424837f00ba14bc8708b2905ba102c3eb86df02ea0bec5da8f2f12a2452c0d244498ed62baa0ddc1bb147d11063208c988377110400280dd0dbe06ec0ba8449270e45a422a87cd0d4a00cc91083a488ab0374341880f28660552224c1bb01ba1124338880f0e610efe1df84538ed61db460a8c1a889306ec0ba84dd09ca10062ee86df0f9a4a2441484008883001406e81bb282205d48b493870dbe4bcc0aa83a5006506ee06e87d7101e06ec77b866d1226102c121926b02a9101e203864125ad06ee06e81bb076e0efa0ddc175101e4d243a28913271a032c87081bb08160edc116c45315a507e611681f888770b6403c8a27095107e611f828883b3119421c880f0dbe49ac0ec84ae83771fa40ba84e509ba203c0a1846d091a126c16e86d32216566429841438196203c3c18a190f0a050c2548385130a172cab141438462091414440dd828606ec01180dd09da00ec01186df02ea3ce45da84db1e620d9416a802a81bb008c0ba814309be1f5c77b88d1004605d40a184df0fae19b477b81bb0dbe05d421a867909be165440680dd15c2037c19c81f905ee01e414d8016886b10f417e8340884b14fca58806d05f600ac2f69059138e044439440dd8fd21f9c1c083252b1a4a9c06e828883f30ce417b89c108fe07e21e0d21d25a907e619c82f70afe07e429c88070d46115216ac5e92295050e1e087d705aa1ccc0a142d5804605d40dd840907824e1c0029169074a214c9a486df0fae032c3a282f7176a0b543e6803b25d2013c19f83810ab2185a16ac17522d20d6477b880d0cda05d406582f708121b7c212801d009223c416a95e108fe05fc15991d285ab3bdc406866d05aa1b4412082890ac1109677b880d02ea45a49c386df09ce273c2dc8a190ff214a43f48425067e1b142df86d0884b19b41c08ab90b960b52204c4a3009e0b0a1e0c1bb004605d49a486df000a0ddc79784a307821d149b98733159e045c3cc8d0d0fb224bc450918929c2101c320876b1915101e65b862f19250f0626e80230dbe3cbc69b874505ce0bec5da89510056101c8a587991a1a36943ec892f1166438c1cb876b0781101e406867712922dec42394ee878b1c849b943c19a6a19046a441bb80464d243a281ba87771f4451841bb83760f04002802302ea0eec26d84e3135611342ca840487770f140ddc02307821b7c0ba84e509ba26ac542800506ee06ec20087330f320eea200c7b10f561b7c41b8d370a92034caf843d196be2fdcabe8be2877f0efc3b78dcd0c82387a1e0c3c107a21004202c8210eda0992200c67917060fbe57283d38eda30ea1e8c3c1078b0f141e3c3c310410f1601181750dbe2ed41e1836f15c90f0e13b876d0ed618ec60d43c1800a008c0ba86df06ee2a1426e84e525121e641d983bb9a1a36943ec892f11420edca70909907760efe62d864118510eee3b7831d1c3e3d4c5d843b78eda1dac58e8c1a87671b7c4068677271a244c1d9844c876b38643b78c5482ab05d436f938722d20dc43c38155060a1e021d9cd37060625445be88470f650e5e6b58d5f0c5235021a4cb2106920314186435386a637dc31f8dda8727205464843778e6e4d242534371ab1a286418280d328a509ce1398c050ed63032196c7cf06590d9617d834086b31b7c08143558e22530a1a8c289066e03c419e430b82a60c2a1a3c7cf019e11f4138432d88fa0faa15ed38128ae1d7a15bd0e90c310ace2d0859f100d0abe0b18f04853f1b9439a429b8a720352148d5cd05210a567be81a8852314043af428b989a18a461442898f0e1e1406a428391a61fcc03942818c8a542a13bc2771c0a1dbc62242778eda1dac61642738ede1db46a6426d84d2243212bc80f08da55c2128c63f15e108d620f9333041f0b9c0ffc52b254d07ee600876f19f507de29f86732b8a19a43d687f32961077e721876b1c01042610d810883a70d1c40c41bb8f5e17e40ba41a1a0e639020b7c0e3125622fa0b3c66f0d324f420a4c3bf0f0504e654884ae82571cdc95084a681ff0c4c61c876b18d102163b58c3080cf1a2c85b40578d02059a002c28b1e721b2c0024017938244aa002c0050876338c00b40338bca4192010c0930b01005e00283950876005c14588dd0256052489b80210f9a0dc458782d7058a1bf483284e312960ddc44a850900cd008600288dd0876005c2ca812b0a29001602b801700661a04224802d0f9a03fc00281fb050609cc719809d112a23f40428021004a00a41bc85e50ab2059c26180d120161e34a7a8809221e317a002c005212e03fe00b80330892165407f8b65080a04e49764057827200cc224801700ae1c3c70a4057800a015c84b414985162bfc1e240578066112400b859501fe2d941f7805681ff00b422482830e1e38cc04e889501fe))) (q (ReplayFast.packedGroup 6 0x177c40942a189be0a821d9c44b12290cb61cf832c856b111c15a43978f5a33321b7c5a709990d6637583fe8193178406443518d0229da06fc6df01bd0c5633e8a32860f1f34527430589022d22178cb0521250a5646d88d8845319c45629372844b08fc25441b9970a4ca43e784432cae4e5423983f505ea0dec24c833e83070bf40dc8a6082f71dfc44041558cf61504183415385fa128c20482250032007445d81190f5e0a5452a411980de158c2a44107acde38a2072c03100ba0392081c44b2905039601895ad147d037621f91a081b71e9c3588a3481af273c6764077833246b2024c6a9157100c608c804900621f3c03b85c701b6112c072867f2c6a297427284dd01ba26dc081810713964a14012817b055204dc1fc80cd05e6497406b809101aa1fdc3fa82288207112c8d082f91395039608c80770609037626e84e5136e1a6c51a8c7081b728fc03bc0310f9e05d436f807701ba139426e89b70f66036c4a840dd82321f5c97681750fae00c436f8bb502320fe477b96110c2e060c0724077809204640ba86df176a00c403b80dd0f9e040c12d84e509ba26dc63887b31c1e032c0a98a9d05fe4a142f187cf18e20fe492e80d7030654448c887e70d7e1e1414489d716a9040e024811902ea1b7c5da87d7006201dc0aa83151ded01de01881750fae1b7c3e7839b14e22dcc23a807722d2040c97683f905e10466024867b101a43f451f80490cf600c49a481750dbe1f3c9e6843f08960d4408c84e509ba0b144db83eb0f66060c2c84351901a244c0aa41a7917a1b4a03bc17509ba13944db86df00ee39da08cc7cf02ea1b7c27284dd136e0f9c2f187b2809301240d38118809300c43e7804901ba00140ba86df09ca13744db87b318e2254406582fb07660efa1a4c76f1c310a0e025834884b705d4109ccb904a9069e02482130061046608c81a70eca11720d3ce0d0c5e372a08cc76b0ece269c50740e9a02e3202070c5dd0d21036e15480da80ef0aa42844049809201dc070862f034d038671a876b1bfd012603b8049006200141bb811901c21f3c21e847523420bd4138880d0c6e439c3b281a081c3189465880e101d20a0c44f88a722f624dc3ec87b704b639845e18ac31c150a0e1418767193e55a45d44283817e55a45e2411980ee0124002837702ea0a0c2688625023224bc3ec87b71cc61dac7054119914223a408c876b193e41ec5d44283881205d208cccbb1abe55a45e340e19a8e1d9c6ae4077809200c400287d701c201dc1a88cd9023218fc141435180762c3c37e938710a60fe4b2483f706a10c16246882080ef00ec0ba86df19720c542c38365176a4bb4b2480770e81038618280e086a3212471143158dbe1a942f28bb526c90c1636f8175176a0dba024c049147d03864068ce70d3a1cbc30b404980920384903404980620014024831483071ffc3a6875a809305d423a847b10a64e1c8b4830507f21e040248182862b1f5c070803102ea1b7c5da83f91dee0bc6534839b03aa1a940aa40e181ba001401880e108ea113425c815481c300c4070803102ea45a41cd87cf129e049c1ac42e58f5a3a74b06428b941e1dac3b28e0c85071d943b58b2284ab139426e8910845352e461a85ae82a3291c9b99171097e0542109d0a72c26542458784fe82871e6c8aa40a38146050a0fdc23d0cf611141ee41dba9de161a0bdc2a924dd0376018870701b9053e3529328828708f433d89e71549037651f803101ba05d426e84e5136e0fcc235849681bb037436f817500621f5c79c83f3176a3bdcb0894ab01ca1d343ff8a1881bb00c406e891f02ea137433b83f308d6050a06eccff102a05d401880dd06fe0fcc221833f0b7e12ca06ec17500620fcc8b480dd08d60386093815481bb205422b909302f608c4a2d40318062053c06e80e1006205d436f84dd09ca02b4225828306ca272a0a7c9eb19f1038601880e104a902b627c81fa806303740568031062a053c0ed822901ba00c418a80ad01c214bc345830d270e45920edc0dd015a00c418a914906fe3cf40ed8212845302b406e803104520c52018c03102ea037405686df08960a2c1b28148851702b406e80310507177c0ba844b05e20a0c1a8958c85071b7c17d814880631f5c06e80ad14e2112c07087bb06ee00c43ec892f126e22cc46593e7211a5412018c00501ba02b453882830dbe05d4225834106ca0dfc79e9169012e4de41d2802b143213048a4880f107a00c2141c0ad01c21f5c06e8a710dbe05d4002938722d20b92114c675229102b651f80e101ba00141bb8175045202b4065828309ca137420083c7076e1eec3ec8937119624bc45988a106a60e5c1459098878f0c0c4e5428381c20f1a056c1750dbe038406e82830bbe3ce45da898101590a2e28c828b186e21c46c8428b8ede0a2a28ccc5b10e236da141c7d701c205d436f80dd000a4e1c8b4828305cb0e940198ef6850719d421f88d7033a2134141422981ba111440794830fd656240aa81d908ca08e411481c905124ea475042df83324f8a0a4cf2f05c9038606e82ef01c2037467f831481c3037433d80050fae05d467f8c17101a4f34065843f153a055416f84dd0826052450c87850f0e08ac36995e11086038416e4503800a0d4e1a98ca517e11406352938e89f31db43b58bf88987048ca01957c88ab) (q (ReplayFast.packedGroup 6 0x1b2c1378eb6824f085c6dd8e8f000a334417383450dd62f6c0938e8304361dac0b88e270312062c2638e78824f1f3c0028cd125ba049c4bb8e651cf21a142ec818b115e19421a2c2e7082e0d14375c88b1d1e1daca728e26868b085c6dd87cf1d1e0014668841517b60d14741821b0fb6392438386eb1cf11c1e449800519a2085c6dd821b2aba045c44585418cfa0a3a1a2cbdb1d1e222c0028cd1068a4b744bb8e791cca1a142ec885b0d96046c3b58b531c4e15043a74345842e36ec2278451024e349a10bc707068a3a3c10b8d6f11161d9474686df1e624d1417e835913550d1610b84651add085e747821717b6222c2218005101e33443b2876b1d1a389c36f91870b2a4b3473c8e831c92062c2838345268209bc17388bd868205d2457d17d2a35085e747801f1125070608d940b042e0702449c76b1c4d222e5ee8e8e8e0f389c3b58e8e83ff0b9c0ff86548c1b3a343b28e8e84b71d9464142258b3e2e420a8c01b2bf5036638391a30dbe0f745b580d902a21f5465c825b19aa179c445883681b3089406c40eb86fa03aa06cc3dd07e6284c06c81f90c1908961f982249117468c1ee815104b633547f182bb07e651da12dc25b25d922060a0895090ef1f347f5486f8e8a2da2427c31d0911211e407823d258d204e271817526711c4e38992591bfa204c0728dcd0ede0a1c6144813a4b237f44098ddb0c6e37c433c8b8315c9204e92c8dfd09be04ac26f867d24b237f4423817504de02e43028375022e1ee440948478b1e0cd2422cfe9229d1af668f87b2886b19e436644098dbe29c417e8175086a01b4204433b88ca10e443b880324421c9c2fa80c506c612bc19d93af0d791c9e21e887704e11c4e0028c9886eb213c3938d7b108a33ac1f991a302a20dd438948459bce21143938d7b101e211c6f184430fd621bc6f48de70e7259643b5876504de37146f281750af23c32437cde70f8a21ba43cc11b042e557243bca7103051c9e3938de7108e378c43c8de90e721edc3ec876d183e24dc465892f11421b7c25d828709a20394542882d058637446ef8d39166e55a408b887690f3379c3b687c5183d21de53d8b9c90df1d946f2484f800a323a393c7271bc9211e6f3805d108b1db460f471987aa104a1fbd5ed22121b221a6c677101a1a642ef917126e6038c56791c90d922aec1a6871912f612fc28f822f01aa41fc14483f6860b05845c98305042e36ca41dcb97042e3aa46db483994aa1ebc0374507871a062c28383450a56107c17392a68a8309fc33e85410e420a3a283c1230316141c7a793328a43027429085df051e598c5b741ef887a0a5436f81ef05fa3cc41ac8a29135629547be90e929b920b625d882b89b61d22414c0c5018611fa214c429276114360f5850d03d1207671485488a1f3b8c82b850f20a5206626f86fe82a3468c0a8866c80633adc018415187ba0fcc0a84813a34e0eba3f8c7e51fa10d46013809d0a420d423f0c1751c451f062fe84dd0e411ec636f8a350de238923cdd53700560a4c4b147998dc62c023bcc7ad1e5e25423bbc2610b311436101850c8ebf1f5435847498dbe3cc42124735901643fa398c67716fa254426e85fc8e5f19ec09b93428e530b4c37e471d97e61db466b471382a23bda388c04d2175133e36f84cf0e8a551a267c0b9099d11a63a780e482a303643e784f31556054206ccb85265211ac31f80d908d1133e36f84df0cfa1d3c8b2828d12a21acc267872082a31bac387815088d34494a9f84688e1f03242c68d192c451bee36f94b08c17168c30546eb8bbe19c436f8c71076e238c4db46e795421db40f846d189b6138c4db41c1a2ee0702365ce4902462f6a34dcb9b0b8d1a5e0c58cc48d1b062ca8d460d942611ac3068b75051103669948b8508d6284c89280d88d1707cc2d5463f970a1ab4994460d8d4e4ca20aec39d02b917e633f8141109a58322e5c6970a6e246a06cc0d929e1063606385390b86063229ec53d294d16e61cd93448b6b44cc30685808a87150c74485b51bf916661348b2084f70e6c23a934482bb09ec0ae45878cfa310c07b43dd88d62e1459c8b7907ba03521bac46b170a2ce41be81cc844b0dd42358b85101e58741be822501a90f361ce83cc870f0e1c88c963e8afb0be4b0a44678b8a02541c084668af70b6416988948ab7270406a8ab9012a119a26cd64d040a0f82267c4d90aee14f426745418cfa0d6426c853d06561602294c71301a9146626c853d2b79142634080991e6d125e04e844b0d024e4c24b81e689ff1bb41b244f985f623f2266c53d005507de340843f03ee1faa260cf3307823eda0fbc19d03ed068666981a0897319d49fc88d2896714e42d095bc894740740d7412f831e04ba24bc10b2a610a6e8049531204d0a063ae875b06020a6a128c28104a2354a0fdc4970d6d028e0fd80a3035d1266144965a858710f417e82c3013602541ac89ab14522ef46e382890a721d7a24bc303145112363098a2e88e72054201849488bb205421c90f2852b14fc03788e50f5a0a521cac39505fa295408c8f7d08af009c0d44447877e06121ffc80d07fd100601d844c85070a0c71143ff96721f3c144880128a21a84636429f8f9e1dfc158829e87ef11dc40343f58eda2fa21f3cb9f29b50f7623583f3055a0f821e3c77f24590efe07c85ca876f) (ReplayFast.packedGroup 6 0x15c03280cd150a037c3a3812180762be43c88f1b15f2188c7e14057830a01943a380570402048416d8005050e1bf406684430826119c19c843d00761fa426d8f3100a6083c11781791322035417b82f30056059c0d582212a92449c4024167845e087c2b38166843f15fc360891a841f0a1c37e80cd0fd22a1402980050d9a2cb42b386990d0a10f4221803b061e083c3fc8a190046010410f824f8eca2be210fd12f0be6393c73f88591a59083e2ab817e8243017414380650672080487080570dfa03343f482dd024200dc42195968243017414380650672015c0c286fd019a1fa4090820f043e0bdc5b8855a843f20141b0888e841f0a1c19c869908ce00ec351897514b2176a090c05708ce017414380650672080487082dd030a1bf4066843d09b62a14798874700a61ea43d5820f024244fc11780d505e60d8c0158807022a1a640d54121867210f4221803b0fd22b8406a82f706c6008c40380410d3206ac0118f9502422be2107c7e915c225d2100c057050e019419c81850dfa033401d8a850e8e014c002866d08ce0804b3e87cf29dd08061fc8201058e13644ba83e084030fe416e8cc10e01015e14386fd00ca033401d8a8500ad061614386fd00ca033421e803b0fd22a143a38053030a080477b80d101a627042e58ffe840314e49018a18830b0a1c37e857500ca033454280d1018e00ec22187e90e8e014c63b824d0d421b220b2cf2b19ad04863b285f2819b1fac2bc833e80cb0a1c37e92eb06f201940c280d1041e059406684db150a3cc402e85530242286416b82d906fe1d1c02e830f04023bda107c017066643ca0c2cab900ba0a1c37e84db09f6059403280cd14320b5c16c837f150a3cc43a38553061e061477b803b0fd615e4100ca3b05820b5c01181270766058497641858d460594066880682cb0a1c37e84db150a1d1c02e816509f60614102820d086a52aa0c2cab902cb033403282c105ae0dfc14386fd09b62a14798874700ba1c9410f80d106f20dfc23f812102ca4d6c2b985af0d523bda094c9b70f9e1eca066c2870dfa136c363806505ae0b643a3812907020de41438a8500ba06143c692a705120c9462f80cc830b1ffc3fd838106f20dfc1438a85000a014c0688165049a076c0c38617034904a6143806507020de4542874700ba04a414496030f9a3bdc0b2c679251a0ccc00b4129850e01941bc8a850e8e0174068961d0f1a4a9c19280cda1e63bda032c381050e1bf454287470ada159c3f5803b064a01943ae82890b763bda032c05d00ca169c2fa4065850e1bf42b6935b09b601941bc837f019a201c10085a50d4e2ae2066c7a90ffa1afc0688209103d01961bc805d04e220042d2820d1571015e3a38ef680a7112c0298b2b2726042c143889512c60b647518065000a0b5c0c2829a80a7015c177805300ca04a409887c525d9019603286df1e620a1427c802a80cb136c29e405385de015c53882b500a60d44127405388961a0404e81e90406015c14782ef0dbe3cc43f58a7100ca109406693b102261ecc83287ed00a6507429c89d702c901963e28057841e089c11980571e4a0d5c143844b0d0202740f4940d11fa22544c2853700ca388c0cc8e9286af083c119809d00ae503475584db02520a1447e8f251d260bcc0c78227112a26142d184df046e105ca554057841e125c02b809d0d02112c14387472a6e1e6c71181292059015e24b820f013a1a04225835700ae05dc0f482870af654dc3cd81991c450d5e10782370d0208cc04e844b02f207a43408ff9013a0a1c1fc88fd112a1a6c9cd835705ae138ca9a95370d6d015e10782370d02125c119809d098e015c1e088951d460b0434d86d129ee3bda263c20f0d02027422595370f3604a40f48199050e388a1e0cff90046083c24b822702c202742a9830f00ae23f444a8357124a0b0402e812714560ece1d98f3507823ee21d9cf0f07820eca02bc09d0d02112c37a82852a5e015a24bc4db0dc23c5a1d9cfb10e123e72107c2ef1ff21a04a76820f0e6a001412785510a424bb2127cff929da083c013801d09b6132c97e824f019e518c1d9420fa9ea03f410744178e8e1e6a14dd39308962cac085809d0d02125c14d8799033a1f82107c5cf29e905c6ab4889f22f647fc999820f2681049e4458171024e35bc74787650ed63a340f78e26842f219c43491751192213c1d74171824e35bc747876d18c61d945388e8c824f222c0b882171b76049c6938451000a105c6684171842e36ec0938d2708a200146688bdb02e23a0c10d8109090e062c4628e791142453c08b93730d9505c65ed82171b76049c6938e8f02e21e540c4818b1cf2570c3d488be824f049c30643458fca112c048964f264d049e1a28127089e222c0028cd1042e36ec20bce8f0dd61dac1738e27258222d44599175118a0a1c545914e868b049c2278e8f17b60014668834502e21a3473c4127824e131c20b82e72b19131e0939451101a1f9c3f287cf1012222c20c8e8f0ed6389c36f8f31143215dc29c86fb136e00ac0b687b3224a43aa093c7cf1d1e222c3c28127082e112c3b586eb1c4e26243aa82fb1e621a042ca94f5294e136c368802b1f7e43ac3d944179d1e00146688bdb02e24d040c58e79068b222c20a876b1c4e1c6c3a44171800a334445a91750ed6453c9098e27022e))))) (q (q (q (ReplayFast.packedGroup 6 0x203406984772b3e009c2a583790b29055e34c80d70146203440384ad0f52570c9cd958d040a0d9c0ab80f5048e071c879854b003a01ea0abc0a30d32203406b8807095a1ea4ae190a3000a104c9cd958d0046055c5e9436781a615740ce856081af1a64406866f0b4e035c8e481a38d32294c02d8e972b85035e4c485a7101a19bc127878706d21ea43d595c301ae43f43a5959f004e00442a540d78b4e093c3d495c30d321e1c3d387ab06ce2624406866f01ae474c36440d7800a028c34c866f0a7616540e3844d210e068c06b921519aa1bf20d1c71111fe1bf206bc6990cde448c27180d704fa49ba051c699101a19bc36480a30d32038c0d18a25048a404c2b482431d8219b2206c7390e7a1c4a1f3c73f0e7a2d42051c3e70d324ca40d1880d0cde034c06380d1081a55542cd85c305661684051891a881b20340688699034619bc11e891b0b4e126c40343e7901a19bc8a343c18eca2d5a1d9ca8501c90eb6002835086e30014b2c835086af2c5c1b8435186ae0eb41a88ad8875b2b5c3b2876d017e1f14559428fa59a19f43c7828e86f30044226436b901e52121abcac90ed62b5a1a8cac70c5e2b341f34347968e38f431e8dec8687001464d4321aa2a1be212bc6e10df905c60c5817082ab0c841d640a38f3a028c3d48154846b23dc45a82348113203c3bf8257081a1f2c044433f80a604e219cc28708110cce4078010864b1b7c037827f0526599c2a3802a855b0ab465983058c761c4a090c053024233fc011839b08e2226a179c4dd19a90b662e290c4857f074c26f867d02760324571809fa04e027c82d8586856b115495042ad8882332ca0894e0841f012c08581cb028d0226b1b890b2c362a74af886110111077e3db88850e1906ceb0b820e81cf390c07382b5187e1d943e28e4081cf39140ef8d010f760ad461f8005195a0ab46a982bf00a62ee416c965913be1f64137892f116606cc6cc8443229219cc71c818b26820b9c19e8e430ae21d9407342d9856a30fc1438376857f391415a8139187d0ab615a8c3f050e0ad461f84092609077e98282ad1c8a0ae416c8d9905e6354c0ef877f1c7e1edc721876b1c021f6449b88cb125e22c445988a1056a30fc1c691a9022e484c137830514f60b9c4168bb9057e107a182ce430f9e0ad461f86df254e14ac3b58e0100a60d643a48f31177238e44db818b0f66174c32a41df85e6354c0028cad0f9e077c50c852b2b1a0b9c36f82b5187e014c37d85771e622ee471c89b703161ecc9a085d31e010bce15a827b187d0b66721876501b2390216bc2052c4d0afe0c58e38856b1db472142ad800a32b214dc67901c908ae115824f8d3212b41b48976845f203c50f42259b1a21da111c0250e8108862159444843f0a2449c4177897e134c30e4045808a05dc0028146841f187430a42018b5a0352087c14b028e043c2fe418590ea088a0b3c80b289504e614380e4824307dc73d40cda70e1e6202bc26f06ed00e64198cd512c5004614380571e221e9c00880390fba20640b3403980ca015c0088f110f4e1f7c01d828710324d2402e8039094e049c3c8873b030a188c727403980760a1c9a4881900ba3c4436a8af90f4e001401c80cc81bf189406dc63b06e9033601d8af9087a049c3c881850f7a13a43118e4f196a35643b9838d0e1622fc67b4065850e015c008803b1e221e9c40c85150fbe3bda008c28700ae1bfc03284e31e221ebc40c93492a6e014c02e830f0fd643cc71985730af2388c066807b002250a49764011800a052c125852301be036c0f8801110761df206fc14b0496116400883050fc500467ea8fdf1fae3ac47f085270021036e3b2814b049623d42ce8fe11faa3f7c7eb8eb10e760042066c28700ae1bfc3f58579269254dc71180cd06d643cc03284e31e221e9c40c8053000a154c18780db0fbe24a406f83430eca02fc7438d2b1c9a3e0c5ef40df9c9e370466b8d2d17c23e0c74440db82c24d241bb802307f2036c15f84c080cb110c1bf80cc80af014c02e80570f4e1b7c03284430a5e43cc06f82f51afd019610080570dbe1b8c3d3890d050e04e43a780650e8e0174107821f04e20de40908336843f1bbc36f805d06d21e3406885a70b424cb410f420f8402015c36f86e30f4e24344018801041a087c3f4820e843f1b8c3d382870f620cdc16b82c10d624eea107c0570dbe0a1c09c874f00ca1d1c09087ea840310f487982871c66015c3d787a70dbe017492082711b8e1d1c09c874f1dee1e9c3d6855915b904e63a38287027243cc2c68166830b3c6c7344167807619b209cc747027200ec0d241398e8e4b3497640df8dc61b7c1bf852f288a0c3456a813880cb019401d80570dbe1e9c3d7805d01be4904138846508ea008a06fc28700ca00ec02b86e30dbe1e9c3d8890d0a5e0cdc01182d705821d7a032c2870b1a017402b86e109fa1bbc37186df0f4e1ebc3a3828701be019416c82d70796093c38940658046019413882ad24ba19b2032c34708ea11ec03294450d7e0cdc3c685a70b424cb206fc6df0f4e1eb4029805d0886452429790f30ce609b435d872708c6299a032c20d08ea11eca228339066e025411280d50b4a4cb202bc28700ba3cc454286fd09b601940668443030a015c06f809502ce008c4db83470f9e03543d982ad08f600fa0b3c2870dfa) (ReplayFast.packedGroup 6 0x7402780e081df1f342ee918a81c700bc3e6803b0bba038c00d80b90eed038e12a80ef01c61f3401d85dd184209249b182870505092661084a50f9a0014ae985bf0e4205fa077c7cd000a1774134826d0fca17f4ae9853481c70a1c635409b8bba00ac0718a35280d00be017941106fe026c1b5963b049203bc78640a19452115c219409b805e203c3e685dd04da14ba017d41104aa104c125821d0a460954209941104960874017809b000a02840a394b28143042ca59409ba822177400d8019003a148c33e84e1073a026c2c190d1062a1a6a017d411043a092c12a84132b7e00bc05094110a3e148a050c02f282208741258255082617741518522805f504410e824b04aa104c3e680050a4e1ebcafb802f13561a2c291402f800a504412a84130a4e56fc10e824b20463f64294945d0a6614dc08d802f014114de34b8c7881430954835882929660282299c41312662ac2294c389036e2ddc5bf8b9917121144412906b04de1c5c6354527ab7e504412a80051d5e149c345867d28221f3426f902725ce187c04a91310d52173c2e84527843a092c20985238b8e150c83845218052145637682fb02b10a0e28a82828a3f19f4717425584aa2c3ca1745158036166212ac7af1e2e0e7c12a439d8076177404d82a300a2388a170c3a90845084e28a839d073e0b84109802b098a584a109c515073a0e7c10982e10076177401584bb0bf612f43f593650f5e1fcc3ad41598eba05643b0421384260b8628a87af1e5d084e28a839d04260b8228ac6df285d087610e895289fb221c21144fb9b823a247cf8be089b315f473d42d7aaa6014c84b428b91060b5c3f842078fa23322100c2070401074e14581d2875b0b9c59741518dca33242ee94b3026a19f45db815129de26ac1d241058bba4d8c30d81050c310a2e0f9814b2a123f3a0e9d4930295068613394ee8277057c30b40e98f9e25da04fc08d01d20eb409d828b15c61cbc04f413b8c5e02341d6813b15c60cd209dc25b0e2502363eb808c81d303a454a81a0813f19f406481d309be04ec8b8809e880f09bc22040e989b2045c00284a701d2101c3b2844104de0ebc45389370fb21ee427ac3750c82397226cc4f5088213640e9828722a913d6320862b06e913661d688a32576137c0a184d38bc617841428440875b0eb43b2822c875b2cec1d644cb800a108a1d6c3ad0c660dd2263d14f010d02de34580b6898305d425fc2d1254112d69098086895b1db460e44a59842212224bc0c70f0a0892238c19906b2512c4668a290fea1d72233c051021d093e57a8467049e1f142384413800a104a233c76515e511263cf837185721f62128c7bb00ad093e57b800506a2119c2248371092e2b6c1c587bb04a2137c1278b24892f20348798af50076125a1b8caf706e22bd439f83ac86e32bdc072826f08920dc456d444995ea112457b8467000a12943b68ab50eca00ec579859519721b7c0438f310c6e051c5928aec894b014c24b446795ee119c4068af50eda08bc55a44978eda2ad202bd1751262426402b87d888e32ad43b68af488cf021c577862b15ed043e0878604875b1c4c1d684591632091c58a876b0eda2c2c55b81c315d2014c5518247162a1b7c2338b0d0c6e18940b88b1306ea4dbc58844679e62014c1d385410cfa137c0874463aa86272a22cc247162a1f1434944418b1a039221ac6430c7a039a214c67b21f904860fb812084470064111418d8cf206321ccc7a9073110960228aac879b0fe41e64423855a335a20bc20908510d2e491834a87e31e0c2a743b98f4e23c21d8c5e709490e6608983b0870f0ee443943798246175c0c5885b2756587a1b4c52b14a2227a1b3c11b22c102ae3f280aa85e749f49af425f87360c941af424f82563aca123c7650e2508de1378117046d08ee3b6876b1856014c6e742379e7200c2117c28700220392115c76d17ed081617e852e82f305e466541cb87121eca0bcc1790ed632840e58ee509be1d9425d80be83db134425d41cb82f21dac65081c7901600420e1c05303dd05e60bc8bea81131dfc3e5822f0111068e3bf91f882f31db4665416f81b202fa0abc5df11763b0c25a81cb2b8904f638d8424825f1f9c3f28386825b1f347e74115acde250a06bc3250811021e04392592a0a35b2043c08724b235b2043cd3d0c8e18bc5788d5b01721774072808726be17f409682f2810f035c66d80b901ca09bc2ee8d3d010e144412f80e3073231ccb2c873f1ad5021e06b80b901ca03ec13e808681f719c48c685dd004e2c3c09680fb0f561e94ad440fb804e04543d986590356185c0689140810f17740718b3d010e0382071c3a5027a2e8c30040d78172039413785dd05721f54b098b0f09ea50bc13094fd18e60e2412a83a901c2229c27b89370a66359a022cd3b0089028e6018bf3188e130c5b3404581c61a64406866f0146011411d81c32b8619a43d4824f025e08aa022c0a302de028c002866f0d32583c022880d0c9e22fc3d486652b86147c36491c902f2282c23b880701ae0a240f6858912d20b72051c91f0145035e07d8699101a19bc4bb88070f520d7433285a70345028e0518699101a19bc06b86690cca080c3d4880507e2108c64840d781461a6440680d7214612b440387a9040a570c9cd958d0046055c12081c70a52554a0e3c237000a)) (q (ReplayFast.packedGroup 6 0x24406680630eae428c5ec82e92bd1033604e80e325a203343308163041622449d880ef0945033603e808120263bf4104847f07f63e8204ec80b0122027406681130122202c3e1807f01060204820806306c209ac041807f0122044c405809d036202a400487ff20c24ebc81485170591044e048807f010602045ec811320822c5c3a38fdc8227024404e80e3901603360e781d10fd5027640587c3010601f40408fa50f12018c04e901317b222446928836813b01f404180811f4a1e2410f939a8123020c03e80810122027406680e302be3e943c4901321463bf4a888417004a044c41e830c82bf4b44071809d0122057c37487c30e6a404c20b881c82bf038c066809d128a428a071c0cd013a024403f807d0102038c105820d0f123e1c4a28bd881c702743e180cd012201fc03e80810e6a06bc2d293f52b621ab40138e2901c6057c7c38f89128a0f545ec41af8f86020c03e80811f4a1e240d793b1112200943d9880b0dbe2432066c167012201f404180cd01023e9417c82fd0f12088417a87c31016292c138421f87f63eca066c09d01224b442a683e305fa1ba40ca8ab8813b112c40594828123112c40594830122092404e8899019a1f1440587c300fe020c04092d3121a4102048c80b0492024404b809d08960c3c054800b000202cc03f80830102087c46b92d320820cac193902f209e09d443d889704b20dca141c76b1479087e52a82fd074610cc23c821e84db00144dc42698ed6283212cc76b04b10926405824884b31d9451e424983a243f208ad573000e001408a812c826b1e544d94115a77e16c421f82490b6610fc09a8811022a09644fe863113e5096610781170e8e2272124c249025b04b44c34249826a047c10781c1931a1db450241518eca280a09ac94d0eda259a08aca1112b229244fc8a6f116a22b42e4942913b9001e79d8a9f0282054409a8115102a110c5948a5f038222dc0038a0924f232444c1807f010601f4541933311f621ac9ab89d10dbe0e52003c443026a045440a807f00fa020420a8a6f083a107c4e8844f072227bc1c983ed25be001c5c584ab06620c8c7c341c1822a205403f808311f24ccc6488a82826b33fc08ac07f010601f409a8f3b150607044b5811514be4ccc47d886b04922824002846513a24d5c22f89828493020c03f81351e762a0c08a8a5f266623ec45c815394de054a08ac1351e7607044b58a8300fe020c03e883113a2562c4c18115037a23cc43185d922f647fc539865314de1f3434292211411045608a81351e762a0c03f80830422096479d81c112d620c44e888fb117229bc2de8a088383045479d863914be07043168a728383001408a81351e762a0c4e8807d2b16026c4c181c110f227bc1788a08841f29e453741359e7604d20d0c765153d04d609a898303072a7c0a880530ed629120abc76d136104d609a8153800a274209ac13502a326c43b68a9e826b054409a8a5e82a301fc03e935710c647fc5378a0902a229143b380d71535054614a8141153d04d654f876b148a04d40a0c765153504d614a84df02ad04b63b689cc822b3cec54641118d0256f42c1809909990416263817881c30d341dc404f9766364c10d8e2080931dac5ac402f84aa00eca08802f009e038c024867f231a562c07080fb0a1a027419386df2c6e0c1c0ac40fb81f601248c6802f04aa013c07187cd000a17740a08131041e00ac29282fb18d503ee01d8049005e562c12a804f01c61f342ee85f92b7e03ec098802b0a4a13e428a40fba31a19fca08810481c300ec024918d282219fc017958b04aa013c07185dd01c203ec2fc95bf0a4200ac0988105a2d604b207dc03b005e095402780e3000a1b7c9448111074a0a1417d833681c301240178255009e038c3e685dd112a406c13089ca809300bc024813501f6095402780e30efe106401581112b7e0414002931b021a03843e681510c390416b1b82f70efe4c6c01d962d10da075415d95b11c661562070c02b02a60382024c03b005e095402780e30f9a17743998105022a01240c18720820b1f3400281d30209060e13084fe809303ec12a804f0f9a00ec2ee935f257a1ddc02441538b0a05dc16a411584aa00bc02780e30dbe4a2407d87cd000a00ec2ee869526c61ddc0d083a481f700bc12a804f000a006c00c83a50bba03be36f906481370954017804f0136038e00281148137026c017803b101e4b34a7984970a9228643ff812c813700bc01d880f092e281cb0e878706f612bc4ad8f0c809f00bc17e87750f9a00ec2ee804f0cfa4b34161835921a228a415e87f70c3d013e0178a710f9a1774017815304c2013c33895bf1332348a027c02f05fa177402787e5019617f2027c2fd0f9a00ec2018183014e11e43ff82b7036620e2024c0fb013500be92c801d84aa00ec00e8023101e4b3409c401d85ae00743e685dd0c321aac024401d805e038c0778c210c12013c3e6803b0bba007412486190d56156423b82f501410926017804f01c603bc00e87cd0bba186c12484bd135628c428882668493177401787cd0c36038c07780c5009e17f434887e509ae0ec427b842704e1007601d801d1e46038211fc7cd0076203c9c786a50d561aa435d837b0ab208fc1b5404f805e038c077804f0f9a09240138b0f14610926077804f005628d426e8f16809f) (q (ReplayFast.packedGroup 6 0x1c3db8947001e290c0078151000e1edcb148946824301fc0408f4b04de001c3db8120809710343ec40138026003c280800f002610e41c9804b00af10e440794f280972b440034013800e003c00287d70026108c407822f0eda261a009c013000e003c407822f00961eec0a08a0514de015c45a4141801a003c00387d9094e1ce40448946822b1db44c54013800e0ae4006800f002658a43ec87b7128d004e0a7809e801b003c009800c81db22cc432807f00fa29bc07640b5916222cc03f80830122045453780b4822b22c445989f914de0242006c005022a24bc4508865001a05020a9c07f00fa25bc9ab89dc8283001c4e689ed2312045c84c826f1e7200c4097c7130c76296a006c0d907364e548498461139a2a643b489ad05f204bc1378293001a25fc67f819d0d6e065437093f10c7d003603f807d26ae0ebc52d81170a820032097c439000e039402981e30371048679c8946822b2814002892f116629bc1568006819b1b5c3a840b5a66627fa048c07f010602d2009c92f116222cc007807f010602440668765000a203c8a48113040a1b7c07880132b16040c53780b481e322cc03f808101e226cc69789b4822722c40898a7d0ce60a0a089c07f01064ccc32a85d914ae00bc53640f1916629bc4508865000e01fc03e89d312e242649ab826f076627e2077c9f50a8227e2066c765019903b69ab8970819b03343b689a8819b01fc003892f116222cc432808300fa1db44c586df019a001407283b301bb261c4cd8a6f26ae4ccc4c6896d02422682066c92f1162228403f808304de03344d0933313361dac4ca880f0cfa2a4c84c8986819b03343b58994819b1b7c37d806d06c642dc40781b4816b26fc99989c48123024400740a7817e29bc5014091800a1d940b7892f116629bc048401380a6004a048cb6b01b2280a007ca1d014e00140b180cd13e202d44b98007001e0ae44dc8091041e22d4091893114221f6412a87b91429033613d800e816b02d449788b3001e2874002809104f6057a05ac007001e0ae43ec87b9142a39d412a8a170c6e2842007c26d143a003c053c76d131d003e1d389d5000e008c50e800f04a222d404881ef04d1003e003807f010229c402989f1001e039204ec005130d02464dc8a6f13e101de9998a5a80c729f43b28a7e800f4964003405f800a26fa01ac0d713e9004e3b589f4801f09bc7a5400d8ece2902003ca9f02ae001c54f81a115361dac4168a44800f2a7c3b689b1028200344c18007144201fc03e8a83002606f499d8a8d042206fc08b803514be20340074035801a01fc54f8083266623ec45c876b02a629140f78a0880272a7c03f808310c645ec3b693330caa26c452f85d9005e29ca007c6772aee1b0c4a486c522121b3474a8788801b060c0038115001e02d4919880b001a29d402f8a4d0c7210444ae400d801e202c0028091001a48cc0b3805f006a202c03186390822004a031c9e502f2017c073806308222582031c07f01064ccc7a79486809702744c5404393161dbc4ed403593361dbc51b4013929a059c3b78954801b02440078e7b019a003421580130eae2f62009c08300fa087c066800f001a10ac01a830100c6024421f808303a207143f5812f07f642e483784832159003603f8083014e00d4007839b0f9202d421f807f00fa00340f48f8903c21a041fe94ed1039003603b800f07361f24714804b016a024473d80cd0eb243342f783030056010c04c861d220e0fec303800d000201fc77190530026415a03bc00f087e01da025c00f0cfe00d49af8a96806b003c05a804b07f601fc041807d20aa3ecc0ca8034809702440078e7b019a0c0c1cd87c9016a01fc03e8e290eb24334a778881005617bc02583fb1f1210ac53440cd81ba003a05ac00f012239ec0fb80a9132a1dac4d640a98eda1dbc52040a787f6415204ec76d13d9018e04881ae80b71c247c6400f812206c405480b5016201fc04080050f86202c04e92d1019a029c80990a31dfa0dbc03186e9208a038c414810700b64084076881f001e4fbc2a890430c96177c35a868f01ce29944818627030903b6374807f0102173446f9043206e1ad450b89a306da2a22071c47d01c5018e3ab806281c703541e4807f01021ba481c895b01da03c41ec8816814f033404e92d10122202c3e1807f0102038c0538bd92076073c0778112839f020403f903b0dd21d4c9d788df204240dc24181af931e1db450e4113800a041c03f80810dd2044c35393c1275e024c81080d506ba40dc2418163943a057e3b28a1a8227517cb37913081df0fec81c40a7819a024404e80e30dd24b443e18005041a029c07786a525a63eec898809318da59ba077c07f01020334048809d01c61ba4053800f20861ffc824820d25a21f0c00286ad0cea03bcad9809301aa0d6c81b8793135a1da454c40ef872e01fc04087b301de0f5481c40ef810201fc824966f08b640c434f89472b9a1c2481f40a7813a024406680e30ffe020403f9049014e1d7403f80810dca251cae6903f0e121c0c8189047058a40e2053c0e30dd24b4440581b1001202c403f80810d4a515481e93af014e408434087eb0ad6077482183df1f99038e968880b0f8601fc03e8a9d00c61d643ab8bd9041a57a44ba874d0cba024c3568f851f2218448268e991f19033604e880b0f86) (ReplayFast.packedGroup 6 0x22cc53785f111420ebc08b80ee808700244598a6f000e27d43b781391319002600788b1114201fc04180630012010c02c826f075e0ea408b87a31176016c3b786551471016e03f808300b501660048058808700240318007001e039400388a104de1bcc84c804321ea02a44c9862f133d002600784df001e2284004826f075e045c2d5867d1a32180a03ec53909661d6a004c00f00020024270817480b719544d04009801e0324450800f00c602cc75b8001019a0c0c015838b001202c403f8083022e04c408583af00b646bc43f911700fa40a41648ee9209e05a4060407d8002001c3ac83b280b70004181802b02161c840068481000e1f5c03f807d0f123e243ab875908263e4463794ef21ea251c1ed95cd00b63e12066c00700023adc06780cd0dd2042c46683b2819f000403f8083010241043b0810b11990336000856f02e902ce00788a10756027608b8eb680c70004450800f00bf102413783af0752045c1c48541006b035c1af400f916600040078063006a28dc02f81c313f1017e537805e806b003c041807f11624ccc03188b300021b7c002803500a63cc404e4035800a00044de8a3914de00d2055c0530526001400086df013b070c09e80b480c7018c053809d0eda0014520827d051a020c03f88b12666000436f886500fa29fc4e6853f0bda4d5c5838fe712fd029e4cd876d14b502764ca809d00ef020c03f88b1266626844598865000201f45379357131a07dc4b64063916222cc432800700fe020c03e80e5000a03743b68a5b00271db41828006801f24dc46580070aa6003c00980e5010601fc458933311662284432800d00fa09bc3b789a1000a261c84c8a6f26ae0ebc4c5898d170e25b2009c55300b209bc009405981ca001a009c5531166228443280010026001402c909914de054c53889d280b322c44598001001a02044d9809121c60c944da40138aa6004c002804d916222cc000807f0102024436f829304fe097c2f689b5083e1f3c0e540138aa622cc537876b0002097c502400f8aa622cc4508001000e0394137876f133600144df909914de277412f89f88003001c0068481004601fc0408005000224bc459800f089e11d40538765083a2812007c00f128e00044978917116621940028007001a12040118013014e1d9402687710ed21d9ca2889ad1482203402c4013800224bc45888b310ca0034009876d0eca26a421e8113251a2a1c99d876b12fa014c51e4013800a003454c8769002626b421e8767271a290402cc0531d59013604180810199003e000892f001e001c00684810046016403b8063009a259c3b2896480c70e6c3e78382809b001c006848100460e6c8ef85d3116201fc041804d0d0a197c32b8062809b001c006848100460e6c8ef88b11166219400280e90156067473d84d90ef2004c02680908157003403f8ead0eca02fc4be8367150d01de00384a7001a12040118083010201dc8ef91f91e721d14146827d2c0242a4307904680ef01dc3a2872c80ef001c006848100460e7c2538083010201dc1eb8f390e8a33544fb84c5215101de00384a7010201da02cc007001a120401187cf000a129c3eb808108ea11ec02c91df2dc61c6403bc74521410166003800d0902008c23a86dd000a01dc05a85e500b101de0038d1f0765016604f8006809b22c44598865000e0034240802300fe020c03e8a6f0eca295c501933326ae51b453e819d12f9004e003800d0902008c03f808300fa296c54c89cd0ed24ccc9ab8a6f135a29fc4bf8a05033a51b2007c007013e00044978005000e0034240802309de003c5c18677129e02d2007c007001a120401184ef0dba53f40078255015643d41d99513154e004a007c00700173f243b288208003001c006848100460dc43db809f128e003c27780010736233c0038eaf240d0006003800d0902008c1b887b7128e00041588007001a1204011809f06e21edc3dc83c901060204005807722b6403c430908e8017001c006848100460f2400580b300fe020c03e80811f0e4104818805922b6064c152903d207e410c17588888003001c006848100461f3c7838001009a033c23d815a809b3c1c186849d004a54441f540019e0e0134003800d0902008c1b887b7128e027c1e480d30612146c000915b128a4132000c30f00160004059807f010640bc81a82ed0549034e003800d0902008c1b887b7128e027c3dc83c900fe020c069878b01c640d44308ffc809b001c006848100460dc43db8947013e1f3c026825d1e0e544c8e59601288a0cac06780d302b61e24071d15b1fda4132026c007001a120401183710f6e251c253809f01060204009807709ee456c854872b06aa1c5402683990fa501de111813a8027001c253807f010240e41689046801f001c006848100460dc43db8947013e011496e8b39170619ec4a7864d096206ac14d91cd01c500360068007001e09bc220812e801f001400689cd000e003c0098a7f00ee01fc0408f4b140a10e42db965913d901de00289cd000e01fc04182b906ee04ac4f6826f050e26b484c876f113e29048bd84df00ed0036003800d02421f6439f8739128e01743b689928243001c00787d70f761edc4a3812102820014b1484fc828300144d94121800e1edc4a387b90f76003c090814113c2274c2328a070efe1d944f441418242)))) (q (q (ReplayFast.packedGroup 6 0x3a472c863506e903a607487e70b2903a60088cdc81c7163c66e40ddaa46272a06dc7671cc1030636f80c081a7034c6cf800518fa1d943b5876d1b3a361c60886df00a63cc413d8b8d027a34c46cb838d0316036c6d080a7125e24b445088b3013a0ea49a0868904de0b9c01d88bc81b72404069cd9f10be367c06980ab038e3682055cce101ba366c3df8d791b3e1cec01187d9125e22cc06d800518fa0e2c36f80ab2cb21dac137833f045e12ec19c8d87171a1f9c698813d06820eb46cb40e1887e07ea06ecd9f00ba034a06dc0d31b3d035e163818681a71db460840cf8d5e3bec57e84351af1033626e825681931784945408b81160392060c43d05fa158c03781c307d22072054d21304e5029e053809f053e0dc405387b70f7202a406d8e308153029c1b880a90f6e1ee43b68c4b0ed6134cb118e0a816b0a7c04f40a98f72157c27a40a7814e504405440b188a6124a054c0a7088202e412a961309de2c3c30e90f5027e050a053c0a9014e0dc43db80b103222c3c055828701ca1bf436880b3879a05b2058c077014d02ae1498f3101c902a602e80a7814e10141e3850b147d029e3eb80a702d62082053c3710f6e1ed4357855f008a253c40681f5014e1db46208c0906f239d45b140a7800a0dc43db8bec802b102c5114013901e1f3421c938f0cc611942808e7b0d761aac0d490c10025000600080148143090c2988c850b3e111a04ed1ff22f6062c0ff9340812b39ac3b68c4e81231de43e085fe81071db455e405b80b61c4a040c43908ca211a03fc637024621f202dc90500b601dc09c8deb0c6e163c6e94077901a08ba02dc05b1bd901ce3e7839b08ea5532031c76d18ad016e02d880b0f861d1c3ef95a308b218b46f5405b90161d8c1ba405981ca204c45483b280a309f4398404da136124418b9084809739f45ef8d732ade39a2024c76b1c35010e056965906a5004e0d581a900320282007cbd3009600141a88043049e0124137800f00262ac459a8b590a0e18845a38b3f0ed613b4593401382e6004c584867d22922e3a024c04900972d3c5ac801316121dac3b68b2724f22b02024c6df16b21abc3b58b27150a4bb2021c04302e5004e5ac83c1001b05cc0098b47000a0d44021824f16b20034558818b0092480418d876d0f9e2b0436f81711e6257dc2a08b34809300345588043049e004c5a3800506a212041378049043a2174aae809d16690126021824f001a09bc025831b0f9e2ac40098b47000a0d44240880d00920de422692cd1669012e0098b471562062c00283512c3e045c75b811c8093010c127880d00262d1c0068ab1000a0d443e783ff06f202542e28b3509be448a021cb5903862672009c0131d4e05ca009c045169e2cd43108b3f0bca1a940248b27138e2f4a007c173001b014c5c74009877a07cc004800d0dee1b7413381a4801b0ef40a5800922ba06943799288801300241de814b0cee119a004c3bd029619dc02881470de653bc00689af0011003602883bd028e1bcc0a581f309be53bc33b87cf01c2104ca158a3e80131f3c20940078eda108a000c00700020024497800d06e21edc0d18946801b00244978001000e003c00680430f761f6439c873f128e004c3ba899280870034007800106720452009c76d001b27b40038009125e00344a387bb00950036003800d001224bc3dd87d90e6e003c4558001000a1dfc38282ad052e0aac98f844f1e720a3450c8fe304a205ec35b88671d59003e0078a05000e003c4e98009125e1eec3ec873700021ce44a3805d16d1003e004892f11560004003800d001e1eeca6587d9052e1cdc00980050e0a273439c894680270204003800d001e438c12888b4801f00244978001000e003c3ec87b90f6e27844a383c713ca19044ec400f800a26cc040807f1e9609bc1bb800680130014000800f04de004c20488b3001a01fc0218009026a26d2004c043001e09bc00488b3000e29bc4e987bb06ee1f62021c00f04de016400980091166001c1b887b9008629bc4fc802f13f9010e00089bf0426270a007c009000e003c02680010026228402d80630086017c4d940439142013402d8063008600040098009000e1eec3ec87370dbe035caa1811880c726fc84c89dc8087004c000804314e2010c00981ef0001016e009827b0001010e0048007001f003c45988a1001a01fc021404d802617c402c805b0156013202dc08300fe22c499985f10026228400080b5012209ec84c89e2809b0164000801300b61b7c149827f009a112c081867509721fcc3f7958d143201cc195866129de07a2007c00f06e1016e02c8013064a0002026c0010dbe01642f8801301da013407840598be2004c0008007081205d4072882b0169004e003805b000a004c02c876d060a029a009c05b014e09bc002800701ca004c03b898680b7000400386df076609bc00280590eda1dbc3878a4080b300244508007130e42641d484491315010e021879514de0502021c9b52132274a007c8b3114201fc040879f083e0ea44da4009800a003c004812c801f010c004800f000e00147288179005e18ac4e14043800a010c004800f11660004006800700fe02044da8795083e26cc1c487cf0dbe0ecc79787b304fe2542021c009000a04b2004c8b314de00240e080430012003c000805904de137c0ba40598aa6) (q (ReplayFast.packedGroup 6 0x1dac6ba40038f9e03cc0348061008a03dc0ba80cb270e1f3426887c319ee01340028357298e214c47080750246000c05184c32bb503de3e180f3050e03fa03ac075179103ce030880d00221f343e1809500c2203400887c3009a188caf140f18eda1c4a075c0631cfd01a63e7806901d300240114069809a1f0c3e680691cd6188c38940af901a0042034c0610eda01a43b2880d0f860044633404d8f8602bc727804d0eda311a05bc7d9126e232c49788b307a6341c62288711aad02be02687cd07dd02a6612840d0e7e391a052c089000f001c5f34089acb2341c040c76d17f50136030880d045e1f0c030880d1c9e004402640698f86554a033c6211cd101863e687c31ded01363b58e068073108c3b58ca6802f426c02683111f4d0026407822f002e00245c2846b14260fcc2cb83e080130184033801f001100c63d9926f0bd200aa00fc80f21e619e424a869d25ba123c6674009803e019c00480690072005c01880c701520202018c01f00ce018401c8009002e01a411280310103174400540318b4e02a200fc061003e1474112401f80d2019c00f800501fa03e4018870f03b602040be9206806303e41c2806700d2005c4078009003e001437186dd02020224018808105b90226034880f002e019c01c80c70dba1b8c0808009015203e407983850de21bcc17180f70103102c9034061802e027a018c59307661d3c33e803109be02da01cc01700ce007c0348009101e10e423292210cc60d2c401401781b2019c00f80690012203c00b843908ca13cc910880306963a841d1806100720b440578cae80c3019c22e846500d200244078aa903b1005e36f806700d2005c1d98175101e018440188010eb65634236846f0b4a159c2b68a9d0936122c07586d3240d018603380170dbe0ecc030882108e62b92030c005002e1b7c1d980610eda2f8c31d8be680c3005c1bb8067003e022436f83b300f6022c37c80690012203c04080610eda2d8431d8b5e80c31f6449788a1231255f43b687850dbe019c00f800500d2076c0448b5b03ae203c00481ad187a2a8460e8c07081607e40c581b70876018428740818eda2fd45fd8b5d06f22ffa03dc7bb0f6e340c31d8cf0802f09f403386df027e14e4034801700f61234146800900d20c2cac686df027e1ffc05286a30dee0a2412280f080f7019c00b828d0101005e033801716b617a466a401780ce2d6c04486df00d200143d983a503ae56a403380690dbe00143d983a5003204fc00f8009101e0c2cac6878700f61ffc05286f701e22aa43888016814b0024034830b2b1a019c40785670ada02043518a63051102063eb80e880f701a403386df000a1ecc1d28019027e14e43eb8a2f0c2603a2033c0690012203c00280e500f6019c51f86df027e239c083861d04c21ecc69b95b103aa0c2a033c3dd147e0024072807b00ce01a400286df027e34dc06c810680f70394034880f08ca4884401807b010239ec10c81d904720802040c0e500f601a4407846510064884279843900120d2c750866322ce0e8ca198683145a12fa03dc069101e119440180ef244210e400480810d461aec1a580d50cc609140ec406980f60394085810f0206203c00487a900d201ec07287a7027e044c085937701e209f43fd80a4822719dc1fb938a821f203c21c8465258d042e03482430f9a08f43d48005021607cc6fa410b80f6039403482430f9a08f4004880f02164e3421c848f021e0fc49c1809e821f19dc072828d000a043a085c07b01ca0a3413e8069048608c411e87a700120014273814b0dee042c16882cd09e1042e0d59549005501ee03487cd0f4e1ea4004880f000a007c8798439021608c412282430942127c0d5811309be136c27188ff029601ecaa4802b002e09f415382dc802f091411886791382005c0c79360822719e43eb86fd0e22448c2da86c12716302a085c0690f4e042c08986f70dfa03c616880f08227203c034867902261a8c366411380d21f5c407810b09be1f3408982b306fa07343364113901e2cb2085c679101e11b423787fd1c1101a63e687a70fae040c034810b08da1fecac690b707663bda085c06902061f34004811502160394033958d03f24a12085c11500d2042c08187a7025a4a8437e811305a204fc38888830a723f02096c7cd0fae137c77b411981a2126208ac06902061e9c08a811882431ca495041198012039409f80671a6e032c7f1811305a212a208ac7cd0f52588c5684113a4164a82034c10302161eac75087cd055e28643c2806900121ea40ec840b069e37d2034d26b09e201a421b410b8216007c072844502061e9c004880f027e019c69b958d1fc61fec1668f4c8217203c08184450fd61eac75081c903b1040e3e6809e81df20142d6880280d748f403540a9800a041c2a84069881601a4b1d926a80d3102c1be84f080af02a41a940098e66011456880091d4e0392004c671101e50cc86980570ce2177c02287d7101e0014081937322e2588c26e86f3104e56243f58c75028e06ec114800900d215143fc87fd06fa56342548a910651015e234805701de040e37a917081e30b3425440ef8ce245244178a3f101e55ec1db846904fa0f12076c4b502f103a61508ef681c7190431a8e3c81b7337407180db0272049a06dccdd050e038c70587472692036a071c0e31c62) (ReplayFast.packedGroup 6 0x1e92c8007005200b403b83348067596411b8f26805b00a419a8029000e1c4c3b28def04b618dc2c78dd8805303c401486df005a001c053892f114200043e783b304de0ea41c486bc805b001c00286df005a2f8a014c713005208ac00386df005b000414383b28053001c389802d01ca0a1c3b68028805b001c389800500021b7c1d9954704de0a1c39b96590eda2f8a014c76b1835005e1d98000800f0d0c389800704762e92005c681150a137c146827d16da3352003c0070e26091c6fd86df001637cc0228ded02e23774a0883750bb2027444f876b242601c46e7400b848e37ec36f8007082a06c4389876d1856002c3b58dcf1e6204f2005c00b0e2636143b68c2b0436091c6fd80071bda05c4aae8ddd022e150449d40079a861c4c003892080171c4c490800b1be61c4c3b592791b9d002e389893b048e37ec1028d43101e1abc221802d1936002c5d285a9259a37b403083791bb9002e11d8712800f1c4c3b2876b1bf6070c6e740018016000400286df002e029c497808b000e00a401980390dfa1b4456880b3269500e60028001002e029c4978029000e228401c403391420394137828700ad00c603980e48053000c00b839b08ea00043eb802924ba4bb2014c6df0116005c00082a902da2b42003c6df002e000c003826f01ca1be437e86d10f6600a423a83e5058a00fa014c081000e09bc07286df0dfa136c00b86d10df2022c0018075045e057409e87e700560d0471982f70232035423e832d058a0f92003c001002e1f5c00280071dca029c49788a124265412003c081002e029c49788a10fae0004002827b000e0ebc37383f9127e2b4200bc0170dbe026400087d7000600140148287027e041c66a8ef7108256a2014c0010dbe022c00b8099010200243eb8003000a039437e8ef7176a2084ae984012b5213b4015876d06ca099200dc2cf05b61be200bc043060656343c280030742030495380290036000436f806d006609f486d91650062515416082c5002e0992036c0430606000c36f930900da09f407240438fae000436f8003013201ecac692a70f0a010c19086f71fc6273c51889ab0522067c32486ad2955010e39b807b0dbe000c00280a50672022c518802706b21e041378042814b1f5c0008ef680f70bf403d409980061b74005877f2c6e28647de84c52266026418183bb01170a34045409980160174437400b8002002a046c68101264bf40f340218d020a243ab802081130e84428405581321a040ca8199033a10fc02a85091a12160497e8a0b05120c0423b82810f5e07f2035c0930d02066421f8471060610b4035802a81030cfc03dc001080900e6137803880eb2d6c00280090dbe00040538937119624bc45988a10006039c0698075055a31146ab9213229e0c6418e826f022e4b049d084890df2022c2278b33042226dc92e83f901ad01d600080e7000a1b7c053892f114201d43b68be7242609bc26486f880eb1db460340398c6e03b2000c00105de00e2034c00507e9013633d94b48073013401c80010cf6531c0048dd4809b2b940348009000a013401c87d701be02ac3b68bfb180e2f9c2288251118e12143cb80b7014901a601c87b90f762ff2026d4c7000100e6000880d008a029c49788b10072253c83e843f235a1a140c4804d0eda01a4328918f0bae38d2034c039129e000421f91ad101a41f43428045014e24bc4588189009a1db402d8e3b0c463952026c04d00b630f43118c48809b432c3284039800a000433d8039009a2e0c046404d87fe03142e288568073029c01c892e807b03941378056800301dc00083d315ca0006002800900ee0134000894f089a1652000c001007a4b74572403d81d21c4c026880d21e6002403b8005089a01a400182190dbe076c0c686790fae11e421080d513820d64ac681d70ffe1b3c12080f5082607c41974001809a03a440690f3001201dc002844d00d2000401e4069ac6e10840bd403d808a016c31d804500ee1db461e4001800a01dc00084ad0bae00f409587391742309c26884c3192900f603d87d9125e1db445083d08003002403b8005101a0134879844d01d21b7c001873f00f601a40ba808b09b626ac3d985d30c761f6449788a1000a01dc3eb890f010202943b69189071600f45b08c41132e249c1c786db0db204940004069800a1cfc03b87d704de18ec052404d809a01dc281404d81ca09bc03b8069014e24bc45083af009a048c13b404d800a01dc072826f00d2029c49788a107521e841d78003101a013423a88030ee20e6c4a782b9016a1b9c5d681df052e4972034c0e504de01dc074806901121894056965900ea1cdc15a8cdc811301dc13b406980ee0394074826f078e01a4054808880d301dc31d83c30e250136026880d00ee28fc201869d01ca011400181b3225204fa026c077008a039402684a70e6e23ac15c826f00d209da026c0e504de001401c892f014e028a01cc0e504de228402b4035838600d2001c061007201dc0018005009a0d4a01cc0050f86000c01c804d8006018402687c3101a0014008871c809b1f3406f804c800701343e680df0005028eb2c80ac80eb039413780ad2cb21ce46854069815a5964206862501b5000e03480f702ea13443e18061008a03cc3e68cf7009a20343d58003085200d403a81230bee23bc45395691a9e))) (q (ReplayFast.packedGroup 6 0x746df80310086026c84b4043800200c43e6801d1b7e203c00280bf00122f7c72680430002011400e8dbf0b52554a022c001212d00c60008e91000201a457c4015800200746df880f000a02fc0048bdf008a003403a8015001e046c1d7889f22f600c4a08867700c235cc025883f2ab9018600080768063000400a800f003a36fc72680310c4e35cc9798e68802b0004022801d1b7e002400a8af9057e018203ac001003a36fc1378075002a001c73480790c46393203cc74f00c101d6000801d1b7e003c03a8d730872078caa940758002001405f800917be046c022800d003a36fc0c5914f0062227c452867723fe21a48a4934104f206fa00ec00100ea3a1c00e8f131c9901de4068e910ed601dc715401d800201d47438079003a011c7344079800242ca03ac001101a01d4aa9800100ef162c84b4075800201d4743880d212e0044aa94075800235cc00280bf00122f7c10d80731c9a000cab4885d0fb61884450800d031239a446289790d4a2354243407380023a44034c76b0e1e38aa023c629000d00f6000955280630004022800d101a001405f800917be011c726400985ae0006034803d00620024000403d80020024000870f014e24bc450803d00d204e2038d3f9001901b62ef800c80d31c3c000403d800a00f2032c7b30ac601bc97a843d00de0bf41f4406389d6003202dc6650019016640d800c80af135400340518c46001a023c00306f1010e1bc800c807f0c7c10b8f9e8047048cb0f402180aa11c200bc505000d002e022800c8013005c010804300120a1c169800b00461b7caa380b08017008400b800927a603e4143945d059e010c165800b0516549c05840098012014402b8021002e0b4caa18721050e1b7c0908a2d001601e400d84cf008e25440219373007e12dc126818080af008400b828705a620bc51f405184fa005a021c01704fa005c01080470e6219dc00b802127a6597407c808e807f1b7c01f40218e1e008400b8005000e191c1a8804304de0a1c0514043800e191c02180210e6e1cfc1f39543045a2154757810d2811010e00b82870e1e02c4010c021099e03a2010c009004601442e3801700861bd426e86f30042001c48c8bb500ae209c0bb8eee80af450439185a31431014600b802100a1010e0108017008619dc42585fd22e21eb42f0809f02b2097439840438016005c00385c70012008c950850522e2187414382d1213e15543208c330eda387a010c28d002d002e00b867f004204dca91800b1a325182005c02109ca002c33f813701b9002e00b86f52cee002a010c67f002e001c0108c970dea436c73b40218016008426e84e51396005c37a96768043005c68f938a80170cfc51f80170086015c26f82e5001614642bb83590532008202bc4df0b82001c05c872f05b213049e983cb00932d2c0a64043800e008c67f80530c8247a200bc0e90dbe005a019c673001b4964019800d067e314c019800d00ae00cc02180491a36029c49788a1001a0cfc0028cc30dbe022c137827d0752484c1d783891ac6045c0b68e5500b2189471d4059887e09f433f89512a461acc95e82df19a9012602180330dbe022c006833f00920164137827d010225443b68bff014e1f3c49791f30f650166019800d00af01640004049801a0cfc034404380661b7c045800d067e001402d808100b209bc13e80430e7e1db4b2c8be880870034019805904de330cb2c873708c500fe0ac835705fe42da019c0491cfe00340298062801b003401f80330b62010c0754033801a203401980431cfe1dac0088e1a807f010c01f800f168a015c55e87650f8a2d0a02bc03f0eda2d12021c0010086163c021800d007e0394149827f00ae1dac3988b4480af00fc0068029163d010e02b80430769015e01f8adf01062d1201fc03f00b5012670d876b1cfd00fe02b8033007e191c6d8821500da046c73f804904de0ebc45088c5081e0a1c62b40498066191c73f80650b1a0122036c0050066191c662406582c200cc000834680af00cc3238bce8067003440887c326fd003601f800500ae00cc0068daf19862f346b1821b24b239fc31b8e3b080e0e349098825114e114449b80a71a350036019803f001a016c3208db100ca18d40674065807e016c3208db110161f0c3b2876d0ed636b46098d8b0dbe2b8c147400d8066016c32092590eda315c3b58e1b0eca39f43218287001a1d3c071403380ae39c40198b410e3e3bec1438e7308d20002019c03f1b5600140bc8bcb010e00cc68a811b053a04141b688a718a224dc3b580a71c2639cc40580648067114448e8b4100b600cc77d8e7280af4964036803f00ae008c05e406d80ae01b473f8e710c6e0ce43228e3b18aa2d14267834880db016c0368d150c823472036c05b00da0014662864102f101b602d80330672018a019c0010e7e00ca02bc05700da496473f406d80ae11d448087651cfa16e403140578002015c13d8255013d015e02d80570c8239c202bc05b0eda1904628403f9e76002401f8e7f0eca036473e403f807e002479d805700c5018620580a080af3cec004803f06660122021c76d010900fe79d8e7f007e010c072826f1a36596439b84a72b1e0ed2021c03f1a362f34021812b09be38ec31d800680870e2c019807f1c7500fe0028cc280730004727402d8a26001a014c6770121) (q (ReplayFast.packedGroup 6 0xa2412086772aee069c1df817e809f02b419c803c808300243b5802f011a021201ac0090ed600d4048802f009e021201ac0ad08964f34016c0ef00e1002601688a511da00d401c800500760104056844b279a01c431c800f007a035c025838d22ea08d40c4808100ae045c143800880af00e42eb80570bed010601688a511da21a444f80350072175c04080ad007a02cc002803b00ee02fc04e85f70086029c2b282050182006c946402d806a00e400180ad007a001401d8041101a10a403b802d02e2012a020c071006a01fa004c03d015a01ac36f90fd03ca0d14113800905121d7201ac03d015a001401d803500b2012c0c5807700824f340494059805e1b7c037843d00be14ac9c6889f22f603d201ac02f0146176401e86df015a001401d804f006a01bc1b4805e809f02b433f844b251a0232024c62d001d00d6025802f0146176401e8005007601dc07f80050076012c1c6802f014602b401e82e1075609bc08b817526920124046845500ca03c405e4019813201c401e86df015a06c4048806d016e238c8a4807d009e006402580350252023c08484510312121c02c88c90d0a241c05886b8806b00bcaa180dd009201d200cc6df006a006403740998ed600e4049c02f01460236023807080c3203c2f8800306f2002c0388621007e028c3b58084807f022c0678618806700cc8a4401981ba26aa00bc017011a03e401780b500d201dc00c8099012600fc030409380d2024c3f48b828127165405940198872006440a90f3015900660468061005e0062046c08d012600bc0b54093970619e400d408d805e4bcc0b54089867a15bc3b0402f81120234a59802e811b02e404480fb015900be01780ac81130224046935f05e64d8c3f484e509ba1bd44dd408d81121f1c2ee81450266524c32d83870f65022604490250f8e177404681d328c21374aa7408d8e8e0bca044c7c70e861b7410382f30dee209c37c400988964f340308009005e01fe07780388013112c9e6841b00120bec36f80d080cb39442a0808100ee010c005818b1292002c33b87a90f5a1de42f184250b221d3482e852d14d6004a016c6df00ca4224204401b80d60014056803d007601fc17382fd0096006c016809b006e1dac03d808382e2024201bc07702e200e2016c005000600ec3f280ed01ee00b42278805019e3bda016c845024602fc3b5809080370014056803d00fe0bf402582fb05ce1b7c01d806b0fd202dc017938d0ef23cbc041934902ea033402485fb0252006c07582030186593401b80ba803702c42e386df01ee062c82b905f003600b4775408380d609bc7a5818b01ed01fe01e80ad00d61fa41438175067a0cdc1c0901480fb020c3b58098809703f4025407180fe1dac030406b8cf619fc340806b012203bc03f406b8cfe19ec3b58055807200860778060802f035c21f93cd1cf6005c06d80c901121fac0108071109a0f3c0ba402181b2037407440178202000c06b843f279a39ec056944b00421fd43fb958d14320c0c9cc8016804310fc9e68e7b0dbe0084a568431085e0c04181808d00fa1bf406a805500d500861d08021011b136c27186b680430e841d1843f279a39ec36f86fd022202342168020811b10fc9e68e7b0dbe01f404685ce803303bc0628e52802f0404001801901ae10fc9e68e7b06060c0400289890eb220244008479084e1f943d98e29002e14e406a808d0126079c0f489d71955005e44680e5018e0384411884d002d038689a94ef271101c6070802b0fee01c200cc0d7087e4f3473d963706061dfc777810100063ef42628e7b0dca44cc518801910a9040606b870f0159035e538800881a31de406b40c781a2031c30540ff813a227a07ec76b008503e6002803a81ef01ec3b5807681eb018434380a28177003c1258413017503962cd888c804b03940198b0701d2016c01295dc81e720344bb95eb0005003604580cf0019001e31e800681e313a400340ef8c6a001a076c64b0d0503ae32581aa801b199c00640e98cd60032072c53f0019038e2a2800c81bf065c00640dd8a8e003206dc19d001903662f5800c819319d400640b78ce2003204dc66f0019022e2f2800c80eb1374064403b89fa108c36f876b011602dcb3084230ed6022c05b807500761654211876b0136022a03ac42300ea1dac04580b71dce02bc0bc409b800e05e477286290172026a06bc14928c1033e352800c8197066c006403f843600fa000c0012c9503160008baa812b000404a400f8002003a060c00109f5013e000804e817f00040b240bd8002049a05bc0010e3902d60008f2a8167000418940b18002150a056c00101fd02ae000877a8153000408e404180020102053c001225d02960008e368147000473540a18002358204fc0011cbd026e0008cbc813300046e040918002381a047c00119f9022e0008ca6810b000470840838002364a040c0011c5901fe0008e2080f700045d9407980022f5a03bc00117c101d60008cb480e700046234069800231a2033c00118b901860008e88809700046a74043800235d2018c0011ab100760008bc8802b00045e04013800200746df80151d0e00c46b980731c9a010c00980668087000400e8dbf006235cc232880f00e6000c077804300ba0cea021c001003a36fc0188d7300e6393400a8e87001208fc03340318002) (ReplayFast.packedGroup 5 0x92c80030002163c0034003815a1c3c000c00701f20004001801100ee00e405a80090bae0014021818b10ba216c011821101561a1422780f2800b000401c8005126a0082004c00d001d00160008011001e005c02280430dbe00dc00540038002004403b8039001e001401d80bf0006005c034804500861b7c1c6800b0bae062c04e8863113e05540df4003800a00ec000801100ee00e400780030066203c004823f06f2010a008c001001e0044265804d001100460008054801f000401c80510145000600086af1dee1d9400980150022003c36f8f3100360064015401b802a1d94009802705aa01740eb401989b612ea008c0010ed603bc048400f801e1f9c00840158eda00043578e5280031db4000801900ce01cc002803b0012013400a400b81160092000c00101f2006c00b800a80371db4039801580a20252000c00101f1003e36f879904fe0bec0444001800e02bc3b28013000e070c00583a701ce027c000800f0baa229447681ed0bed002e00387650026006c00580e700f205c4043400f80020412006c003007d002e28580068013001c976800f003e00a4976800f001a002c40680090006028405283790039003e976880d0012001c007858b002e0252007c005005202a4976800b0012003c0018015000e001401680a108021652016c0070cf2002c406800506f20074200928c802b00c40698835002900a69768009101a001c87f8e750129006e06780628033014c003400d88ba001a004c6070cd9001e01e80ad000e0ce40254007801202b4002803b00521dac0039149019202dc03b80610071001e014876b007a02b436f8009008e00640068035001e01040038038801b0064002803b071a013c1d5889f23fe006c014876b0012002c038803d015a00b40068039005e04dc02480a2801b112c20a86df0be2188400180a329de022c067800d00b6062406f8c6501ba4d0414290c28033001400d80290ed600240058071007601dc05580190fb618840c4800d0145013e002801b00521dac004800b015a00f401d8117009e00b403b8123003100b6225802c809f00a43b5803d015a1b7c0048047000a00ec0208039016a047c01a800e808f038c129404180521dac004800b012500d6119822713ae0a24a0e402d84c64c9c0f580cb01be0a2404b8a190832037401540298012002c0388029012200bc023808480530024005802c801300f4002803b00121dac01a807b009e012c0418005007600243b5804f00960e3401a807b015a00f401780850bb20274020889f101a19dc1d581170236003c0148ae10832)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39691 : (runProg 6 (evenMask 217) (s39691,get4 s39691 0) p39691).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h69 h75 h84 h100 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s39691 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R Z3258 u125 125) 127),(R (R Z7192 u28 28) u75 75),(R u1 Z4 1)⟩,⟨(R u7 Z725 7),Z4403,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1432,(R Z5219 u120 120),Z1432,Z1432⟩,⟨(R (R Z2186 u108 108) u122 122),Z5710,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3500,(R Z7502 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u114 Z899 114),Z4642,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1606,Z5345,Z1606,Z1606⟩,⟨(R u126 Z2394 126),(R Z5844 u120 120),(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z386,Z3756,Z386,Z386⟩,⟨Z1064,Z4831,Z1064,Z1064⟩,⟨Z1817,Z5466,Z1817,Z1817⟩,⟨Z2613,Z6795,Z2613,Z2613⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),Z4114,(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R u84 Z1220 84),(R Z4967 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1975 u118 118),(R Z5594 u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2863,(R Z6906 u75 75),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3325,Z7295,(R u65 Z26 65)⟩,⟨Z779,Z4463,Z779,Z779⟩,⟨Z1475,(R Z5250 u100 100),Z1475,Z1475⟩,⟨(R u44 Z2243 44),Z5736,(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨(R Z295 u69 69),Z3564,(R Z7650 u28 28),(R Z295 u69 69)⟩,⟨(R Z941 u20 20),Z4734,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1646,Z5366,Z1646,Z1646⟩,⟨(R u127 Z2435 127),(R Z6721 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z457,Z3825,Z457,Z457⟩,⟨(R u54 Z1095 54),Z4852,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1834,Z5490,Z1834,Z1834⟩,⟨Z2655,Z6831,Z2655,Z2655⟩⟩,⟨⟨Z638,Z4223,Z638,Z638⟩,⟨(R u121 Z1279 121),(R Z4997 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2013 71),Z5615,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2946 57),(R Z6972 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3385,Z7337,(R u1 Z45 1)⟩,⟨Z802,(R Z4543 u120 120),Z802,Z802⟩,⟨(R u126 Z1539 126),Z5272,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u44 Z2259 44),Z5770,(R u44 Z2259 44),(R u44 Z2259 44)⟩⟩,⟨⟨(R u71 Z319 71),Z3613,(R Z7749 u28 28),(R u71 Z319 71)⟩,⟨(R u84 Z1003 84),Z4782,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u65 Z1694 65),Z5393,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2489,Z6743,Z2489,Z2489⟩⟩,⟨⟨Z484,Z3907,Z484,Z484⟩,⟨Z1129,Z4876,Z1129,Z1129⟩,⟨Z1908,(R (R Z5529 u100 100) u120 120),Z1908,Z1908⟩,⟨(R (R Z2689 u20 20) u50 50),Z6858,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4278,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1337 u122 122),Z5019,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2055,(R Z5650 u120 120),Z2055,Z2055⟩,⟨(R u57 Z3034 57),Z7017,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3449,Z7385,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z847 65),Z4590,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1580,(R Z5304 u120 120),Z1580,Z1580⟩,⟨Z2336,Z5807,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z339 7),Z3670,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1020 84),Z4803,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1756,Z5433,Z1756,Z1756⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6768,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨Z546,Z4023,Z546,Z546⟩,⟨(R u71 Z1169 71),Z4927,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1937,Z5557,Z1937,Z1937⟩,⟨(R (R Z2770 u118 118) u125 125),Z6887,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z699,Z4335,Z699,Z699⟩,⟨(R Z1388 u75 75),(R Z5054 u120 120),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u121 Z2117 121),(R Z5673 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7080,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R Z3263 u125 125) 127),(R Z7208 u75 75),(R u1 Z12 1)⟩,⟨(R u71 Z745 71),Z4415,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1436,Z5230,Z1436,Z1436⟩,⟨(R u44 Z2194 44),Z5718,(R u44 Z2194 44),(R u44 Z2194 44)⟩⟩,⟨⟨Z268,Z3506,(R Z7524 u28 28),Z268⟩,⟨(R u84 Z904 84),(R Z4663 u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5350,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2403,(R Z5850 u120 120),Z2403,Z2403⟩⟩,⟨⟨(R u1 Z398 1),Z3763,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1073 u69 69),Z4836,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨Z1822,Z5471,Z1822,Z1822⟩,⟨Z2632,Z6804,Z2632,Z2632⟩⟩,⟨⟨Z599,Z4194,Z599,Z599⟩,⟨Z1235,Z4977,Z1235,Z1235⟩,⟨(R u7 Z1984 7),Z5599,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2868 127),(R Z6922 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3341,Z7301,(R u65 Z33 65)⟩,⟨Z787,(R Z4478 u100 100),Z787,Z787⟩,⟨Z1485,(R (R Z5255 u100 100) u120 120),Z1485,Z1485⟩,⟨(R u44 Z2247 44),(R Z5747 u120 120),(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨(R u7 Z302 7),Z3572,Z7676,(R u7 Z302 7)⟩,⟨(R u84 Z945 84),Z4744,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1653,Z5373,Z1653,Z1653⟩,⟨(R u127 Z2444 127),Z6726,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z467,Z3839,Z467,Z467⟩,⟨Z1107,Z4859,Z1107,Z1107⟩,⟨(R u44 Z1838 44),(R Z5503 u120 120),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2659,Z6837,Z2659,Z2659⟩⟩,⟨⟨(R Z647 u69 69),Z4239,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5003,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2021 71),Z5623,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2956 121),Z6985,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3412,Z7342,(R u65 Z65 65)⟩,⟨Z806,Z4555,Z806,Z806⟩,⟨(R u126 Z1545 126),Z5277,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u44 Z2264 44),Z5781,(R u44 Z2264 44),(R u44 Z2264 44)⟩⟩,⟨⟨(R u71 Z327 71),Z3618,Z7769,(R u71 Z327 71)⟩,⟨(R u84 Z1007 84),Z4788,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1701 65),Z5399,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2501 u108 108),(R Z6749 u75 75),(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z488,Z3974,Z488,Z488⟩,⟨(R u7 Z1139 7),Z4884,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1919 u69 69),Z5535,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2719,Z6864,Z2719,Z2719⟩⟩,⟨⟨Z682,Z4298,Z682,Z682⟩,⟨Z1341,Z5027,Z1341,Z1341⟩,⟨(R Z2078 u100 100),(R Z5656 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u121 Z3048 121),(R Z7046 u75 75),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨Z141,Z3456,Z7437,Z141⟩,⟨(R u65 Z854 65),Z4603,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1585,(R Z5310 u120 120),Z1585,Z1585⟩,⟨(R Z2345 u125 125),Z5812,(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z3708,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1032,(R Z4814 u100 100),Z1032,Z1032⟩,⟨Z1773,(R Z5444 u100 100),Z1773,Z1773⟩,⟨(R u121 Z2548 121),Z6773,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z551,Z4042,Z551,Z551⟩,⟨(R u71 Z1175 71),(R Z4940 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1952,Z5568,Z1952,Z1952⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6891 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z703,Z4355,Z703,Z703⟩,⟨(R Z1392 u75 75),Z5200,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨(R u121 Z2125 121),(R Z5678 u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3209 126),(R Z7132 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z3302 126),(R Z7241 u75 75),(R u1 Z16 1)⟩,⟨Z758,Z4431,Z758,Z758⟩,⟨(R u84 Z1440 84),Z5237,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2226,Z5723,Z2226,Z2226⟩⟩,⟨⟨Z287,Z3524,Z7581,Z287⟩,⟨(R u114 Z908 114),(R Z4698 u120 120),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1637,(R Z5355 u100 100),Z1637,Z1637⟩,⟨(R Z2426 u63 63),(R Z5869 u120 120),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u65 Z430 65),Z3795,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1077,(R Z4841 u100 100),Z1077,Z1077⟩,⟨(R u44 Z1826 44),Z5477,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2642,Z6810,Z2642,Z2642⟩⟩,⟨⟨Z621,(R Z4206 u100 100),Z621,Z621⟩,⟨(R u57 Z1248 57),Z4984,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1992 7),(R Z5605 u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2885,Z6931,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3355,Z7320,(R u1 Z37 1)⟩,⟨Z794,(R Z4498 u100 100),Z794,Z794⟩,⟨(R Z1496 u125 125),Z5260,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2251 44),Z5756,(R u44 Z2251 44),(R u44 Z2251 44)⟩⟩,⟨⟨(R u7 Z308 7),Z3589,Z7705,(R u7 Z308 7)⟩,⟨(R u84 Z952 84),Z4749,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1657,Z5378,Z1657,Z1657⟩,⟨(R u44 Z2459 44),Z6733,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨Z473,Z3860,Z473,Z473⟩,⟨Z1114,Z4864,Z1114,Z1114⟩,⟨Z1895,Z5511,Z1895,Z1895⟩,⟨Z2663,(R Z6845 u28 28),Z2663,Z2663⟩⟩,⟨⟨Z652,Z4247,Z652,Z652⟩,⟨Z1315,(R Z5009 u120 120),Z1315,Z1315⟩,⟨Z2030,Z5630,Z2030,Z2030⟩,⟨(R u121 Z2963 121),(R Z6994 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3424,(R Z7353 u28 28),(R u65 Z69 65)⟩,⟨Z810,Z4562,Z810,Z810⟩,⟨Z1554,Z5285,Z1554,Z1554⟩,⟨(R (R Z2318 u46 46) u61 61),Z5791,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z3642,Z7800,(R u71 Z331 71)⟩,⟨(R u84 Z1011 84),Z4792,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1712,Z5410,Z1712,Z1712⟩,⟨(R Z2505 u108 108),(R Z6756 u75 75),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z492,Z3987,Z492,Z492⟩,⟨(R u7 Z1146 7),(R Z4895 u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1923 u69 69),Z5543,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2745 u61 61),Z6869,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z687,Z4307,Z687,Z687⟩,⟨(R Z1363 u28 28),Z5037,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z5663 u100 100),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨(R u121 Z3058 121),Z7059,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3471,(R Z7448 u28 28),(R Z164 u20 20)⟩,⟨(R Z885 u20 20),Z4614,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1590,(R Z5328 u100 100),Z1590,Z1590⟩,⟨(R u126 Z2380 126),(R Z5820 u120 120),(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 Z363 71),Z3730,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1049,Z4819,Z1049,Z1049⟩,⟨Z1790,(R Z5449 u100 100),Z1790,Z1790⟩,⟨(R u114 Z2590 114),Z6782,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u44 Z559 44),Z4067,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R Z1203 u20 20),Z4947,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1959,(R Z5581 u120 120),Z1959,Z1959⟩,⟨Z2825,Z6895,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z710 7),Z4371,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1423,(R Z5205 u120 120),Z1423,Z1423⟩,⟨Z2136,(R (R Z5690 u100 100) u120 120),Z2136,Z2136⟩,⟨(R u127 Z3244 127),Z7156,(R u127 Z3244 127),(R u127 Z3244 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3318,(R Z7272 u75 75),(R u65 Z21 65)⟩,⟨Z772,Z4451,Z772,Z772⟩,⟨(R (R Z1469 u30 30) u61 61),Z5245,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2238 u75 75) u108 108),(R Z5729 u120 120),(R (R Z2238 u75 75) u108 108),(R (R Z2238 u75 75) u108 108)⟩⟩,⟨⟨Z291,Z3548,Z7616,Z291⟩,⟨Z932,(R Z4711 u120 120),Z932,Z932⟩,⟨Z1641,(R (R Z5360 u100 100) u120 120),Z1641,Z1641⟩,⟨(R u127 Z2430 127),Z6716,(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z446,Z3818,Z446,Z446⟩,⟨(R u54 Z1083 54),(R Z4847 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z1830,Z5484,Z1830,Z1830⟩,⟨Z2647,Z6818,Z2647,Z2647⟩⟩,⟨⟨Z631,Z4214,Z631,Z631⟩,⟨(R u121 Z1271 121),Z4989,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u7 Z1997 7),Z5610,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u54 Z2894 54),(R Z6949 u28 28),(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3373,(R Z7333 u28 28),(R u1 Z41 1)⟩,⟨Z798,Z4523,Z798,Z798⟩,⟨(R u126 Z1530 126),Z5266,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2255 44),Z5761,(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨(R u7 Z314 7),Z3596,(R Z7735 u28 28),(R u7 Z314 7)⟩,⟨(R u84 Z999 84),Z4774,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u1 Z1666 1),Z5386,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6738 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z480,Z3866,Z480,Z480⟩,⟨(R Z1125 u118 118),Z4871,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1900,(R Z5523 u100 100),Z1900,Z1900⟩,⟨Z2671,Z6849,Z2671,Z2671⟩⟩,⟨⟨Z663,Z4263,Z663,Z663⟩,⟨Z1322,Z5014,Z1322,Z1322⟩,⟨Z2044,Z5636,Z2044,Z2044⟩,⟨(R u57 Z3021 57),(R Z7000 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨Z88,Z3430,Z7367,Z88⟩,⟨(R u1 Z823 1),(R Z4578 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1574,Z5294,Z1574,Z1574⟩,⟨Z2325,Z5797,Z2325,Z2325⟩⟩,⟨⟨(R u7 Z335 7),Z3649,Z7825,(R u7 Z335 7)⟩,⟨(R u84 Z1015 84),Z4797,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1743,(R Z5419 u100 100),Z1743,Z1743⟩,⟨(R u57 Z2521 57),(R Z6761 u75 75),(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨Z515,Z4011,Z515,Z515⟩,⟨(R u71 Z1161 71),(R Z4901 u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1928,Z5549,Z1928,Z1928⟩,⟨Z2764,Z6881,Z2764,Z2764⟩⟩,⟨⟨Z692,(R Z4323 u100 100),Z692,Z692⟩,⟨Z1372,(R Z5048 u120 120),Z1372,Z1372⟩,⟨(R u57 Z2095 57),(R Z5668 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7072 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3489,Z7468,(R u84 Z184 84)⟩,⟨(R (R Z890 u20 20) u50 50),Z4631,(R (R Z890 u20 20) u50 50),(R (R Z890 u20 20) u50 50)⟩,⟨(R u127 Z1595 127),Z5338,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2388 126),Z5830,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z367 71),Z3739,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1054,(R Z4826 u100 100),Z1054,Z1054⟩,⟨(R Z1813 u100 100),Z5460,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),Z6788,(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩⟩,⟨⟨Z584,Z4086,Z584,Z584⟩,⟨(R u84 Z1209 84),(R Z4954 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z1968,(R Z5588 u100 100),Z1968,Z1968⟩,⟨Z2848,Z6900,Z2848,Z2848⟩⟩,⟨⟨(R u7 Z719 7),Z4383,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1428 84),Z5211,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2171,(R (R Z5702 u100 100) u120 120),Z2171,Z2171⟩,⟨(R u127 Z3254 127),(R Z7179 u75 75),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 (R Z3259 u125 125) 127),(R Z7195 u75 75),(R u1 Z5 1)⟩,⟨(R u71 Z733 71),Z4407,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1433,Z5220,Z1433,Z1433⟩,⟨(R Z2187 u122 122),Z5713,(R Z2187 u122 122),(R Z2187 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3501,Z7505,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z901 84),Z4643,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1614,Z5347,Z1614,Z1614⟩,⟨Z2396,Z5845,Z2396,Z2396⟩⟩,⟨⟨Z387,Z3757,Z387,Z387⟩,⟨Z1067,Z4833,Z1067,Z1067⟩,⟨Z1819,Z5468,Z1819,Z1819⟩,⟨Z2619,Z6798,Z2619,Z2619⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4115,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1222,Z4971,Z1222,Z1222⟩,⟨(R Z1976 u118 118),(R (R Z5595 u100 100) u120 120),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2864,(R Z6910 u75 75),Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3326,(R Z7297 u28 28),(R u65 Z27 65)⟩,⟨Z780,(R Z4470 u100 100),Z780,Z780⟩,⟨Z1476,(R Z5251 u100 100),Z1476,Z1476⟩,⟨(R u44 Z2244 44),Z5743,(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨(R Z296 u69 69),Z3566,Z7660,(R Z296 u69 69)⟩,⟨(R Z942 u20 20),(R Z4739 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1649,Z5369,Z1649,Z1649⟩,⟨(R u127 Z2437 127),Z6723,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨Z1103,Z4855,Z1103,Z1103⟩,⟨(R u44 Z1835 44),Z5492,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2656,Z6832,Z2656,Z2656⟩⟩,⟨⟨Z641,Z4227,Z641,Z641⟩,⟨(R u121 Z1280 121),(R (R Z4999 u100 100) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2016 71),Z5617,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2947 57),Z6975,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3386,Z7338,(R u65 Z62 65)⟩,⟨Z803,Z4546,Z803,Z803⟩,⟨(R u126 Z1541 126),Z5273,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2260 44),(R Z5771 u120 120),(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨(R u71 Z320 71),Z3614,(R Z7751 u28 28),(R u71 Z320 71)⟩,⟨(R u84 Z1004 84),Z4785,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1695 65),(R Z5394 u120 120),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2490,Z6745,Z2490,Z2490⟩⟩,⟨⟨Z485,Z3931,Z485,Z485⟩,⟨(R u7 Z1132 7),Z4879,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1909,(R Z5530 u100 100),Z1909,Z1909⟩,⟨(R u114 Z2694 114),Z6860,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z679,Z4279,Z679,Z679⟩,⟨(R Z1338 u122 122),Z5024,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2058,(R Z5653 u100 100),Z2058,Z2058⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7019,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3451,Z7404,(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z849 65),Z4594,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1582,Z5305,Z1582,Z1582⟩,⟨Z2339,(R Z5808 u120 120),Z2339,Z2339⟩⟩,⟨⟨(R u7 Z340 7),Z3689,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1021 84),Z4809,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u114 Z1757 114),Z5436,(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z6769 u28 28),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨Z547,Z4031,Z547,Z547⟩,⟨(R u71 Z1171 71),Z4932,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u54 Z1940 54),(R Z5563 u120 120),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R Z2771 u125 125),Z6888,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z700,Z4339,Z700,Z700⟩,⟨Z1389,(R Z5196 u100 100),Z1389,Z1389⟩,⟨(R u121 Z2119 121),(R Z5675 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7100,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 (R u126 Z3291 126) 127),(R Z7220 u75 75),(R u1 Z13 1)⟩,⟨(R u71 Z746 71),(R Z4422 u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1437 84),Z5231,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2196 44),Z5720,(R u44 Z2196 44),(R u44 Z2196 44)⟩⟩,⟨⟨Z269,Z3517,Z7532,Z269⟩,⟨(R u114 (R u84 Z905 84) 114),Z4666,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1633,(R Z5352 u100 100),Z1633,Z1633⟩,⟨Z2412,(R Z5863 u120 120),Z2412,Z2412⟩⟩,⟨⟨(R u65 Z418 65),Z3764,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1074 u69 69),(R Z4838 u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u44 Z1823 44),Z5473,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2634,Z6806,Z2634,Z2634⟩⟩,⟨⟨Z609,Z4195,Z609,Z609⟩,⟨(R u57 Z1239 57),(R Z4979 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1986 7),Z5600,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2869 127),Z6923,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3351,Z7309,(R (R u65 Z34 65) u69 69)⟩,⟨Z788,(R Z4482 u100 100),Z788,Z788⟩,⟨Z1487,(R Z5256 u100 100),Z1487,Z1487⟩,⟨(R u44 Z2248 44),Z5748,(R u44 Z2248 44),(R u44 Z2248 44)⟩⟩,⟨⟨(R u7 Z304 7),Z3574,(R Z7690 u28 28),(R u7 Z304 7)⟩,⟨(R u84 Z947 84),Z4746,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1654,Z5374,Z1654,Z1654⟩,⟨(R u127 Z2446 127),Z6729,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z469,Z3854,Z469,Z469⟩,⟨Z1108,Z4860,Z1108,Z1108⟩,⟨Z1871,Z5504,Z1871,Z1871⟩,⟨Z2660,(R Z6840 u28 28),Z2660,Z2660⟩⟩,⟨⟨(R Z649 u69 69),(R Z4242 u120 120),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5005,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u71 Z2022 71),Z5625,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),Z6987,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3413,(R Z7343 u28 28),(R u65 Z66 65)⟩,⟨Z807,Z4558,Z807,Z807⟩,⟨(R u126 Z1546 126),Z5280,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2295,(R Z5783 u120 120),Z2295,Z2295⟩⟩,⟨⟨(R u71 Z328 71),Z3619,Z7777,(R u71 Z328 71)⟩,⟨(R u84 Z1008 84),Z4789,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u65 Z1703 65),(R Z5400 u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2502 u108 108),(R Z6750 u75 75),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z489,Z3982,Z489,Z489⟩,⟨(R u7 Z1141 7),Z4885,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1920 u69 69),Z5538,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u54 Z2726 54),Z6866,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z683,(R Z4301 u120 120),Z683,Z683⟩,⟨Z1355,Z5029,Z1355,Z1355⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z5659 u100 100),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7053,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨Z156,Z3458,(R Z7444 u28 28),Z156⟩,⟨(R u65 Z856 65),Z4606,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u127 Z1586 127),Z5314,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2346 u125 125),(R Z5814 u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z3710,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1038,Z4815,Z1038,Z1038⟩,⟨Z1787,(R Z5445 u100 100),Z1787,Z1787⟩,⟨(R u121 Z2550 121),Z6774,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u44 Z553 44),Z4043,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨Z1182,Z4942,Z1182,Z1182⟩,⟨Z1954,(R Z5569 u120 120),Z1954,Z1954⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6892,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z704,(R Z4358 u120 120),Z704,Z704⟩,⟨(R Z1393 u75 75),Z5201,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u121 Z2126 121),(R Z5680 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),Z7145,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u126 Z3303 126),(R (R Z7250 u28 28) u75 75),(R u1 Z17 1)⟩,⟨Z761,Z4434,Z761,Z761⟩,⟨Z1443,Z5239,Z1443,Z1443⟩,⟨Z2232,Z5725,Z2232,Z2232⟩⟩,⟨⟨Z288,Z3545,(R Z7590 u28 28),Z288⟩,⟨(R u114 Z909 114),(R Z4699 u120 120),(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1638,(R Z5356 u100 100),Z1638,Z1638⟩,⟨(R Z2427 u63 63),Z6713,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u65 Z431 65),Z3799,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1079,(R Z4842 u100 100),Z1079,Z1079⟩,⟨(R u44 Z1827 44),(R Z5478 u120 120),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2644,Z6811,Z2644,Z2644⟩⟩,⟨⟨Z625,(R Z4207 u100 100),Z625,Z625⟩,⟨(R u121 Z1265 121),Z4986,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1993 7),Z5606,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2888,(R Z6936 u28 28),Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3357,Z7325,(R u1 Z38 1)⟩,⟨Z795,(R (R Z4502 u100 100) u120 120),Z795,Z795⟩,⟨(R Z1497 u125 125),Z5261,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2252 44),Z5757,(R u44 Z2252 44),(R u44 Z2252 44)⟩⟩,⟨⟨(R u7 Z309 7),Z3591,Z7713,(R u7 Z309 7)⟩,⟨Z969,Z4768,Z969,Z969⟩,⟨Z1658,(R Z5379 u120 120),Z1658,Z1658⟩,⟨(R u44 Z2461 44),Z6734,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨Z476,Z3861,Z476,Z476⟩,⟨Z1116,(R Z4865 u120 120),Z1116,Z1116⟩,⟨Z1897,Z5514,Z1897,Z1897⟩,⟨Z2664,(R Z6846 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z653,Z4255,Z653,Z653⟩,⟨Z1317,Z5010,Z1317,Z1317⟩,⟨Z2035,Z5633,Z2035,Z2035⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6995 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3425,(R Z7355 u28 28),(R u65 Z70 65)⟩,⟨Z811,Z4563,Z811,Z811⟩,⟨Z1555,Z5288,Z1555,Z1555⟩,⟨(R (R Z2319 u46 46) u61 61),Z5792,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z3644,Z7801,(R u71 Z332 71)⟩,⟨(R u84 Z1012 84),Z4794,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z1714,(R Z5412 u120 120),Z1714,Z1714⟩,⟨(R Z2506 u108 108),(R Z6757 u75 75),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z499,(R Z4002 u100 100),Z499,Z499⟩,⟨(R u7 Z1148 7),Z4896,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1924,Z5544,Z1924,Z1924⟩,⟨Z2757,Z6872,Z2757,Z2757⟩⟩,⟨⟨Z689,Z4315,Z689,Z689⟩,⟨(R Z1364 u28 28),Z5038,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2083,(R Z5664 u100 100),Z2083,Z2083⟩,⟨(R u121 Z3059 121),Z7061,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3472,Z7454,(R Z165 u20 20)⟩,⟨(R (R Z886 u20 20) u50 50),Z4615,(R (R Z886 u20 20) u50 50),(R (R Z886 u20 20) u50 50)⟩,⟨Z1591,Z5333,Z1591,Z1591⟩,⟨(R u126 Z2382 126),Z5821,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 Z364 71),Z3733,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1050,Z4822,Z1050,Z1050⟩,⟨Z1791,(R Z5450 u100 100),Z1791,Z1791⟩,⟨(R u114 Z2596 114),(R Z6783 u28 28),(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u44 Z561 44),Z4071,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R Z1205 u20 20),Z4948,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1961,Z5582,Z1961,Z1961⟩,⟨Z2826,Z6896,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z713 7),(R Z4375 u100 100),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1425 84),Z5206,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u44 Z2140 44),(R Z5691 u100 100),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u127 Z3245 127),Z7158,(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3319,(R Z7273 u75 75),(R u65 Z22 65)⟩,⟨Z774,Z4455,Z774,Z774⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5247 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2239 u75 75) u108 108),Z5730,(R (R Z2239 u75 75) u108 108),(R (R Z2239 u75 75) u108 108)⟩⟩,⟨⟨Z292,Z3550,(R Z7633 u28 28),Z292⟩,⟨Z935,Z4715,Z935,Z935⟩,⟨Z1642,(R Z5361 u100 100),Z1642,Z1642⟩,⟨Z2431,Z6717,Z2431,Z2431⟩⟩,⟨⟨Z452,Z3821,Z452,Z452⟩,⟨Z1088,Z4849,Z1088,Z1088⟩,⟨Z1831,(R Z5485 u120 120),Z1831,Z1831⟩,⟨Z2649,Z6822,Z2649,Z2649⟩⟩,⟨⟨Z632,Z4215,Z632,Z632⟩,⟨(R u121 Z1274 121),(R Z4992 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2007 71),Z5612,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2897,Z6959,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3375,Z7334,(R u1 Z42 1)⟩,⟨Z799,Z4535,Z799,Z799⟩,⟨(R u126 Z1533 126),Z5268,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u44 Z2256 44),(R Z5765 u120 120),(R u44 Z2256 44),(R u44 Z2256 44)⟩⟩,⟨⟨(R u7 Z315 7),Z3606,(R Z7741 u28 28),(R u7 Z315 7)⟩,⟨(R u84 Z1000 84),Z4775,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u1 Z1672 1),(R Z5387 u120 120),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2482,Z6740,Z2482,Z2482⟩⟩,⟨⟨Z481,Z3868,Z481,Z481⟩,⟨(R Z1126 u118 118),Z4872,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1902,(R Z5524 u100 100),Z1902,Z1902⟩,⟨Z2672,Z6853,Z2672,Z2672⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4266 u100 100),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1326,Z5016,Z1326,Z1326⟩,⟨Z2047,Z5645,Z2047,Z2047⟩,⟨(R u57 Z3022 57),Z7002,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3441,Z7370,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z840 65),(R Z4579 u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1577 u63 63),(R Z5295 u120 120),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2330,Z5798,Z2330,Z2330⟩⟩,⟨⟨(R u7 Z336 7),Z3651,Z7830,(R u7 Z336 7)⟩,⟨(R u84 Z1016 84),Z4799,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u114 Z1744 114),Z5424,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u57 Z2522 57),(R Z6762 u75 75),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z517,Z4014,Z517,Z517⟩,⟨(R u71 Z1163 71),Z4921,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u54 Z1930 54),Z5552,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6884 u75 75),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z693,Z4327,Z693,Z693⟩,⟨Z1376,Z5049,Z1376,Z1376⟩,⟨(R u57 Z2100 57),(R (R Z5669 u100 100) u120 120),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3115,Z7073,Z3115,Z3115⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3491,Z7469,(R Z189 u100 100)⟩,⟨(R u84 Z891 84),Z4634,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u127 Z1597 127),(R Z5340 u100 100),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2390 126),(R Z5832 u120 120),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z368 71),Z3741,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1056,Z4827,Z1056,Z1056⟩,⟨(R Z1814 u100 100),(R Z5461 u120 120),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u114 Z2610 114) u122 122),Z6790,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨Z589,Z4103,Z589,Z589⟩,⟨Z1210,Z4958,Z1210,Z1210⟩,⟨(R Z1971 u118 118),(R Z5589 u100 100),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R Z2849 u63 63),(R Z6901 u75 75),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u7 Z720 7),Z4386,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1429 84),Z5212,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2180,(R Z5703 u100 100),Z2180,Z2180⟩,⟨(R u127 Z3255 127),(R Z7181 u75 75),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R Z3260 u125 125) 127),(R Z7203 u75 75),(R u1 Z6 1)⟩,⟨(R u71 Z739 71),(R Z4411 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 Z1434 84),Z5224,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5714 u120 120),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩⟩,⟨⟨Z247,Z3503,(R Z7512 u28 28),Z247⟩,⟨(R u84 Z902 84),Z4655,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5348,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2401,(R Z5847 u120 120),Z2401,Z2401⟩⟩,⟨⟨(R u1 Z389 1),Z3759,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1070 u69 69),Z4834,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u44 Z1820 44),Z5469,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2620,Z6799,Z2620,Z2620⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),Z4190,(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨(R u84 Z1225 84),Z4975,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1977,(R Z5596 u100 100),Z1977,Z1977⟩,⟨(R u127 Z2865 127),Z6919,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3333,Z7298,(R u65 Z31 65)⟩,⟨Z783,(R Z4473 u100 100),Z783,Z783⟩,⟨Z1481,(R Z5253 u100 100),Z1481,Z1481⟩,⟨(R u44 Z2245 44),(R Z5744 u120 120),(R u44 Z2245 44),(R u44 Z2245 44)⟩⟩,⟨⟨(R Z297 u69 69),Z3569,Z7668,(R Z297 u69 69)⟩,⟨Z943,Z4741,Z943,Z943⟩,⟨Z1651,(R Z5370 u120 120),Z1651,Z1651⟩,⟨(R u127 Z2439 127),Z6724,(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z461,Z3833,Z461,Z461⟩,⟨Z1104,(R Z4856 u120 120),Z1104,Z1104⟩,⟨(R u44 Z1836 44),(R Z5500 u120 120),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2657,Z6833,Z2657,Z2657⟩⟩,⟨⟨Z644,Z4235,Z644,Z644⟩,⟨Z1282,(R Z5000 u100 100),Z1282,Z1282⟩,⟨(R u71 Z2018 71),Z5618,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6976,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3388,Z7340,(R u65 Z63 65)⟩,⟨Z804,Z4547,Z804,Z804⟩,⟨(R u126 Z1542 126),(R Z5274 u120 120),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u44 Z2261 44),Z5772,(R u44 Z2261 44),(R u44 Z2261 44)⟩⟩,⟨⟨(R u71 Z321 71),Z3615,(R Z7752 u28 28),(R u71 Z321 71)⟩,⟨(R u84 Z1005 84),Z4786,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u65 Z1698 65),Z5395,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2495,Z6746,Z2495,Z2495⟩⟩,⟨⟨Z486,Z3939,Z486,Z486⟩,⟨(R u7 Z1135 7),(R Z4880 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1911,Z5532,Z1911,Z1911⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6861,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z680,Z4283,Z680,Z680⟩,⟨(R Z1339 u122 122),Z5025,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2071,(R Z5654 u100 100),Z2071,Z2071⟩,⟨(R u121 Z3046 121),Z7020,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3452,Z7416,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z851 65),Z4595,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u127 Z1583 127),(R Z5307 u120 120),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2342 u125 125),Z5809,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z3691,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1022 84),(R Z4810 u120 120),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R u114 Z1758 114),Z5441,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u121 Z2544 121),Z6771,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z548,Z4035,Z548,Z548⟩,⟨(R u71 Z1172 71),Z4933,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u54 Z1943 54),Z5564,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6889,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z701,Z4343,Z701,Z701⟩,⟨(R Z1390 u75 75),Z5197,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u121 Z2121 121),(R Z5676 u100 100),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3202 126),Z7121,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 (R u126 Z3293 126) 127),(R Z7227 u75 75),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),Z4427,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u84 Z1438 84),(R Z5232 u120 120),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u44 Z2198 44),Z5721,(R u44 Z2198 44),(R u44 Z2198 44)⟩⟩,⟨⟨Z270,Z3519,Z7547,Z270⟩,⟨(R u114 (R u84 Z906 84) 114),Z4667,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1634,(R Z5353 u100 100),Z1634,Z1634⟩,⟨Z2423,Z5864,Z2423,Z2423⟩⟩,⟨⟨(R u65 Z421 65),Z3784,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1075 u69 69),(R Z4839 u100 100),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨Z1824,Z5474,Z1824,Z1824⟩,⟨Z2635,Z6807,Z2635,Z2635⟩⟩,⟨⟨Z615,Z4199,Z615,Z615⟩,⟨(R u57 Z1242 57),Z4981,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1987 7),Z5601,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2874 u120 120),Z6925,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3352,Z7313,Z35⟩,⟨Z790,(R Z4486 u100 100),Z790,Z790⟩,⟨Z1490,Z5258,Z1490,Z1490⟩,⟨(R u44 Z2249 44),(R Z5750 u120 120),(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨(R u7 Z305 7),Z3575,(R Z7691 u28 28),(R u7 Z305 7)⟩,⟨(R u84 Z948 84),Z4747,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1655,Z5375,Z1655,Z1655⟩,⟨Z2449,(R Z6731 u75 75),Z2449,Z2449⟩⟩,⟨⟨Z470,Z3858,Z470,Z470⟩,⟨Z1110,Z4861,Z1110,Z1110⟩,⟨Z1879,(R Z5506 u120 120),Z1879,Z1879⟩,⟨Z2661,(R Z6841 u28 28),Z2661,Z2661⟩⟩,⟨⟨(R Z650 u69 69),(R Z4243 u120 120),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5007,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u71 Z2023 71),Z5628,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2961 121),(R Z6992 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3415,Z7346,(R u65 Z67 65)⟩,⟨Z808,Z4559,Z808,Z808⟩,⟨Z1547,(R Z5282 u120 120),Z1547,Z1547⟩,⟨Z2310,Z5784,Z2310,Z2310⟩⟩,⟨⟨(R u71 Z329 71),Z3620,Z7780,(R u71 Z329 71)⟩,⟨(R u84 Z1009 84),Z4790,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u65 Z1704 65),Z5401,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2503 u108 108),(R Z6753 u75 75),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z490,Z3983,Z490,Z490⟩,⟨(R u7 Z1143 7),(R Z4886 u120 120),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1921 u69 69),(R Z5539 u120 120),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u54 Z2729 54),Z6867,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z684,(R Z4303 u120 120),Z684,Z684⟩,⟨Z1358,(R Z5033 u120 120),Z1358,Z1358⟩,⟨(R Z2080 u120 120),(R (R Z5660 u100 100) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7056,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3469,(R Z7446 u28 28),(R Z162 u20 20)⟩,⟨Z859,Z4607,Z859,Z859⟩,⟨(R u127 Z1588 127),Z5320,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2347 u125 125),Z5818,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z3713,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1044,Z4816,Z1044,Z1044⟩,⟨Z1788,(R Z5446 u100 100),Z1788,Z1788⟩,⟨(R u121 Z2551 121),Z6777,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u44 Z555 44),Z4055,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1197,Z4944,Z1197,Z1197⟩,⟨Z1955,Z5570,Z1955,Z1955⟩,⟨(R u62 (R u54 Z2787 54) 62),Z6893,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩,⟨⟨Z705,(R Z4359 u120 120),Z705,Z705⟩,⟨Z1421,Z5203,Z1421,Z1421⟩,⟨(R u121 Z2128 121),(R Z5685 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 Z3242 127),Z7153,(R u127 Z3242 127),(R u127 Z3242 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u126 Z3306 126),(R Z7262 u75 75),(R u1 Z18 1)⟩,⟨Z770,Z4435,Z770,Z770⟩,⟨Z1447,Z5243,Z1447,Z1447⟩,⟨(R Z2236 u108 108),Z5727,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z289,Z3546,Z7605,Z289⟩,⟨(R u114 Z910 114),Z4703,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1639,(R Z5358 u100 100),Z1639,Z1639⟩,⟨Z2428,(R Z6714 u75 75),Z2428,Z2428⟩⟩,⟨⟨(R Z436 u75 75),Z3800,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R u54 Z1080 54),(R Z4845 u100 100),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1828,Z5481,Z1828,Z1828⟩,⟨Z2645,Z6815,Z2645,Z2645⟩⟩,⟨⟨Z628,Z4211,Z628,Z628⟩,⟨(R u121 Z1268 121),Z4987,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1995 7),Z5608,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u54 Z2890 54),Z6937,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3359,Z7326,(R u1 Z39 1)⟩,⟨Z796,(R Z4506 u100 100),Z796,Z796⟩,⟨(R Z1498 u125 125),Z5264,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2253 44),(R Z5758 u120 120),(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨(R u7 Z310 7),Z3593,Z7716,(R u7 Z310 7)⟩,⟨(R u84 Z997 84),Z4770,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1659,Z5380,Z1659,Z1659⟩,⟨Z2463,Z6735,Z2463,Z2463⟩⟩,⟨⟨Z478,Z3862,Z478,Z478⟩,⟨Z1119,Z4866,Z1119,Z1119⟩,⟨Z1898,(R Z5521 u100 100),Z1898,Z1898⟩,⟨Z2665,(R Z6847 u28 28),Z2665,Z2665⟩⟩,⟨⟨Z654,Z4259,Z654,Z654⟩,⟨Z1319,Z5012,Z1319,Z1319⟩,⟨Z2041,Z5634,Z2041,Z2041⟩,⟨Z3018,(R Z6996 u28 28),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3427,(R Z7356 u28 28),(R u65 Z71 65)⟩,⟨(R u1 Z814 1),Z4571,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1556,(R Z5289 u120 120),Z1556,Z1556⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5793 u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3645,Z7821,(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1013 84),Z4795,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1723,Z5413,Z1723,Z1723⟩,⟨Z2507,(R Z6758 u75 75),Z2507,Z2507⟩⟩,⟨⟨Z503,Z4007,Z503,Z503⟩,⟨(R u7 Z1149 7),(R Z4898 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1925,Z5547,Z1925,Z1925⟩,⟨Z2758,Z6875,Z2758,Z2758⟩⟩,⟨⟨Z690,Z4319,Z690,Z690⟩,⟨Z1368,(R Z5039 u120 120),Z1368,Z1368⟩,⟨(R u57 Z2086 57),(R Z5665 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3060 121),Z7068,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3475,Z7461,(R Z166 u20 20)⟩,⟨(R (R Z887 u20 20) u50 50),Z4623,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u127 Z1592 127),Z5336,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2384 126),Z5828,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 Z365 71),Z3735,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1051,(R Z4823 u120 120),Z1051,Z1051⟩,⟨Z1803,(R (R Z5451 u100 100) u120 120),Z1803,Z1803⟩,⟨(R u114 Z2602 114),Z6785,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u44 Z564 44),(R Z4074 u100 100),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R Z1207 u20 20),(R Z4949 u120 120),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1963,(R Z5584 u120 120),Z1963,Z1963⟩,⟨Z2828,Z6898,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z714 7),Z4379,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1426,Z5208,Z1426,Z1426⟩,⟨(R u44 Z2151 44),(R Z5698 u100 100),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u127 Z3246 127),(R Z7176 u75 75),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3321,(R Z7275 u75 75),(R u65 Z23 65)⟩,⟨Z777,(R Z4459 u120 120),Z777,Z777⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5248 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2240 u75 75) u108 108),Z5734,(R (R Z2240 u75 75) u108 108),(R (R Z2240 u75 75) u108 108)⟩⟩,⟨⟨Z293,Z3551,Z7636,Z293⟩,⟨(R Z938 u20 20),(R Z4722 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1643,Z5363,Z1643,Z1643⟩,⟨(R u127 Z2433 127),Z6719,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z453,Z3823,Z453,Z453⟩,⟨(R u54 Z1089 54),Z4850,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u44 Z1832 44),Z5486,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2651,(R Z6829 u28 28),Z2651,Z2651⟩⟩,⟨⟨Z635,Z4218,Z635,Z635⟩,⟨(R u121 Z1276 121),(R Z4993 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2010 71),Z5613,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),(R Z6961 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3382,Z7335,(R u1 Z43 1)⟩,⟨Z800,Z4539,Z800,Z800⟩,⟨(R u126 Z1535 126),Z5269,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2257 44),Z5766,(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨(R u7 Z316 7),Z3609,(R Z7742 u28 28),(R u7 Z316 7)⟩,⟨(R u84 Z1001 84),Z4776,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1689 65),Z5388,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2484,Z6741,Z2484,Z2484⟩⟩,⟨⟨Z482,Z3875,Z482,Z482⟩,⟨(R Z1127 u118 118),(R Z4873 u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1903,(R Z5525 u100 100),Z1903,Z1903⟩,⟨Z2674,Z6854,Z2674,Z2674⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4271,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1328,Z5017,Z1328,Z1328⟩,⟨Z2052,(R Z5647 u120 120),Z2052,Z2052⟩,⟨(R u57 Z3032 57),Z7009,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3443,Z7377,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z843 65),Z4582,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1578 u63 63),Z5296,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2332,(R Z5799 u120 120),Z2332,Z2332⟩⟩,⟨⟨(R u7 Z337 7),Z3663,Z7832,(R u7 Z337 7)⟩,⟨(R u84 Z1017 84),(R Z4801 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u114 Z1746 114),(R Z5428 u120 120),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6764,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨Z518,Z4019,Z518,Z518⟩,⟨(R u71 Z1165 71),Z4922,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1931,Z5555,Z1931,Z1931⟩,⟨(R (R Z2767 u118 118) u125 125),Z6885,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z695,Z4331,Z695,Z695⟩,⟨Z1378,(R Z5051 u120 120),Z1378,Z1378⟩,⟨(R u121 Z2112 121),(R Z5670 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7075,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3495,Z7472,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u114 (R u84 Z894 84) 114),Z4635,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u127 Z1598 127),Z5342,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2391 126),Z5833,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z369 71),Z3750,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1058,Z4828,Z1058,Z1058⟩,⟨(R Z1815 u100 100),Z5462,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z6791,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩⟩,⟨⟨(R Z593 u75 75),Z4107,(R Z593 u75 75),(R Z593 u75 75)⟩,⟨(R u84 Z1213 84),Z4959,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z1973 u118 118),(R Z5590 u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2850 u63 63),(R Z6903 u75 75),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z722 7),Z4387,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1430,Z5213,Z1430,Z1430⟩,⟨(R (R Z2183 u108 108) u122 122),(R (R Z5705 u100 100) u120 120),(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u127 Z3256 127),(R Z7182 u75 75),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u127 (R Z3261 u125 125) 127),(R Z7204 u75 75),(R u1 Z7 1)⟩,⟨(R u71 Z740 71),Z4414,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1435 84),Z5225,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2189,Z5715,Z2189,Z2189⟩⟩,⟨⟨Z267,Z3505,Z7515,Z267⟩,⟨(R u114 (R u84 Z903 84) 114),Z4659,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5349 u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2402,Z5848,Z2402,Z2402⟩⟩,⟨⟨(R u1 Z392 1),Z3762,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1072 u69 69),(R Z4835 u120 120),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1821,(R Z5470 u120 120),Z1821,Z1821⟩,⟨Z2623,Z6800,Z2623,Z2623⟩⟩,⟨⟨(R Z598 u108 108),Z4191,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R Z1232 u120 120),(R Z4976 u120 120),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1981 7),Z5598,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2866 127),Z6920,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3339,Z7300,(R u65 Z32 65)⟩,⟨Z785,(R Z4474 u100 100),Z785,Z785⟩,⟨Z1484,(R Z5254 u100 100),Z1484,Z1484⟩,⟨(R u44 Z2246 44),Z5745,(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨(R Z298 u69 69),Z3570,Z7671,(R Z298 u69 69)⟩,⟨(R u84 Z944 84),Z4743,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1652,Z5371,Z1652,Z1652⟩,⟨(R u127 Z2443 127),Z6725,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z462,Z3835,Z462,Z462⟩,⟨Z1105,Z4857,Z1105,Z1105⟩,⟨Z1837,Z5501,Z1837,Z1837⟩,⟨Z2658,Z6836,Z2658,Z2658⟩⟩,⟨⟨(R Z646 u69 69),Z4238,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1288,Z5002,Z1288,Z1288⟩,⟨(R u71 Z2019 71),Z5621,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R Z6982 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3390,Z7341,(R u65 Z64 65)⟩,⟨Z805,Z4554,Z805,Z805⟩,⟨(R u126 Z1544 126),Z5275,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u44 Z2262 44),(R Z5780 u120 120),(R u44 Z2262 44),(R u44 Z2262 44)⟩⟩,⟨⟨(R u71 Z322 71),Z3616,(R Z7754 u28 28),(R u71 Z322 71)⟩,⟨(R u84 Z1006 84),(R Z4787 u100 100),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u65 Z1700 65),Z5398,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2500,(R Z6748 u75 75),Z2500,Z2500⟩⟩,⟨⟨Z487,Z3955,Z487,Z487⟩,⟨(R u7 Z1137 7),Z4881,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1914,Z5533,Z1914,Z1914⟩,⟨(R u114 (R u84 Z2707 84) 114),Z6863,(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨Z681,Z4295,Z681,Z681⟩,⟨(R Z1340 u122 122),(R Z5026 u120 120),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z5655 u100 100),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R u121 Z3047 121),(R (R Z7043 u28 28) u75 75),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3454,Z7427,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z853 65),Z4602,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1584,Z5308,Z1584,Z1584⟩,⟨(R Z2344 u125 125),(R Z5811 u120 120),(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z3696,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1023,Z4811,Z1023,Z1023⟩,⟨(R Z1760 u100 100),(R Z5443 u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2547 121),Z6772,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4039 u120 120),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u71 Z1174 71),Z4935,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1951,Z5567,Z1951,Z1951⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6890,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z702,Z4350,Z702,Z702⟩,⟨(R Z1391 u75 75),Z5198,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u121 Z2123 121),(R (R Z5677 u100 100) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3203 126),(R Z7130 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 (R u126 Z3294 126) 127),(R Z7232 u75 75),(R u1 Z15 1)⟩,⟨(R Z754 u75 75),Z4430,(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1439,Z5233,Z1439,Z1439⟩,⟨Z2207,(R Z5722 u120 120),Z2207,Z2207⟩⟩,⟨⟨Z272,Z3521,Z7572,Z272⟩,⟨Z907,Z4695,Z907,Z907⟩,⟨Z1635,(R Z5354 u100 100),Z1635,Z1635⟩,⟨(R Z2425 u63 63),(R Z5866 u120 120),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u65 Z422 65),Z3789,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1076,(R Z4840 u100 100),Z1076,Z1076⟩,⟨Z1825,Z5476,Z1825,Z1825⟩,⟨Z2640,(R Z6808 u28 28),Z2640,Z2640⟩⟩,⟨⟨Z620,Z4203,Z620,Z620⟩,⟨(R u57 Z1245 57),Z4982,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1990 7),Z5604,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2884,Z6926,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3353,Z7314,(R u1 Z36 1)⟩,⟨Z791,(R Z4494 u100 100),Z791,Z791⟩,⟨(R Z1495 u125 125),Z5259,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2250 44),Z5754,(R u44 Z2250 44),(R u44 Z2250 44)⟩⟩,⟨⟨(R u7 Z306 7),Z3579,Z7698,(R u7 Z306 7)⟩,⟨(R u84 Z950 84),(R Z4748 u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1656,Z5377,Z1656,Z1656⟩,⟨Z2454,Z6732,Z2454,Z2454⟩⟩,⟨⟨Z472,Z3859,Z472,Z472⟩,⟨Z1113,Z4863,Z1113,Z1113⟩,⟨Z1894,(R Z5509 u100 100),Z1894,Z1894⟩,⟨Z2662,(R Z6843 u28 28),Z2662,Z2662⟩⟩,⟨⟨(R Z651 u69 69),Z4246,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5008,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2024,(R Z5629 u120 120),Z2024,Z2024⟩,⟨(R u121 Z2962 121),(R Z6993 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3422,Z7347,(R u65 Z68 65)⟩,⟨Z809,Z4561,Z809,Z809⟩,⟨Z1553,Z5283,Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5786 u120 120),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z3635,Z7798,(R u71 Z330 71)⟩,⟨(R u84 Z1010 84),Z4791,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1706,Z5408,Z1706,Z1706⟩,⟨Z2504,(R (R Z6754 u28 28) u75 75),Z2504,Z2504⟩⟩,⟨⟨Z491,Z3985,Z491,Z491⟩,⟨(R u7 Z1145 7),Z4887,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z1922 u69 69),Z5540,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2735,Z6868,Z2735,Z2735⟩⟩,⟨⟨Z686,Z4306,Z686,Z686⟩,⟨Z1361,Z5034,Z1361,Z1361⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5661 u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7058 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨Z163,Z3470,(R Z7447 u28 28),Z163⟩,⟨Z864,(R Z4610 u120 120),Z864,Z864⟩,⟨(R u127 Z1589 127),Z5323,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2377 126),Z5819,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u71 Z362 71),Z3715,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1046,Z4817,Z1046,Z1046⟩,⟨Z1789,(R Z5447 u100 100),Z1789,Z1789⟩,⟨(R u114 Z2589 114),Z6779,(R u114 Z2589 114),(R u114 Z2589 114)⟩⟩,⟨⟨Z557,Z4063,Z557,Z557⟩,⟨Z1202,Z4945,Z1202,Z1202⟩,⟨Z1957,Z5579,Z1957,Z1957⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6894,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨(R u7 Z707 7),Z4363,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1422 84),Z5204,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2131,(R Z5689 u100 100),Z2131,Z2131⟩,⟨(R u127 Z3243 127),Z7155,(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3317,(R Z7265 u75 75),(R u65 Z19 65)⟩,⟨Z771,Z4443,Z771,Z771⟩,⟨Z1461,(R Z5244 u120 120),Z1461,Z1461⟩,⟨(R (R Z2237 u75 75) u108 108),Z5728,(R (R Z2237 u75 75) u108 108),(R (R Z2237 u75 75) u108 108)⟩⟩,⟨⟨Z290,Z3547,Z7613,Z290⟩,⟨Z917,(R Z4710 u120 120),Z917,Z917⟩,⟨Z1640,(R Z5359 u100 100),Z1640,Z1640⟩,⟨Z2429,Z6715,Z2429,Z2429⟩⟩,⟨⟨Z440,Z3803,Z440,Z440⟩,⟨Z1082,(R (R Z4846 u100 100) u120 120),Z1082,Z1082⟩,⟨(R u44 Z1829 44),Z5483,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2646,Z6816,Z2646,Z2646⟩⟩,⟨⟨Z629,Z4213,Z629,Z629⟩,⟨(R u121 Z1270 121),(R Z4988 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u7 Z1996 7),Z5609,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u54 Z2891 54),Z6939,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3372,Z7332,(R u1 Z40 1)⟩,⟨Z797,Z4515,Z797,Z797⟩,⟨(R Z1499 u125 125),(R Z5265 u120 120),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2254 44),Z5759,(R u44 Z2254 44),(R u44 Z2254 44)⟩⟩,⟨⟨(R u7 Z312 7),Z3595,(R Z7734 u28 28),(R u7 Z312 7)⟩,⟨(R u84 Z998 84),(R Z4772 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u1 Z1663 1),Z5383,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u44 Z2472 44),Z6737,(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨Z479,Z3864,Z479,Z479⟩,⟨(R Z1124 u118 118),Z4869,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1899,(R Z5522 u100 100),Z1899,Z1899⟩,⟨Z2666,Z6848,Z2666,Z2666⟩⟩,⟨⟨Z657,Z4262,Z657,Z657⟩,⟨Z1320,Z5013,Z1320,Z1320⟩,⟨Z2042,(R Z5635 u120 120),Z2042,Z2042⟩,⟨(R u57 Z3020 57),(R Z6999 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨Z87,Z3428,(R Z7357 u28 28),Z87⟩,⟨(R u1 Z817 1),Z4575,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1558,Z5290,Z1558,Z1558⟩,⟨(R Z2321 u61 61),Z5794,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z334,Z3647,Z7824,Z334⟩,⟨(R u84 Z1014 84),(R Z4796 u120 120),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1735 u50 50),(R Z5415 u120 120),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u57 Z2518 57),(R Z6759 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z514,Z4010,Z514,Z514⟩,⟨(R u71 Z1158 71),Z4899,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u54 Z1927 54),(R Z5548 u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨Z2761,Z6876,Z2761,Z2761⟩⟩,⟨⟨Z691,(R Z4322 u100 100),Z691,Z691⟩,⟨Z1369,Z5040,Z1369,Z1369⟩,⟨(R u57 Z2089 57),(R Z5667 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,Z7069,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3488,Z7463,(R u84 Z181 84)⟩,⟨(R (R Z888 u20 20) u50 50),Z4630,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u127 Z1594 127),(R Z5337 u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2386 126),(R Z5829 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z366 71),Z3737,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1053,Z4824,Z1053,Z1053⟩,⟨Z1805,(R Z5452 u100 100),Z1805,Z1805⟩,⟨(R (R (R u114 Z2607 114) u118 118) u122 122),Z6786,(R (R (R u114 Z2607 114) u118 118) u122 122),(R (R (R u114 Z2607 114) u118 118) u122 122)⟩⟩,⟨⟨Z583,Z4082,Z583,Z583⟩,⟨(R Z1208 u20 20),Z4950,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z1965,(R Z5587 u100 100),Z1965,Z1965⟩,⟨(R Z2847 u63 63),Z6899,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u7 Z716 7),Z4382,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1427,(R Z5210 u100 100),Z1427,Z1427⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5699 u100 100) u120 120),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u127 Z3247 127),(R (R Z7178 u28 28) u75 75),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3322,(R Z7276 u75 75),(R u65 Z25 65)⟩,⟨Z778,Z4462,Z778,Z778⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5249 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2241 u75 75),(R Z5735 u120 120),(R Z2241 u75 75),(R Z2241 u75 75)⟩⟩,⟨⟨(R Z294 u69 69),Z3563,(R Z7645 u28 28),(R Z294 u69 69)⟩,⟨(R Z940 u20 20),(R Z4723 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1644,Z5364,Z1644,Z1644⟩,⟨Z2434,Z6720,Z2434,Z2434⟩⟩,⟨⟨Z456,Z3824,Z456,Z456⟩,⟨(R u54 Z1092 54),Z4851,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u44 Z1833 44),Z5489,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2652,Z6830,Z2652,Z2652⟩⟩,⟨⟨Z637,Z4219,Z637,Z637⟩,⟨(R u121 Z1277 121),(R Z4995 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2012 71),(R Z5614 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),Z6964,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3384,Z7336,(R u1 Z44 1)⟩,⟨Z801,(R Z4542 u120 120),Z801,Z801⟩,⟨(R u126 Z1536 126),Z5270,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u44 Z2258 44),Z5769,(R u44 Z2258 44),(R u44 Z2258 44)⟩⟩,⟨⟨(R u7 Z317 7),Z3611,(R Z7743 u28 28),(R u7 Z317 7)⟩,⟨(R u84 Z1002 84),(R Z4781 u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1692 65),Z5390,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2488,Z6742,Z2488,Z2488⟩⟩,⟨⟨Z483,Z3881,Z483,Z483⟩,⟨(R Z1128 u118 118),Z4874,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1905,(R Z5528 u100 100),Z1905,Z1905⟩,⟨Z2683,Z6856,Z2683,Z2683⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4275,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1336 u122 122),(R Z5018 u120 120),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2053,Z5648,Z2053,Z2053⟩,⟨(R u57 Z3033 57),Z7016,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3445,Z7378,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z845 65),Z4583,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1579 u63 63),Z5303,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2334,Z5800,Z2334,Z2334⟩⟩,⟨⟨(R u7 Z338 7),Z3665,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1019 84),Z4802,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u114 Z1755 114),Z5429,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6767,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨Z519,Z4022,Z519,Z519⟩,⟨(R u71 Z1167 71),(R Z4925 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u54 Z1934 54),(R Z5556 u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6886,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z696,Z4334,Z696,Z696⟩,⟨Z1385,Z5052,Z1385,Z1385⟩,⟨(R u121 Z2115 121),(R Z5672 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3119 u122 122),Z7077,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3498,Z7494,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u114 Z897 114),(R Z4639 u120 120),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1600,Z5343,Z1600,Z1600⟩,⟨(R u126 Z2393 126),(R Z5835 u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z370 71),Z3754,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1062,Z4829,Z1062,Z1062⟩,⟨(R Z1816 u100 100),Z5465,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R (R (R u114 Z2612 114) u118 118) u122 122),Z6794,(R (R (R u114 Z2612 114) u118 118) u122 122),(R (R (R u114 Z2612 114) u118 118) u122 122)⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z4111 u120 120),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨(R u84 Z1219 84),Z4964,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z1974 u118 118),(R Z5591 u100 100),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u127 Z2862 127),(R Z6905 u75 75),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4391,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1431 84),Z5214,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5708,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3257 127),(R Z7185 u75 75),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39691 ok39691)
