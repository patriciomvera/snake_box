import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s28598 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 83569594793991) (lf 57349) (lf 57349)) (node (lf 11476983971) (lf 8265123213309972791320) (lf 11476983971) (lf 11476983971)) (node (lf 48933166964805) (lf 8043735284817523802176) (lf 48933166964805) (lf 48933166964805)) (node (lf 1958063) (lf 1071931485487562760) (lf 1958063) (lf 1958063))) (node (node (lf 9740205143286557491204) (lf 918834384642424843) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 103915460010125) (lf 8265060173910305767468) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040845519) (lf 1008918473562914892) (lf 16040845519) (lf 16040845519)) (node (lf 3227907) (lf 7305793441184017317910) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 116553870278663) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424759972) (lf 963869284357554228) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976533143) (lf 1103489669972656136) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178801) (lf 7674737338654227218470) (lf 3178801) (lf 3178801))) (node (node (lf 48930482233353) (lf 774702703623634968) (lf 48930482233353) (lf 48930482233353)) (node (lf 864796144030826654) (lf 100063612026934) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825364418639) (lf 828739306377019400) (lf 69825364418639) (lf 69825364418639)) (lf 3391835))) (node (node (node (lf 1204357) (lf 918828891312324652) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 8043591158634331406380) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175256455500754599946) (lf 105561170149440) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 7305766414088694906892) (lf 679987) (lf 679987))) (node (node (lf 81000834017446539126980612) (lf 105562444922938) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702699) (lf 981879284820557868) (lf 11879702699) (lf 11879702699)) (node (lf 14027432081) (lf 1008922871475208276) (lf 14027432081) (lf 14027432081)) (node (lf 3195149) (lf 999890383049900064) (lf 3195149) (lf 3195149))) (node (node (lf 46732801122323) (lf 1008918473160097799) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076653869361651925158) (lf 98964503199796) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 134702523662358) (lf 48934106505241) (lf 48934106505241)) (node (lf 3391803) (lf 882802289893998640) (lf 3391803) (lf 3391803))) (node (node (lf 10403094669) (lf 810731504266543128) (lf 10403094669) (lf 10403094669)) (node (lf 4765294659) (lf 6711476282) (lf 4765294659) (lf 4765294659)) (node (lf 53332690018337) (lf 7305586267904576503816) (lf 53332690018337) (lf 53332690018337)) (lf 3162479))) (node (node (node (lf 2483101701) (lf 98959939239947) (lf 2483101701) (lf 2483101701)) (node (lf 1515687) (lf 94562832302124) (lf 1515687) (lf 1515687)) (node (lf 114912724082885) (lf 981902372551442504) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523817079) (lf 855785094202769428) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433745) (lf 123154631229498) (lf 1433745) (lf 1433745)) (node (lf 11879702701) (lf 1008905279020417076) (lf 11879702701) (lf 11879702701)) (node (lf 14698602707) (lf 117655798054998) (lf 14698602707) (lf 14698602707)) (node (lf 3162391) (lf 999907975236206624) (lf 3162391) (lf 3162391))) (node (node (lf 7822230218758660702340) (lf 116557561659476) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 34638576050203) (lf 864791190858891318) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275530) (lf 1103490771497566246) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162439) (lf 107764488273988) (lf 3162439) (lf 3162439))) (node (node (lf 2080595991) (lf 83569595072536) (lf 2080595991) (lf 2080595991)) (node (lf 55530505183301) (lf 1008923970718318650) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859683) (lf 7674593206973476683784) (lf 1859683) (lf 1859683)) (lf 3539321))) (node (node (node (lf 13221798021) (lf 1008905281906409524) (lf 13221798021) (lf 13221798021)) (node (lf 11611234467) (lf 864785693166534700) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 8053899336) (lf 7449747535) (lf 7449747535)) (node (lf 2105565) (lf 82469277925398) (lf 2105565) (lf 2105565))) (node (node (lf 5435957261) (lf 918839886160166976) (lf 5435957261) (lf 5435957261)) (node (lf 3959873587) (lf 98962757976116) (lf 3959873587) (lf 3959873587)) (node (lf 1098999269653364932) (lf 123153356210272) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3326241) (lf 828755801064947750) (lf 3326241) (lf 3326241))) (node (node (lf 118209782210711) (lf 123154362990688) (lf 118209782210711) (lf 118209782210711)) (node (lf 35738356211759) (lf 918834387998048310) (lf 35738356211759) (lf 35738356211759)) (node (lf 1810651) (lf 134702925807678) (lf 1810651) (lf 1810651)) (node (lf 3244369) (lf 8191291221909447508030) (lf 3244369) (lf 3244369))) (node (node (lf 10625612834976808763408) (lf 83571340017688) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 47833655337027) (lf 954868679756546112) (lf 47833655337027) (lf 47833655337027)) (node (lf 13208400238163494748198) (lf 7674701293364533772296) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 123154362793995)))) (node (node (node (node (lf 548869) (lf 83571944390680) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 1008889887468552216) (lf 1351717) (lf 1351717)) (node (lf 48933166964745) (lf 954868682172563520) (lf 48933166964745) (lf 48933166964745)) (node (lf 17248936145) (lf 675616915825278988) (lf 17248936145) (lf 17248936145))) (node (node (lf 684626317392527492) (lf 963870384875814966) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 846773498580074636) (lf 8265096202707324796972) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 53331750395977) (lf 112158642569292) (lf 53331750395977) (lf 53331750395977)) (node (lf 3318163) (lf 8191246163922941165590) (lf 3318163) (lf 3318163))) (node (node (lf 5570224147) (lf 117653516124171) (lf 5570224147) (lf 5570224147)) (node (lf 1499191) (lf 981883681659109428) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 134699301928968) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3309873) (lf 936839987864404006) (lf 3309873) (lf 3309873))) (node (node (lf 84122707067016) (lf 774702705502683160) (lf 84122707067016) (lf 84122707067016)) (node (lf 175926223028272) (lf 918839882200645690) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025195735) (lf 5534689829625983565832) (lf 123710025195735) (lf 123710025195735)) (lf 3162463))) (node (node (node (lf 1204359) (lf 981879286095626284) (lf 1204359) (lf 1204359)) (node (lf 56628540203047) (lf 810742499382820908) (lf 56628540203047) (lf 56628540203047)) (node (lf 13893198019) (lf 105561572966464) (lf 13893198019) (lf 13893198019)) (node (lf 2007251) (lf 7305586274501646270484) (lf 2007251) (lf 2007251))) (node (node (lf 112711552868493) (lf 112155286781963) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819226795) (lf 1008900882584829996) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 116556286427220) (lf 5839167571) (lf 5839167571)) (node (lf 3326221) (lf 96762929217568) (lf 3326221) (lf 3326221))) (node (node (lf 10182981044251920580612) (lf 112157031759883) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 963870381587251254) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287332377) (lf 134702925594656) (lf 53332287332377) (lf 53332287332377)) (node (lf 3309887) (lf 909823887658270768) (lf 3309887) (lf 3309887))) (node (node (lf 12684796045) (lf 7527091320773662916632) (lf 12684796045) (lf 12684796045)) (node (lf 13624713411) (lf 963882476215304250) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457315872) (lf 693629115311538184) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3482023))) (node (node (node (lf 4630618117) (lf 98965106786356) (lf 4630618117) (lf 4630618117)) (node (lf 12416491657) (lf 981879282807029804) (lf 12416491657) (lf 12416491657)) (node (lf 112713566560397) (lf 117655797940296) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 7453367392674450538516) (lf 8523800679) (lf 8523800679))) (node (node (lf 1695883) (lf 6845579275) (lf 1695883) (lf 1695883)) (node (lf 11879686289) (lf 7527136372163099492404) (lf 11879686289) (lf 11879686289)) (node (lf 14698569875) (lf 1008926170010091610) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 7305658340891777351716) (lf 3293463) (lf 3293463))) (node (node (lf 30238650343447) (lf 117656804704342) (lf 30238650343447) (lf 30238650343447)) (node (lf 1414162721943142426) (lf 963870381587365942) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610379350219) (lf 1103489672657010736) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293511) (lf 999907981276201030) (lf 3293511) (lf 3293511))) (node (node (lf 6375596055) (lf 7822284261949826400280) (lf 6375596055) (lf 6375596055)) (node (lf 97926090784102505085681668) (lf 119853479051322) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1859779) (lf 7305703361494888349704) (lf 1859779) (lf 1859779)) (lf 3359103))) (node (node (node (lf 319495) (lf 98962892029963) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 918828887084433452) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 954875277900152908) (lf 6375989319) (lf 6375989319)) (node (lf 1810621) (lf 8191102048734865047574) (lf 1810621) (lf 1810621))) (node (node (lf 3288604689) (lf 954868683447631936) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 7896125296833490157620) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653250196) (lf 8456552548) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3162407) (lf 855785095410728998) (lf 3162407) (lf 3162407))) (node (node (lf 7896026205551489900678) (lf 8053882887) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 69823350956063) (lf 954863185017077814) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832804045) (lf 134703328460868) (lf 14832804045) (lf 14832804045)) (node (lf 3375445) (lf 8191246189211708604484) (lf 3375445) (lf 3375445))) (node (node (lf 10625756967207516176400) (lf 918817895323631640) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 56630687899719) (lf 105559827742784) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973761194) (lf 7674728314962298044424) (lf 15973761194) (lf 15973761194)) (lf 810731504870522904)))) (node (node (node (node (lf 286731) (lf 819749699509993516) (lf 286731) (lf 286731)) (node (lf 10773132750418740527108) (lf 83570937610264) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 48933703852041) (lf 963875881427320896) (lf 48933703852041) (lf 48933703852041)) (node (lf 1712305) (lf 828753600296828940) (lf 1712305) (lf 1712305))) (node (node (lf 614411) (lf 100064887078966) (lf 614411) (lf 614411)) (node (lf 4228259887) (lf 8043744281021662281772) (lf 4228259887) (lf 4228259887)) (node (lf 12396576851988690042896) (lf 8043744303011894837332) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3383707) (lf 828753601236353050) (lf 3383707) (lf 3383707))) (node (node (lf 14161191059) (lf 9060515912) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 1008905279423381556) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287348821) (lf 1103492968776024076) (lf 53332287348821) (lf 53332287348821)) (node (lf 3506485) (lf 855785095679164458) (lf 3506485) (lf 3506485))) (node (node (lf 101165338624136) (lf 7084360455804573614104) (lf 101165338624136) (lf 101165338624136)) (node (lf 106115691421881) (lf 105559827677242) (lf 106115691421881) (lf 106115691421881)) (node (lf 1008928926708973774) (lf 7305577260705321746440) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3408225))) (node (node (node (lf 1335435) (lf 94564845453323) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 7527091331768779194412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1679437) (lf 112158239719496) (lf 1679437) (lf 1679437)) (node (lf 2023603) (lf 891794094777696276) (lf 2023603) (lf 2023603))) (node (node (lf 7527046280383705464964) (lf 117656804573242) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 94566053888044) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 116556689244244) (lf 6107619411) (lf 6107619411)) (node (lf 3260687) (lf 12348751904) (lf 3260687) (lf 3260687))) (node (node (lf 14295408787) (lf 112158642372615) (lf 14295408787) (lf 14295408787)) (node (lf 12953526455) (lf 100063611666486) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769417) (lf 134702523777060) (lf 66526963769417) (lf 66526963769417)) (node (lf 3440961) (lf 882809992917844030) (lf 3440961) (lf 3440961))) (node (node (lf 120958896783508) (lf 819738703118647320) (lf 120958896783508) (lf 120958896783508)) (node (lf 14161600707) (lf 112157031759930) (lf 14161600707) (lf 14161600707)) (node (lf 123710025212113) (lf 936823494652723208) (lf 123710025212113) (lf 123710025212113)) (lf 3506547))) (node (node (node (lf 10000343173) (lf 954862082686615563) (lf 10000343173) (lf 10000343173)) (node (lf 1450121) (lf 94566053527596) (lf 1450121) (lf 1450121)) (node (lf 990906280989769924) (lf 119854821228616) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7986798647) (lf 891794095985967124) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433759) (lf 8456192007) (lf 1433759) (lf 1433759)) (node (lf 11879686289) (lf 8265006135112823734324) (lf 11879686289) (lf 11879686289)) (node (lf 46734814781461) (lf 119854821310554) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244315) (lf 7305703376888051138596) (lf 3244315) (lf 3244315))) (node (node (lf 84023517438318590189256710) (lf 119853613269003) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685058221) (lf 100063611781174) (lf 12685058221) (lf 12685058221)) (node (lf 120410684874907) (lf 1103503966308384816) (lf 120410684874907) (lf 120410684874907)) (node (lf 3457353) (lf 122058139484248) (lf 3457353) (lf 3457353))) (node (node (lf 14966579355) (lf 864774699795087384) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 123153356161082) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603336999258325028) (lf 882806691161735176) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3506559))) (node (node (node (lf 1368199) (lf 98965107228724) (lf 1368199) (lf 1368199)) (node (lf 3020251173) (lf 1008900880974020652) (lf 3020251173) (lf 3020251173)) (node (lf 14027448519) (lf 8265105227498765598796) (lf 14027448519) (lf 14027448519)) (node (lf 1720444884563509310) (lf 855785094336987158) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879456909) (lf 105559827677191) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 918833288083767348) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 1103463281693196296) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 936849888703545382) (lf 3309863) (lf 3309863))) (node (node (lf 13745439023113) (lf 9060679782) (lf 13745439023113) (lf 13745439023113)) (node (lf 69823216672815) (lf 963870384271835190) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690034775) (lf 134703462678598) (lf 53332690034775) (lf 53332690034775)) (node (lf 3539285) (lf 936857580050448454) (lf 3539285) (lf 3539285))) (node (node (lf 6644080675) (lf 954846690732048408) (lf 6644080675) (lf 6644080675)) (node (lf 98531217821735768226848774) (lf 7896125303430559924288) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 827437) (lf 7453376393276635529224) (lf 827437) (lf 827437)) (lf 83571943882776)))) (node (node (node (node (lf 548899) (lf 864785695783780396) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 7084360466799689891884) (lf 99517413499043) (lf 99517413499043)) (node (lf 1663051) (lf 981890279936835648) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 792710506137124876) (lf 974931) (lf 974931))) (node (node (lf 1663115) (lf 100064887242806) (lf 1663115) (lf 1663115)) (node (lf 7449468971) (lf 963864886311043116) (lf 7449468971) (lf 7449468971)) (node (lf 14027448525) (lf 963886876946251860) (lf 14027448525) (lf 14027448525)) (node (lf 3260681) (lf 101166210138144) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 9329115208) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 98964100382772) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332287348809) (lf 134702523645972) (lf 53332287348809) (lf 53332287348809)) (node (lf 3424567) (lf 882806693846089776) (lf 3424567) (lf 3424567))) (node (node (lf 14698143899) (lf 8043591147639215128600) (lf 14698143899) (lf 14698143899)) (node (lf 1153027620231151792) (lf 116553870278714) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1008928926440472734) (lf 6051207670890045292552) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391845))) (node (node (node (lf 1597603) (lf 94566456066055) (lf 1597603) (lf 1597603)) (node (lf 12416508069) (lf 819749696892747820) (lf 12416508069) (lf 12416508069)) (node (lf 42336231399437) (lf 1008922871206674504) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108019663920054450) (lf 7010510426915794632724) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81605370723245044590002182) (lf 119856096297018) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1369121227842879504) (lf 819754094939258932) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14430150867) (lf 981902374967394390) (lf 14430150867) (lf 14430150867)) (node (lf 3195157) (lf 107758045659168) (lf 3195157) (lf 3195157))) (node (node (lf 117110136316053) (lf 1008922871206674443) (lf 117110136316053) (lf 117110136316053)) (node (lf 12416622745) (lf 7822284278442500816950) (lf 12416622745) (lf 12416622745)) (node (lf 103971162662587912732344344) (lf 1103503965503078436) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3195205) (lf 104465953390654) (lf 3195205) (lf 3195205))) (node (node (lf 2214846491) (lf 918817891968040984) (lf 2214846491) (lf 2214846491)) (node (lf 1613893) (lf 1008922871206674490) (lf 1613893) (lf 1613893)) (node (lf 140752589668572) (lf 738665111585325064) (lf 140752589668572) (lf 140752589668572)) (lf 3424633))) (node (node (node (lf 11074117765) (lf 981883684142137396) (lf 11074117765) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 7822284272944942678060) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695823) (lf 123153356161096) (lf 1695823) (lf 1695823)) (node (lf 25233924214) (lf 7305604289999667413014) (lf 25233924214) (lf 25233924214))) (node (node (lf 1187857) (lf 105557948628999) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 954862082686779444) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 119855224127578) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178785) (lf 7674737337554715590692) (lf 3178785) (lf 3178785))) (node (node (lf 100615985504407) (lf 123154362826848) (lf 100615985504407) (lf 100615985504407)) (node (lf 35738356244535) (lf 8043699250522946633782) (lf 35738356244535) (lf 35738356244535)) (node (lf 990912328639266970) (lf 134704134553680) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293515) (lf 7674737351848366751806) (lf 3293515) (lf 3293515))) (node (node (lf 53330676293663) (lf 1008889885857742872) (lf 53330676293663) (lf 53330676293663)) (node (lf 116561454579844) (lf 8053899322) (lf 116561454579844) (lf 116561454579844)) (node (lf 65428391780423) (lf 101164197281800) (lf 65428391780423) (lf 65428391780423)) (lf 9060171787))) (node (node (node (lf 40133852274697) (lf 864791193073483830) (lf 40133852274697) (lf 40133852274697)) (node (lf 97318390292621) (lf 94566456295468) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 981896875664425036) (lf 14966972619) (lf 14966972619)) (node (lf 3162371) (lf 999900282413105174) (lf 3162371) (lf 3162371))) (node (node (lf 14027202705) (lf 105562445381696) (lf 14027202705) (lf 14027202705)) (node (lf 1387137825643986964) (lf 954862085102796852) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151126) (lf 1103473177297993736) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244331) (lf 8191210143922015158310) (lf 3244331) (lf 3244331))) (node (node (lf 48929945346057) (lf 9060728952) (lf 48929945346057) (lf 48929945346057)) (node (lf 864796144030826654) (lf 1008906380142968886) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 69825498701911) (lf 134705073340504) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227993) (lf 999910174259609674) (lf 3227993) (lf 3227993))) (node (node (lf 3422904355) (lf 8265105198911463276568) (lf 3422904355) (lf 3422904355)) (node (lf 117661100425350) (lf 918839883945574464) (lf 117661100425350) (lf 117661100425350)) (node (lf 69826438291503) (lf 909801897425715208) (lf 69826438291503) (lf 69826438291503)) (lf 954846692946640920))))) (node (node (node (node (node (lf 90117) (lf 83571944226840) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 981868288362102808) (lf 12013887651) (lf 12013887651)) (node (lf 40136939708425) (lf 8265096213702441074752) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105583) (lf 8781650052977196253192) (lf 2105583) (lf 2105583))) (node (node (lf 9740205143287027277830) (lf 918834388870463542) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 846773498580123812) (lf 918828890037256236) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1712209) (lf 1008918474770874444) (lf 1712209) (lf 1712209)) (node (lf 3252619) (lf 882787996242837526) (lf 3252619) (lf 3252619))) (node (node (lf 5570207763) (lf 116557292929096) (lf 5570207763) (lf 5570207763)) (node (lf 9002857885867424759956) (lf 963869284760207412) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 135804653068439) (lf 1103490769484300296) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211569) (lf 891803991590617126) (lf 3211569) (lf 3211569))) (node (node (lf 84122774184073) (lf 7527046284777389129752) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015575691422) (lf 100064014680118) (lf 105015575691422) (lf 105015575691422)) (node (lf 69825364418591) (lf 7231754255613330292744) (lf 69825364418591) (lf 69825364418591)) (lf 3440987))) (node (node (node (lf 1335429) (lf 954857688331354156) (lf 1335429) (lf 1335429)) (node (lf 810742502000967812) (lf 8264952087519248678956) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893214411) (lf 105561572802624) (lf 13893214411) (lf 13893214411)) (node (lf 1666396739890462770) (lf 882782498684698636) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 9887797121270329483274) (lf 9060286522) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 12819243183) (lf 981879285223211052) (lf 12819243183) (lf 12819243183)) (node (lf 15101206673) (lf 1008922871609426004) (lf 15101206673) (lf 15101206673)) (node (lf 3244301) (lf 93464394285088) (lf 3244301) (lf 3244301))) (node (node (lf 46732801155093) (lf 1008918473160097803) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925142) (lf 100060390441014) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882073) (lf 1103489670912180246) (lf 66526426882073) (lf 66526426882073)) (node (lf 3440955) (lf 7453376415266868084784) (lf 3440955) (lf 3440955))) (node (node (lf 12684845205) (lf 819738698957897752) (lf 12684845205) (lf 12684845205)) (node (lf 5033730115) (lf 8053653562) (lf 5033730115) (lf 5033730115)) (node (lf 53332689952801) (lf 7674521149379438624776) (lf 53332689952801) (lf 53332689952801)) (lf 3285391))) (node (node (node (lf 4630585349) (lf 98965375107124) (lf 4630585349) (lf 4630585349)) (node (lf 1368201) (lf 918828887084318764) (lf 1368201) (lf 1368201)) (node (lf 121510062301387) (lf 1008923970718318664) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147495) (lf 101165002588180) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 6711361543) (lf 1695889) (lf 1695889)) (node (lf 1450159) (lf 98962757861428) (lf 1450159) (lf 1450159)) (node (lf 14430134467) (lf 117656200708182) (lf 14430134467) (lf 14430134467)) (node (lf 3211543) (lf 114355115524128) (lf 3211543) (lf 3211543))) (node (node (lf 1237015) (lf 116557293273172) (lf 1237015) (lf 1237015)) (node (lf 1414164371814629418) (lf 864791192066850870) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224275482) (lf 134701315194918) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211591) (lf 1071964475802632260) (lf 3211591) (lf 3211591))) (node (node (lf 4228112411) (lf 83570937249816) (lf 4228112411) (lf 4228112411)) (node (lf 55531042054213) (lf 117654455763002) (lf 55531042054213) (lf 55531042054213)) (node (lf 6913040483) (lf 747672310840082440) (lf 6913040483) (lf 6913040483)) (lf 3187075))) (node (node (node (lf 1105927) (lf 98962757812231) (lf 1105927) (lf 1105927)) (node (lf 11745452195) (lf 864785693300752428) (lf 11745452195) (lf 11745452195)) (node (lf 5302214727) (lf 8456552520) (lf 5302214727) (lf 5302214727)) (node (lf 2105533) (lf 738672808166719510) (lf 2105533) (lf 2105533))) (node (node (lf 2214731785) (lf 918839886428602432) (lf 2214731785) (lf 2214731785)) (node (lf 3959840803) (lf 98964100153396) (lf 3959840803) (lf 3959840803)) (node (lf 1098999269653364884) (lf 123153758863456) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3195173) (lf 828759099599880230) (lf 3195173) (lf 3195173))) (node (node (lf 6715326495144419672198) (lf 123153356161035) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738356211743) (lf 8265096208204882935862) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101305045) (lf 1103490773510832196) (lf 15101305045) (lf 15101305045)) (node (lf 3260753) (lf 999903577189843006) (lf 3260753) (lf 3260753))) (node (node (lf 10625756950164884619280) (lf 7822338305145354944536) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 56629748359235) (lf 963875879145504832) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040878283) (lf 855758701897170952) (lf 16040878283) (lf 16040878283)) (lf 9060679691)))) (node (node (node (node (lf 155655) (lf 83571944439832) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 1008889887871205400) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852101) (lf 954868682575216704) (lf 48933703852101) (lf 48933703852101)) (node (lf 17248936113) (lf 891789696731185164) (lf 17248936113) (lf 17248936113))) (node (node (lf 106507) (lf 1008906378532012039) (lf 106507) (lf 106507)) (node (lf 1433647) (lf 954857685714108460) (lf 1433647) (lf 1433647)) (node (lf 53331750395921) (lf 112158239932492) (lf 53331750395921) (lf 53331750395921)) (node (lf 3449251) (lf 936831191771381782) (lf 3449251) (lf 3449251))) (node (node (lf 10134659219) (lf 119855827861576) (lf 10134659219) (lf 10134659219)) (node (lf 30239992635415) (lf 981883682867068980) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108003719927611542) (lf 1103503963624030216) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3375413) (lf 999890383050309670) (lf 3375413) (lf 3375413))) (node (node (lf 101165338640532) (lf 774702706844860440) (lf 101165338640532) (lf 101165338640532)) (node (lf 175926223028256) (lf 954868679756480570) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025162911) (lf 666607513789169672) (lf 123710025162911) (lf 123710025162911)) (lf 3211615))) (node (node (node (lf 1335431) (lf 1008900883591462956) (lf 1335431) (lf 1335431)) (node (lf 10846928735012479320070) (lf 819749694074175532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14698537163) (lf 954875276826345544) (lf 14698537163) (lf 14698537163)) (node (lf 2007219) (lf 675621313871790100) (lf 2007219) (lf 2007219))) (node (node (lf 11610988677) (lf 112159514787898) (lf 11610988677) (lf 11610988677)) (node (lf 16040452267) (lf 1008900882987483180) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 116556689080404) (lf 6107603027) (lf 6107603027)) (node (lf 3162383) (lf 104465953177632) (lf 3162383) (lf 3162383))) (node (node (lf 10268876947) (lf 112158239719431) (lf 10268876947) (lf 10268876947)) (node (lf 106115288719541) (lf 1008906378532044854) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526426865737) (lf 134703328296992) (lf 66526426865737) (lf 66526426865737)) (node (lf 3350935) (lf 936845485422542896) (lf 3350935) (lf 3350935))) (node (node (lf 14832279693) (lf 7822239225953552613400) (lf 14832279693) (lf 14832279693)) (node (lf 14161584323) (lf 981896874993221690) (lf 14161584323) (lf 14161584323)) (node (lf 1585320401457250336) (lf 101164196823048) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359091))) (node (node (node (lf 2483200005) (lf 918833285130780683) (lf 2483200005) (lf 2483200005)) (node (lf 1515685) (lf 1008900880973905964) (lf 1515685) (lf 1515685)) (node (lf 121510062301381) (lf 117656200593480) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800663) (lf 882786896731209748) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302663) (lf 9060679738) (lf 1302663) (lf 1302663)) (node (lf 1450157) (lf 7822284277342989189172) (lf 1450157) (lf 1450157)) (node (lf 8043744303020015894674) (lf 1008926170144309338) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326231) (lf 747687704002871332) (lf 3326231) (lf 3326231))) (node (node (lf 47832447000599) (lf 117654589980683) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559221) (lf 981884780365283382) (lf 12953559221) (lf 12953559221)) (node (lf 122610245066955) (lf 1103490772168654896) (lf 122610245066955) (lf 122610245066955)) (node (lf 3342663) (lf 1071965575314260038) (lf 3342663) (lf 3342663))) (node (node (lf 6375858207) (lf 8265006119719660945432) (lf 6375858207) (lf 6375858207)) (node (lf 97926681079912863791333380) (lf 119854821228602) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1859747) (lf 7674638242969750470664) (lf 1859747) (lf 1859747)) (lf 3383707))) (node (node (node (lf 581639) (lf 98965107179572) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 954857684640268332) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 954875279242330188) (lf 7449731143) (lf 7449731143)) (node (lf 140753864720572) (lf 765694405930991638) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 5436088337) (lf 963875882433953856) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 8043699249423435006004) (lf 12148170899) (lf 12148170899)) (node (lf 1761367) (lf 8456700004) (lf 1761367) (lf 1761367)) (node (lf 3211559) (lf 882806693175001126) (lf 3211559) (lf 3211559))) (node (node (lf 7896026205551422750854) (lf 9060679780) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 69823216705591) (lf 8265105215404137693238) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810645) (lf 1103503967650562116) (lf 1810645) (lf 1810645)) (node (lf 3391829) (lf 936856480538820676) (lf 3391829) (lf 3391829))) (node (node (lf 1335331) (lf 7896161310237346398232) (lf 1335331) (lf 1335331)) (node (lf 56630687883331) (lf 105561169920064) (lf 56630687883331) (lf 56630687883331)) (node (lf 15973564586) (lf 882780299661443080) (lf 15973564586) (lf 15973564586)) (lf 810731505138958360)))) (node (node (node (node (lf 548875) (lf 94561892663307) (lf 548875) (lf 548875)) (node (lf 10773348923200854310916) (lf 83571340263448) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12101460473106039095364) (lf 963875881829974080) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 17248690353) (lf 7305658327697637818380) (lf 17248690353) (lf 17248690353))) (node (node (lf 1155211) (lf 100064618659894) (lf 1155211) (lf 1155211)) (node (lf 7449485359) (lf 8265105209906579554348) (lf 7449485359) (lf 7449485359)) (node (lf 12396644407632502292496) (lf 8265105231896812109908) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 3178761) (lf 101165405241370) (lf 3178761) (lf 3178761))) (node (node (lf 10403111059) (lf 9060532296) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503578646) (lf 1008905280631341108) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 48934106603593) (lf 134699570364428) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522869) (lf 101166478983210) (lf 3522869) (lf 3522869))) (node (node (lf 1269787) (lf 810731500642664472) (lf 1269787) (lf 1269787)) (node (lf 869299194305118384) (lf 105559961894970) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 8265145767599913156766) (lf 7674512142180183867400) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440993))) (node (node (node (lf 1597579) (lf 94567060668460) (lf 1597579) (lf 1597579)) (node (lf 12282290339) (lf 7822239236948668891180) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921925) (lf 112158642372680) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859795) (lf 81369766297620) (lf 1859795) (lf 1859795))) (node (node (lf 385041) (lf 117653516009483) (lf 385041) (lf 385041)) (node (lf 35737416622125) (lf 94566456541228) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839151171) (lf 981902373222563926) (lf 5839151171) (lf 5839151171)) (node (lf 3293455) (lf 122058139484192) (lf 3293455) (lf 3293455))) (node (node (lf 12147957909) (lf 963886877550231636) (lf 12147957909) (lf 12147957909)) (node (lf 106115288719513) (lf 100064014319670) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332287234073) (lf 1103489671851704356) (lf 53332287234073) (lf 53332287234073)) (node (lf 3506497) (lf 891817192172601406) (lf 3506497) (lf 3506497))) (node (node (lf 120958896783500) (lf 819738703521300504) (lf 120958896783500) (lf 120958896783500)) (node (lf 15235342531) (lf 112158239719482) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490641) (lf 74772696530952) (lf 141302345490641) (lf 141302345490641)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 954862086377865268) (lf 11074084997) (lf 11074084997)) (node (lf 1515657) (lf 94566456180780) (lf 1515657) (lf 1515657)) (node (lf 990906280989769868) (lf 119855223881800) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577650871) (lf 8191246162823429537812) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695903) (lf 9060728890) (lf 1695903) (lf 1695903)) (node (lf 1581233) (lf 864790091213045812) (lf 1581233) (lf 1581233)) (node (lf 48933972254741) (lf 119855223963738) (lf 48933972254741) (lf 48933972254741)) (node (lf 3277083) (lf 792723700276658212) (lf 3277083) (lf 3277083))) (node (node (lf 84023517546408279848181766) (lf 119856096542810) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1548469) (lf 100064014434358) (lf 1548469) (lf 1548469)) (node (lf 999920078253867210) (lf 134702926594110) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3490121) (lf 130854232637528) (lf 3490121) (lf 3490121))) (node (node (lf 12819095703) (lf 954846689523990552) (lf 12819095703) (lf 12819095703)) (node (lf 116561924366530) (lf 123153758814266) (lf 116561924366530) (lf 116561924366530)) (node (lf 61029808365639) (lf 891813890416492552) (lf 61029808365639) (lf 61029808365639)) (lf 3539327))) (node (node (node (lf 1630343) (lf 98964502642699) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 94564711465004) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 963882478497087564) (lf 14966989007) (lf 14966989007)) (node (lf 2105569) (lf 891813891356016662) (lf 2105569) (lf 2105569))) (node (node (lf 14026940557) (lf 105562176798784) (lf 14026940557) (lf 14026940557)) (node (lf 29140480991253) (lf 918833288486420532) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 1103464381204840456) (lf 47834326425623) (lf 47834326425623)) (node (lf 3326247) (lf 101166210547750) (lf 3326247) (lf 3326247))) (node (node (lf 48929945346069) (lf 8053899275) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823216672799) (lf 981884782378696758) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690034767) (lf 1103503967784779846) (lf 53332690034767) (lf 53332690034767)) (node (lf 3359063) (lf 8191291226307494019142) (lf 3359063) (lf 3359063))) (node (node (lf 2886000675) (lf 954846691940007960) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 8043699256020504772672) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 630829) (lf 7674737322161552801800) (lf 630829) (lf 630829)) (lf 83572212318232)))) (node (node (node (node (lf 77978150488493595035746308) (lf 94562832187399) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 810742495758942252) (lf 12148121765) (lf 12148121765)) (node (lf 50033081294923) (lf 981890280339488832) (lf 50033081294923) (lf 50033081294923)) (node (lf 974899) (lf 855785093665898508) (lf 974899) (lf 974899))) (node (node (lf 1155085) (lf 100064618856502) (lf 1155085) (lf 1155085)) (node (lf 4228243495) (lf 963864886713696300) (lf 4228243495) (lf 4228243495)) (node (lf 15101206735) (lf 8265123246295321624660) (lf 15101206735) (lf 15101206735)) (node (lf 3293449) (lf 891803990382395424) (lf 3293449) (lf 3293449))) (node (node (lf 7748434236364146507923) (lf 9060728904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 98964503035956) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 1103489670777962516) (lf 66526963769431) (lf 66526963769431)) (node (lf 3473719) (lf 101166881636400) (lf 3473719) (lf 3473719))) (node (node (lf 14698111123) (lf 8264952076524132401176) (lf 14698111123) (lf 14698111123)) (node (lf 1153027620231119024) (lf 117653516124218) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1004422578034032798) (lf 6493929528659879837704) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3359079))) (node (node (node (lf 7158066364012550996100) (lf 94567329153068) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532105) (lf 819749698234925100) (lf 11208532105) (lf 11208532105)) (node (lf 5167996941) (lf 116554944118856) (lf 5167996941) (lf 5167996941)) (node (lf 2007253) (lf 7231871355800711905300) (lf 2007253) (lf 2007253))) (node (node (lf 1187979) (lf 123151745236999) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 98960878813236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 1008923970986836054) (lf 14698586323) (lf 14698586323)) (node (lf 3227925) (lf 909835981346619424) (lf 3227925) (lf 3227925))) (node (node (lf 12147925125) (lf 116554944118791) (lf 12147925125) (lf 12147925125)) (node (lf 12953526425) (lf 7896071254737473241142) (lf 12953526425) (lf 12953526425)) (node (lf 1794139) (lf 134702523793446) (lf 1794139) (lf 1794139)) (node (lf 3227973) (lf 999903583229689918) (lf 3227973) (lf 3227973))) (node (node (lf 2214846487) (lf 954846689523875864) (lf 2214846487) (lf 2214846487)) (node (lf 46734143692867) (lf 116554944118842) (lf 46734143692867) (lf 46734143692867)) (node (lf 1153045214564942032) (lf 828753600028393480) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 1008905279020367879) (lf 13221601413) (lf 13221601413)) (node (lf 10994466657705893576714) (lf 7896071249239915102252) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465227) (lf 123153758814280) (lf 5436465227) (lf 5436465227)) (node (lf 206716307161176) (lf 693636811892932630) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1140957193) (lf 105562176553024) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 963869282075738164) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522401300) (lf 123152148234336) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211553) (lf 891802892078989348) (lf 3211553) (lf 3211553))) (node (node (lf 118208171548823) (lf 123154362843232) (lf 118208171548823) (lf 118208171548823)) (node (lf 35738356244527) (lf 8265060179407863906358) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101305051) (lf 16443179096) (lf 15101305051) (lf 15101305051)) (node (lf 3342667) (lf 891817185730150462) (lf 3342667) (lf 3342667))) (node (node (lf 53328528744465) (lf 83569595187224) (lf 53328528744465) (lf 53328528744465)) (node (lf 954875284410613892) (lf 8456552506) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808136231) (lf 999900281473581064) (lf 61029808136231) (lf 61029808136231)) (lf 105562176487435))) (node (node (node (lf 9739988966106397196292) (lf 100064618414134) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 7822338316140471222316) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714443) (lf 981896877006602316) (lf 16040714443) (lf 16040714443)) (node (lf 3187075) (lf 7305766419586253045782) (lf 3187075) (lf 3187075))) (node (node (lf 936845489248239752) (lf 105562176995392) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 169328347742228) (lf 8043744285419708792884) (lf 169328347742228) (lf 169328347742228)) (node (lf 122609976631495) (lf 1103478674856214536) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260715) (lf 7305793449980110340134) (lf 3260715) (lf 3260715))) (node (node (lf 18143619751945) (lf 6641602569237720039448) (lf 18143619751945) (lf 18143619751945)) (node (lf 105565935550638) (lf 1008906380545622070) (lf 105565935550638) (lf 105565935550638)) (node (lf 69825498701903) (lf 134706147213400) (lf 69825498701903) (lf 69825498701903)) (node (lf 3277145) (lf 1071967769371279434) (lf 3277145) (lf 3277145))) (node (node (lf 11476967587) (lf 963853889852588056) (lf 11476967587) (lf 11476967587)) (node (lf 117661570228358) (lf 918839885153534016) (lf 117661570228358) (lf 117661570228358)) (node (lf 1648378493358686254) (lf 936823495189987336) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 963853892201398296))))) (node (node (node (node (node (lf 155653) (lf 83571944243224) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 981868290106933272) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852103) (lf 954868680830386240) (lf 48933703852103) (lf 48933703852103)) (node (lf 1958097) (lf 7231790286609372577804) (lf 1958097) (lf 1958097))) (node (node (lf 10268778629) (lf 954863185621057590) (lf 10268778629) (lf 10268778629)) (node (lf 846773498580123788) (lf 918828890439909420) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750412365) (lf 1008918475173527628) (lf 53331750412365) (lf 53331750412365)) (node (lf 3260675) (lf 7674737329858134196246) (lf 3260675) (lf 3260675))) (node (node (lf 1812127763) (lf 117653516124167) (lf 1812127763) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 8265123228703135580212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951430) (lf 1103492968507588616) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3244337) (lf 8781541983078813581350) (lf 3244337) (lf 3244337))) (node (node (lf 101715094462613) (lf 7822194189957278826520) (lf 101715094462613) (lf 101715094462613)) (node (lf 1581121) (lf 100064014827574) (lf 1581121) (lf 1581121)) (node (lf 105784551419033653416149022) (lf 7305541231908302716936) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3490139))) (node (node (node (lf 1597573) (lf 963864887317676076) (lf 1597573) (lf 1597573)) (node (lf 30239724199971) (lf 810742497637990444) (lf 30239724199971) (lf 30239724199971)) (node (lf 13758980291) (lf 105561170165824) (lf 13758980291) (lf 13758980291)) (node (lf 2023669) (lf 999876089399148556) (lf 2023669) (lf 2023669))) (node (node (lf 11611021453) (lf 4832313355) (lf 11611021453) (lf 11611021453)) (node (lf 16040468655) (lf 1008900881242652716) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322190992) (lf 1008922872817385556) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3260685) (lf 101166881308704) (lf 3260685) (lf 3260685))) (node (node (lf 46732801122309) (lf 112156897542151) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076626847213796245654) (lf 918834384642457654) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 1103490770423824406) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522875) (lf 7674737344151785357360) (lf 3522875) (lf 3522875))) (node (node (lf 12684845197) (lf 7084369463003828371480) (lf 12684845197) (lf 12684845197)) (node (lf 5033746499) (lf 8456306746) (lf 5033746499) (lf 5033746499)) (node (lf 53332287299617) (lf 675614716802023432) (lf 53332287299617) (lf 53332287299617)) (lf 3309935))) (node (node (node (lf 1409392645) (lf 864790093561856052) (lf 1409392645) (lf 1409392645)) (node (lf 11879620745) (lf 954857684640153644) (lf 11879620745) (lf 11879620745)) (node (lf 114912724082829) (lf 117654455763016) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 7305766418486741418004) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302667) (lf 6711361547) (lf 1302667) (lf 1302667)) (node (lf 12953460911) (lf 98964100038708) (lf 12953460911) (lf 12953460911)) (node (lf 14430134419) (lf 117656200724566) (lf 14430134419) (lf 14430134419)) (node (lf 3227927) (lf 122052099637280) (lf 3227927) (lf 3227927))) (node (node (lf 30238247673875) (lf 981902375571374166) (lf 30238247673875) (lf 30238247673875)) (node (lf 1414164371814629402) (lf 918834384642572342) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558297154224209946) (lf 134702523826218) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227975) (lf 936857586492899398) (lf 3227975) (lf 3227975))) (node (node (lf 6375596059) (lf 83571339903000) (lf 6375596059) (lf 6375596059)) (node (lf 55531042086981) (lf 117655797940282) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913024067) (lf 8191102041038283653128) (lf 6913024067) (lf 6913024067)) (lf 3219847))) (node (node (node (lf 73735) (lf 98962757812235) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 864785694508711980) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 8456699976) (lf 6375989323) (lf 6375989323)) (node (lf 2007261) (lf 828753600967917590) (lf 2007261) (lf 2007261))) (node (node (lf 3288473609) (lf 954868679756480519) (lf 3288473609) (lf 3288473609)) (node (lf 3959840787) (lf 98964502806580) (lf 3959840787) (lf 3959840787)) (node (lf 1098995421161226388) (lf 123153759010912) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3227941) (lf 7305703377987562766374) (lf 3227941) (lf 3227941))) (node (node (lf 7895918115861830975622) (lf 123154363039840) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 69823350956087) (lf 954863183272247350) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 1103492972534120516) (lf 15101305037) (lf 15101305037)) (node (lf 3293521) (lf 7674737355146901635140) (lf 3293521) (lf 3293521))) (node (node (lf 10625756967207516225552) (lf 918817893578801176) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 47834058006599) (lf 981890277923422272) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040681643) (lf 8191210127429340741640) (lf 16040681643) (lf 16040681643)) (lf 774702707851493400)))) (node (node (node (node (lf 548871) (lf 810742494416699403) (lf 548871) (lf 548871)) (node (lf 55528894341157) (lf 83570937593880) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535120437257) (lf 8265105220901695832128) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040730801) (lf 76971719786508) (lf 16040730801) (lf 16040730801))) (node (node (lf 221195) (lf 1008906381149601846) (lf 221195) (lf 221195)) (node (lf 3288719403) (lf 954857687056285740) (lf 3288719403) (lf 3288719403)) (node (lf 53331750363153) (lf 112158642585676) (lf 53331750363153) (lf 53331750363153)) (node (lf 3514795) (lf 999881586957287446) (lf 3514795) (lf 3514795))) (node (node (lf 10403094675) (lf 123151745351687) (lf 10403094675) (lf 10403094675)) (node (lf 34638307581975) (lf 981883683269722164) (lf 34638307581975) (lf 34638307581975)) (node (lf 1108007568553853078) (lf 1103512759717183496) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3391797) (lf 1071947978161979430) (lf 3391797) (lf 3391797))) (node (node (lf 828746454143238280) (lf 774702707247513624) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1441187619047604256) (lf 963875879145439290) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 122610245099727) (lf 828743704423596040) (lf 122610245099727) (lf 122610245099727)) (lf 3277151))) (node (node (node (lf 1597575) (lf 1008900883859898412) (lf 1597575) (lf 1597575)) (node (lf 10847144907794593103878) (lf 7084369473998944649260) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14698504387) (lf 1008918473160097864) (lf 14698504387) (lf 14698504387)) (node (lf 2023651) (lf 8191029990041315360788) (lf 2023651) (lf 2023651))) (node (node (lf 13758472325) (lf 116553870163979) (lf 13758472325) (lf 13758472325)) (node (lf 12819226791) (lf 94566053871660) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 116556286443604) (lf 5704933443) (lf 5704933443)) (node (lf 3211535) (lf 108863999754272) (lf 3211535) (lf 3211535))) (node (node (lf 117108257235091) (lf 112158239719435) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416639157) (lf 100062269489206) (lf 12416639157) (lf 12416639157)) (node (lf 48933972287513) (lf 16442392608) (lf 48933972287513) (lf 48933972287513)) (node (lf 3375425) (lf 999895880608448560) (lf 3375425) (lf 3375425))) (node (node (lf 103364428988556) (lf 8264961083723387158552) (lf 103364428988556) (lf 103364428988556)) (node (lf 15235326147) (lf 1008918473160097850) (lf 15235326147) (lf 15235326147)) (node (lf 12986944728738332016672) (lf 882780298318970888) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3391859))) (node (node (node (lf 4630683653) (lf 918833289358835764) (lf 4630683653) (lf 4630683653)) (node (lf 1351817) (lf 94564711350316) (lf 1351817) (lf 1351817)) (node (lf 114912724033677) (lf 1008926169741606984) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800631) (lf 8781532965983954173972) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433735) (lf 8053538827) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 7896071253637961613364) (lf 106114751766673) (lf 106114751766673)) (node (lf 1744981) (lf 1008926171352268890) (lf 1744981) (lf 1744981)) (node (lf 3162395) (lf 7305676355290286866468) (lf 3162395) (lf 3162395))) (node (node (lf 47832447049751) (lf 117656804851798) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559213) (lf 1008906378532159542) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066907) (lf 1103496269726875696) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408201) (lf 111063023157322) (lf 3408201) (lf 3408201))) (node (node (lf 10671579287) (lf 864774698050256920) (lf 10671579287) (lf 10671579287)) (node (lf 97926681115943860034904068) (lf 119855223881786) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 6778806341) (lf 792708307113869320) (lf 6778806341) (lf 6778806341)) (lf 3408255))) (node (node (node (lf 1122439) (lf 98964099989515) (lf 1122439) (lf 1122439)) (node (lf 3288703019) (lf 963864884029227052) (lf 3288703019) (lf 3288703019)) (node (lf 7449862223) (lf 954875279644983372) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563640414) (lf 7305703369191469744150) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5436219409) (lf 981890280943468608) (lf 5436219409) (lf 5436219409)) (node (lf 12282388643) (lf 8265060178308352278580) (lf 12282388643) (lf 12282388643)) (node (lf 52232775721031) (lf 8456700006) (lf 52232775721031) (lf 52232775721031)) (node (lf 3227943) (lf 891813892429758502) (lf 3227943) (lf 3227943))) (node (node (lf 1253401) (lf 8053882891) (lf 1253401) (lf 1253401)) (node (lf 69823216705583) (lf 963870382527004726) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810637) (lf 1103512763743715396) (lf 1810637) (lf 1810637)) (node (lf 3424597) (lf 999906875724726340) (lf 3424597) (lf 3424597))) (node (node (lf 2617548835) (lf 8265096191712208519192) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 105561572573248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15168258218) (lf 8191237149027105013768) (lf 15168258218) (lf 15168258218)) (lf 819738698689216519)))) (node (node (node (node (lf 286739) (lf 94567328596012) (lf 286739) (lf 286739)) (node (lf 11611185315) (lf 83571340410904) (lf 11611185315) (lf 11611185315)) (node (lf 12101460469257547055112) (lf 8265123235300205346880) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 140753461969072) (lf 765688908372852748) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1269899) (lf 100062403674123) (lf 1269899) (lf 1269899)) (node (lf 3154468903) (lf 963864884968865836) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502259728) (lf 963886875201421396) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3211529) (lf 882790195266093082) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 6845693963) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 1008905281033994292) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426882133) (lf 1103503963892465676) (lf 66526426882133) (lf 66526426882133)) (node (lf 3359031) (lf 7305766430581369323562) (lf 3359031) (lf 3359031))) (node (node (lf 10404224882845061103626) (lf 7527082313574408159256) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9445602264933595545776) (lf 105561169854522) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1008928926708973726) (lf 666607517547266056) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3490145))) (node (node (node (lf 1335443) (lf 94566053412875) (lf 1335443) (lf 1335443)) (node (lf 12282355879) (lf 8043600165833586163756) (lf 12282355879) (lf 12282355879)) (node (lf 5436448843) (lf 963886874261880904) (lf 5436448843) (lf 5436448843)) (node (lf 1859763) (lf 7305649324896429572116) (lf 1859763) (lf 1859763))) (node (node (lf 647185) (lf 117657073008698) (lf 647185) (lf 647185)) (node (lf 35737416605713) (lf 94566456688684) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839151123) (lf 981902373356781654) (lf 5839151123) (lf 5839151123)) (node (lf 3326223) (lf 891820483057057824) (lf 3326223) (lf 3326223))) (node (node (lf 14295441557) (lf 1008922871206674439) (lf 14295441557) (lf 14295441557)) (node (lf 12416639129) (lf 864791188845625398) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769369) (lf 1103496268921569316) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522881) (lf 909831590682116158) (lf 3522881) (lf 3522881))) (node (node (lf 990895282450497676) (lf 864774695634288664) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 14161633475) (lf 112158642372666) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564942032) (lf 999873890375434248) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 963869285364187188) (lf 13221568645) (lf 13221568645)) (node (lf 828759099600830600) (lf 864785691287486508) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 990904631520952460) (lf 123152013983816) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16577642678) (lf 936830092259754004) (lf 16577642678) (lf 16577642678))) (node (node (lf 1695919) (lf 8456192011) (lf 1695919) (lf 1695919)) (node (lf 12953460881) (lf 864790092555223092) (lf 12953460881) (lf 12953460881)) (node (lf 1531272257522516036) (lf 119854821326938) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293467) (lf 855785095276511268) (lf 3293467) (lf 3293467))) (node (node (lf 84023517546408279781031942) (lf 119855828156506) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1548461) (lf 7822338321638029361206) (lf 1548461) (lf 1548461)) (node (lf 999920078253867162) (lf 134703329247300) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162443) (lf 7305793463174249873470) (lf 3162443) (lf 3162443))) (node (node (lf 14966579351) (lf 963853888912949272) (lf 14966579351) (lf 14966579351)) (node (lf 954875284410613892) (lf 8053882938) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 61029808365607) (lf 909828288926007304) (lf 61029808365607) (lf 61029808365607)) (lf 83571943604235))) (node (node (node (lf 1122313) (lf 100064618299446) (lf 1122313) (lf 1122313)) (node (lf 3288703013) (lf 94564845682732) (lf 3288703013) (lf 3288703013)) (node (lf 16040730831) (lf 963882478899740748) (lf 16040730831) (lf 16040730831)) (node (lf 2105537) (lf 936849887629803542) (lf 2105537) (lf 2105537))) (node (node (lf 11879456905) (lf 105559961894923) (lf 11879456905) (lf 11879456905)) (node (lf 169328347856932) (lf 8265096207105371308084) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641372183) (lf 134699301470216) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162411) (lf 999900283486847014) (lf 3162411) (lf 3162411))) (node (node (lf 18143619768329) (lf 9329115238) (lf 18143619768329) (lf 18143619768329)) (node (lf 96111964126363120197550110) (lf 981884782781349942) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825498701915) (lf 134703731114058) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490135) (lf 999907975236354118) (lf 3490135) (lf 3490135))) (node (node (lf 3422871587) (lf 954846692342661144) (lf 3422871587) (lf 3422871587)) (node (lf 963883583311200390) (lf 8265060184905422045248) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 891787498916200456) (lf 1957999) (lf 1957999)) (lf 864774700399067160)))) (node (node (node (node (lf 1106053) (lf 94567060275244) (lf 1106053) (lf 1106053)) (node (lf 11611185285) (lf 7527082324569524437036) (lf 11611185285) (lf 11611185285)) (node (lf 99739700883462732043010058) (lf 1008911877701107776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 811091) (lf 909828289194442764) (lf 811091) (lf 811091))) (node (node (lf 9887652990688889487364) (lf 105562176487482) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 7449468967) (lf 8265123224305089069100) (lf 7449468967) (lf 7449468967)) (node (lf 15101206733) (lf 981901273710936148) (lf 15101206733) (lf 15101206733)) (node (lf 3326217) (lf 936839987327189024) (lf 3326217) (lf 3326217))) (node (node (lf 1220629) (lf 981896874993221639) (lf 1220629) (lf 1220629)) (node (lf 135802505322647) (lf 98964100399156) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348761) (lf 1103490770289606676) (lf 53332287348761) (lf 53332287348761)) (node (lf 3522871) (lf 999900284157935664) (lf 3522871) (lf 3522871))) (node (node (lf 120407194820755) (lf 810731502521712664) (lf 120407194820755) (lf 120407194820755)) (node (lf 1153027620096901296) (lf 119852807815226) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1843297) (lf 828744803935240200) (lf 1843297) (lf 1843297)) (lf 3424615))) (node (node (node (lf 872488965) (lf 819754097288069172) (lf 872488965) (lf 872488965)) (node (lf 1368229) (lf 819749698637578284) (lf 1368229) (lf 1368229)) (node (lf 44535388872717) (lf 116556286296136) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007221) (lf 7231889370199221420052) (lf 2007221) (lf 2007221))) (node (node (lf 1187975) (lf 123154362794042) (lf 1187975) (lf 1187975)) (node (lf 1369129474381430800) (lf 918833285130829876) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14295916739) (lf 1008923971121053782) (lf 14295916739) (lf 14295916739)) (node (lf 3277077) (lf 936857579513495584) (lf 3277077) (lf 3277077))) (node (node (lf 14295408773) (lf 116555078336523) (lf 14295408773) (lf 14295408773)) (node (lf 864792845495992472) (lf 8265006136212335362102) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 52232909905947) (lf 1103486373450989606) (lf 52232909905947) (lf 52232909905947)) (node (lf 3260741) (lf 891820490707484740) (lf 3260741) (lf 3260741))) (node (node (lf 4228128799) (lf 981868287690752024) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021443) (lf 116556286296122) (lf 55531042021443) (lf 55531042021443)) (node (lf 140752589668560) (lf 7231871349203642138632) (lf 140752589668560) (lf 140752589668560)) (lf 3473785))) (node (node (node (lf 11074183301) (lf 1008905281637974068) (lf 11074183301) (lf 11074183301)) (node (lf 10994520702001000833034) (lf 8043645201829859950636) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5436465223) (lf 8053882952) (lf 5436465223) (lf 5436465223)) (node (lf 25233924184) (lf 101165136347158) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214731789) (lf 105562444988480) (lf 2214731789) (lf 2214731789)) (node (lf 3557187619) (lf 981883680853655604) (lf 3557187619) (lf 3557187619)) (node (lf 117112149942421) (lf 123153356193888) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244321) (lf 936838888352776228) (lf 3244321) (lf 3244321))) (node (node (lf 118209782161559) (lf 123152148201483) (lf 118209782161559) (lf 118209782161559)) (node (lf 35738356244511) (lf 918834386387435574) (lf 35738356244511) (lf 35738356244511)) (node (lf 14832853205) (lf 134706147819630) (lf 14832853205) (lf 14832853205)) (node (lf 3178833) (lf 8191246185913173721150) (lf 3178833) (lf 3178833))) (node (node (lf 53330676293657) (lf 83569729404952) (lf 53330676293657) (lf 53330676293657)) (node (lf 116561924366468) (lf 8456699962) (lf 116561924366468) (lf 116561924366468)) (node (lf 65427854647335) (lf 1071957875511640072) (lf 65427854647335) (lf 65427854647335)) (lf 112159246352395))) (node (node (node (lf 79791760533807327459983364) (lf 100064886849590) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 103915460059277) (lf 7896125292435443646508) (lf 103915460059277) (lf 103915460059277)) (node (lf 14966972615) (lf 981896877409255500) (lf 14966972615) (lf 14966972615)) (node (lf 3195139) (lf 855766398478565398) (lf 3195139) (lf 3195139))) (node (node (lf 1204243) (lf 112155286896647) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 8265105214304626065460) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631447) (lf 134702523547656) (lf 122609976631447) (lf 122609976631447)) (node (lf 3309867) (lf 882796792335859750) (lf 3309867) (lf 3309867))) (node (node (lf 48930482233365) (lf 774702702684110872) (lf 48930482233365) (lf 48930482233365)) (node (lf 105565935550622) (lf 100063612010550) (lf 105565935550622) (lf 105565935550622)) (node (lf 69825498701855) (lf 5534653800828964536328) (lf 69825498701855) (lf 69825498701855)) (node (lf 3342681) (lf 999913472794493008) (lf 3342681) (lf 3342681))) (node (node (lf 12013838499) (lf 963853891194765336) (lf 12013838499) (lf 12013838499)) (node (lf 963883583311200390) (lf 918839885556187200) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 13503584176538181550126) (lf 8191291192222633558024) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 981868290710913048))))) (node (node (node (node (node (lf 286725) (lf 83569729011723) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 1008889886126374936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453641) (lf 954868680964603968) (lf 44535120453641) (lf 44535120453641)) (node (lf 1958065) (lf 7305586270103599759372) (lf 1958065) (lf 1958065))) (node (node (lf 10268844169) (lf 954863185889493046) (lf 10268844169) (lf 10268844169)) (node (lf 846771849111306380) (lf 8043735273822407524396) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750412361) (lf 112158239916108) (lf 53331750412361) (lf 53331750412361)) (node (lf 3293443) (lf 891795195497594902) (lf 3293443) (lf 3293443))) (node (node (lf 3422740499) (lf 117656804573256) (lf 3422740499) (lf 3422740499)) (node (lf 9002857885867424645268) (lf 981883681524891700) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917328870719638) (lf 1103496267042521096) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260721) (lf 909818390100131878) (lf 3260721) (lf 3260721))) (node (node (lf 828746454143238280) (lf 8264916047727113371672) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 35738356162593) (lf 105557948629050) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658228184424395685918) (lf 630578720528236552) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3539291))) (node (node (node (lf 1138823) (lf 981879282806915079) (lf 1138823) (lf 1138823)) (node (lf 56628540137507) (lf 810742498980167724) (lf 56628540137507) (lf 56628540137507)) (node (lf 14698520779) (lf 105561572819008) (lf 14698520779) (lf 14698520779)) (node (lf 2007267) (lf 828744804740546580) (lf 2007267) (lf 2007267))) (node (node (lf 13758505101) (lf 112155286781959) (lf 13758505101) (lf 13758505101)) (node (lf 11745452199) (lf 1008900881376870444) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1008922873220038740) (lf 1728595) (lf 1728595)) (node (lf 3293453) (lf 891809487940616224) (lf 3293453) (lf 3293453))) (node (node (lf 10182836929063844724740) (lf 112159514984524) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651826838) (lf 954863182198292534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 134700241453078) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277119) (lf 891809489148756016) (lf 3277119) (lf 3277119))) (node (node (lf 14832328845) (lf 819738699897421848) (lf 14832328845) (lf 14832328845)) (node (lf 13356277955) (lf 954875276826345530) (lf 13356277955) (lf 13356277955)) (node (lf 1585320401457315920) (lf 8191029983444245594120) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342703))) (node (node (node (lf 2483134469) (lf 864790088797028363) (lf 2483134469) (lf 2483134469)) (node (lf 1450149) (lf 963864884029112364) (lf 1450149) (lf 1450149)) (node (lf 121509793849541) (lf 117654589980744) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147447) (lf 7305793440084505690132) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433739) (lf 9328951354) (lf 1433739) (lf 1433739)) (node (lf 12953460909) (lf 864790089333997620) (lf 12953460909) (lf 12953460909)) (node (lf 14698569923) (lf 117656200872022) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 828753601907441700) (lf 3277079) (lf 3277079))) (node (node (lf 47830433718291) (lf 1008923973335646294) (lf 47830433718291) (lf 47830433718291)) (node (lf 1414164371814563866) (lf 954863182198407222) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1558295504352788506) (lf 134702523875376) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260743) (lf 108863999901766) (lf 3260743) (lf 3260743))) (node (node (lf 4228112407) (lf 864774696171208728) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021381) (lf 117656200593466) (lf 55531042021381) (lf 55531042021381)) (node (lf 6913024035) (lf 7231916385199915925512) (lf 6913024035) (lf 6913024035)) (lf 3416479))) (node (node (node (lf 188423) (lf 98965107032116) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 864785694911365164) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 8265096220299510841420) (lf 7449731147) (lf 7449731147)) (node (lf 2007229) (lf 747680007421476886) (lf 2007229) (lf 2007229))) (node (node (lf 5435957257) (lf 954868683179196480) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 7822338320538517733428) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 8053899364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3309861) (lf 792724799788285990) (lf 3309861) (lf 3309861))) (node (node (lf 7896026202252887867526) (lf 6845923339) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 69823350956079) (lf 954863184614424630) (lf 69823350956079) (lf 69823350956079)) (node (lf 1843421) (lf 1103496271069052996) (lf 1843421) (lf 1843421)) (node (lf 3342673) (lf 891820484265033796) (lf 3342673) (lf 3342673))) (node (node (lf 87046201075363972919787536) (lf 918817894920978456) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56630151028807) (lf 1008911876090298432) (lf 56630151028807) (lf 56630151028807)) (node (lf 15973761226) (lf 7305793433487435923464) (lf 15973761226) (lf 15973761226)) (lf 774702708119928856)))) (node (node (node (node (lf 155659) (lf 810742500255236140) (lf 155659) (lf 155659)) (node (lf 55528894275589) (lf 83571340247064) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933166948361) (lf 963875880085143616) (lf 48933166948361) (lf 48933166948361)) (node (lf 2105553) (lf 738667310608580620) (lf 2105553) (lf 2105553))) (node (node (lf 352267) (lf 1008906381418037302) (lf 352267) (lf 352267)) (node (lf 3288719399) (lf 954857687458938924) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 112158642733132) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3547567) (lf 7305649328194964455450) (lf 3547567) (lf 3547567))) (node (node (lf 12013707411) (lf 123154362794056) (lf 12013707411) (lf 12013707411)) (node (lf 65424633159703) (lf 1008905279289163828) (lf 65424633159703) (lf 65424633159703)) (node (lf 9076798001593970114710) (lf 134702523580428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3424565) (lf 792726998811541546) (lf 3424565) (lf 3424565))) (node (node (lf 101165338640520) (lf 810731499703140376) (lf 101165338640520) (lf 101165338640520)) (node (lf 175926222913568) (lf 1008911876090232890) (lf 175926222913568) (lf 175926222913568)) (node (lf 122610245099679) (lf 7231790284410349322248) (lf 122610245099679) (lf 122610245099679)) (lf 3318163))) (node (node (node (lf 1204363) (lf 94567328940076) (lf 1204363) (lf 1204363)) (node (lf 10847144912193109417990) (lf 819749695013699628) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8043708269824413548682) (lf 112156897542216) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023635) (lf 101165002129428) (lf 2023635) (lf 2023635))) (node (node (lf 13758734477) (lf 116557561364538) (lf 13758734477) (lf 13758734477)) (node (lf 16040583343) (lf 94566456524844) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 116556689096788) (lf 5704933395) (lf 5704933395)) (node (lf 3244303) (lf 114361557975072) (lf 3244303) (lf 3244303))) (node (node (lf 12147925139) (lf 112159515148364) (lf 12147925139) (lf 12147925139)) (node (lf 101717107974297) (lf 100062403706934) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426865689) (lf 1103478676735262756) (lf 66526426865689) (lf 66526426865689)) (node (lf 3408193) (lf 1071953475720118320) (lf 3408193) (lf 3408193))) (node (node (lf 120956615032972) (lf 819738701776470040) (lf 120956615032972) (lf 120956615032972)) (node (lf 13624729795) (lf 112156897542202) (lf 13624729795) (lf 13624729795)) (node (lf 1585320401054597152) (lf 891787497707929608) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3424627))) (node (node (node (lf 9463472261) (lf 954862086109429812) (lf 9463472261) (lf 9463472261)) (node (lf 1515697) (lf 94564845568044) (lf 1515697) (lf 1515697)) (node (lf 121510062301325) (lf 119853479051336) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798679) (lf 7674737328758622568468) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695879) (lf 9329115194) (lf 1695879) (lf 1695879)) (node (lf 12953460909) (lf 8043645206227906461748) (lf 12953460909) (lf 12953460909)) (node (lf 48933972369429) (lf 1008926171754922074) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195163) (lf 765702102512386084) (lf 3195163) (lf 3195163))) (node (node (lf 84022336846697872777953286) (lf 117656804900950) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1581245) (lf 100062269603894) (lf 1581245) (lf 1581245)) (node (lf 122610245001371) (lf 134701986283568) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424585) (lf 114361558040656) (lf 3424585) (lf 3424585))) (node (node (lf 12819095707) (lf 864774699392434200) (lf 12819095707) (lf 12819095707)) (node (lf 117111747289283) (lf 123152013983802) (lf 117111747289283) (lf 117111747289283)) (node (lf 6778560549) (lf 855785093397463048) (lf 6778560549) (lf 6778560549)) (lf 3441023))) (node (node (node (lf 1237127) (lf 98965375615028) (lf 1237127) (lf 1237127)) (node (lf 24741897609229) (lf 981879282807144492) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 8043744298613848326220) (lf 14027448523) (lf 14027448523)) (node (lf 1720444884563640382) (lf 792716003695263766) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 9731940489) (lf 1008911878976176192) (lf 9731940489) (lf 9731940489)) (node (lf 12282388627) (lf 918833286741590068) (lf 12282388627) (lf 12282388627)) (node (lf 52232775720983) (lf 1103458883646619656) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711))) (node (node (lf 18143619768341) (lf 9329115236) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823216705567) (lf 963870383869182006) (lf 69823216705567) (lf 69823216705567)) (node (lf 1826911) (lf 1103496271203270726) (lf 1826911) (lf 1826911)) (node (lf 3490133) (lf 1071964470836396100) (lf 3490133) (lf 3490133))) (node (node (lf 2885984291) (lf 954846690597830680) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 7822338327135587500096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 827469) (lf 8781532959386884407304) (lf 827469) (lf 827469)) (lf 819738704125280280)))) (node (node (node (node (lf 548883) (lf 864785690750451719) (lf 548883) (lf 548883)) (node (lf 12148056227) (lf 810742494819418156) (lf 12148056227) (lf 12148056227)) (node (lf 12101460473106039078920) (lf 981890278594658368) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 974947) (lf 7305703363693911605260) (lf 974947) (lf 974947))) (node (node (lf 1400971) (lf 100064618807350) (lf 1400971) (lf 1400971)) (node (lf 4228243499) (lf 963864885103083564) (lf 4228243499) (lf 4228243499)) (node (lf 12396644407632368042000) (lf 963886876543598676) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 3227913) (lf 891802890870751264) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 9060679752) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091735) (lf 98962892423220) (lf 105015777091735) (lf 105015777091735)) (node (lf 48934106603545) (lf 1103472078591655956) (lf 48934106603545) (lf 48934106603545)) (node (lf 3408183) (lf 855785096081817648) (lf 3408183) (lf 3408183))) (node (node (lf 10404368998033136959498) (lf 7822230218754297856024) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1153027620231151800) (lf 112155286896698) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1008928926708908190) (lf 675614713043927048) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3514795))) (node (node (node (lf 1597587) (lf 94567329103916) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 8264961094718503436332) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 981901273039798344) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 828753600833699860) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 119852807700491) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 819754093060210740) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6107586627) (lf 981902374564741206) (lf 6107586627) (lf 6107586627)) (node (lf 3178773) (lf 936856480001851424) (lf 3178773) (lf 3178773))) (node (node (lf 117108257235077) (lf 1008922873824018516) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526453) (lf 7527136373262611120182) (lf 12953526453) (lf 12953526453)) (node (lf 66526426767385) (lf 134701180977188) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 936853188446388286) (lf 3547567) (lf 3547567))) (node (node (lf 120958896734348) (lf 83567716024344) (lf 120958896734348) (lf 120958896734348)) (node (lf 8338874188302428700867) (lf 981901273039798330) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123709958095056) (lf 7305649318299359805448) (lf 123709958095056) (lf 123709958095056)) (lf 3408249))) (node (node (node (lf 10000375941) (lf 981883680853491723) (lf 10000375941) (lf 10000375941)) (node (lf 1400875) (lf 7527136367765052981292) (lf 1400875) (lf 1400875)) (node (lf 990906280989720716) (lf 123152148201544) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 206716307161176) (lf 999880487445659668) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7600842271574581133446) (lf 9329164346) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 918833285130944564) (lf 1466419) (lf 1466419)) (node (lf 1531272257522515988) (lf 119855223980122) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326235) (lf 101166076330020) (lf 3326235) (lf 3326235))) (node (node (lf 100615582834835) (lf 119856096591962) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564735) (lf 7896125297933001785398) (lf 1564735) (lf 1564735)) (node (lf 999920078253801626) (lf 134703463465030) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195211) (lf 882809986475393086) (lf 3195211) (lf 3195211))) (node (node (lf 14966841503) (lf 981868287690866712) (lf 14966841503) (lf 14966841503)) (node (lf 112163408068740) (lf 8456536122) (lf 112163408068740) (lf 112163408068740)) (node (lf 56631493189671) (lf 936849886690279432) (lf 56631493189671) (lf 56631493189671)) (lf 100064618266635))) (node (node (node (lf 40133852209157) (lf 100064886734902) (lf 40133852209157) (lf 40133852209157)) (node (lf 97318390292645) (lf 94566053642284) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 8265123241897275113548) (lf 13893198023) (lf 13893198023)) (node (lf 17248821441) (lf 101165136805910) (lf 17248821441) (lf 17248821441))) (node (node (lf 14026940553) (lf 105562176946240) (lf 14026940553) (lf 14026940553)) (node (lf 169328347856916) (lf 954862083760619572) (lf 169328347856916) (lf 169328347856916)) (node (lf 103367511432038939215151174) (lf 1103472077786349576) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195179) (lf 1071957877524906022) (lf 3195179) (lf 3195179))) (node (node (lf 48930482233367) (lf 8456552459) (lf 48930482233367) (lf 48930482233367)) (node (lf 96114251522628260181950494) (lf 1008906378800791606) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332690001999) (lf 134704133767248) (lf 53332690001999) (lf 53332690001999)) (node (lf 3178841) (lf 1071965570348023878) (lf 3178841) (lf 3178841))) (node (node (lf 6644097059) (lf 8043744270026546003992) (lf 6644097059) (lf 6644097059)) (node (lf 113263053914246) (lf 918839883811356736) (lf 113263053914246) (lf 113263053914246)) (node (lf 69826438291535) (lf 8191246156226359771144) (lf 69826438291535) (lf 69826438291535)) (lf 83571943997464)))) (node (node (node (node (lf 1138821) (lf 918828887084204039) (lf 1138821) (lf 1138821)) (node (lf 12148056197) (lf 7822230229749414133804) (lf 12148056197) (lf 12148056197)) (node (lf 12175202411205714526218) (lf 1008911878103760960) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 811059) (lf 101164465717260) (lf 811059) (lf 811059))) (node (node (lf 9887797105876965343236) (lf 105557411708939) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449600047) (lf 981879283478380588) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556881) (lf 981901275455766612) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178765) (lf 91265370996768) (lf 3178765) (lf 3178765))) (node (node (lf 29138736029715) (lf 981896874993221643) (lf 29138736029715) (lf 29138736029715)) (node (lf 7010591510958326464662) (lf 98964503052340) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 134700107235348) (lf 66526426882121) (lf 66526426882121)) (node (lf 3359035) (lf 7305793455477668479024) (lf 3359035) (lf 3359035))) (node (node (lf 981871590588432522) (lf 810731503863889944) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1597507) (lf 123151745351738) (lf 1597507) (lf 1597507)) (node (lf 53332690018385) (lf 7231799291609604079624) (lf 53332690018385) (lf 53332690018385)) (lf 3457383))) (node (node (node (lf 1409359877) (lf 98965106671668) (lf 1409359877) (lf 1409359877)) (node (lf 1450151) (lf 864785690750566444) (lf 1450151) (lf 1450151)) (node (lf 5436448781) (lf 116556688949320) (lf 5436448781) (lf 5436448781)) (node (lf 2023543) (lf 7231916391796985692180) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 123151745237003) (lf 1302673) (lf 1302673)) (node (lf 1369129474381414416) (lf 981883680853540916) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14295916691) (lf 1008923972329013334) (lf 14295916691) (lf 14295916691)) (node (lf 3326229) (lf 108857557303328) (lf 3326229) (lf 3326229))) (node (node (lf 14295670933) (lf 116557293224020) (lf 14295670933) (lf 14295670933)) (node (lf 34638576115739) (lf 864791190724673590) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909840411) (lf 1103489671985922086) (lf 52232909840411) (lf 52232909840411)) (node (lf 3342661) (lf 936856486981271620) (lf 3342661) (lf 3342661))) (node (node (lf 6375612447) (lf 1008889885857628184) (lf 6375612447) (lf 6375612447)) (node (lf 46734412161093) (lf 116556688949306) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589652176) (lf 7305658325498614562824) (lf 140752589652176) (lf 140752589652176)) (lf 3506553))) (node (node (node (lf 13221666949) (lf 1008905279020367883) (lf 13221666949) (lf 13221666949)) (node (lf 11745468587) (lf 8265006130714777223212) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 8456536136) (lf 6376005711) (lf 6376005711)) (node (lf 2105589) (lf 891795194289324054) (lf 2105589) (lf 2105589))) (node (node (lf 3288473613) (lf 918839882200645639) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 1008905279020531764) (lf 3557187603) (lf 3557187603)) (node (lf 121510330671253) (lf 123153758847072) (lf 121510330671253) (lf 121510330671253)) (node (lf 3277089) (lf 999889283538681892) (lf 3277089) (lf 3277089))) (node (node (lf 118209782145171) (lf 123153356161031) (lf 118209782145171) (lf 118209782145171)) (node (lf 69823350956091) (lf 918834387595395126) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853197) (lf 1103489673596534846) (lf 14832853197) (lf 14832853197)) (node (lf 3211601) (lf 936853182003937342) (lf 3211601) (lf 3211601))) (node (node (lf 53330676293649) (lf 83570937364504) (lf 53330676293649) (lf 53330676293649)) (node (lf 1630279) (lf 918839882200711232) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219142) (lf 7305766411889671651336) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 117656804573195))) (node (node (node (lf 9740205138888510980100) (lf 918834384642424839) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511117) (lf 8043699245025388494892) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714439) (lf 1008918473428697164) (lf 16040714439) (lf 16040714439)) (node (lf 3219847) (lf 8191210135125922136086) (lf 3219847) (lf 3219847))) (node (node (lf 1543675923) (lf 112159246352456) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 963869283015376948) (lf 103915996881045) (lf 103915996881045)) (node (lf 135804653068487) (lf 1103486371437723656) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326251) (lf 7453376409769309945894) (lf 3326251) (lf 3326251))) (node (node (lf 48929945329673) (lf 7084324427007554584600) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935485086) (lf 100064014663734) (lf 105565935485086) (lf 105565935485086)) (node (lf 69825364451415) (lf 630578716770140168) (lf 69825364451415) (lf 69825364451415)) (lf 3359067)) (node (node (lf 15235063971) (lf 963853891597418520) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 7896161332227578953792) (lf 44535120453701) (lf 44535120453701)) (node (lf 1958095) (lf 999873890375893000) (lf 1958095) (lf 1958095)) (lf 1008889888475185176))))))
set_option maxRecDepth 524288 in
private def p28598 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2e480486aaa1cb0cd419050e3852a409a870c18103c5437e3a187578f8a1d5a86ec0970542035a168c2d101ad436e06b80930365414605c905102a14366206848e8107020c86bd07d03cd05560e1808d02a94356186903882ab04141868154a1a700f405046b381721acc3c787a50bf9433e22d8065074a433a868c065219f101c1f746b58d6a02e2866c06502ea05427d7c5a31f5d432e34b8760a0531aac05c47c7a05208b23d6c7c70f5a188a851c09d0de3428c37850c580ca4312864c0e3218f019404150c5808201ea861c17501c60a3c81c50c180ca412285fc3870579416e2d18494a073019482d878f0de208ac00a80072071416e032869b0d92416a85ec57103c51c9e3d187268d0702e434181e6a1771b14368503f803602e481f867c8dfb1e3c37e4375838602341ba473b8f661cea3a5c1fb05091ca6395874a86eb0dd40ca87290f1e1b52374c6e901711ab635680b89f5f02e424a8faf0d5542e6850838ea16f41f40f050b58d2e1a8a12cc34104b142ce25885710a8542c62b88cdea15f023c12c50ad86be0e22855c7cd0e431f1c39050a98f461bea853c7670e561aa2852c6fd21471e3c35350a18f721cc284fc4ab0a5e407a346c68d0edd3f167e285a89fdf1f343c0c7c70f011c7e7f7871e8f731eec3dc509d8d6602e284dc7750f2e1f423b5c7c70ed542660b782f6a12f0b6c17b509584960a22849c3891ff73fec38f5091a01e0bd2847c49d0c29423632585790ce1422e16d82f4a113073c1c1508785a60e52842c2e106d60d123e4c7cb0f92404a35cc6b90f8a1a52841c71f0f961ed432c508188ea035a18bc06f03a60c5c0b1507b85b641ea377c0690d621bbc05c85f704611bde12d80b9207e1bda83fc7c30de91bb63d986eca0fb1b7434bc7b30d2d41b6034906c82ab019c05c905102a941ee17a8fe3068941e63e5871ea0ef0cc41c1507581a60e0a839c26d04b541c617a8703a01e1962350c7030d4141be37b87038e060ae2836c03f00f540468088658a0d703a482e50698f8a1a82348c6910f9219c2833c29320b9417e3e286f6a09b01a482f46e98d561f0c34f468981be09cc15c467b8dd21bc433d86890d261d2482646af8d5e02e2826d04d00fd419605c83ef0d5e1d163d98744a0c71bc43c78748a0c31c2415c505f83e608b282ec0b90d5619ec38082b8a09f0414827505b80f600140a75059813a0adc82bc6a10e071f143815055813211bc06b5053a0a202e2827d04f01711b163d986c4a0a31b143d986aea09f1ac47dc814e8e131a24384504d80120fba360c7c30d8119fe033867ea097019c02080e302ea412603d90258172409434950478f461b4a822c7410db140d681a86e8a0870ab419250418f861ba2367c7c50d9d1d063e18740a07f1f14356503d8db2078a81dc1e101721a0e81286d88cff041405c86ab0d5a1abc33d867f0d061b6436786c503c6065c2b881508d8f1b1c3d186eea073053c03d90378d8240d63e18692a0671b6c818c7c50d7140be169839ca05b024c04a81b2a0571a2437850298de202e434486b2833f02540cf502783e608aa0cfc113033d40963e186aaa04702fc0608382a0431904805866e9f2702540cf471d8c823e4a1bec6410cb10dee1be80d106f51a3e347871c9fc73f8c38f4fd1869e15b47e8501f89ae1dbc32d868d8d1a1efa80ecff32017402c3e4501b82ba0c9280cc0a708ad405e3218656a02b1dbc16d868d0e220bda809c6410ce13f667ec871ea0230bdc807c7b70e1b1f1c386500d8f6e196a345c7b90d161cc41c447738ee6402e34887b50cb5402633d875d0921401e32783e909ed40160eb837f01aa1662801c11d05ed400631082f69fff190432d4ffd83fa00ea7fdc6910e593fe63b684d69fef1e54346873307153fd625585429fe719343384ff183ba0e2a7f7c6910e5a0e2a7f6c38b06261cb438ac7cb0e293fae2d3876b0f8e1e427f4c13503613f9e31d84b90ad604d4271470f8e1e0e2c34587309fcb1f247f1c7cb0e153f862b5866a9fbf0b6417b4fdd8abe19aa3d7c7af0c451db63dd876c9fb71da43bfc7cb0efd3f663e587b49faf128c2df4fd58d161c641894fd38f961dca16ac7bb0e1d0b1616a82c501ad3f4605381b29f9f052c27c4f998c4e3e627e6c34f0cd53f2e2af842708a13f2632b8fc78b4e3f163dc87bb0f253f0e326836506213f0628984a909a914361d7850c9f7f0ae437487c30e013ef623e81d50a02164a7ddc34d0cd50fde03983f69f731e8c36341fd83fa07fc31c43f580e611dc1fa4fb78902035a7dac56508a53ece31686330a1138b672b8e2d09e2394a2d5c5750b551e263e187889f63159422b4faf8f861d72286c09908ee10ba283c50d0c5e141a7d6c5b30b6219aa7d2c09907523e927d5c4710b2b01cc1d383f68b23165406985909f5311cc2cb4fa780da03dc0444fa5888211bc2174fa388e20fd27d0c6470a6a196a7cfc56d1f3b0d543354f9b8c523e661a78f978ada19aa100c20104c91e663e387989f2b15943354f938cb219bc7c8c7b51f1f1f2c3e44f8d8c8a148c32d4f8b8c8e196a7c4c4bd097e00ea7c3c2e106b20d0a11bc201054e08da7c2c5711f0712c42a04c0d981a146c28f8be6981b2f8c2988c0c96d73e0c5a4853116d53e0e28d851f16993e066088c1d0a322faa7bfc3e90825) (q (ReplayFast.packedGroup 6 0x2256464832b92ee02340478349210a0d1c16d889506ae0d7c43488f506560d4c33b8396a33f157c2138552a33b194c0ae8508a32f465c2988914a32f465c49e811d12ee190432b87b70e1a04fc43490971191466e2b584e0a33325442a2c5750a8945ee8bd87929ff30234048908909563fe43c151978a4e0474046808f232e1edc390876b09ae18841a488c8a32f149c7ff8976a05f19d4817519585520dfa1e5c3cb0e721d7a8c9c6750cd5464609e84e6a31f120c2d3518d8a4e135c08e81b6a30312ec2a942d1811a023c1a8918085830b04168518ba1420e2a8c4c49d0b69461e09f8304a30b04d42715183811a02442ad856312a2422449e5181919221a48bfc2db06910e561638394a2fb158433550b3a1661e0c8bdc7b90cb545e623984a301ad45de09f84e2a11312ac2a3474985524222008c0690e921d1481586af002208b286dc09108ce1e5a7e8c56d1fa20d3c86d51758abe15628b9c3ef201201fa8b8c567036d45be804807ca2db45ac793840f1e3d45ae20184091e4145a62c684c10aa516f62de86610b6d44de04e913703c5459e0e3830d029d45960c88162a0c30e9c280912e8d93418436450a98b9642a28b1c3b3076218e28b0c3530601457e2b28450a2bb11c41fb515b828215ac0d9503583da431481a822aa2b30b9c180515788be1e5a8aac03d081a10f403e9153a16a027a8a8c1d502c5182e305866a8e571cac2fd514f8c2619aa8a6c0db007a01ea8a5c2990d5d452606a84a4a28f15a4335514586aa0a1a874c2a303ae43a28a1c1d71f6d1be60f7825b0df2084a8a0c5a5091d44fe1d083eca27b17fc06b513b821605aa836c1d300de41b289cc1e3013e44de83486daa26b0eac1ec4fb7855e3eda899c47d0a020fea898c6bb0d4544be23e83fc9ef73dec2368f78a1871a5c35d86c5218601f2866c0e9008a4332896c2db068544ae8458fe3068544a621e809ea19b09ac86651278b4a078a118c6c7046144960a891239f721a12890c4710949447e307866aa23b00e41eb511b8d32446636f81e2a22f41ec093511381d6444a88ac4d30251444e2d2903d8f2e40f285dc1512176065a888c5ed0b96088a887c267016144361848378a21714ec0cb51098d2e01fa883c47f0b294416343870aa2070e841f751018216058a87fc045013943f61578380a0c70a3483150fb8eea188a87cc38506f143de34b807aa1e706e401f90b6a1b303cc22680b0a1a70e9c1ec50d1a0c21a6a866c09d214a096a861c1290a2605421d5c3ad075618e285fc1c50f2d428e38a870aa0df0a3413481ef20c741bc12d46f98dca1be282dc7950b4d416606f804704e61f2a825c03d064f037c193502989560efc26a46a181be0a3c85143278d42027218fc31f0c620c9a813c267086202c27c0c22f181b418c1f7467f838a19fa041c06501051f2e04590588f8f022c81346e981161ba23e2c0690f8d1bbe14e86ee8cf701ac33d47c38376412a12cc08f04b11eee07390d88f67117c82d47b1852242fa210c0910841055614d81548f5f30347c047ab837643ca3d4c1bb21991e9e0dd90c28f4b117486847a38116434a03fc06500fd01ee032807a81030194040407d80ca01f20cac08d032908ae034822a8143022c050425b811e096a0cbc08d032d0fbe03583ee813b022c04e441f8122107a1f6c06b07d90fce03583f287e301ac1f8423180d208c2117c069045d0546033815082a7019c0a9414f80ce053a20ec0910839027e045809e8147022c051425d811e09723d0c7bb0f5d1e763dd879c8e9f1eec3a747198f761c62340c7b30d011de63d987788dcb1ecc37246bb8f661aea3cbc7c3205119e63e186788eab1f0c3d047378f861d5239ac7370e691c9639b87248e271cdc38947958f2e1e523c2c7970f091dd63cb87748edf1e5c3b747538f2e1d4a3cfc7a90f3d1d463d487508d0f1f2c343479b8f961e6a395c72b0f4d1df6395877c8ecf1cac3b3473f8e561cfa3c7c78f0f491b9e3c786e68f1b1e8c3c6477b8f461dea36fc7a30dbd19f63e2867c8e731f1439c46e38f8a1b8a311c7b10c451a1e3d5862280371a1c00d46858d0a006a340c681003519f633e801a8cf319e400d50b781c6019485b50eb80ca06e4072817b007e42da871c06921c542060dc90ea9f4701cc7d1442f813210ba058c09301610c1631e830484cb025c1324201812e0802271c63b09c5058e037816282d301bc0b4416b80de05aa0b3c06f02cd0596037816489d318ec27444e58c761392270c63b09c1139e31d84e6860718f418143078c7a0c1a180c63d06010fe603983f887f701cc1fd43f5875e0fd211bc071046d41b615790808deb03a40f9808d051e05ec37a906ca16f42dc03d50eb811a43aa041c5a50822020a854c5c9007506be072906c835b06bc33481aca0e70a440749072a14701a40f682731f7e08aa839c38705751bd634987c30dea41ca369c29105750ff603983fc873742a436943938736198c1c94a918af22a423adc72b0eb51b363e186cca04f0a3c06f902704d6428a87ac08b01be09cc023809ca1e703fc0b7814ea1e300dc1ed50ef812a074487450ed82ae046a7d3c0551f4d1ac60578b24845b01a4116408980da022205cc6b1017143ae0808194a1d303e423980d68dd31ba405046bd8f461af2873c38703c140263a086928d57) (ReplayFast.packedGroup 6 0x17ec3c78758832b0d041358259032a001400a90a484b31b5482386fd0d4a0964003809ca14b0a3485251fd80ce072484e51fb8a9e14328fcc1c1020a05bc85d51f783ba462c32e45e38bc618e28fac10d1f2547ce0c98344a3e300b400e86730b7e12741eb51ef80de01b40c4515b897244463298638a1e319dc7dd501f897a0f5a450c6190c362282197c32f23053f5621384549fa3194c2824f4b8cc2108c2294f4380763e2409884e292a715d42a0492f86aa02bc1424927814e114a467c02121e1231e1b2838a91833d0c6ee84031e95009e01388c7102920be7e984f8804f009c41b85f112dd20b62b288ce8fcf02640498033003e24ba311c6230ede1352013c0270fcd20a62b5834f124d208e2b68452804f032406380c5004e02547e888118be62302407c5f50cdd1f9e40887e71046191c1a78887105a149c32d87b70ed620a23f3c811105e254c3f38093012a0d3c44381b5105a047409f8fa1101e3cd63db870d212d254e4178093012a0d3c09a81b4905f15a4410c82f10412506297812311f124be1ec8454924f18ec8c948f985ee23be38987c10cb520a60498095036606b42b0811d117220a2417c5ef105d221e1a78886918f17c446346b388ce1aca46ec36b0e39235e3db870d2115233e04c8093093a114a460c5f1124d22e625584d6915f12ac29481231143135c44cc2f70ee31c4c3b84891812600bc00f809522b606b2447c093012e0a1243ec35110f9220e1a6888290870c4c42186589107024c04b82c7050921f610d828690a7191c42948779faa1f3a42cc8430625214e189865b10871a3c3e043498c7a0d22388c5750a850e5e421802f018a058c0b581430126025444c871110a60e5c33086630365214e388802f018a058c0b58fe71086050c06480c7004e024c04a835706f20d3c7e88887035a06cc08e81330ac2214c44185ef1121214e04c809705c2191c426885310c22164255852709ae1da434385c10bd9213632382e105ee428c1894397909a0d3c1cb484d8126025442681330359213604c8fe70126025c43b887d06aa0a1414388870562082444788a11c363cd46a9866b071215b4397870d0876422c42648a191d2149c4774887812602542b381b290fb21dc7f3887d110e23a429588dc910f191c1708093012e02541ac8f111c360c4c38b8719035a1c34398811d07120bdc135880e90fb3f9c443852b10f9223e447852711d20d64443488f91de0d644474877812e02547498f1306823ce2388c02f018a058c44c8843018e1c441aa834f06a60de443b4899812602540c281ac90ef0264049801f012e226447c883706b23c4470d826f22223b52388c843005e03140b1816b1fce024c04a81ad03660474099856d0ac224bc4a9894110de12ac84b87110ede13641e2896e9087233c01780c502c647b408e816b1fce22bc43b8093012a191c42181b30ac2159c45c88c10956149c80f4843805e03140b191ed0266210c43b864705b204740a1834f05ee2284385871506260d9446b51ed812602540d651eb8f421f3a4a8c34d12a147a681b814ea3cf016c05842038406081431c51e586aa20c28f1c06903da19e28f0c467074a176c1f94d7f81be03a46bf51df8b4216946fe51dd83da08428edc0f104f202c28ecc6490cdd475e23f83faa3ab014c04447c98f921ed28e7c06f239d45de2b384b922ed474e8c58f8aa2df45bc1f651d19fde150a8e7c0730a0d473601e8437013d472e29f841ca14b09ac85250af80ba0502852c09d214a42ba8e4d0f70d45471e834809ea38b3b9c78680e508ce414288ac04d2229470e04b82a901ad4706072807aa37f1af409446b9881e134c03e86b9025141460339050a37b018401d51bb87460e8479151b9851a07bc134825aa3430734089816aa33311f41fd48f588ee23d2829c1bb20a6054a8c1c2e706a60c0a16ac2d50e6140761b5901c9a2315b405781b692ef3e3c33649738952144426b495d895225724b3c579211a16a43ca87d092bb144484684d70eda1f3a4a8c2c70739252e0998302927b158c33549298ac6138248ac4c10aa90b46168897291eb0ebc1fb43dd815e0a221e9c3d3004a0f72418c0f301610cae02d844907520f52168c32b106224f416888f509c612e448a851f129523d6418893d12ce15a42f78928919315d42d448958aba12ec271483185a214ac48a42d192ee0b443db8ffe85a31e044b38977011a02442f7892905a2460c2af919912b90b4639089670be220c416885ef12521e04048808b112a25448d088c90cd602bc68848c98e4225dc046808f0cea232447a489592ee023404890890a8a24f444a895ca36f187426a51b589521dac26a51b38976139a464c8c923630d7c1a351af8c0a179a8d6c6530a1d46ae3298322a35312e427251a78af2146c2d451a585b20d9418951978ac621a625c84e286930d2c335432b823a465c4ae834910d223241958ff98e460b5484b48958c76468a403c49d0b7d0d261a48951023a04fc099893d100e14bc7fc4349a32e257408e8349094e12ec260893d1296145426b876920f222528d1c6730cd50d268cb895d0ab604741a4855312ce46862f791a28693156c4bb86410ade16244a591a10f9a19c4464835f11ea19dc7e6808d011e18f431d8869127a0b6c28a84a90692135c3b68722a347109c49451a18e42))) (q (q (ReplayFast.packedGroup 6 0x362c6c98d9483ef07dc0fa86869c0b1a1c3da4d9382ee13c43fd45d79b2a10146c9401180da16740088e050bae3652007c7470e8a3ee4357800f02a1175e702859d002201cc03685d71be9381629885250a66146449f88091fce25322ebce351c0a175c008806d049636e2702c06d00223762419c6330c5a142a2ebc0cf017a00442eb860f094a05547028e490c7615a488f8e3b077204fc1aa8e3d10653926014801d028238fe31e8f969c0b00442eb860502aa04d470285310a4a24fa702c07100da38046e185db1c0938f6298865d082e1d4e3a987be9c77033c065806d09c212e425d85931bfe10046f645d782aa01b471a8dfa820f0a3c03186ad213a483433e902b0bba175c083810904561a1c92087b50cae2022008c1551c76102492d80108fc701c40378ee71e423cbc7378ed3088211ac14e8f2901221f0a3a7c29b21a9174e1278f2a802338ec20484030e9e00440aa802d003a25c41f485d3129a17641ec922b12f218fc82d866c8bb33dac3028f6e8ba711ac2fa87e30812100c06780bd00e20fa42ed85d30bb2350c7848efd094a183c308844b088219ac7738f0705fa0a4c4358e3d245a202271ec0711dce03940378e6700c605b474f81bb20a6471416c8109220a0bda71dc74f1c7614c429285330a3224fc404894d027248ac43589790ca6225c7ef870b1f1e3fcc1b588ca9c7700440aa80731ee218143088f771e4e496c75f807300e23c0c072829d00de3a1c06680cb02ea06ec3d3880921aa0c249274e358a621494299893f026a2022702d25b12e125ae38682fa8e9f00440aa80cf017a01cc7028e4f094a1d3c29885250a3224fc4a687938ad221a23a7ce3524b625ac2d387930e9e173c2094e3580e638d2702c1550806102437884431ca91bc6016801d0c760f6468d4443819e02f4252860524be01c471d8e4d0bb60a74235843108864974724444380e238ec3088e3f01ca393414e8431019a00ac2218445223e38141aa82651c7a09ac82686f10f45497e220844b223e0d54066802b04ca17aa92ec3a504b1004603780110a661ace73b81751d6100460aa80cf017a01cc038806f00da018c0c788090faa14c47a38e771de63d3c7588403037612940718f410cba181430884410f6a3d4c78d8f4d1f1e11ac14e85db074a1acc86a8011211a0fca92dcfc70cb91f5e2018f3e82ab01cc03681550fae374c2088f469c6b092c71a52598b2622541ec52458cba1a347e05239805a00741eb47d78fae491420880cf0196166491c47d7a48a104491b87d69c6305d4715480380e601bc72f81711c611f5e92287d723de200a92ac55f2495200e206841102aa121c24688090cba1edc3de87bf0f321e7c3ca85a91006495440252578c8219b292ac7d500e601bc03186430b8617842ef85d1218a0a742f886930d361f0c3f287970e120b2c0ec82bb1cd9494621385e68faf4914206841102aa121c2469251101219743db87b50f7e1dac7c787950b52047426d87d70ff1494e186829b20a51f5e275807300e201bc7438f032456202c31f86530fae19c2928c073005a00747b38ebf07b201cc0388f0300de3a1c27580cd019648ac32987d7249f0cec1c08f5aa48b0554039806d248a16946d7524582aa01b40398df4a43f19d47e651e1815e115a701c4bb0b2537e60f6920c82ab101c20280cf019601b40aa85991bfd05562448487080a101c92286750c06493c0aa8df900e201b46e14df9898213ac29d806d1c06153c70091e11bf1380e06680cb00e601bc0368e030a1e176c3298381243e224a8f0c3a523c2437c20e4da986be404a0aac48d090e101420392450cea01b46ff80cb019e166427580cd00e201bc0368da51b86489c6d4865302aa0e046f1524f819e032c03685971bfd49161ff8407080a01b49228deaa49b0e9420e524b819600a47c95249805a00741ec5245805a00741ec8407080a01b491c92451bb1491e1278614a48b18ec06780cb244e16642cb8653112a1574922866a8faf018c186829b0fae414a922c2fd069e04d419e4833906621ac106896aa2e71c3417a4f359e6a1972898c09f226204a200cd23f1ba5001e00c800722e5490e1a78fe0a48305240a2903ea47f101c2068f3ca47b1a4c3a083eca477048c26d523980e601b46ff84071ee948de039806f080e3a1c91ac1751d7d48ce039807100da10142088dbea46348c42888525120d48c64878513128d48be039806d1c02176c6fa5227819e032c039806f0b32489c2cb522d80e201bc0368dc31cce05d474f522b80e601bc25c850aa45301cc037806d1bfe369c2788df6a44f13042854e2f9c5e01bc03692259bb205dc6ce522382de3672717c06d1b55389e717817502f6389a717ce2f02e23972910c1751d65487e037806d1b4e0c346f2521d8ce2416e82d87d0a4370d947f9838924331cd43e94d1186aa344290bc70d05ed485648787f703ba236a909c56d07a93e5e1a98f96a42301cc037806d1ce6374c0ba8eaca1f720143fb83e90ff5193e32790fb200d483e34c8747080e0fb4004807c80230a3c008520d851e1f1233dc67b04593fb60e081c31fd9482e1d0840107d948260f69207853a08b2902d19b0281442624791090ec1480e02780ef01114806012802d006600e47c484e4a3ff11fc1fb50a588921d661d4842e8dfb15347c94259883e) (ReplayFast.packedGroup 6 0x1b46fa8da509ea01b40388dc30c0a48bc4a44dcb801e15bc7014db18cc616e26c8c9470a6225322ebc0730bae38d471445d780e601b42eb8d909b5b16846d84d8b9b4236bc27785a1128d361e12786f18c221ba2359c56f239e01bc03684091cee13d40c786b30ff51ba603986e90de210243e3c4071e9d1bc67a385b188223d12209cd71081e358a17ec56f239e01bc0368db31bf636942d184f5128d00462b791cf00e601bc0368daf1bea477c6d084ef128d003e37882fd001e00442038403081216c42098611049e3d3a371c24f1e8116c66c38f6d0b623daa209c2fd0ce616fc17e800f0022104c2048403019a032c038806f0dc63ae47a08e831dfa45ac071817503761e9c14790d506123d5c3a6c39106f1065603781a91c1201c4733828f019a032c031802b0346099472d8e6b03721f1c0ca83091cfa0d3c1bc46e39c7a48e2209c4030812468c108cdfd1ad1004637882fd001e19cc03980110422103c2088dad1ec908460398f71081a36b47b34011801e01bc0398d8b1d0e3afc0ba80e3002208447b3804300f601bc0398e871d7e06ec0ba80e32235084603780731b163a1c0078ebf02ea038c0388f031e8e120c1dc824b08263b6c3a6804103da431438686950dc6093c79387a71fbe09d41084d8b85fa003c039840f1b163cf424e92389b17003c20782fd0de2362c2d88dcb1bc247c406680cb00e601c40378eb51d023bec3d3830d06120de47aa4de180e601c403791f11d6a3a0477d8d630f4e0c3488f83911ea9372e308807323e245b26e3c0e500e601c47648e13008209cc8e487a29b1719cc0398f75081e10447b48f731b1616e22d9c407081237042d985d31e9d37067a8824f1e5936f633b80cd019601bc2d98ec31d161e9c184830d07023d7a007c2fd0de201cc036800f1b7a37d46f9840b1b82379a6dec06d1b7a37ec1ff8deb1b83361c33985be9b7b1ba403680cd019601c40378405080237046d18de909e236b433b824f1b62372c0bb8dbd1bda371c6f088f69bdb0334065806d11f637861c38335070237826e3c0e900c619041be87b51f1e19b4338846b070e1f6c9294dbd8fea202c40483871b6f1f241be4dad8b7e361e016801d09be360e2b283d48dd301cc0368dd31bb210146eb400f80e601c4037806d001e374c6dd818f1c5e202c404864106fa1ed47c7866d0bb62012007c2fd0de237b40088e3d1b0e16cc2d8807300da003c91c8e4d0dd236142008d82801f361c039807100da00b400e800f1b7e10041eb8dbc801f361c016801d07ae003a6bfc27320b9003e039806d0c2218140078d7f1bce176c6f74d7f80e601b42008db71b91003e039806d0c2218140078dc708023722007c09b011601cc037806d00c60a3c6bf8db71bce367c6d68def09e205dc0dd846b20a2003c00b83f29b6f01b404d8d7f00e601bc20080491b4236bc0bb81bb226e09cc1258db69b0f16cc2d8807300e201bc03680631bea34246d28dc31b6606ec3748d870116037430886051b9a48bc700828f08d61cac35a46e9803a4794335422d851e07b413986e901420f9c35186ed04593936039806d1a12340c2008d009c7b127417e4dfd805a007431d83d89bdb01cc0368dff1bee10142008dfd1bda362c701c6730b71362e016801d0896137c1ea49778052007431e863b0281256e3f888ef91de425a446ceaf080e3ab22eeceb5080e3ada17ec2fd0022362c44684070812363c4ad80cf017a01c41f485dd128e3c2491584a50882181431685e6911b362c17e801100e201b44468dc312b617764b085dd0bb6195c3da897712c9362e008896100da24dc2958d8b249238f46f54d8b8022258449b852b05fa100c49b8d8b0cb9363e201840700e23bf46c785d885fb00444b0807305fa380c49b852b1ece38f61e189589c0701cc0368e03111a37d2701c2fd019e032c05e8073111a3dd47b3840d1ee212942b484e10972380a17ec0110fc2032c039806f00da0bf424192491c5622346fa8f471d0e092c0738d89049e3c9c1478ebf246e06ec3d387c30ffe4354184846106763d6c87e8f7685fb00b400e83d900221bc44b092391c7a112c1dc80730c7622347a384130e9a1d4488f870d0f7a0bf432b885d0c360bda446c01112c21bc429b851f0ffe251c09c922b10ba2594329837d111a39263db8e478e1a3f7a71ec961019a032c039807100de3d147808e851ee214dc295851f0ffe24dc4a3922b0ca60cec4468381061a3d62715c07300e23c0c9198f009b133b6c2088ed88de31bc4039806d1b223624714ce4f082239426c5c7b70ed6136a6c4c06d00e61bc46c88d1d1ca601bc714801d1b1216c4728818902f2103c7238d8b0ff6144c3fc8895249606b422691e5223d362e016801d232e16246c54d8980221bc4241806d00e6364406780bd12c212944ac895b1b12103c295851f1c8e24dc4a3844b10d136264b086430cae1ef43da87511fa6104c1dc83c3126e15a427384a70972401c4a346f19b12100c7158e350de2110a71ac409080e3952715cd89080610242038e3500de01b47158e33031205d487d4e359cae465c2c48e351ca938ee81b87a89c6b00b400e8e4b1b170f54226924b035936260088d8923de362a6c7c5db12b5362e0368d8b0802363c71a87ff0a6e258271ad1972491362e0368d949b1347bc036806f1b12)) (q (ReplayFast.packedGroup 6 0x1bd47588e771de60e443d581bb01fe3d3423183a50b6d1bd6036800f023a01bc0c387d50d261b0434a802b080e00fc03880631d5e39d477887ab037603fc0a883e107ca16de2db867c8bbb072427a81508b6f08943cb43e38056100c0388eeb080e3cfc349875500e601b4302861111823c6423585db052617ea1c8c02d003a0c2e2208fa505fb22541ea415584e607b4147905902aa0e1435186e50dda477411582f106120cf20aac273013900ae039802b1d5a05541278ea682ab003c039802b1d5a0f8c039806f1cbe03fc08e880300e23a6c0d786930d2a40c483480e5007e04a426681551d7a0bf475a83bf0776027c705824b1d2e478c04887dd088a3aea17ec073005a00741ea8431089a027c705415580e600b400e8483081a0f642ee402b87c601cc037802b072205540dd8e8508223a1a0aac3e3001e05ec071803f00e601c403781551e023a1479280ff035e1a4c18586c10b3a1ea46e58f7082ab0f8c007817b01c600fc0aa82fc87230f8c071800f007e01cc03785b702aa093c1c88e7282ab16740aa45b7805601cc1278f44889f157c2294413835e0a3c812439183760c2a140c77309ed06960dd80e3061500ae06680cb00e601bc01581bb037a39cc73d81a507220dfa0d2c02b037601bc03981bf1d1206e472c8d251f5a01bc0398d25019e02f42529255223d00ae1f1800f019e02f42db84a500560694140856d223d0a0608e8665036d069606780bd094a01cc226844f0826447a015c0cf017a16dc252843107c6003c0bd807300e200ac30881a51dda3b941258dc6834b18440bd80e3007e0334065807300de018c03d86930d2a1a6c36090690e121f7c7038e170f561ec414782bd061243e4710402b819e02f42db84a507c6003c0bd80e3007e0074015844d088a01ec34986990d361b7c38481e1034a0a041a98222834b1844071803f00e601c403186050fc6069477f8f050526436a0d2c0e3019a00ac14782b904ce069413286f48fc701cc79180910fc51bd61c2817b01c601cc1c3828f0572209474786f51d99209614780cd019601cc1349035221a3c523f1c07300e201bc7728e6d1e3e3b4407f91bb23c516de1f1800f02f6038c01f85b70fc343dc36e45b78b3a0f8c007817b01c6078a1f1c07300da003c6e983e30b6e37d20aac5a302a91f7e06e809e8ea7473c4a645b78ea61334016801d00e601b42698de707aa14940378da102e603fc2b687df00da01cc6c2811d1b5e06dc06e85b68fbf00b400e83d500e201cc0368dbf00de3684195844d1be237cc048845b049e372414780ed20a206ec6d7475380da01cc0378da102e604740c487f90ff61d362b588688d6724dc298893e8d1b1aec36845d7831220222e9c02d003a158c6c145b780da01cc0378da1037603fc0388dbf019a032c03181e30dba1b143d5916706121d346ef4443808a037489843e3801e01b4039806f1b4236bc0b7811d00da01cc0378df50312147c404430f8cae1d4c20a430b82ea0bf688d807a814309cc050422d83da08aa0cac68d0cb9041e20484011ba1003e0838567001d0046322865a801f003c08380cf017a15b4252400f820e003c2b791cf00e600b400e86e90bae159c0ca8011045a3dc42068f6709be484a116c07300de48c420784111eca3a1426f84ef126506562b78567239e01b40ca92310812101427684011266137c6f441958ade473c038806f05fa101c7848e8b1d8605d46f785d2820f003c2b791cf00e201bc0368d87032a1ba4083830b08d20c3c6e68dfb1b4a370c076828f09ea1f7c12591fd1b7240ac0f6822b06120c346f182fd045a16d2187c30b0ade473c036840509da16dc6d68946861701cc036856f239e01bc6f98df51b42167c27785b7128d041e374856f239e01cc03781070616104474284ef129a16f42988946861701cc715856f00de3dc47938e8708be0a3c1258d890b6e3afc2d187e10f85041e374856f239e01c403784690812101c7848e8b1e56092c0e484f501ca37bc76e87df02da01dc0f6920d07c6041a0cac00f0616361c6c586b3032a100c20482110ade0c3a185c00f1b0e362c35981950ade01cc038830b1a820c3a185c00f1b0e362c35981950ade01cc037830b1a4a0c3a185c00f1b0e362c35981950ade01cc1858d4b061f36c488f430b9b1601cc185817924690c2e1478d8b01ca003c0e48d870d6606542b791cf20724354184830f0616110c27787fb067225348088854888701cc6b88f5b1b6219ac116c0cd019619dc1c041958ade473c06680cb00e601c40378de1032a3c9c6b88e871e060394147911f03923afc0ba87a721aa0c243a68f5a832b18142b791cf1bc2033c05e84a5019a01bc01584030422447c22187e301ca3804116807706aa06a41328825032a3982412c56f239e13d40ba88251c1a09ac7514e0188d215bc8e7807100de399c7868e9f09ea092c14987df0f863b2a116c0e5080610c42b791cf00de018c6f78e611d0606fc125844d1cc63824020822c9bdf11a403181c909ea1f7c6f647e388063aa412587e29bdb0394147879720a21a4c002807a9bc336446e5c5190a3e2582359cd8b00e6003c6e586b31e8d372e039800f0ade473c037806d081239cc0bc84ef031e1fea6c5c00f0ade473c6e58de11b1613b46c84d8b80e601bc0368d8a9bc315bc8e7807300de) (ReplayFast.packedGroup 6 0x149c6de865c9b870b2c1444dc18c9a0d943374dbf823a064c0da4dbd8ada1edc3b5918c9b733f8c8964db18aca19cc8c44daf86be0df47ec912c8f731ee43e74dad9fca19ba4acc65b0f6e1c343b589589b4f424432e4c918aea15e46484d258a5234926d1c51b0a6230d26d0c4d509ee0ffc2d344c5898a18e26cfc9531fb6135265ec57f197936762ba8db69b37189433542cd859a0a226ccc05d05111f263e4865a9b2f15e42d44d9386be2f526c8c3c31f81363e16382889b170d348c94d899c923e2a3dcc7b906f9361e16785d29b0b0d7c83d4d83801e21226c0c5250a4e31726bec5270a221d4a481c00f1205350629285270a223122692c5250a222752164c2c90511256680084d692a314942938ae29297039c884425988ce09624a3c53523ed24de326901c918b037489b48c183aa4592041c0e701051f2e06f87ca8c1f039c307485d81ce483a415c0ed0579209607190e090070a3486646b381261aca050c04701411ffe2af8fd48fcb18ec8ad47e381c244a23efc0e122a91f760bd90f28f6703ac3d947b181d21ec2210c4670841171e0e885c68fab0d4c4a54773a32e1dca3d5c0450fbd1e8e2b691e08f2719d44a8477f86ca3fca3aac0670f550cbe06d87a28233074408c42a782660cba100c2a704011bf646286f5811a023c8bf46f189020aac06b400781ca001a375c63706491ba60b4913b032119ee1349072800f001c33d42bb8ec20a4c357849509220764218910f05751b9e24081d70b2d1b8e2b184e28d97194c1fc46c78ca61404192411982321bf2359c06d01de3eda307c4110b4a12522fec6c702a517760f6829b0455176625d8554845f190411745d7874e3e8a2e9c6750c29171e23c854f0b2d16ce08983168827172421285e687e7159c1aa91a287c700fc8e041a580aa02220a6c14d126e146c499414d8a4e14544a341078b86381432c402b8bb6481a007c06f00e20534015800f020e0f8c2048e6700da101c74584031d06093c73781a51c12036c01f811d0312092c0aa8e6287c701bc036811d1b4a10142008da31b3e06941278d7d1b360f8c1f991cf1b4e13b44a6806f00da369429b86f087e701bc0368da519e604747d681891b2e092c0be8d9904e60d543f243e38d6637821c8c4ab09a908be805866c844b1bac115421183c61b843b38492835f06ec0749050834b37f4373414d801e04748f7822500560f8c2038409080605347b585d300e23c2400781710bb23df42df802b080e10246de85b2829b089400783e302e200ac201803f081203fc08e807100de01b403181890faa17641c8814d0ff6465c2c487f910161ff425584d50ed21dfc2a0854308c60e940e081510d861b2c367867d0e520fcc32485c703ee1a1c74f82e32101053600783e302e200ac036811d00de06243ea8403081201c403183e5029a3bf43718eb922d6038c0dd8412829b00ac1f283e9044a003c1f1817100da047403781890faa10242018211020e01c403186e7034a383474f80db049e3aa40d7828f0d2641043cb814d045d06962ce803f03490e46015840908060844007811d1eda0e4437385d68bb315bc27a91cf0ff5175e015800f007e102408380711e1638947bc8dc101160e940d7869323c6092c76f4225844a0f8c00781710bad089601583e30812100c10880cf017a1bd425282251b1e112c307911f1f2e0d5432e885d105622f43db82db0e1a0bd41068958844b1bd400783e302e200ac2038403081203fc0388611044a45ac77e85d9035e0a3c23585db0d261b043aa85dd22ce36dc2fe422580560f8c204865d0f7e1e5406780bd0dea129421884030422003c0b88407023a032c03880630dce112c924889510d2164c37483e109ea0f947858e25044a16b237ac00f07c600ac2038403081204747b586f524921dce03780730a0e033c06587928deb00ac1f184070812100c7b5800f023a033c065802d003a1ba427a92591ef91ba600783e302e21bd21f1c02b001e047403683e3080a100427886e91bd21dcc6c886b3819e032c039806f005a007428386b307aa1e4e44a85968ee70f8c00781730ee6175e036811d00de175a3b9c02b07c601b4007817309e20474037852b0dea465c0c487f88deb0474037806d0de306243fd46e9801e0f8c374802a8d671e4c35985250a562582374c17309e20474039806f00da06243fd85070dea16243748dfd0dce492c37846f58ffe14c440446f1823a06b2374c7fb023a46a43fc852b10110f8e007802b023a01bc03683e303121ba41f388048dd30f8c036800f023a01bc0c487d51b66041c01581bb00e201b46e180ff019e032c031824f1b9a0a3c07480b920a21b7c27584f5245216642ce81e287c701b4007816f1b65041e007806d020e0f8c0b881731bb10f8e015806f00da36742048e76820f1ba403683e300561bc40838dd88de3003c036806f07c636740388dbb19fa00ac03186e71b021bc421884411baa118c1d28dab044b011404580ff03761f7c06e86a30d3e1b143408797044a053a378c00f023a033c05e802d003a12941ea919700da01bc1f18d9d0056003c08e81871b56364c6ec46e7819e02f400e844d094a479433985d30cd50f8e1f180e301ca1bc475245b78dce084a1f1c00f007e01ec1f186930d821a54007803f0056102408e807100de01b403181870faa)))) (q (q (q (ReplayFast.packedGroup 6 0x39dc6ec8f1b1de61e9c7584cb7968e2d342938b5090b3190442c8ffe96632cc465b520d86be2c8a76dc0ff0376414276ccedb1db1481e2988b98a3fb30241af8bbca3ef0c9408bc1170c7147c606080bf06fd131632984c4a3c717b43008264a3c304bc01d51df94e2149c53542e985d20bac01d51c585da4712898c071019a44c286cc05b21b1477653b8aa90a4a2a328e8c4c122a147265558aa30ae22a6a8e2c2ef00753db623984a49e3b3c744e9853518713c76297852713b137b60348dec9d673bd46ed8f1d1cf21e9c7594cb7972a0dac5a14c918af232da4fccc9113f13c562b88c989e033c547808f6d194940d614e80e7206947062c8859912cb06640d8495592ca25542b8894e9287250c4bc852712c946ee258857f200d3d0e2b58f42a2f7159c8d1516d8ade1ee2786d17b22da3c328d4c653203546460578822a31b057418f518982660c1a594c35f06ca2ca2784cf0916cd3c167828beb1812149460e4f059e0a14ac2938be6a2f73194658852519c945b6295852718b545ae3248b809e7b3ce478d83871d61326e1af834294030d644e249f9992615fc64d49f793ee28042bf89f89a4b349479e5167940a15c44ff4b3997160dac59c4b3186ca0d7c59851658ac206642ac515b983215d460e4111821e044431c51558ada11528a8c5610aa544ee845835f1b7122f645e8579116144de46b837c8f0715d43c1513180de032c1bf831ea25313242aa4b1f8cb20df458f47b98f72495a882d07f0db143f62b390f08a2f441487e852d0a2e312288dc997221f14dc56c510da21a14ac2978980a21b29ac29b898493d714ac29b89eaa2132f8428f8bfea20b325c4f98521187943f64ef851313f943ee28591510a0943e6007881ca1ef030405f8380929710cc4a550f3874e0fe27e7c57f1f9d438619b902ea1ab0d941c44fcf89623f3a859c3c5216543361698614a1734864337459b8186166a859c3c31861426e2b584e2992b146c64a50918bde29fa575c5ef15d5421e2f78a84a0e719d4162839ca0cf15fc549505ba13613e2829c7670dc1413e07586aa8f9319043e4504d8cea421a81cc5791b6d20be41787b49ed3146c7b4501d842e087c01d5019867640ba7f7c5750e223fbc7f9500f8e6e1a7a806c0ed20cd39be3238e6e89b31dc426c500b88e6164a3c6c0b90f1a1612801c64b096215fc8e88670a0030b6409182f69feb064c0d84feb8b861eb27f1c3c318d92a462ba8a909fb71dfc7f28e5093ef15d42bc89f69fab0b5417b4fc788f2164a265c03909951db63b68ff49f831c541894fb7a2c60ff27cbc05702813de616c88ae9e7b3cf461a851d13a53cfe79f8c430a2e27627bbc0c30b313db62998c3c9ed319148594f5981a61292261c4c30c713d5e81887429eab07742d44f3f8a2614b44fc4f3d8a3214cc4f54783877e12242928feb07211db63c1876d07213cbe02d81b4988f192462342fb82460bea794c4830ade169a736c52f1cd93c9616c83129e4707741c74f1f8246277a388c4ab0e213c5678a8f009e33149c295852f13b13c56294852d18b13c366538531187d3c265bc852516a13c1e16c864706213c167828c02963f190c58f495192a22b8c589852515f1254678389510a622b62783cadf0a562bd2782c53117c13c0e5b1852b16993c065048eff93be14944f94efb88f216626d1c00f0fed350677f8d411b463bea77fcf031e023bfa781cc93194a147c61c4f018a2a14ac6214eff98b2144c65f4efb992e146461e4ee78c82191c3218b829dcb14c44c94edd8a6e2b7a581c51b15b52bee57d8b0d0ae22c0a57dc5790aea2bea76dc5350a3614c44ea4ed99db2148c29b8c429db3276428f89f89da3030c2c94ecd812a024c0da4ecb825240cc0f14ec98c8223e2761c067209d3afe24485310b4d3ab62b58eac9d7b04d40db4eb5894e188475a4ebb823a23e275bc5790a3608ba75ad00309cd3abe0c985469b3f12ac6cf4e0d9c1a0bea756c13509d1381e2ba8e069d530d948464ea78afe15d465f4ea583ba3822751c569015a0f4422b4e9f8afe32ea74dc51f19751e763ce85de9d2f157425d84e1112a3a3e1d48e8b80be0f5a744c4bb0aba1382742c6410c863232345c68b0cb13a0e2fa82b10c293a067e38ffe9cfb17bc5734e7b8ada4062710ce210cad135e09184d69ceb14941e184d49ce701841ec4e6f85b21eb48064e6d8246228244cc89909b539ae2bc866c9b430fa428f8da10cb51e6e3cd87b49b431ef43cf85de94b30b6432886868eeb30142f88a588edf1e543ba876f0c963682731ce5104ea0e226d0c4a90af2368272fc20d1c5338a47c545d385a6174a72dc52b1f15396632186589cab120c2fa86149ca70834728c2d905e9393e28a852719753936236905c9c930b2c1414e3d85620a0a4acc527114322844ac4e3588de11ec30a4e2fa0021362715ccdd0a223302714c2d9212138863db87811f09385e84b82f705b22cb26c7c34d1b1d384e04c8f8909c2138c1d4813100753836807865c9c17382c62a8537140d382e298853513b538268bd85a89c0f15e46594e058ad20f448c84e0386620c7a700c35923a537f6007891691b7003c46d4df186ca474a6f7c1cf06fd37860c9917e9bbf00dc01281409b8f02bc1aa8dc69bab064c0d942f985b20be26e5d0b90cb53726091909e9b8f) (ReplayFast.packedGroup 6 0x1b46c1887b05b223e408e8188908b1f0439a87bf0f2a077c2d6838181da0e3a1bac65b0f6e1dac4b988f905b222120a3c0bd028e0dd443c88fb0f920dac44e4375828e033406580bd000e0e0431f865b0f6a3e3c1ba884510cf226c1af8874908b1dfc1c6c35911a50dd632d87c10e6a1ed438a800f02da01b43e4889b10e20b641898de311f203fc1c5838d1c76431a0a3c0cf0196194c41e85991291001e48780bd0c7e033c065807300e201b41ba894f001e051c422865311d616640034845921e0dd405e894f00e20cf49088eb103ba23cc6c58ef2900b23ac1b28888828f02f44a780cb019e01bc03684eb0b32051c19e8e792442376a0a3c4eb019e0dd40658599100a0c244a780bd121e18fc316862f00e6196c3df8795028e21146ca81dd10ce3b020a3c90f0cb61edc39087c9045e0a7c2fa800f019e032c275859900e601c40368007028e15ac4768555032622742f4825722fd001e3e4822f053e07747508ec11b6a372c2358d8b000d253e1ba80bd0fea1f241af87f086eb18fc48780bd06e920f6329894e86eb23ec752880a817b20f405e41479f1a1efc3ca87b51fa61edc38684b11ed216a427c814702de425c1ba47f98832179a05ed28b2512033c05e80cb0b3238e43fc806f00da00a400e81411cae3a346ff8171100a202a945d289019e02f406585991c720cec7a8494980e601c47858f751b162522944c0bd1cd21fe2921c07100de3c2c1868e8ca3b31c84722480580e601c4037806d005200740a08f0b1d1a37fc7ba8e5702e2362c4024e69921e146c6e2490b801e242a3ecc6f50fb1391616d83449c7302f4427c90f001e213a6e2c00f120d3656487885510e215e4038806f019e032c2cc8e6900da37143f481750b51219e4338d8b8bb608ba417c7c9061a20bc008497180de0c3473c41e181c6078483e807c8ff302f441e894d127e243c4b080cf019616644bc87f900e601c47858f7512e21f443b7891692e318fc33685db12e125560c99084928b243c4aa85790aea2512427c9070af2246a41ec6250cea490a3fcc9790af2253205ecdfd0c5e1fe441e80bd107f15a427040bd8ff2003c48d890f0c4a033c05e84a511fe17cc40e834d0cea361c33585f50aba1ee42ba890a907b189491c800f0ad224442f88d8b10391fe6329890f239e15bc3fc883d10d621c442785270f920dac41f47f9921e38e46ca91cf0ade13ac1c2863f00de01b4944818f0ff24764293800f1bb2391473b5289a39e15bc329833b0fde1fe440585270f920dac3f851d98ff2149c7044d95921e38e4037806d005200740b685350282365271cc65312e224fc8ec91ef1012048c71c51d980de01b4014801d02820cec0c74e4581c606ec0f086dd0d2e1b1403e800502a138e644b8979019a032c039807111960e0c84b836b0e1638e47228f8f0bb64762943c56f0f914a1631a862d06494a0e16d8686a50336ec2ed8dd2871b0394071838c921f003c487527f8aba19aa93ec2e106b20c4293dc20904ae0a0a93cd1b50f6d2586275814d127e14444b0482b852620aa903c16f24f146262b09206a2ab02bc8aa50e186a646221a5c34b21c11ace0eb86b28143037c05050ff81ba43fa713c55b1c4d44a62b0912885771c1415d415581b60552861c17321853fb60dc8fec8cff023433f4c0d8bb630340155279837636ca8b7c40d008601f242ec17510ba101c7dc87a9002e00148b7405380a63ff293bc5630b7d49d60288088a4e70fa47a3527186a219aa1eac05f07a949be2b385bea317462c32c4fd59faa48b20c6c15d031949b62ba8ff2859b0294166526b812a02642ac515d91ea4574228483382be20ca191c32304720ca2262d1c5098944c619a9130a4d303bc0585267869e40ba784c5611e11499631a862d0645498e1198206a30b15ac8c252618d9e1a5292fc52b0a2a312a92ec34f22e1496e2b785b8a4b319cc2b385bf031e16e40ea917893470d7c4d152558ca60574285515183ae0dfa784d1510ab245a40e880d685f71c3417d4f039e063c228cad195039e06ca448c56b1d9a04d44485253836e06cc08690ae999b017c0a04c919d4e32446665231a46230a27a5c4991e95493e05e80cf0949130e32984c2a1db04ac876524b826a16e40d6811909c536b61af8dad2115488e2c485b8a213442428a852b17c5389e2c489149b1b389c6d592231b193c3e09a88949da70fa46634ecf87222972718c2690711186e30d86709c3309a48964e15813238c2707ce0f1e1e38641378ed29c1f383c13482731c29383e707826b1d9d28ae1b2835f145549261af8344a48311cc2cc520786a604bc0cd81b4a253066c89442a1854209927acc0bf1eb143ae1ab871c9d733b5c70f82731e353a560e681648fc701243f14e61839a044c0b14e33839e3e4a718c3a9007536966d28b9f0a562ee26d2c527240d36566d28e331c6236526d9c0ff02a136966d98da502f639826d9c16f02e236ca725ceb91bd63c8472590eb1d293f067868ee706fa3c0c3da82d91f810ed61da842ea46f0c9419081d302c93c0e7818531196d1c3e38782f4a2d719c47f9916a8b3702fc2cd453d8e421eb429e83449df73bec2ac523588fa0fda919c64d234948c65ee8359170948be2838d40a45b0d7c1c5511185ce4442446c88d1b55428e72890a32349484e0cc8554a41f)) (q (ReplayFast.packedGroup 6 0x18ec93f4e358aea495a716c6450ae23f22704c4a90c9642342bc851120b5376e02280dd013a17cc3d54dc581fe06ec7654db5809e49a26d9c4b92339365602f84e09b170dac17083429afb09cc06f8fbe984f0cb48ac4c0d893a457a5c9c6670cca06c25a0cc2717260dac5a0497989e2481a4b9c0db00fd1ad60de80eb0d6925c623883fa8e633e1c1ac90928e3715a427443e78e321cc434787d30e361e7c32885c306ca37043bf838b071217dc2fc81bf01d2418c15c912d0e02233482e83e700d217824b0d219118d256e20083a103e611ac60647078dbe1c1a4a7d225030205d473b43e780d60f9c3cb494980660f5a4a2c03d0139250e0828150927f04140cb4933869e06ca3f0c20304c91d6623c854f0eb107a63f081e8921711e43ac48fb8ac616e21d6c3ad07ad0fbe1d2846307dd23ce01e807c8043008447948f785c20d12479c03707ad23b639f86a891d707547d448e781d6449a470c1131d29234e028814091970a3472648bd880a4502458c46d08c2169a18ac06700d20c5244ec34d058e0a0a44dd20304a9202e18a880b00ce448a44bc6c50d0212cc6d9489386764132444c42722e92216085816690f3048c90b487782ba063a43ac0e521a201fa438c56b09d121ae1a7901890cf116c248485580c2088a427c53523a520f62b7921a905f04fc8c1480b86220c540e38150901347ac338480588f210ba3fec6370c6214223fdc13f11291fc63f889870a4e26123faca8d155214a44c547f18a6a14bc54447ef8b0a065c367878a8fd338d42ff85e68fb710b42a947cf8bea361a3cec79d0f9d1f661a682cf0cea0e623b8c0611c291d4e3318661026a3f9c8e0474f8a2a49e47ff47279e063c3478289510d731934851463f8c9a21dc7f945d981da12422e2c03f0202038c0cb926100f915de234920a89f31174278920a89e7118c1d283ec871f04040dc8196840b099410285e6871b16840df8824863300fc35c4231a3b21cba0fbc55d0bb1053e1a7814d8c763f820a3cef3061a3ce2067d0970ee225ca065c0e500fd02f63258877211900a601480cf01961664487807300e201bc05e8dfd0c82051c7ff87b51f1e37142bc908d24523dd47858e8d1c5a490c14d84f31b1603fc0e38171029e07dc11841479cd237f2014c029017b003c48d4029823a033c0658599121e01c40378029003a02f40a0816d028e15e491489611e163a3476280e303761d3c2bc87c912ba24fa0a3c0bd023a2154499890f019e032c2cc8d7d1142253205ec0cf019616644878071017a25140a38855129a0534444838d063225c477a438d823a404c72387cc863305344448805248614d419d87fa829b190408e814d063222c4477835f0a6a23ac19987fa86331f2429a81350ff50536038806f063e0d5c6db4147817a251406780cb0b32051c06780cb0b3248a4487806f026a202428e814d1d19051e325890f0a3601c4785806f1d1a01cc7ba84f3105e48a409a814702ea038c0dd87fd0a36192c3e4829b09f1051e487851b0c96382205ec90f019e032c2cc84bb109e02f4914814710d6146c0378e8d230a05343f44147921e051c6fe414d82ea3b120a3d2290c96146c25d918500de3a3408e8ec502ea256a05ec4bb023a21544a688b1029a0b6c7644007921e001c0a385350a4e02f4317814d0632239c7f387f4829b243c29a851b029a46143fd4319921e001c0a385350a4e194c8e7856f06320ddc4428fe70fdd0dde1b28db68633250c7f3880a828f001c05e862f121e01bc03688f710d60c642d081dd1012051c0c48979129a0474329889711961dfc1bacfe5212d0c6605e88f7000e18bc4bc81470ea625342b78653112e232c3bf81cba43248b20a3c90f12c214748c2880880c711840ef86aa800f37f405e8063000e15bc48791cf11d615e447d4063800e243c06680630ae23712031c063121503362b791ce80c7158431f890f028e196c3db8721000e15bc05e862f00e601bc2aa8193039606fc0ee81df00c6033418c850711610c661ac8e44819b02f400381470c5e15bc2aa8193039606fc48781dd03be018c18480cd01960dd419e83790fe20d6418c4375921e001c0a3863f017a18bc2b785550326072c0df81dd03be018c16c88f9023a47ba031c90f0c5e15bc31f865b0f6e1c843ec870d00c60ddc2bb8579071a1fbc449918510ea22141ba82db1c8a422c1ad917f0952048409286af03de1eb42e28680871b44c44054377871a194c1bb8e4511610e36039806f0a0e22220e5c0070396051a1bbc653107a0d7c45841cb8c7e243c32d87bf0f2a16bc317856f0aaa064c31f865b0f821cd41c5838f0522072c22f80ed00c61edc39087d901721c9c38683771be20e321bbc8670522072c32987db06ee422c837917e8fb70d7c45e4147800e051c43847a785c247ca18cc07300de39c427a8f32828f15bc487807300de15e42838854800f001c0b6890f017a18fc31680cf0196018c32d87b70f7e1e043ca814709d621e42cc83190fb623cc47d87c9045e17d414f85f70bce10647c288ed084e23842d385a9091606f481d4319861218fc32d87c10e6a01c4037806d11360e2c1c482b11d660c6477c8de50f4e39fa44dc07100de0d5c19a831e89f3196c3df87950f6a3f4c3db878109623da47c285a709f2023422d8ec290f318fc007800700de) (ReplayFast.packedGroup 6 0x28fc1b58a6693a328ac51e835914a526ce4d18a0113a1268e4d189b29b573ac46d581791cb9428e4a78eaa96632cc491850939f162dfa82dcb3d06d62e3a82cc5c30bc140ee55a8aab0a4e2a3a80dc58f1fad2a0e2f78a828feb1fc43fa5009a38a46aa7ebc56124253f562b6845082a705d40a94fc181d241ba7d4c1bb09e2054a767c45d0b4a101424a494d929a35da248cecf09213bfe21988671d9f1d7c766c757083d219e21988669a7b34f41434ec583823ee482386df02a242f40cb4eb381ce104424a90cb00f93a9685384909d43016c77c49a587520f624d1c9a31349359e2f883c31d9d358e1af83651655304e07b9274977f0d949064b6996d22efc1ac8c0a978f2f1c5b883591825357e56f9097173d311e3258c468a9317c42f78a68888f111c2a4890a99ff04fc1a9856b1d9900c600f8031044634f467f4d4d9f163f647c3487d8126025c43e4d458126025c8a24d3d803e00c469e43498cea0d224b0c9610efd34f616582229a6b026404984529a5f18cc64c4cff86aa223a67cc2db1fa9326604c80970bd92e4e39486b495db0d341ca49f1a0f239124f3c21b21c1278e1a8821b050527761af90b92459261685a832e804f220c013494d880e35c2449c79922e6187c2e8470381ce03946a641f583da07d417a45dd9a6a184469744cf8c8e1c0c72841738e821dda019c17300661774091894d0a56048c26784d3112614ac4ee48939126276a4a6c63b1dfe25324add00909e525365048a0d0cca197c2df849d116b17bc4f345dd9d8a18f42d9c52b0a5e264a0b9c0330c7618f40b98997221e2be20b9c63b02e616cc0b980330c7627cc29889d28b6714cc29a8c3c82e718ec0b98033194a27b429b8f1c82e700cc31d88b513e200cc08e817302fa05fc2ee86650cce18f492e81b50b660c244a648b5806622d408e863b12b627bc2f889850bde34444f1495b861204740b9817d02fe16cc2eed20319e916ce3328667036a256c1298cf319de0904125824f0b6633e467b8cfb19fe0a6c6be85dc92b733f46878251049a090c6a38d310d4234ea45ac033023a1994333863b0c7a22d44f9817302fa05fc67a920324ba06d44a6c33d1cc2348245ac0330cce18ec32188b50a6e2d1c61d82d90be241c453582090bde0b2c1ee8c2a916b18ec321866713de26ac2f882d9130a41c416582090bde0a2405789e29127170c3218659020e1edc17987990ba1162e2f78aec87f7103c2088d66872f41a43d543798b8629620c6c0e722dd00ce33390190066199432f818d0b710ab630285be831b06340198589023a1994333858b1f5203220c6c033023a199432f82ad031a3a844a68b930b7216fc0e89178831b0de41cb863b22120ab40c680330c4a18ac1fd833521ca00cc6a9835f048622d492c43fb8c764424594871d1aa617d412783fa855b063401982c3055a18041fdc65f0c76185424e897107a60de41fd872718910fee1fd84d30a56357c5a4836b17350fee31d872718690de631d8cc724be3262156c6250c5608d4872418d8066197c31d818d066a0de444980d505860aa415682af07f6185469d8d5d1aae12741e9895a9127224c1bf437991261894315901b055a0dfa0c6c03311260de41cb818c86f3031c1bc48938cca197c23fc1d70b710e5e0078ea5120d063608e80c908fe00cc332865f0b720d5c0c6856f1b6e0e5c8998892872f450c3138479072d224e019816d0c76224c3938c3f09a635946b18d5509e6094c12787291a02352434e83e29127199432f863b100e0f4a393c7271ac6355420482531a011c9e200840f1aae094c681447f8066063433286270cbe3a846fe85b90b7e450c0eb849b072f470c2f44033823a00cc06441898c8e462a064c18904a6062a019c63b1a82189432f863d0c52050c0ae8033072e0324282847108fe185416582d31a521c9a064c65f0ade120423990cd01910e5e31d8d4102ba3c0c31e89510286199c7868fc106ae0d944498f04806718ec6a0815b00663a940c680d70c020e5c2ca88f5031a18ec6a0803302b63a9406b82c302ba3c0c0a1863d12a2199432f8615094a3c3422a8d3d1e0a1c9c1b28fc1015e34a269ec6672031032631d80c91e050e5e31d8667072e4064782495b9a8a256c6aa43978c5218ec6a086250a0a15bc0ae8f0302860e14064c63b1e0a18f44a882d91d663c32019c6250c5200cc06483f70a1605741cb418d831a199432f8fd69a5318f431d895123ba08341f3cca91b0233720c6c63d0c76254408e80871a82063478182d90cce406478281910312050c81d8f0d21ee19341b291a51a5218fc38b82410b421c847e08ce11a7a33742f8822707cd3f862958fe0a077021c08e8189028618ec6a0818d0cce406431e863b12a23c0c16c8f051e1a43dc1b28d290c7e16847e08c58831b0cd40c64fe598aa360461d4fe18a6232827d4c19f03613da602a90d29df318ec8694ecb8bde30c2762c63d133e14b45714ec3933e08345064ec18bde322a759c3650c7d3a8608e8ea09d4b1894314806f00e6142a750c6650cce3b3274acb01024627f2746ca1102462c7273fc3d31a0127de4fb9167141538f61ac8f870712095c71e4e79814a0a22738c63b06aa3f82734c2db2255008e011911c9caf039486244c5898a00ea726c5a303c9391e1c3829120b138ee25c92549c73))) (q (q (ReplayFast.packedGroup 6 0xb8442682f70e161c3438a90790e5e3c1c47b838b07120a3c7f6810502ee03a43648150a1430e2c850837ca18f057c08d50c38a1a0ed42855043818e4714821470780c2434a10ec215043a00ea15bc0e9056e1c1c0f350438ca6410c8044929897224a283ec76b1171405680a88b88c370d7c30d92488f37190c3cd505986b223da784cf091ffd0a6e1ac82e1247a1dfa14bc29b052e3b82806c00724550dd61ba8da89ffb08246c24e5d86be1f22515ca2b1cb905ae1af8e44822b04540b544f7896215fc27b4fcf86d642325b8c36b1fe50a0632284b10ae20a023b7c6470c822dc209bcc9119b104b6096813700751ca60dc87288a27144c3b74fa983ba49a22e2c1b90b893dc6021907c84570a6c11541d388d2074a7b3c1771f51054e0dd81529d9f03ac7674e6b8c9639aa7b2c64320b1176623085d8859b0d3c166489199fe22426bec5671af93d36231924c9e8b19dc7b84e398cea38e278ec45d218d279e19c89e691e7036c4794973807a25ca2bbc4ed0aed384e2ae9180833f07340cf42bb81d20aea029c06d00a537ee07f90c29beb404c8b54df385de47da6f4c461201936863228da0820f190c0834d7f8ace492a6bec663244531063258fce92cb15ac70940838302020a28bc63d2221145628a8516928b15844b249439882314c2bc8c4c90570fd42eb84528f8b153c6fa47a580ba3ff2394c0dd03c51bce0e089428ddb09ac4a2402b80561bb470f402b83da00ac8208693053a011c8a08dd91afa094478d46ed83da00ac37987290bb6440c7a086ed1afe3d32376c1ed00561bcc39485db22063d0402d8de90dda1c143b3829d08d60e9486787a51bb23c6c07780ed10563c743e281d91d6137a62ed82d09aff016c1d4844907ad1e962ed92090de61ca43d282511bb1037e06f8d7e839f073c8e14c93853a324a375c62f0dd536ae6d58de79bf6102420284011bd136ae6d58de7081e102c6f94de79eca10446f34dab9b563d9a00cc0191e8949c61d383d6a4d348b48509242a4bf169c2a0848308323f5292ec4a91b7902f60a580bc9f8b3f14008450f8286143a05ec36b05c202f290ec483243948660ee85290b5140a6325835f215a48643384fb5823a3fd27c0d25305113dc62b385b89e7f14ac814493d8c7624f2784d0a12459177e2e185de9b5736ac7b84395869a19d41ca4d2587a60f6402d8fb4992711ac2ed8f8093d706fc0de87c893a73c24215901b01ad145628a851f13d5145628a85230a5e30d228ac9d30a2a27524f6cd251e7e30e44f6852119251bde04786f682eb3a6473281751b750d0677083411dd149662b781f6a4af0dac52851a586ae46923d6c2e10f59259e260919e91db16841c5480f8a22259a30bc049079223b404f45c18b82185c40785e8a4ab44fc3198888a48714d47ff523d8c7e1f343e9870d0e421cd484b922d23f24922918c8d71ffd489628d8010a0ef0d7c846507398ca316c28d8c4a858b0b1433a83988dcf42a42f642ad89020abc37381d7244a48c41a782ad012a41dc83949778cee19aa156c2af03ae1b9c918834f036e120415685990706487c038862b12ee0ccc8d442ad8dce48c433b82aca4630abc8a8485d88ba2172914c1bb03c54896499837e8dcf15842b386e6a44305f4473521782fa44522e2c17b0b893a0629884870af63a02909c64320e148462339108a26b017c6ef83d88ef3016c89a40b58a721ddc3bc87410dba0fb405b80b503c505ce23485a109da0fb40b98538a41b2e7c0ee8b86a3e70d641b58bec8b0b11942d08584a0fb103c1c6907d223940ce0be88e72066445218cc1010631472e23291caa3df450422e923ca3d706cc02b81b0a09301941479048a3b308cc8d44e39869a38e259dcb2916752a7e2f985ef153d47066488ce4a37b00e413282ab08253e563398f94927b19cc49e4dc3843a370a89ec601227946ae09d8304a34b095c1a14fc786aa06c2665c3510436309a65accb50af2332a6fac1d11f8d36ae6fd840d1be90eb61d685e6929f253c6d5519d8c7a49c28c3c353230d45e62f78baca2df17bc5e751678d7604a28b1cd8b210a096c1cd8196a177041485d515f86d60b840a5852310b121e616c88790f6e3e32555c5f1155544fe21385ec936b0f3c27249b381d244fa4d1c9a313660d941b589b487330d3c1cc515781d6455a8acc44923cd161e2d18586a28b146c2938bfe81cf010c20680e6a283101c073513f85261aba898c7490725440e22e83ff220540de81b815084570c34115512b8ece409a893c59f08be3aca7d7c1bf1f5d448e230829f0d5d4476071818100f9443e14c825aa18f0ffc89f5037a06e431a0e9c4f507e105ae0e9816aa2130e8c20f4117822a045a7d7c45f1f5d43960de82910f2d43468b18fa2a19b0ebc7d150cb875646f2862c1d502c9039e073807ea04f03b424a4f6b9ff2391278ec0ed08c2124c81382b89e330d5405281b69bf737ec6f584071ed537ee1ff84031bf53c067808f1d1e3214dc29889eca17b42d485cc9890be62792843c5f1210d42d62f885ef1305429e29785351941278e16589e28f3739643cd905897b7364c6104b83980a0d7c5dd4b2f93a22cbc2f88e5c96832d045ed8359170539765bf8c2306b22f5a597c5f1145728ac59f836b172128ae1b2835f165928065a0836506be2cba4e8c9d1145a) (ReplayFast.packedGroup 6 0x15ac27184e9097a0f5c02d81b69c6738cc1cc518795c6264c2918adaa2d704746884e979d2e384a8a1c2b107b935fe6bf8ae2850f0d54143513d91c206c26bfc20d14ed04462b58d7f230a04d443885bf0b72016c2268119254d001e0038110898b001c26246f1800e1bc2263c007098d130e00384c2825b001c09650f9800e45aa3d2c0070f4943be003927e843b001c10e5043800e410a4e9c00713a5073e00381ce8dcf001c37342c5800e0b12874c007227941560039054a197001c8654771800e1dc2804c007201138560038e149e87001c7a142e9800e0ba286ec00723894076003901c92cb001c4b250b3800e4372854c00723850b0600382c09f8b001c8a14f89800e43a275dc00721dd035e00380d68077001c01d4eaf800e3e22743cecb18b9399e12386149c0715c47e24dfd8be629ca6d1c63d06a619aa6c1c38904ae0ac44974d818bde2f7a692c5ef172d29662e182db06b2194452c87a10e161cb43918e5107120e2c7e0834292ef21ac780491b9b4a2e8a488c5f11435243e62e89038be229da477d16f1741228e43589b690f7360462a484987220ee492f481d86aa02bc8aa81b508323aba2ddc56f0b751fde3d685cd07210a1e05782868fb702bc0da44cb806a132a375cd251f9518e661e90b318b9147600384c70fb600ea19bc63905f3001c85441878a3a49a208bc355148101c61e7883e80db001c09d91e0803b042c0b2400f822e0592003c01d05a637f400e834f00da003c00386eb0c7615ac4bb8070800f00747438006827319dc1ce4071803a01bc927406d86960072014c5db1ea5003e424800f0ac6007433b85be801f212400e890f00da003c6fe833b06620cdc6d1887b0052360c29a864709720b6475d800f003a0cc443d833b1b4614d419b8d8309ca01c491c83dd1222397c87c4071803a0cec6d18535001e0cc443d83371b060824714406d80da061a037c675228d01b66fe88491146003c09c811d121e01c403687f704aa14d4104806f10f63e2c3db870d05f2360c733881c9147212409f8028909337f4375801d069e19d41ce46eb803a003c481833b06620cdc6d1887b109214bc323812311de228a037c01d00e201bc70186eb06ae4a1c48d4e878cee0d3c1ce4e2d824623ba3b9c56f1e8904e609c877291b7146c716430591b60c12733c01d00e201b416392a49c6312a4311455b8ab6468a48bc55d2365244e3308614920f064c82c48ff88ba0fb246dc63709cd207648885f121f101ce05881ac805b086c8c3401d803a003c489401d9bfa00740078910803b399c00e8073005903361ac8e311f0d00b6950832d11b639643da8f8f001e21ec6e0891a803b17bc72c87bf0f2a1edc3cc85c3019a0ee42e885f10412003c016801d07ae20742d6c2cb07b9033600788ff0be220743d18917001e120c24e890f242a00a429a80cd0b5901ce9508e591cce1ed47c78e87065a17bc46d800f10f623fc95489030a5e01cc0a58907239e15bc95552a9827e1c6a743c5c31cb21edc3cc83b90ba217c410492a1065a1f0439a87b70e42003c46d887b103a0d4471e88a29ccf245c6d1407380e601c40378e871ccd4a9e0d891e50359245e9508335001e245c95092a9254d4aae3bf891aa553003c43d864711b619643db8721099e003c45183591f0e1a2c7e08188a54f0ce46c152278a363f121eec35507b9403630e85d0800f001c039806f0052489c283413982724032952c21b04a946b60df81e2828f051c73b46eb80e601c403786eb23594a8e09f835309ca18dc18152a180de01b40c7894f1b45061e037806d030e36346d1529f8ade36da743c5db1d0d4a769288633233d3cbe02f8f2e8557179c2f682ab0fc14a6e2f78baaa5332ebc2f98a4ca2df17c45204bada2de2eb2088c63b022213743d2528f86aa0a0a57dcafb251e2c1294bccd10aea33722a5c35505110ed62a5847907694a5666e8cc119522574675437f818a0dfa1f8c46b07e10aee23082ba8edf19143b744c59f12139a261c4c309894196035846b20c9131e26484c700754a4e23084948947128c30a529183e60a5412d5261871e498494550378b9609842f445fd82f240da186c4c9023508ae0e3830d0bfa08aa378c0970de142fe04690bea51f2c542bf8afc9d3f3a7c66f528d8aea15c46254f299e52467a8a3c63b228d3e467c58f911b8149ae295852714e134be697926aa51700fc071817b00f54a26047828d0d5d14762758ed918b214744ef402b9ea63b5c7a78f4700563bca86fcf4d21be13ca8c1c32d230549fe31b84bd097e40748c352699db227f46248533197d2a0e5418c870be62ab2541c5f11505498e13085cb24c5193e28c84b10ae2193a926c5f51cd5081e2e58206a49719242ba8670a47b2f542f78bb2a457095c1a3522386b21c7c82c5015824640526d9c4b909c238ec9048db2a0fb41f43db5057967e17bc59b40a18142415c3445209874e48d2096c4b910d238ec09683a709c147e65c485ef172147de4dc85ef138146065df8ba4a2d7471401d85cb0fc944462f78ad69293007c4a44e7586be42820cac1951ce9440e2ba8e5c846308c41c550cf86b20b847c591d310a61edc3e0816f037e03fc90387210e6a1b147c388f707121b74047828d23f203a40d7857303c53fb623d842e8cd319a433187cd24b636a2364c64706b2)) (q (ReplayFast.packedGroup 6 0x1d4e0eb80d685ab422c16a90ac861b066c18646c99be648da35cc49d07ba46443d18061134919fe19d81388c7f17d48754613852641aa26cc16f1b890e66016814516a22e8c1cc8c5918ca317426c8ae312060b3c632836b1d0e24bc1ee8257041239a226cc67509b230f42b58da289b30b841b584d918a215846d144d98c9a15d425588090b86318210cc4ab09b2425a016c145073231646328beb17462d4462e802d15c6086461e85ef0be230c453b8e710c26314425d91e1084e467c0ee919108e61d4c4ef461386d649b42ba87cd12c2486c7ed872103be41bc7c3421986d617bc2f88c3114ee15b41aa80af0c7e31446308a59094e12a448d919e805b05141cc8c5918ca2e8c62e8b511232184c61e856b027e17bc2f88c3114ee08641e883cf05d200b2309c35306d624642f785f1186229dc2b68da3015e18fc6288427231246443048613206e104c1ee8221007518fe6ea8fee8733051462e85ef029630c21bac4ab0fed0d2633988fa829719cc24e85650b7d05160a2882906ea05144bb814506ea052c364839910d60dac81085f505c221640a189370ade3ffc3da8f8f0cfe0d242b0856d0d223ecc283850d0bcd0d2649b836b1ffe1ed432382e110b215bc7c7867506921ae431f877324da30dc4eb85f1134e29bc8ce8adc8ee730e44ec8c4d02de427a35cc36b204217d449b856f1ffe1efc3ca87b51f1e191c33a83490c7e1ae46268c3913b237246d18ade8d730dac93685f10b5e29bc2418d868693191c1a486b91f9e275456d89a718691ae64ec915f188519fe1b58c550cfe49b435c8c4e873305141ba814b0d920e641ab886b0ee50e6633a82d307311dce5cf8fff0f6a3e3c3e4903924da15bc5ce86b917351b263238ba5187e0d2c57289a710d6278235cc5610c7f24545a691d086eb051431f83748cff276c8af8c448c7f0d3c49e4375828a052c31f837506d61dca1bacba106ea2e64364852f114518fe5d28c3f10d627841ba82e10a5e0d2c5728879202a048c6258c5305ee389c385819313e1052e0a2814b16450dd61ab82d32389052e5a9886b0c822d1c1a58ab6828b2efc46b814502961e9c31f837517ce40e45f18fe7138e14d492189370f6a15d48e78be486eb19fc1ba81351fce22546db8691928615d42bf8c4286eb15ac0c38869023a04fc34889d913260dd42d08cf88d233ea456f884d02ee33e233fc2e10ad63e2c784867f10a61edc0b78fa90e1a1c846af924906a604fc7fa463f91ae1e9c1708bbf028a052c2b586470ce6044431f89c722be2f8c8bb9197158e047434885b88c7f19cc170856b0fb6201c4278e710d72465c08e85b90ade18fc4b0837502ee264a35cd18710f626044ea820d0d7213bc7ed487b85c2457c536820d172d213e09f8cff21de1b8a403c67324b624da3edc56b13b6457c6229177232e2d2c57047a7977e235c0a2814b17422e1c3d38b9f20722e6c7f389b7241a213a3d3c56b0c8e19cc08889b70d92148c5cd9177232e2aec08e85b905b21a4617b856f0d221c2a364c7c90ade36c4692414b974a317c5f6814b18b61b2429a90731fce2782364c56b1f1638043db81dd0e42278447b8135032606c47e3835314f2397c572414b974a0b84339811113c2052c2918c4b22ee465c572811d109a1b240bb820d0e1d052e170864710a638040a5816f189623e48bb8ae4828b235c3238bbf166a201c5a7887b028a3c145f389370cb640e42b785750f6e2f8c5f287210ac21e9c48a4145828a30e47d490390cfe30d46db856f0b4215d49118c370326158448a4145828a149c78087db15be30ec38687211ca6422c6c58a710412095c1aa8e488fb70b841a981330fb618fc0a1833903151f6e0a2852705c2191c61d87db18ae15842e1853d18991f6e3909249032617bc2f88c2d0fb629c261dc7b72301051617086471f1624dc7c88f0910a619fc3db846d037e05bc7d4915f028a1c8484f87ef249121ee61d8be918aa21ec7d4867e969f2efc46b8b4f16692e5e35c81770e1d2d3e2b38673253e16e233fc2e11f1624dc7c88f0910a61edc3e0846d0e421cd46c59249215a0a3433f491b8ade0a6a403cbbf11ae2cd45d08b99100e246c5cf87c9207215bc2ba8b9b173a158448a91d1169a45bc4f38abb12b217bc08e91b2969b398447a8506900f19cc2b385ef100e2e5a59acba518be2cd47868f8b0f6e1c842f885ef11ee29e4619819316930d545a2c0af0ada06ca59ac6730ace17bc4038c32934f14bc71648d7977e2d4c5a78b23166a2d1446b8b4d1f5240e44d38fe71691235e5df8b5316462d142b5863b166a19cc0888a2f156e0fcc46b9197169704742dc856f06e92d1659a8b4b0ce6159c2f7880716892d1e5a391c31c5a269a5a5ccb7169a397488190390ade2d2c2f78b4923a2109c5a251cf86d63e3c83c8ff30ade473c47b51e192c2488c2b791cf832607da878c56321e119fe074867e945f33fc09f856b145d46ce6888b9687af0f5c05791b2a38b19dc1cc51c3968e14bc4d347738ee636da40ec56d1039460632c837d0c8e2d4a5dfcbbf166a2efc8f98b86977f46041ac8bbf16a5380e28d8e029f1b17c44c04a2fa1de138a46bcab7145e2c8c7c6820d11ad0de625883789f1b2d444d38f8d16910c1675784e284330d442738305097e12f41108219007546ce2b581b687af) (ReplayFast.packedGroup 6 0x1b419c8b3b06ff2ca4517837e965311ec5944b3b80da0ce423d8e0b165315b41a98b28831317bc2f889f31306290c0c48a3096530d2c036802d06f618f45978253223e378a54fca9f130217c42f7839114fd2a7e4c08391145b2a7c63c49f38bde17c452b49e791462a442f78a809227066c17c487d8ade17d494e47f18be21fc2408c35105111f5650683c313e516fe2f88be688f723d46fe842980722c9a036c35300d90ece1d9836b06ca2e221d9cb2506be2cda150cb2f1e7101b603685670c7a468a039cc130b7d01b6039806d205a15b423d407380e608dc0b1c025006e00e42098b27128610b421482650542030406880b1094a244c7c981b280e701cc0b183b30ada40b403683a71c7e182422843b3876601b423dc87d10210ece039816300720ecc6f982378436279c11b416381320ebc036407382c601ca183c06d06031724175d1bd1ba1058e3018e3e828f2f4c60f835916f501ce0a380730faa18dc4f386350c7a18c41554147828e086c11b414786960dec1a58a2f0c7a181478083d3005a36ac1758d95060e0c0406080bf025e18dc31887e102c6051a039c07321c204cc04c806d075211ec1a582eb094a021c0c8407380e617944f149ed96522f1a039c09900da01cc8b083a906961814175c02d049a36aa039c09900da009431882eb00e617941d492a306960dec4f68a2d028f18140a34a2d86f6381a0a3c34b1b56480c1288243049a3cf40a38e0f14592ca659d836b16522e321f3cfe51fc20f9a181c303192126064c085ef0be229ea4eac54913a90ede21683b696d337947ae84071ec12ce67278e5319512c9e2e48df290432da459c835f06ca2c9a408c8111041394e1df83c3190d393e1e083c318d539362f8898a9c9343a44a149a98bde26a26f1cf5f1bc6101c7ad4e2d81ea0a22703cbbf1e7137f61fb91ff11ea03541024dfb83ba42d26f9d1e30bcd22d645a8a0c9baf42c466941378b2204da6e9cc990985374621285ec9b8b3bec2aa4137826e3d42671c42b22d10c0e1818cd70ae23312648c30319c504de64891c1026e15c46634da39dce19626cad1d5011201441834c7f99420efc63f4d5f87820f0c53d4cbf87820f0c633438383ae0e0a62dd10d151a14b44c547c78316480a2d8cdcd1e56101c79345218b621f1a0c3c1871db214824fecef302f239923e3cf470f8e37624a1c5e90bd6026417c483180be0f62341c0dd0d0509be7638e1104de3b82348c69112864a3462d47d781c6079a1ffccc119a215fc675401980320ffc3eb8dd68a431484299851913f914865048521197d16c62d88dd7080a374a2d8c4090b6116664188f40890312042cc43ffa47e0ffc6e84d4581aa41d2418cdd908063d1a2cdd1e71062166c2de49fb8a6e147c4fd49cb939614d42978c029a7b0ee4104900c91733f9c5b643758ed60dd240ec8b90722047440e4cff897220fa142c097012634f41424cf99a8a0b0473c80d6997b082471e4cb785961ae265ac135196904463318110996b159c1aa81b7015634448c2901f10e132562f78bee9397272429389ca98d33b944cd41898c8e19643da871505c20d6418981770311318612b8d8a989f1e8c70a919093e3048c79a458587421612442c9f1162908de165823682d303ac26c407382d2468444280bf00e5296631e8a58913727342f8897e846f0a0c14482371135128e33984a2988703b494944f78c9613da140c51b05011bb606d86ec8b0f117c2c348bd81d622f25f6c0eb17d92176071885c936b12747d841158636045244bc4bd1369042608488969877116c77f4155807a055261cc0e5209130d60828ec483d3038c0f447ef838a1fba617c03f1bf5274e26089d28b0b101c8f74319837e16120bfc17f063130b607490e497ef06fc8ab4587837e161a45ec45d11792fb60df8e4c97cf47745f2d1df24d614c45444ba58a5614dc4fa47f587860f045d3437f8be21fd206fc08b01bd031e063837e903b0ee440e4b9d826a15ac7e349ab9172232484087108dc7198c141416782ce221425f86e291f723ec293853513552e5e50789af06ca273243ac28f10e90c9e14783269147381c4514b878bde2d825b1d08b1ca22cb25a8c53f24c12d061aa80ab1b8528065008b40909b393c42648fb935a14bc5b14303996a15d465e42e9a14e23ea036c2e9043e085c03642eb8c6e0bac87d42e986a64584183813b05d101b61a9806d05d20c0a162c0c1017e030c1c182c493a317c44e84b4f86aa38f25a6cb3f16ee2dfc4d78fa91659240e4818aa496971c2c38a8fc2968f3e2c3e087351f2211b46f890d5166b06fc83549418c8e0b644a04b239fbe48cc0b78df0958f14dc29589ee9577275c51c4ab785ce4582186c0a908a5016602c805d036d055e0ab812b061919de2b386771f992abe263855294b30d4c8bd49f195820d7c56849db9bb2390c0bd8eb08933128424c80d693af3ffc3e087350f6e1c841af92311c3242b24eacdfd185d269e3398110934b2abc2f98c8893032a2c2f98c6892ef298448dc5f317ed240e2f98c7e91f7281c29389ee91f317bc64648d78be22a9a451ce9f199121ee8f580b1126521e6260901a840b08142f5484f817e3dda273c05109cd213664a8ca0900f16640e885588ef311443bc84528fef01b40db47db9b2a138a3d3c6410aea3f223b9c5371895))))) (q (q (q (ReplayFast.packedGroup 6 0x29c15642c5a12e3ed4722402790520d3c013828501a23b9c5a0886b07a63c0432b87bd0f3e051416282cd0fb202246a284a51b0e379c2fa85df11f10b3616287d906ae351438e84a50f9d034643582cf0cea0d3c2b391c507e6189c3f480d1059a029492940d18ace034423f80d6894717c452240278a9221ac169908709463c041e98675004e0b1423d863f0e621fb42f88d5e8c7f189c6ad8d710fd2094c2528de68947471431f834f22f6189c8e285e909461d2432846e796f614c45a945658cea0d34186427fa04221f43e4427d877217420cec5c31b4102a6416849d0ce61594213830d1f96114c02d80a904fe09f430a92550dce06748744601943e0c9451044998c82191c4a943758cb21edc2f88a8f207628f4529837515450c362af84271fba18a4313855322ea49440e8860121d212641864383893a361c30087d9070636c21bccaa7146e2a4c1bc8a9c92a717c451e46b19c6a1ac44a949618976257e928919f0bea45b2192c3c3064921560118854929f41f47ff49039fb2396247dc53b0a19122e07484d88553089c83140d181a20aa424548ed805a237238fc3c30e3d16ce2d9911a91bb17c42f78a1c80e312f4038410980ce0422468c56703611fde1a987f687af0d541eb48cf81d63eba3fcc3a3187514763fc851c832b149c0ca4403880635a245fc63b21e122ee71a8e550f4d222e2fa88dc878b0f141e08c3e90f72894421c5f315dd20be5c983ec902332fc63f47f9812a02642ab47ed9dce195c3db876b153d1dce51685f121211cc61a7917c8e3f14ac92246f99c2a2aba358c5f50ff1148e35885230a3e2782358c77313fd0e76258928286670d3c199839c872b0cc41ca46918ad604f40db46518ace0d3c43d4139866604e231cc5911ea23d1c7a78dd9080e1a42297c1d503ed12161968fe718d10cb6196853116050ede4c2914c856f0a441c382b686ff0dec79c8f4713da2efc1f48a0086c70a5437c432d95fa147c56f4329974a30fc29789e0864b14ac1c842378bde085e2f88a3082cb05944a7415fa18a0ca209dc0bf1da1031e32382e1108503167158ca8805b00b419680c702be0d4c1a5802d19960cb41539183184e04ec09782170189031e0638ab683133b4c632415f8312057c1a98ccb046d0c8e64b8cad07d230f2190cb390c710bfe5ed8cea82b3056419142e9876e00ea10fcca90a5233720afca8302be332c016421b808245020b1d0771529031e11e80c6818b0314175415f82be062410d415f805a06244178189005a0ba43288163018f087c10b82e7069618f43298dd3064a0c842e4815f018e40720b1c485031200b41748217043e0dfc358851508f60bfc1a5863d22f604bc06282f9203a0edc0b185f506c51ac68c1802c8ca308f4174448ba1d217a2242c2a700590ede26383b686ff233c1ed8771164d0d8e1b0822f114617c44f34361a10e26921a8c23506710bae17c82eb00750ce66f791510aa90c1e01d842d0dcd0ba60c48ab70059031606280c719320594932421b86a615b4816830683130cb401641498bde290a0a3c49d248d01b6170835910a500b652c806d06960ce40c4821b0596278c4088257005a2cc44d18a2b02920ba40a3835907ba2e1a0a3c14703ba14d413388d511a22ccc323836106c63e846e587bf0f2a0f745da85af0916121482e42e986ca0d7c2f786b08293051c4d18a2b02920f743284149a4861edc39080af05d100b60c489e304ae099c036834b067200b41a88ce517a22de44af8c1d1412258c3268f8705c21cc439187250e421c643e9872f24fa0c4c7f98dc107160a740a4846d20d50d46016818913c6095c036834b06720d441bf8bd314162dec323888b1a990dfe1a5806d067206244f18257005a0d44133864106fe1c7c3f6888b145e23ea445cf8705c21c8c39087190e5e0c4c0bb838a8fdb19044d690831f0d1c7e0368339137e14bc5178bb886ff1f248108fff08da1edc3e087210e6a0e2c1c480e905260ae4380837f1a9a0d1c44590be86ff2cac45d88bf168d0d4660f8b8f167a19048418d8a805b01b41bf818913c6095c165821b1022097c1a8888f06960ce43f6871f120600b447689b10a5228bc5b348ed8c9a23b47c3402d938614cc016471f97ba28545c281dd0e3e3e1a481c0af014a48f445a81dd07161cbc39687330e423e3c3ca8d8b20ee23245b989d316dd1fb66108b4318522e543268d8b0e4a1f4c93686710cde30642b785f5253a17bc5fd437f8312278c12b82cb043620441a8806d06960ce4057837f0a6a149c3f68903145e27d2481c5350c8223b48fb8f8713522d32476c7250e421f4c39788ed0ce11fb60368339069628bc4e5437f86fe1fb44818b8716fd240e8e98d4d03ba27123f6c2670f9240847ff857b0f6e1f04390873507160e240ee81df05260ae438091f71c7a0d1c3f690be86ff0dfc61186518bde2ff21bfcfff0f6e1c84174d0571b1647e20c4c34b165e06220a3c1471ac6416a0c4c37f15060dfc036834b06721944517818905d119461bf806d06960ce432889f312c23b9c32d87c10e6a37ec1c546519dce196c3e0873512ee0e2c328890292c317bc2f88a808ca3077485c437f80da0d2c19c8b2906fe1942493c56d084e249c4e9465199ce28345be8ceb184233745ea865103ba25844ee856f0aea17d494e8cd09653) (q (ReplayFast.packedGroup 6 0xc0e7c7924a8197032c4518cc2844717bc61941fb83f600b411142c38a363882132c3f512e243cc228423b826a04448b842358ce649ba0d6c4fd0a0607f20b2c7b70f6a1e047c786b0826f116c21987ba824f14048d040cf808601f40c680e31d39032e4518dd680ff03048a4402981963b6403f8ef3024e356c29786f90052033a093c309240609441268e1f1e361a8476b40299ab614bc7798309005244d46ef8f4107f23d1c2cc83a119263d4c3038255241e042c85740299de6466c2b590f3046a3d1c2c886391ea218140148302819f3b647798e4321361fb42b083b11e8e3ac4093813713b605bc90180cf1ced04de4f08a1307d227fa093ce43024e480c128824d1c3e3c6c75c8045064d049e7218eb1061237644ed803f25161a4c34a86c10d9a4104818875521c639dc4708e9302021f748408daf024d033e47081ac819701fc37c8165023a061c09b8d5b0ac214bc1d88f47046a44d41918f410642033c2cc80510195033e5718c4918b2033c5d1423586121f6c261831f067247c41618089241d05960c381370fe23d1c2b083b080ff01fc76c82431bb2019411f8f1b047a356c119823504ce0d541448165034206ac7588e93223e19ac3e7808d1e9e180c6f48f5282cb390c0b283e30ac21fb211ac07f1db2090c11e8ed7047e3c6c11a82331bb20394132906f1e25059644a856b10e2138c2c884e921e612fc7a8863913ee3d640b2407f8df2108c165807f0476480c2a5407f830e0b2c78d8267026e08d41198dd901ca20ac2b08b410762131c19c8f3905220ae4382869706a244d47a08599008601fa1a8c233098e1584744813112ca0d4424085e6905704dc1aa856107c5108e1218187026e08cc2118a828fe3225472187f10645108e0c3855f07623d1c27483230fe2390c21191351dae16646bf8c5c8fe3195474683e91d290f8e89e8e7707c606ec75847ed8b223d444fb8afb024627e464f8f15194d1f66761898a8a5f18bc29743e39cee37641848d8d1c860f8c07f91e88f9f06ec0dc8e7711c23a4a37cc34f066240ba273c089034a139a240c6f922ca12023e5c3551f010ec68cc83f507f20ec42a947a38ac604b23a7cad303ba26721a8c633098649941a892848e931f4c84646c98f4646441dc84191b3d1a4614787ca8cab3c7c571421585da0852103c56b027a3cbc272420385da08cc0fe8203040d14be31986370d91130e470852f098518ae1e18ae685d3245c09e813105f20ba2300c52d247513a60388f4307a204f427445d394f2083457245bf87ea20ac22a43c5878a3f8a261c55d0985085610a92628a93467c928913f1112213c0e886f08313062467644c38976371224cd2590ce1121624285351db9108e02e8222840b108c102442585da47621bfd14f08a50de6627860908250dd6130851c865b18ac7cf412b825606da150c0ab0d21056e128824d07b905561e183c117dd051631b84c2805700ac057835504ce15b401382cb07ba0dec0a28605223e092c1268d5d1a8e33f46878d53053e412a0a2c02b015e0b2c1ee8215041224bc5a0802d06aa15b43d19191189e0ee420c8427084a179473386730ba639cc3db81310f321e040da85d10326187430f85c30a8e45cc584402b828a00ac24e8027005a0cf415041458056051424e81550a6216fc28f8fe70f9d0556013802b093a174c3df87950f6e1c840aa8427093a120c3029251253a17ac319856f04ae45d40c985f1165e169c1a38a4a82ab00ac013837b093a174c3da802d02b60cb47f3859102aa3d8a196c0270056051424e85d30f6e1dac386849906ea17c46db86010a921d2484b83c3064a1d3c6b390cf14690a860a287d90fd900ae0a5802b05420cb43ec8144865b00b47f39185065a2dac25385f105b2041c53a851f152d0a8601382a1005a0cf41bd815b1e710a860158fe7004e04d432a865d0f6a225c1fc8ea3005a0dec0a283790b220a840ad815504a62da20aacafb0be205548e443798c7615b469784270976459415589131b890a862c880270cba1ed41bd815b1d563cec79b8afb0b4617c41bc415b804e2742015c02b0fe2009c016802b067a0dec150402b8b7e00aa043c70d0e420b12015c37f0ada21f4043808504a2094c12682431ab63d3c76b8f1b01da41bc78980970056180c87485e50cd6056c22981a9031500ae209802b07b2457243ec02708f60dec0a28b2f1bc50dfe013888704a60934121887d23ae0dfa43ec41310f9221e01385d30f6e1dac23d837b028a378c4108d9113d921f61fc802a8bbf00b43d180af06aa15b468885df03651fb6013837b13a23ce2375c4270dd51fa6212803a8fb314dc29885f1130d1f3e2f88a92804f00b4013451d8ac244a428e4749951228cc522893706d615d413f8a868dcf02bc6c7856d069e494a23fc0711e85032e23f808880df0d3c0374027819618ec01386518ada487a31fceaf066d177e0868ccc8ba70df432e86590c8e1b9a065c027019602bc2b689330ba61d24163892e8ba7009c06580af0ada0d3c1638d8f07260cec929447f81ee39ea0aaca9106f1032e013847f0ada0d3c8c9838505a621ac2df8d5b1a9e092c12082531a6e350c684804102aa0a3c0728d13057a02b4382869701960c046fe83d90807100c6b84549948a0c94524447f804e0b366d8849d110e0b4c2e991c51f8a) (ReplayFast.packedGroup 6 0x140c0c190c483f71b5c3b38ece803b001c778845d1d3203bc7088ef3075602fc45e87610ebe1d1483487ab1c6e074c00483ed09d613c473281830039074e0778e110227036404f40c39d3203bc70880071de2036421e8049117a471c3af407d9d22004e3ac8eee801b03bc6dd8eed07560364021807d0d261a7434b8767000e3bc43a08f1d09d63a640788ee308ba01ac1d580d910ce1254777859d0f8a3a4404681b913664a2444340038006001c7788ef50b3e3bca001cef5001a3bb40018e111d32022c03580071de20eac4678013000e3bc422f83ab018636ec07a8ee3051a3b842a687610ebe1d143ab85e51dde0e9421b84f32396107427a80e79d2214ec0cf8e648187001c778845f075603640618761087e123a061c03d07561a5c07340139dee004c77180f51b763a6403583ab000e3bc405f80c30f661d843ae869702261e2447985f90b0e05b40ba817b09d621f2089c3ab017e1d1434b83f103a623cc2758e6502da05ec43e40c39d32022c0038ef10756233a009c08b00d6001c77883ab0526233c74c4003801a3bb477a80031dde03bc6dd80071de23bd41d580c300263baa061c45f0086252a009ceef01223a640788ee300d6001c77883ab00263b8414688ce8027016c07780071de2004c061827b03f5030e6dd821b1d8d004e34e87670025000e0038ef108be0eac06c80030929004e1d580071de2117c08940039d3203bc6dd806b000e3bc422f83ab01b21d843ae8745112e2fdc00190bf002605b40ba8e9107da13ac470400d9dea00340618eef0f1a384444bc0f1112d1e3677a800d01863bbc3c68dbb01ea225e7718293051a221e77b87a58bca3b823c6c0071de2117c1d5854d0ec21a5c4b940c3800e3bc422f83ab0f1a1d843af869720d2030c77180f101ea384474c8dbb007a039e88e8ef28187001c778829301ce38443f180c31dd5039e0778dbb1dee001c778910701ce3baa3c6c3ab000e3bc406c848f086e384407890271dc500360038ef11dea117c0068e1101de15346dd8e99000e3bc41d580d900061ba60c08ef2800701943b0875d0d2e2fdc001807c8a9b0eac0038ef10227036424a400d9d32022c0038ef11dea117c08984eb0a9a1cdc5fb800d07ea3bbc21b841e8a9b0eac0038ef101b21d74247843709970fd477741139dea06fc04580071de2117c1d580d909961e5c3c6875d0a76123c21884370225132e1d580070b7a24321d5c0071de23bcc2058eeb080a06b677680c381861652089c50d1ddd03e620784091dd6441c7764007800e181477b405d8d2a41a46ed40079de6001c77580f91dc60a4c07b8dbb00ca03cc708803d01163a6406c840f223a1a4c02e8ef508da06fc3cb405d81b203e407b80f31c223a640038eeb1b7600f4207911d02261a548348ee3035a3a44376809d02fe3b841338e3700ba07ea0d6c69520d21a4c0038eeb01f23b8c14980f71b7601940798e11007a022c74c80d9035a1e5c0dd8e65013e10e477781ff8a9e067a0d6c46b08ce3bb447a8eee82271a5483481131dc5001e07c8ee3052603dc6dd806501e6384401e808b1d32036469d8fab1dda11ac7798409223a1a4c34a8741185a1e5c8348ee9037e06e40dd8ef51d2239940038113a1ea3b1a003c11301ee02ec003819111822384329831b035a432a003c1130176001c275850309fa0fb41cf87a4800f044c07b80bf01761ba408a831d21960eac0ff81fd000e1534265487d803a38da427ce991b7605d40bd91011c6d1fb605787ff06ea109c92890370bd618cc31a86270c5a097c44487ed21960a220dac1b504ae3782415c35506fa0d7c3db87c10e421cd45a283890562064c915892e900b00b457b44c986b21f3a1bac19b09922222055c35505120a0c05583748fe30754920417182e20eda3f6c56d23223aec2a940d181a22f623eec2b104ae4a3a3e7cd11023a425c385870d20f21cbc6c1912c81a333b43e780d121161c343f640d181a230941af87dd225a1c843f6c72f0fd91f7610487dd0562095c134928f15611f760688c2506be0e2416a872f04121c84896825704e22ac414387dc8fdb034461290ad0fe244ec13a87ec8fe3034461290ad04da1fb655883550fda1f723f7c35f015e1fb4397870d0e42425c6df8e448fdb42b41588b4507ba064c7fe47dd8fba322a3ddc6750e6103463e780d119c21fbc66a87bb0cea39c465686f917023de43f640d18f7619d4738897514b203423f7c7bb19ce25d42b28ec08f771eec55847ed90d628423eec5ef19cd1f3e0168b1c8f7717c467347558ade11947bd47538a9e2012382d00f013d1ac623987528d4317bc4ca46398be225ea303c08f22950ab635982ac8bb709446ee85db047e36ea2ccc53b0b21152e080853f0fdd121624289508a47386434544d79b72425a240c70d0ed6135a0e5c1cb20ed1146240845089af0bdc31084d68903311448489051896311c5cd848109863122263c735169d130e1af8e751b5e17c438e8db70d1603a40df88ca89032e6c16d8c4b188e2f8c62483990cb244dc2f887b7041229b41988721069a41348d2889c88a300b456d44238a4624a419443cb8cb20df41e543e398ca2fac1af8ba28797190c63143b18af240a21a8d25714750ce6219886707460f2a193c0eb09290c8e147822c863f042c1d587a4821b06dc0d9810d11a5))) (q (q (ReplayFast.packedGroup 6 0x60c74c8e650a0e06ec05183d51eda0ea47788eef080a239c82284f2814706ec779807f1dda001c21880a31de222f482988e68147007401684310ade3bcc03f8eed023a1104777886b12a23c140518f671fbe1c2c7c7877f1e19028e23183a51d9a1b0a03fc01d008f017c869401d800e00747788ef30146011c03f40a789d613bc1fe847d1de9011e00e8ef1008e3bca051c001081610447758dbb09ba137c09a84e680ff04d44ec40478b4a3a6200ec001003a011c775807f1dde0e8c8908f6d1dea3bb426680071de610040b98e9880ff007423780471d1210bc01c802512c9011e00e800122423bb40358ef309be017c0038d3b1eb201fc2528f6d20aa116423a8ef51dde3bdc276911f0c2247947718e110526014c6dd8083049a3a647328ec70376037a00ec01d1dda3eac023407184e60eda023cd3b107e18bc31b84b921a100760388ef3003a3bac41f8e890972011a00ece991de61334003844d0882384477783a5003a020c6dd840900a605cc27587f11de9020e0c18fa680a71024029401d88823bbc74c8ef3086213340008e65010604d4204801c810713c41d2800702e613cc86f8ef50e8e14ec23985971f7207443798e9080a7256c47940479f463bb4200845109e213b47328ef503aa402a003c0071d3100760d28dba80270384752809e801f1044779400d887a185a003c0071c6e05f477940078dd236ec0b6800124e9000e01681408003000470880f11dc6003477a8e99000e3bc42d1845f0756000c89586e080070004708800f01e23b8c077800d1dea3a640df80071de2168c00180d9017e2fb40f1838702da3ba418d884e8003003477a8e99000e3bc42d1845f0756036404580fd091e1d7c3ae876320d21b7c5f6809f0002011c01e8bf71d8e36ec1228ee30566028a007c0071de2003477a8e990b4603bc06c8e6502ea48a436e8697026d00360078eeb0006004c74c80bb0756001c77880d9001a03d40778ee31c2210f43f186a50d521b7c3b385d91dee0ab4774838703ca1694779400d801a3a440078eeb0006004c74c80bb0756001c77880d91b76030c06780430fbe1a4c34c81e11c221b3436f80f103c63b8c2ce838702763ba429d8115032e0414732400d801e3bac00180131d3202ec31886370756001c77880d9018234ec00e8dbb0186019406787df0d2e3844078800d014a029c77187e123f63b84777845b251100760078eeb1d320eac0038ef101b203d40778ee31c2210f43f1801d0d4e1aa438487670bb23bdc1568ee9070e1b4a007cef3001e020c6dd80ef1c22000c0098e990176001c77888e70dc21d9c0878053074e0ea47768eef086e22f2087c0071de2003c74c8003002602ec2d280831b7603bc70880f51dc6007446240bb837a06ec77481151cc9014e0778e11000618c431b80bb1a76011c0228ec71c6e043c029400f9d32004c00186350c6202fc69d816d02ee003c73240839d32001c77880750186044c73281bb01063bca0a9ceef012230b2089c0030026045477481131d31030e00980030c6a18c405f8d3b02da003c0ba401d800618c431b80c11a76099c13581528027001c77884eb003a3bac0c080c31b76063434986990e821b0436f8f1d1dda14047798e6500263ba40e38e990b4a2092061c181003a3bac0038ef101b203bc0d68e111d323bb42808ef31cca169406186a50dbe48a20c0c1811d3206b477685011de605dc73241ad803a3bac0778e110092001c778843d09d63c743a1906903a50606275801d1dd6001c7788dbb03023bb40218584830314044fe41538fc23b82041c5a5010604de6dd83ab219100760038ef1003a11747768461220e3bda00ec01d000618c431b81372412142a09bc0030636408a009ce99037613ac1d580071de203640a987a9061200141bd83850025007674c8ee9022636ec07a805507263bcc0898dbb01ea3b8c1c38291037a0074708808b09d6000c1d580071de202fc05d85a5026e05b40be81771c6e399428091011dda4374035839f105d04de04588d90d05044e0de801d1c220eac0038ef1007a3bcc2d2911d01071a6436f8824803b001c77880ef01e236ec7718e99070e06f40418ef2802716940c090d72239000e0038ef10006044c0098d3b08c2117422d8ef71dda3bbc27d84ff0bc5004e779801d1b763a640c080071de21694759811309d6004c7758e99003a36ec00180071de202ec69d8005007e010471b8ec7026e3bb442e8e650a0613f418f4137822613ac74c801d1b763bcc00183ab01b2140473281bb0bf9044e779801d1b763a640c083ab2192001c77881131dda1174779801d1b763a6434e87670c1d044e0098eeb00060e9c89740139de600746dd80131c223a640c080071de216940788ee300060eac00680cf0d321a7436f8767026e3bbc2a680b70fae0e141c38ee921ee1b1c1fa401380263a6207ec007087e3bc2009c01d1b7600f477980030756001c77885a5223a060434a869920d21b7c3948e9101fa3bac0898431086e004a07ec01d1b763bcc01e83ab223a1a5483480c3800e1f8c778401d81de38440038ef1003a3bac21e8ef31d3216941d580d90fc61aa43b38496803b06b40778e111d323bcc00180071de202ec69d80c31dd6015400e8431086e3bbc1d483b512161d4c29d8e91037207ec1c781971c6e03f408283371cca) (ReplayFast.packedGroup 6 0x38440418fd70002415404f807b1c22020c77a84451de6026420c91291d3206fc05880b51b76038c03040b58516013c6da803b04ce097c0f590371dc2096c88280c0816316840028e37000e0e7c1d483af1dd63bb4269840109da02d204fc07b1c22020c77a844508de3bcc0028e37000e4294286842f1dd63bb41cf8e9909a610040b94083888a153c0e88753006e3e4a03dcef3000a38dc0228e9901ba01ec0068ef501063a442a78fa51dd6134c0ff8e6509b216742e340839d3201ec77a80051c6e003477981010372026c0ea807d0d76485c0588eeb0db63e94367910a80fb1b74061407b883201f40028e37008a3bcc00380011a7603740df85a1227200340f1843101761b7477587450aee01ec776407d9b76036c030407b88ee0fd428684a51afa156a030cef31dde001471b8dbb007e001c03091271de101867798dbb000211bc03084a5000a38dc01f8007086211142208e111dd6103c03e40618b3a3bcc0028e371b7600fc003807b0d261a643a0877b00c23bac20784d30aee020c29c40619b76018476380070002184424e86051dc63bdc07282931cae1a6c38486890572384413391e680c3001400080610936127404f83d31292008c18240e19d8e09cc77186110019027e22584a50ac60f4a00bc3a905fa1432009c40511ea3bb2006cef101c2001471b8045000e3bcc0098eeb0816134c3f1800d0d46005c8b340139de63bc407080051c6e011400983a701e23bbc21b845b013e1aa43b384930b3e48d477a40f191ea004e7798ef1000a38dc0228eed080a117400984371dde0ea474c845d000a38dc0228405002610dc777843101c2001c2d28ecf0ec61b7c0f18729037e3a443a98ef481bf00143a6832a81b3101477940cf800a38dc90386c320d210ec3d540b1800a38dc08080071de602c488a8dbb01763baa061c00120aa11bc0028e370da242040618ee321660a8c1a040c3800a38dc08081b90da2065c29d800120aa030477b800701d2078c779859d1f4a3bac0028e37020211bc003809b222a168435b8ef50e82164c7de84eb1dda11ac90540c1800e0a941578ee301023ba205dc3a900aa0c2a058c0051c6e06e49108ef10136038c1c6817f1dea3bac8308fa51dda14ec20485c4813706e40028e370202399404d8dbb01c630bc0bf86d11dd6065c29d8fa4813700140c58e651c6e04040038fa71dd6445435b86c112f21bcc041ceed09d64332040c0e921cd017e2bb8f572229014600380011c8e0e1c15b8e1103ce099c8ac81530db101262768ef2801f001c0ea80811cc90026021911c800b34ec00480051c22000402b800f000a384400481a91a763e52007c3f301610016004859d00923bac0028dbb1d32017c778800f01b6001c47980510d323bd436f91ac80bf020c74881a31d3200146dd80491dd6017c0048ef3012a036c2ce80070002026c9388eed081223cc34a869920d21b7c0f1838d037a3bd47748473039e3e2477086ed1dc5026e01e80db1a7610c404f8fad0d4a3bd436f838c81073a640028dbb00923bac04d80090ace167400381930e5206cc36e86630d2e23cc9378ef3081201fe7d58eec800b001411a8008800b01247758fa7026a00140238eec800b012477580831cca001c004859d00fe3a6491486db20d21b7436281bb1f4e04d477984f102a2001404f843107a5028e77b82931dc50126024807f81ba3a62024cef3077200242b38d3b00fe399402480a31b76000c0c1892902ce14bc27040a39d2200242ce8007081e23cc34c86df0e523a62024c07f1cca0ee40048d3b03463a640518eed08020e84024843d1de202ec6dd8f711f5a3bd205dc003030624a447040498092001c03e86171b76133400140a39d3201fc7328049001216740038d3b014610c404f86a50dbe078c0df81bd1dea3ba4280847d024e045418e8fb681473a6402480090b3a001c051809f0d3e1a9439b86df03c602dc0df8ef523f6442477740a388720304777407f80fe13ac2788eed001201242ce80070176027c05186a4817710e4265407f8012012400380bb0e8e1a9403f809f1dda10c421c8eef0a1a14ec0608e91038242ea060c50d001234ec0d1855a817700242ce800701471b7c040d2291d3101fe1d084010092167400384f907da13cc77880b708d63bbc77b8e99118a1834771826b0f4901f647980db22a5014e3068ee280a303ac003803d11e61a5434c90690dbe027c8e68729086201f2001c10b00a2060c001401d8b9e3b1a004c01d1de6002477580531b76103c78683e700863c046a0811d000e00b404089510d361c2443b8f0300fe3c141698ee30be2039415f407f85b22d2c7ef4053803a3bcc1f380531de200040048f0103063a6403f8f6d0be2056c5f3407f9de63c046a08eeb00023bd491787fd0b4244848d483e7005631641e18ca480a73bcc74c85a500123bac205801d1e02060c73280531dda13e422e87450ec20c9a029cef300123bac2058e990b4a0f7c62c8c570f363152004c01d00123504779400989d601fc7768ef3014636ec05d843100a63bc474c845d081222f43b087450d2e0fb4004911c80a7001c22684411c22014c77740bb80fe3bb4204801d000e00041ea83a91dde014c2798e110e8e068436f8e991d220e340dc8ef511ce3db477840a39de613ac03f8eed00be007400380010112)) (q (ReplayFast.packedGroup 6 0x41841d38e65014e481a026cef500263bbc00584631dda119c77b80251de6001471b800f1b7600fc88e86990dbe1a5439c80b708b2000426983a3079210e420d8e110b8a024c74881d10182035a007cef500263bbc00584631dda116c7788005001e3bac8998045800a38dc77984d300263bbc0038e65031603fc901809d1c2100967798005000203e46dd91d723fe1404012818b0111003e0308fa680173bcc77a80451dee002c07c8dbb001e3bc4006807b1c21003e0228ef71de6002c07c8dbb00a601f477481bd1dea004c7778091000a00040078eeb1f4e062c0ea90610de23bb4770829700d64274384824d04a23b1c33d8ee2801f011477b8ef3001603e46dd8ef500263bbc2008eed0136475c70884eb0a02033c732400b808a3bdc03e8ee9037a3bcc77a80131dde02440028e370002002c6dd803f01c6447405a869905220a5c36f8ee30de2013c00781d11c22169474882791de205fc86c8eea8017011477b807d1dd2014c00580550522020a005cef31dea004c77780051c6e002c0358eed01023bc40068e11013e3bac2698433009902060358eed00ce39942808ef3000a38dc8308fa31dd64804269890080a703ac074805280ab011477b807d1dd23bcc0de80131dde02443cb86d9000e020447380539dc61834778404f837a001c006808100a5011603e8ee9037a3bcc77a80131dde02440028e37000e17d414f804f1dd602c4708804501ba003402a80b51b763e9c0c590611dda01ac1d2906521b6176c36c80811dc502d603280ba80ab001471b80b11c2203740278eeb00fa3ba414f81bd1de63bd40098eef012201546dd806508121abc7768c2f20c2399202ac0b11c22001471b80dd009e3bac03e8ee9053e06f477a80131dde024400080550112062c8308eed00d61ab4834824d01c243fa058c04f1dd63bcc77a80011a7602c40618dbb00f602d2061c05b082210247788eed089a49c2058c07d1dd20a7c0de8ef300263bbc04880051c6e02c46dd8065007e038c05dd025223902c60278eeb00fa3ba414f8ef31dea00140008d3b013e3bb403580b1016b3bc423990d9089a0d547d684a4816306f40098eef0122001c889409fa0c21f1a027c07d1dd20a7c0de8ef300263bbc04880051c6e001c26980091b76013c005806b1dda027404d8e10809b004c77783a3000a38dc0268007079246fc39e409d8872110a027c0131dde0244779807d1dd206f414f80091b76001471b804f08023bb404d8e1101ba10e41cb86ac81373bd4002920322660322027c0131dde0244779807d1dd206f414f80091b76013c074808384a23b8a027c0131dde02440de829f001236ec1d180051c6e134c02680070d5e1ab486d86bb0e76417c36c83c9086210e4708804f1b6a099c04091151dc600548ed910f1dc10026032840f01c64094004407d9de63bd40098eef000a38dc00081d700fa11cc8548ee101063bac02684d30746026c6dd8065081e038c00486930d2a1a5c39b8739079210e470880931f8a3bdc3038421037206ec073409b800a38dc77980831dd6134c77a80131dde001c000809b1dee1acc7e28e11012a10e422181011d21026e00280831dea075c000807d08e642a404d91ed1f11026e0098eef1dc23bac0028e37000234ec771824d1d8e07bc8dc88030dfe38443ad92110862005c25240839dea01f40418dbb03ae000423990a91dc209341288ec71f823b8a041cef503ae000403e847321523b8477980131dde02440028e37000e038c041840901f23bb477b85d720c20a642758edb1cc9020e07180051c6e00fc77a81d7000201f423990a91dc23bcc88e869520d2020c708809d0dda09bc1238ee281071a54818869320fe1a5c07180051c6e00fc03281d7000211cc8548ee106ae001c04990d91f8a1ac47c482671dee0a2c771910f0c0e09748dc80150372445a03ecef3000a38dc0038ef10b4a01f46dd803f1d6501f60098eef1dea3bc40758ef3001a384403d807d1dda01d400080931f8a020c2ed83ef0e8a1d847674083801a384477a8ef101d63bcc2d2807b00fa3bb4035804f0002024c7e28ef700263bbc0488ee318860a4c15d87650e8a1c2427982bd09d60e1411a900480fb004c777847d0ff21654775407b9de60014205840524063bac7768061a0c2062a02fc7b1185a1c0200ec8070b21005e1f98db48027001403d8e1100c2013c009801d1dd6112400b401d80260ebc23b80831d22007477a81c5000a38dc080807b1c223bcc00384d3222a1adc35f86cd0efa065c29d842f088a3bc4205859f0a7213ac1fa4013803a3bd47798eed09da01840028e3701063a44080807b1c22001c02f8eeb01be02ec778801308a1018600e8ef5083236ec03080e31d3100760028e371de601ec708807d08923bac2228ef101063a440808007222a1af434c818d1b760934002807b1c2201f42248eeb1c6e020c74881010862111477880071de64454026840b09a61afc39f801d079901f604f8eeb1d32001471b8ef301063a440808007222a1aec0dc90331de201f40ea809a813f0ed403d8e11000a016c1d4844709c60f6a041c0831de23bcc03d8e11013e3bd423c854f214a3bac0028e3709a601340588e651d3216940b440b1813e07fc77a409f81063bc477980070b3e3a640df80eb03c61b843b380130f65020e04f855100f6) (ReplayFast.packedGroup 6 0x4f47f3809906aa0544144814d0ce603e40b08771012a00ec1d78153085a0e647c980bf1eb249d400c41618e9a0d5409e8131012a053417c86030bcd056e71c8675059e38ca0a8c74b051104de2f78cd0807300e42e58136828f025c0a8413784c2054207dc6751ce1029631d83f2813312e4016813705da0bbc3a68147014a026470a803b075e38ec90240a5826e18d417682ef0e9a051c3298355097218ec2f385ed012e00ec0ad84df074e19ac7e8850b02c21bc405282c90c6a179c2f686f104ee182412680fa82b73f9c016813705de1d340a384b92409054e04c87e8828f1d3402b814682a317a47f685ec828f0d546e14141a40638b4044413b81ca0a3c7df8322826f1d34329813105960d5425c863b111e04f419b4127877e180202dc3d900b60a2208cc8d719b504562f78c6c8227093c00c410f816a14c408741119d5a08ec0889185026a11340d881190b79043e74d80b4821b425c04f4105808621d207fd08b013d03e6016833c813b270401689c3138a01342f8897d06fa1edc3b5870d013a03e44dd80fd078602ca07ed16b1c5d03e64e1809d138a17c44be835506fa1ed47c787f3127a014c04f89bd1c6a17d481b80dc816702d47c680f9138e0d2c02689e113be009c1be89b70f6e44dc3908209016503e64ef80f9012627841be87c10e6a26dc73a90ad1f8236ba07cc9e1005a013489b89b681eb14cc296800c81e3191432b87bf0f2a365c75b857913d617e42fb904f0b4d039e0ee81ca81c7191c79240e18c8a0b0a06fc355054103762b584e881b7220c2b240d985de43b206bc1c1127d033e19a84248193016c2cd404180824302061c35519f1030633981468177429c10f40b78c9612a41af907710121f342e691b4816b2e8405a8399016e1be45f440b38cea227412b912d06ae02ca05bcc5f18ba190432c87c10e6a1edc390913704120d7c6d790ad0a46095c158928f14e502d60168ae081670cc457640a39626029c0518b0e81631dac3c08016814f2c445898b1f0f821cd43da8f8f162a192456880a704ce216c42f88850e3a404c8c583890bee17e459a40a7944617c458740a38b16218458f87b70ed617c45118675069a15948a38b05001a0c9456f409f973e2f3c5d68bd1013e029c4df80a31b4a147c2b48db31781028e0168bcf17a22eb40518ac0815b191432b87bd0f3e1d443db87990b860fa46d08f7f0ba23d9481a8414814702b408e8d11014502b670685f1041216b452540a7973e2f3c0168ac117a214dc2f88a4b175a0b2c053820907b9029e2f88a4b22d63832051c5f11495027e0159178813b17bc4dc4093805a01364cf899d0c72268404e8991009a36dc049856f133215d44cd8db10d41024e04e8991009a024c6db85f50ade4a74350409d813e02744cc409f804e26841be87b70ed60e541ab8db70aea264c4cd8325117e265a04ec34d0cea1fac18686a081371ffc25d891703422222049c99f1322013438e408394a22ad41af8a648103090c0c8407fa406043203ec1df070216ba03dc193236101861af827e80ab12ac0b2405389760dd44b08e0505f1014624f8e7a809f18ec7ca404d86be263a024c375084e113c8c88927015a0be41758263227d01162bf8c16807f0d342b680af03660cec1639131125d009604387b6802f12ac40e40139cda32aa007c56d06aa02bc0da8286801b32846528009005617bc633400b86be1c72004cca50016300c6538bb91cea0d7c6db81bf0e3a0df43e08735071224d4004846d1272184a005cbb91946329432186590f6e002c390870d00122a2416d908b0412227412b834306ae0e52005c02d15e900262f88ca0800f49e4912400586a646aa000ce99000e002c0df80011de203ac2d181e30dba0024000800d1c220014775800f0862016c938400f8002002c77885a301d6004c7778465037e001c108400980023bc477680d900263bbc1d2874500023bc401f88fe800b00040058ef10b46004c7778465037e001c219800508163bca002c0eb091e44643b14001804a004c777800f1dd6002c23281bf0122001471b8ef3001236ec0268e91000214ec0cf804480033bcc0278777000a38dc0098eef0016003c775809108ca06fc01280091b76134c2d083a3000e000469d8049063214e43c584010eae005a024c4eb09da0122027c0131dde02440078eeb001611940df8025001236ec1d180011a761d0439b8577002f107477684310872448400b8e10809b040429f92170d1a0e3a024c9711dd900fe024800a804b184430280a2801f00fc73280051c6e002c01292070d8a1b74003800f016648a42ce80131dde00040678e11089a436425282cb08ea028a007c00b007e399401280051c6e03fc0098eef08ca06fc048800720a206bc06e800e804b13ac27a8024807f01346dd804f1d22073404a80e3000a38dc01f80131dde002c23281bf0122001c00090c10516035c23a8ef705261844771404f9b76001471b80131dde2d44005404d80263bbc0058465000a38dc77985a1009a013c2a58e90809f025403f800b1de616840098eef08ca06fc0488007000201ac12682511d8e3b8c0748051207a3ba4149906d1ded013627584ed004b175c776400f9c223b8c16590d88017004c77780051c6e3bd4779800b08c6119c7768ef7004a003c6dd803f223a1a4c360804d1dd6)))) (q (q (q (ReplayFast.packedGroup 6 0xb1c1ee809a82ab33640168b0d02aa19743db870d21162f320b3c16719b200b45028b0d02aa05a4667817d041219747068da70f6e047430f879910e20ee42e88cd282fb055466985f10cba2a8c3e085ef0e6a31f48a18f2282d3334c0b385f1014a2a8a0b3ccd9005a28145868e6d193d0596091848082ab334c0aa8a050a6e33620aac13f19b2255c29585310a3e327c6678cb9019e1e8a09fc07d027e327a056c07d193e2dd466c85f11546026465c851f02da05545ba807d193e33642f88aa3013232e40568cd682ab01f464f8309027f33642f8803b196a2a8a03eccd900fa026e2f78c7c80fb026c66785f10a4e2a8c32e8355015e1edc6de870d0ed61864310807d161a03f42e7907080fb026c2f88aa306aa333c057802b0a4e19746de925d1972129c4ab85170b96172403e409b899a17c465b8aa2812300cc68c405d80ba4a2a047c8b5011e273c016809104121f6416783dc8123283404789cf0cea024431d85691f763932048c08f139e02cc04886751e02026c18087d5069e15b43358d371ce635a204dc08f139e00b43734091811e273c45a8a0d0df20e0c726408f916a285404e835f141a00b402687cf1c99003e08e800e811b492c068408b81621b243c8918e80fb02bc2b687f680eb15ec2fb87b880db01b403a87b702d101d60be807d0e420bc437a8075102617c40b3407585e21c840b3808b011e055413385690e421bd403687bd0ea200ac18480991166191404683b9114a147c168826507d23dfc3cd830f09060b2c03a813b0b61023639086f50ad21e04386808d0122026c75a813e82ab1c8437a82f10f021c343cc808d01220bd430f862102ce17441dc809b027f151c45b408f8e421bd417888a90bde059a045c181027e022c0478155005a05920aac20902aa01f6016807c82ab109c390870d0f320bc417a81670c3e09f48aa408f8e42023a045c7210116023e45486f5005a212a045c7810116023c0168154811f0bc40b2408b8122022c21380af07ba093c70e407d8e4201f4046808f108246c4439413f82fe17c409f87210dea204a0c0c5ef02ff1c84016816682fb05a4036407d80da01f40b4ce5905a101f603e87b702d200b4390816700da1c8433a87310c52189c2f7817d0dea23544af88a882fb01b4439895f109505a63db802d105205920b3c6fd10c905963c08721011a02440aa81670dea05920b3c7810e4222b437a815482cb422445b4155811a0244428908910ad01f6016807d00d9054e3f684270c12208a03ec2d1120601f209fc02d101904367fd90ac818f17c405a407d908e1bd444f406d919a00b443680c7106a01f408e8d1100d9037e3928748818f17c44b6407d9ff21bd2036c92d0bde25b2031c1dd119100ee2f785f1004e00ac01d8a6914622a0432386590f6e1ed439087150a62191c40f8a571486353493e905906b2380403681f325220a540dc894703be1bec37b8c35090e3f2201dc3990056018c1aa8891007215ac3ed8063004e00ac00c8355112200e48cd807d0a62008c0108e1505f2179c2f685f504ae00ec0ce8bf9176235345ae403b97e22ea46a68b56807312fc25d84bd0072037c01d407d804e018c015801918e22fd403e80c7175901f60158c8080c700ac0aa80630bde043464240638bde05a40aa802b0be201f4619806314d101f60b483c3032a1874293865d0f6e1e642e881550f821cd43df879500fa1ed438a84ab0c421c7c01580270be204fc0b28153191a00ac1b2871d1d020ddc2be90d51f8617d42b782b11bf240dc0a6891e82cb2d640b28b6082a70d541e181950c3a149c32e87b70f3217443b584db00961f0439a87bf0f2a1ed438a87210e1a12b425786210c321c7c0158153062a00b455e8e6d041622a4405822902ce2d1c1bb413f827e29f20b4c155005617c42f78c2b16aa14c47c587b70f821cd40be8209099e05a20bec72114f60d545aa8e3d174d055601580270be23c140be8c950056009c2f78a5711c62cdc5ef83550c8e06540aa871f0cb618742558bf10f6e2fcc3cc87210ac221e46718bfd0ba20b045c4820918c20a0a0bec027005617bc5fa4175805a2b2a0b9c5ef17e1035e0158236818f39643da87151f1e1edc2e18643005617c40638b5b20ee2d82063c72106b23e1c82c927d0f5a031c94884b10736035a0b4c02d15cd059e5b08af3176a32f472841538e420d6493e8f8700fa0aa41c440638056009c2938fff0f6e1ed43df87811f1e1e540a98b5d10fe22040b28b591c6a1c443d388c9249617e40e1806282cb3ffc3e0873507662c9438e87c9215a05862fa856f0562056e81b814c82a7149c7c885f5206e3ffc3da8f8f0efe15f42b787bf0f2a22c41b2926d0f821cd4015807d21aa0ac4149814d123e247482e414d86aa158405580590a3904fe5428a3114f60df41b285270f6e1f24390856f0aea29fc2b0891512aa290a086c02b16b60d942f889211246320472c8db70e3a1f0423685f90e6a0e2459a90a081df46dc2e840e18a363ffc3df87950af23afc3da8fd31d6e1f2414f84f701c246ec1f0825881ab035410240bf8c763c046ad4095821a028a00cc74d0972466c1aa856b1fce00641038095027e04c404c80fb1ce203e41aa828505f20e6405f8b491d1502fe1d483a70bce18242904095811203bc0d9401985961d34098815b0342) (ReplayFast.packedGroup 6 0x316c00b41bd8c7614520d9ccfd0cca197c31d81851a1216e4678819f806613ac6a04159836605646bb80170166197c30a81bd02b21894314840d033e35a20dec1590166197c30a91d71a12253400b41b39a12056632f86650c4a18ec31485b502b2050c2848d4082b302cc0d981590e0603b467d41b39a0e197c33285b501661854312863b0c52005c6a083fb033f441c28241598cbe19942da81511a16067c3b186df19e633f40ac818519ea33c40df9220833f167c22f863b092a124c208840b086239fa0acc63b1e0105462088016827302cc67d840f1a91036e00b863b03aa34a2063cd55089a343a062c84d018902fe1b58ac281670944059400389d618ec00180908167093c67e86111ab2005c2088d5a815327ac85b40958a52022a002c2210009022e2ba808a80db15d42558808802f005c1cc40558a3601b200bc0db018e02a404a856d01661f9c02a813906aa02fc0a8801702b2109c3f68609232105467828f0d1056369200bc0db03a61edc3c0876b002e054461f415983a61edc3b5870d005a2b7461b8c4d01fb25646e384d101f9054621880db03a61efc3ca87b51f1e1edc3c0876b002e01fc00489010aea38d446487a71b6e211414f88b1037a067a09cc0db03a61efc3ca87b70f021dac53c8a6b17ca29c452a813914de12ac2ba88488273036c03088ee817f15b41aa80af065a3e7418682cb1b3624bc1ee9195017e05640d940bf849602fa02ac56d01b6074c01686751f323e6c1a78055015e0b3c6c7833324a5015653c8a6b14e2257c02a8a6e816720a401680b306aa02d614280af06aa18ec2b680b501ba453c0a840b59d46085423f40b3805a02d406d881b143629e44778a550c82073204ac0db016a02cc05481d30f6a3e3c3db870d005a27541aa8099050a11441eb8039023a04f48cd80951d1e17bc1d6924d186502ce06d802d016a17bc6198ad7185639b40598d2501b6190447e802d15ae21ac0e68bde8153074c3db802d016a02a42b380b3029627541aa82cb0272088c05a8d250e421c348888d8103f70d7c16240db873202d476580c714ee036c63281fb06aa31645d1802d15c60b6c62889190ada02bc3f78beb0cea0b3c1998151016622bc06e8c3c83f707ec618820507c62fac0168ae3018e29dc3e78ba2840b00b457180c714ee2e8c06d8c51069a0b3c09c88bf187a195410c82cd0641036e4878e8701b62fac5d1855f18ca00b457181ff86aa1fba0fdc5ef0169075629581d4803716dc00d41f3805a21ea066cd4d019a0d8c93e41eb81d206ba0f3c2b1041202aa0d9c1b323ea06da0f2cb2d15862f245dd89c10c8e372202dce7300b506860e481a083c7146480341e18f5e026478241ad83a6368a07fc0ff014505d66e0877f08da0d9416c87350e261a3c1c4838b1ca23f0c07481bf035901fe3ba807f041205d4602407f83c20034605807f0af22ffc2ba8c010ade23a4055856110f2338c160407f9812301c605864903c20034472802d159601fc5ff914520723adc91292271f9217e42fb87b701d606f4386817d171640ac845836b045a2f84602808187d21e6a03fc1e11e0a0d5403f802d159630246058fff0f921edc1ab870d1716208484b8335231a0474040407f805a2b2c1658c09180e302c32481e1001a23944e489cb24861f241178fc90f6e1efc2fa85f709061c343ca86150b522e2c330805f212e01fc0bd8dcc82eb05d40f0803b181105d660481d30f6e1c345c5908b02e907866028775059617bc35c8bee83ab14c400641d38cb2190c322837d198a1964321837d19d21964321865d06fa318c29585f1195e026455941d19556337a0cac4a31775001e5208a5103a214ac1e18815013e001c0ca85ef0cba291c25384ab14861efc52487951e5201220e8c5ef0296290a078c18b044901b603680f080bf01b402f41cf80da44920e6c06d098501060368040838f01b45a341c580da40f20e1c06d187107060369122836b01b435a410980da04220d7c06d207d06b60368df8834b01b46f641a180da41420cfc06d0d5506360368684831701b433e418380da19e205cc06d0171060603686ac82ff01b4357417d80da427200dc06d003505a6036868082cf01b4377411780da4172082c06d0f8502460488d5a815302a408286f907961edc386872102ce083408b816905960d5435c928f04ae349484b917f023a064c468416980da29e440d8a550c82130c5204117815219cc01681171ce2174a08bc93d0c7602a40b3820d0df2159c339806d0c823e7408b881b098629520b3c02d02d205b42f78ad7122212742ef40a982fa17c4054863b0ace059c8d1417d815205a631d8567234617c40b440a982da00b40be8ae515b216cc2f78ad7093a05fc4a78add0152109c21486ea82ff00b408e8d11122105f60be837d226e1edc4b58123173105f60b68c3f0652048c70641058412041449e85f102d2059e1e581670f6d05a601683551435059e386908b022d0416104802d020a0f2c3db85f114360bec535410584ce0fcc16586b907a6092c11e824d19fa351c6aa8105000105566d88fc5211d01160228c22827f323c6398c6b12ba320a06fc3c10c5502b606f912c813717bc5f9407d98a6026c09f830919a601f405685ef193e0ee463e81350e3504fe04d813f19a5026e0b38c1b02aa082466985f11546)) (q (ReplayFast.packedGroup 6 0x2c6c55c80b50be6026c57740b5944a028c169867516362c5c80b87b51f1e17cc57780b51176005205ac0bf04fd01c6169834b004e005c1a680b3162e405c3db876b00e102ce29b8531009a19fc051409ba11e222c561407d80060d3c33a82cf117645f400a407180060d3c33a9193029e45f42b68af7002a3cfc577405d8a66005a00ac07d00ba005404d837c80cb0b641b290391282149c45088591be23e443e4812103be11b40d0405f84121f7200ac003002a0174015803b07e61dca00ac05d03a61f0439a87b51f1e1ef43cf87b70e420c24320805f00ca02cc52e8827149239d4856800b1b5206fc14980e908da01c40c086f70d9e00540fc8197249102ce02e81d30be2026e3db870d00be305c0168bc9160e01ce84582db008d0196001805d03a61ed47c7805f06aa01942b5801900e6305c65991a3199241dc5e4407380ca01cc048c355005a02d2039c00300ca15ac1aa91a300e6019400c805d012217bc63b409183a61ed47c785ef175641dc637407380be026a032c00300ca0fcc039802d00ba074c3db876b0e1a2afc04f80fd176d01ce032929b1791019602e81d30f821cd43da8f8f0f7a1e7c3db87210e1a0c2432080731cea42b40058da901d206fc158829308da01c412b928f0412422c032407380060d5402e81d30f6e1e6402f8c1700fe0fcc60a85ef17e615b405782cb1b8e447c22b8d3d07b90196016806480e30d7c64d83470c3e0b9417181970daa411c3c78167017217ec03585e080cb017402f8b07159e20ac575405f80ba00b40388b0700be01cc66480fb00ca256464e407380be0b1c0388bc9005a2c1c02e807d069e159c8e28357004a0df202fc05f0ee501c602e80678df2009a032c02d160e21ac07d8a030246327202ec05d026e31ea02ec05d19a1017e001865080bb000c2b6921f179601f460c835f0be22a843e7802d1615015e1e18016808f1f0439a87b70e4248b48568fc1193501060168ad2807b00b458d4037805a2ae2019c0ed03b616ba001c041002e011c01b8033016618ec6ae8d47052600f46ac80031aae10046aa824d07a634c421880a1018d000e019803d1ab203dc02b8471049a25c46988033048600040f6816d006e189c312862909d6000c69085090456354c0eb90a90bd100f600b8047080a102c6ab803d1aa9015e02380330cca197c31d8f010a2a13ac0398090808f00cc1298d5a80870a3c0504037806e01061298032807b00cc31d8f68806f18146ac8d5b007a00dc6ab403da20e35542058016806f101400b4033806e00cc89980408067010c01e801700661024208805d093a35ba020c037233200f400b8033081e18ec0218047093a0f4c69180371a5606ec09c86051ada0a4c0bc80e508fa189427585892186359423381a5008234fc11e8d32808f02cc32f8056808700f400b8033081200dc05986250cbe18ec3148d410086142c02380578c2a441c1fd40478c4a00f431d8d410c5200dc00b80330812010c28583e71e02011c890818f01e617c402f8be6808f00f400b80330c4a18ec6a08629006e1024021850b08e6067c20780470b2a346a023c03d002e00cc01b84090086103c312863b1a8218a428583e70be22f9c02b8ef900ca3552021c19f0c763c046a085011a3a06146ab4033807a010c0238cf30066019c24e819f19e2061467e4067808e33cc01e8017006e18ec1e98d01080244cc6814047807a005c01b8143008e34042008d03233202cc67d8043007a050c3028d0d0526019c01b84730c4a01c42ce8589093a33d486180e902ee06ec6828467038901c601e80170286011c6808cfd0c760f9c0ea8b390be22f9c032c0af00bf02cc333909480af02cc33380571b31011e021803d0c4a18ec31483d3093a35040cf850b008e33c2021c03d002e02cc32f86151a0e10142058d03220e340201ecd09006e02cc31d803d0086353c6b483d31d420e9c83084311a2620c47398d271a3e05c469b40438166353c01e88f5006e00f400b840d1aee18146bd8d7508ce010c2808d270526356c1258d37020a34b2021d199006d00f600b863b007a010a02ec0170c76010e1e98042807b005c0218d71002e101c21880370166199431286291aee353c239849d088211340728d751a2600f400e850b11d614ec3828f4c806f1994312863b0c520564085801700e200dc282804307a611042268431093a154c6a08d711aea344c23483a5019617c4197869f0e6e107a021c727080500de332865f0b7205644b881b302b2042c02e860501ea036c6b4804300e211c41fb83af0eaa00dc31280650c5214241208d43037a0c5c6b0805f1a5906f60b681c3037e34b206dc0170c4a18ec314840f1e0235040cf8509030a346a02ec10b02b202cc333863b07a611341d388311ce6016c0de80db1a26347c02e8d2c837b34dc0cf8d168367005c0858159090602cc333863b1a9e102409c8d4b07a60e9c38385dd093a016c06d40719af202cc6a880170216056431d840f081235ac6b983d3089a1c1c218849d1a2a01c469c40f582b2042c0598d470c76356c00b840f081235546ab83d30e0e10c424e80c71a6201c607a8070833f18ec0cf417184e605c2085c6650c4a197c31d86290216342428485b91a81042e0d98d09006702cc67d86670c7618f40de84eb006633c40858f97215e33bc1448cf704e6) (ReplayFast.packedGroup 6 0x59458c40db869e036c5414095812a32a2063c34f018d049e2608889233e064c2b7861a821b04340b5411597aa1c3484b908b0ac204740c98fc7155a1c8416d8271193633aa085c02d163104260ee8d110266023a082cc0f020a042c3db87210e1a00b456685f10212296a085c1ad182104265c6800fa116425c104800e820b05cc6074003800618fa07ec0031f3903de001820281eb000c1bf40f38006156a076c003066d0396001877881c7000c8be40d780060aaa066c0031f2902d600191a28167000c30540b180063e7a049c003223d01c600181fc809b000c335404589760fd4709847d003901060018633028900de2af8014802300b40084027878a005a008c011002e009c026804100560f4c01b852b0786011201bc01100560134038801700220104049837d0f6a1c543db870d009a00ac1e9802701f200dc01d859d06ca02c406f837b1e6102c61b286411ca23f7c10792330d16122c8c54093809a0044020802b07a600ec211865d0f6e045438685ef16c227a48008af2808301340088017008200da038c5ef16a90106020806580060fcc01d404181ae05b401586470cb21ed438a8f8f0f82421c4c088dd0a560102026c0110076269c0018037002200ec02683f30bde00ac10b88dd06ca0df43da87150f6e1c342f892331fbe260c0b790a0809b000c008802b00760fcc843404581f23d0201fc00307e500de0018027002200ec1f9802b13e50046013803f006e005c59f837b14562e440088c0f1fce03e405889cc8023308c28f80110f921ed48e78044807f00b401b801700ca00fc58d804d0a6e147c5078fe71985013632380b31c5236243db87b50f82012c39087150e6a03345eb403f80ca009c016803706ca00fc02682d90126382c0598df11b12214c3da87c102de01c2049c027006e00b4032803f009a05b47f3810f01661ed43e080719f1e1c54020404d86ca029c24290391be22bfc7f3874e807f01941b28027005a00fc01b8017134e03e41bd809300e20134058c5371e7101c62ce80b1100201c41be40b18a6e3e2c4eb88c300e1024e5128a4d13120b6429b915f1d92433c72e407185b20d943db87b50f821c347c787150e6a05d46e0877f01c643541c585f70bf242640e482b503890196016803f006e005c5bf8a3915722cb44eb85370a3e22e44d7403f8006009c01b801900ca02cc3da8f8f007e2dfc5b6807107e62dda038ca2b2119019600c801713f632d4087403f806e00643b783550ad600b432c87b70f6a1f047c78735007e0e24158806500e22c6c0438bd680e33fcc38e856f0afe17d40ad801480cb2bfc0438bc2807f009c5154037804e005c01b802d02da00fc03f88f1167e2b4c611852b05b202cc6c487b70f6a0484092870d0e421dac38a8a2b17223c1c3e4902110b20a740fa856f039217d403283910afe0eec0e74065802a458c94e891a807f05b401f886315722c6c57b83650a56396c8e987c920421edc3da87c10ade06fc23687211f1e1cd486a80e905260714754857515fe00542b08915120e2b0a020cd891c52012c16c8647062a1cd46f88f9106ca1f2442c817521aa3f0c2368293037e175411380e902fe0424737403f800600fc0b68a2b008214ac0ea8b6519562a2c5dd856700ca19a48d140658ace1c34390808716c63e1c3318269107a16e2020ca2b01661edc3da87c10e1a1c8438a873516c6385c02582f300822dfc55d8b2c80830e2c1c480e90c8e038c783831503760a3c0668bbb17ae01947c887c908da071201fc26706aa28ac01f80b30f6e1ed43e0870d0e423e3c38a873516c60e2410482b10506095c8968b2d11862f5c0ba8f070f9208a40e3403f80060fcc0ea4037804e005c563803f007a009c00b8ac7007e024c0138017158e00fc01b8027002e2b1c01f80b30f6a3e3c03880411be21dfc0ee856f005a029c51285f31b622bba020c027002e2b1c01f804080e3009c00b8ac7007e01040018027002e2b1c01f80b30f821cd43da8f8f0f6e1dac86a8dc11be21dfc15885f503ba15bc81b814d002a20141c880b107e6204201fc0b30f6a1c543db870d01ca01c413380b5007e2d94591807e816b02cc3e087350f6a1c547c789af10022e5c4e6877f1e0e435414781c680e3039405987b70e1a1f0439a8071135e2e5c4c48e63139901c605987c10e6a1ed438a87b70e1a00fc03f8b652466231c0b78fde807f02cc0b287b6804f005c1a58071007e21ac4148027016a03965bf8a0f128232aa05ac027069e02d44c485f313ca036e2b680c78006464a05ac641004e2b1c05987b70f7e1e543da8f8f0f0202fc00a8dc916ca24ec6c4811d018e02d400640c7804e2d941a780b30f6e1c842b381b1032642140f240bf80061eea05ac575126e15d49368e350f4e232475f837306e222c424681b501721d6c82390810a8a150c25b841e81673ffc849407d800619da01fc0710136009c16380b3007e0f747058209016a48c404f8fff0f6a3e3c03e40b5804e38a45bf40b3802e01c404d802701662dfc66f8c890c8e14c4244865b1f921edc3b5886b0ade322400b8a0f024e32ac00c8e97019502ce00180710136009c320867510d61cc470580150cb61ed47c78fd300fa2ddc5038dc91882003400c8cba8137000c87e40718696005c1698071069e02ca038c34b004e01c451282d30cea))) (q (q (ReplayFast.packedGroup 6 0x1edc184826705962d040138f21028202547a08deb048201a2054c00700560d54079801703aa0f4c19a8f41004f029c033807f000e00ac1aa80170ac200b40e987b70e421c3406f802703f61fd2034c13b1df9019e003802b07a60d5407980e3002e07541e181d30f6e1e643b5806709aa12b425784db00960c247a082410c063bf47b7806903da036a053c063000d02564498e7c80cf0f0c077406386621e4a030c1d30f821cd48568e83001500ae00380af06aa15b40158215005a0b2c142809100c204ac3e5406185960f745a080b106f20872003c067000d014e2a98014809307dc00a40338c8a0e72003c0070be2052400389f30022074c05e80bf11d9001e2f880071076294c00385f114ce004405a85f1000e07442b680bd0f0201240198015156600b42e1864306ea109c2b685f103a61efc3ca87b514524a0c25380f7233e035c175856f0c6a38140728be7231d00ce41c81d30f821cd43df879500a6263429a89471e4607742d4835d06b600cc2b9811680a70a9c51482db1566041c25384ab096203dc547812d1535012621881d30f6a3f4c317862d0ca6152454d8ab3002a025470182811f0a12c40f188db03be11741f58490800f02d42f8801103a61efc3ca80170092027c40a8007147e14c45228053002a018c070809d1fce291a024c02d016a17c402480a71432121488180610029012600b8641016a17c400881d30f7e1e543da8f8f0f7a1d4405e876b0e1a0b6c8459097041e082c023881914be14c453180bb0b86040c060807f00920f0c73684830b5e02a420b40c18a62206440b82db00a6031400a897f018238d2024c07f064a1c7c00a8049020903167f38053020a193c00a40c193e21dd40298015096e367446487a702d20dbc0ed81c0816b00440e987b51f1e02f4386859d0ce6005c062849d019217c406c8641016a0b6c8459097041e011c6d8847b14c615bc33685f50c2a08fc0608251111a4a040bd81e881b3031400885f101921274180801714b2074c3de879f0f6a0c2405e876b0e1a20e4514908b212e083c105811d1566190c2e19283020603648cb8a9b033a0fa425985e101b70a7407840d9802e1bac54783250029032606280110be220b424e8301002e074c3da8fd314a6001c522807d1d46014c4be847b149e437400a85372376291c3f2883321f1031600881d3017a02d42f889f3029202fe38682db2116011c1b040bd8f6e06b205dc5f1147e298c16d8fea816b17bc2f880b514b2287205ac5f10056074c3da8f8f0ace19cc24e80b506a6285c50c8a290b7636a205ac567016902e61498116812b00548e4857520cd01f62b58fe71e1e3ab411d8111019101c62958016800b01f4002807080fb00146108095021601f40478cdd17aa0b6c67580bf002a22bc6548019198202f437c8b7c812b01f40478cdd000a308441480da811b42ac47b407d800a21ac6104005821601f41c28ceb17aa0bfc16d800519820ffc32590290ce20ac43e6870d0e42422c64d820904ae09a49478aac800b01f40468cdd17aa0b6c1c282ff002a33ac0028aad01a2492c3e6870d0e42422c1388c9a811b159c0468355016902360a58a8280fb01f4260802d163202fc0468a8319d622245ea82ff032604da046c07d017e3084675803f000901f66758cc1011a2f5432580bf184200b458c835f05b6025433887cd0e4201f204ac02d16320b6c05f8c2106be158429d856f0b060254386872105ee0bd464d83450202012c0f78193032e155c36886e50426099c2138a82812b160c2c080bf18420d7c2ce864b005a2c644b4872f0f9a0e2c1c4866f01d20a4c0e280b9208e02547b58123026632a204ac583005a2c6416d80bf18420d7c325853b032e0e3c25a84d705ee095c38585c10d0d023666080bf184200b458c8cdd1b2603148468b7d0f9a0b643908bd500fb04541a2407180fa3082002cbd50272364c66e896f003232a404a8c87000a077450682a716320d54329808d07120ac405d8561098221e40718ce30186082403880591b0a44ec0c9825701b20c1a061c6e304be030a05dc0150f06005a046c72f0e5a021c7c78561011a0052002c095190e00646548bd50272364c66e922d0e5e1ccc3c08795000a005494b84ab0a8210d42d540058e4200641aa865312de1584260887919c60b040028a0d054e2c6416d870f24f644b2002cca919ba25bc05d921902ca15bc58c912905ce0014076409580322f5409c8d9319ba1f3c58c82a70212283491680950e5e1cb400a87211f1e049a09ccb7d17aa00b46c98cdd163204e42ba926d24363f6c3e687d3041209d439084c7155904e658c84eb1b260e1400a829b0ac213042b78555032604e4086907b03ce2a0a062cd9319ba330484687d30e6a03147f88a0c818b33746c98cc1211a1f4c39a87cd0e421c341538b1907120e2c0ef8bd502d644b4845811504d200545568355198212c466e908d0f9a1e042bc90031f06064c062856b1fd1031666e8cc1211a1f443ca87cd0ed615e46549295018a144c09284d50672169a09ccb1903262f5409bcc21021a1f3c83d8275155904ce67588950ff6047458c81330e16425c5ea41338ff62c6483c81331982389c2c48bd503263d140b58c2082673e3c44a864b01e60d3c0d182ff0931036e2ce80bb1952036c6758bd518420774916802d0e5e) (ReplayFast.packedGroup 6 0x23a041c003010502f600183508177000c06840b98006062205ac003064102ae0018a828153000c59840a7800647f2050c00322b502760018ea6812b000c437409380062dba042c003178902060018b0080ff000c5ca407b8006307203ac00318d501ce0018b5e80e3000c5784069800631ca033c00317f501960018c8280c7000c495406180062b5202cc003158901560018af880a3000c546404f80062aa2023c00314c901160018ab48087000c41b4041800630a201ec003191d00ee0018bdc8073000c663403580063392018c003196100a60018bb2804b000c528401380062ef2008c003164100360018a3a8013000c54c40078006289a000c0430001000e004800d00260f3c00880030c5e18b432986cb004a001a013c441235d001e0048549193200340088091230a004401680290482001a001c003004b052c0044003801a004401286370012004c1e88633193212fc0018233042a12e425d83cf07f2001e003810f001210c400b859101963d447ba8f0b0496093c1298edf1e5a37fc14780a1080e389486c8f7c804b0034008800900260f4407b80dd001200342b58097005e34d43028942802700340048cff0012004c01280311fa90096009800d001215ac012802708aa00c620c800d233612ec00a84a7000e00440e987b70f02032c2a04027801200340d4871a804b00342b580928027003475680090022005c2b580130ce612744da8c0d009e0144751920303520fd4262811309ca05546d8803504660bb4317815e803712ec00a4013905a002600881d300120d540094009801a00440e9856b009a004c5a08009042a466c0108e150c060eb2009c007008a004c02a8361008e25da009c00703e5003600d803d000e00344e68801141e27041af8026801b004c01d8e6d001a00f4018803b000e0d542b38bbb170600940d6400d801a004e01d80070025003601e801b007639b401c800c807b00c40318010803701040188071007a047468880410022005c02c8071007a074c3da8335000e01841df801b0c823222030c3d31e81006e00383bf175e00ec09281210062099c00383bb077e1344492928303e2006a02cc07103a61edc3b5870d0076001c17a908b0c4213541df8bae8083001c655893b008230145c180278c8200c4133871d1b6e462c345846d037e009a020c031069a4062018c01103a600c40038045180a32ac01d8047032900c600886f9008200c40a58058806301040038031149a17cc0a58bae806300ec020803102960d82018c03103a50106003804107ce00f2020c011000e0f9c01d81230082019403090bd10d60162032c007134901860e9804700a90166003897680ab001c94c40478f6e1c3403940418ada1f9c00b803b0246047400380c7008e283c6748335060237f402092731985011e2b680c70076048c08e8007008e262444d89d70139011e2b680c70fce074c3da8f8f000e01040238a61149a058c5524047866a15b43f3801703a61efc01d83011bfa01047a380470a260fa408c4047800e303c4eb8bc280830c0419a815d019e064404280412012437417590431bde046a01ec8a1007700ec2b3867301fa001c01d803d0ace00b451280c715a62b0c0088673005a001c030849d108500ee01d8045a4ce0cc4008403b805a001c5618007007a00b40038ad30c8200b4051800706be40e401d85270cb639748818f0920421edc3e0856f0afa15ec00a81df0e421cd42b090ad0526218c57f8117122a09b403d403b800e201201cc007177601fc7d489ee806702bc058835502a500ae16080c28017259c00a4009897612f431981470071001e2f7800b001200ac00383550ad6006474280fb11be238c5fe8b8917e22fe41be85c30f6e1ed43df87991fa61e5449e8bf5207215e428d8eb700ea0dbc1b685f5206e00cc02282e9077217448d38fc900aa03ac016900703022b2425984b5041e082c0c5403397ea237c00a80e100a9002e019800b00562ed2019c00b005600240038019099a00ec16d893118ea00fc3228c85035a3234808851b0f6a1efc2e1921300961e5434380330412082c2598103002a0b2c0c180ab0d6e15bc7aa81288077002c015802d15e5002e0158009000e00641be87b51f1e002c6d4856f00760d2401680a320ee2ba201dc37d00630b6c02391368017001c01f802b0016027c0158009000e00645d4851b06fa15e45d8807520720da41b3803b0612229c3db884502fa40ac01883b9112608b40408054806300ac0048007115600e48cd402781d202e2004c00700120192005c02d157900260168009007e001a004c1d30f6e002410480a70e1a00ac2f7800b1592422c5c4400b8056002410481d30f6e17bc386800b15e6422c5da400b8012009c01881d30f6e08242f787bf0f2a1e043b5870d0056001c1aa80ff0a4e002c736908b05ea224c4b5809d114e0b5c16f82dd078e0ef408e818d208e26ac00a856102ae25140db80591e3209ec724400b83a61f0439a8abd22063974856800b02c20052013c009041200ac2f781d30f6e1c34573908b174d002605381d30f6e1dac0158017004e0054192807f00ce075400485ef18da440c5d34067814e074c3db876b002e009c00a832500fe00b4003802b06aa1c8438685670bde2b9c63681fb174d009e003802b06aa03cc0548067002e07541e9802d03a6)) (q (ReplayFast.packedGroup 6 0x6c00780012336008401180711682385400383ad0bfe0072007c6730012001473880aa801b0024055400b80060034064800981d600440048005001e002c2ff80d4801f0014000801106020fe4004800f0b3200d47a4806f030e04d48c2871b0c66009c1298f7302a237da008c009000a15a4007800106aa02bc07e85bf1e96002c02a8599006a061c7ba4009800600fc00485f10089002600280110026000401f80c100120054158864b06be003c0018033017617d42e1879d0cdd004e001803f007500460028011014a003405a4011801a000c00885f1008d0046006807f003e0244002400f801a0014000806b01d6004400980170032003c3c887cd003e0094082804100f6078407180dd0af2423473585a70b520db439581b4804b03ac00880130032001400080590171007e00787cd001a001400080a900ee1f3c020908d00f500660028003000202ec06e809a802f00fc0084013800a000404280dd0175004600185f1001a03ac00180050002020c023802500120114008804f00fa023c00a864b00d6038c00b80130ce219bc2b7857f0b060a4c02481931b0a08c47b5820b041e03a402e4015a05204342b7857f03260122009c7cd0fa61c3439087352116425c8968e45245a082c025811f051a06e40f5401180d6001426681cb076241dc05680e703b203a43e6870d0e42422c84b8e450096040409480e30d764a22006c8290009002e2b480010036034400e80d1000f006c01c4005801602ac0058013009a00340058007000a032a003c355012e007c017888f128602040594005803200340058005000617bc03a803d00e60d7c040803f01fa019400a8069017e15e4704880f02de004404782db000d001600c8355001a002c040803f0056001403a803d00e60194034835f12ba41dc704880f02de1f340478087000f0a9c003402b800a00fc104826700c600f4039806506be02ec324802b000e0b6c83d870f22760b546d681b903be0a342fb81168057194c03082e7044203b409780c5218d00660168018802b018400a80a3012a00aa00ac08100a6005406780b7005500661ac830906aa002c026800d000e000c14285ef007a020401f805f01fa13ac030829b0ade014c00a80cf032602dc83d82c10412030a006c04d00160034009c00500510036005800d000a00f2006c00b002612ac006864d06d60b8400c866f0062095c6c587230e321e8418885d5017500c61b5864d0cde17d45b8857f0ade0b842f485eb0b8218cc31688fb0a7a000c38b85ef0626143c03440198c9a1f343d680bb0b86000a009c00b000a01d2006c00b001a001401f8064801b0034003800500ce0d7c2ba806700e60a9c04781dd1fee4862006c2db000617bc033835f00da02ea005c00b0296004c001802d000e0b6c00680311e1a015c8b58898801b006400680ba8033004c005804d0296029c1af801900f50036324802d000e002c026814b00260034338800f0f99003602c80a08017052c00980030be201440228be7009e015c02d80bb0b86192403c8037011238c43118009094e002c06c856f0326003432980d70c6a031c07280832439003605e800d011a37d2044c2db01d501e632484ab0aea0e44311876d0ed20cfc181405b8832367c0684013802603341aa8003007717c40124013800617c4012803b0026027c00cc56d011602c4057835501a2006407a84550c12104c02d4077820a1324049406f806a16647ba405d823e06ba021cb9d011d006601b8452800300640008043125200b40a5885480873f9c021805d105203e202ec08f24ce000c02180a906f6036c02e8f3880033f9c000806f0139000602180f900f2120c00180a906f63b5400c80010ce649da000c0f9011e01dc044920304a2090c70d80011e2d02266e7808901be03840698f310b2a3cca03bc07701b501e600c8043013202747f384b91c0a01e2044ceab1b9e428c0bd91011c8101e604784a1011220a407c80a906f63b546e7861100f23c5c12a820120de3c4204ccfe7013a01bc02180f906f602a479b4043808615a4077404390d2000c098813d01de0264180804321f103be04c80aa80db19242e1806c81b717c4027408b81b6022a075c02d000d027600c80aa807301c40294035813a00d42b88038802f0f8400b40e387ca005a070c407002d037e206801680f301e400b40dd87d2005a06dc525002d00562aa801481b3156400a40d1884e0052067c42b002902de0cc80148147163400a40958b1e0052040c561002901c62ae801480c3130400a40598ada07fa02ac56b1d7900ce339908e8023144405b400781b2018404a8011000617c42f7800700e200fc1aa80af0ada00cc0518059002a033c06880551d7a006404780e7010103462b680af0956375406840d9809a030400340d18a861e1c3c287250fa2186a067c56f0aea15e400a89670101028603d856f014215e44b381048197000c064c5ef00cd02d60608046808717c4021409b8bde01a203bc489002d013604d80fb069a0b3c33a838510d6023c78080b1009a02d41e980770356069c9018e4a80ef0b3c7909267002e0e141338d8f1c46092411c8deb1dfa01dc34840c583360052007c70d0e42003a02fc0a9007a01c40328067005201a403985791fb60ec402f80ac818317c400140058bde000e0018004817f000c09f408f8006) (ReplayFast.packedGroup 1 0xb0012000c00085ef007a0d7c0144001801a003c00380090016000c00280010bde01a401e802900ca400c07381930085001e0068009000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28598 : (runProg 6 (evenMask 217) (s28598,get4 s28598 0) p28598).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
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
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h64 h78 h80 h84 h93 h108 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u84 Z2699 84) 116) 120)
  have u114 := (R u120 (R u116 (R u84 Z2705 84) 116) 120)
  have u124 := (R u120 (R u116 (R u84 Z2710 84) 116) 120)
  have u100 := (R u120 (R u116 (R u84 Z2711 84) 116) 120)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28598 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4025 u114 114),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z4876,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1820,Z5609,Z1820,Z1820⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z6880 u108 108),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R Z165 u20 20),Z4327,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1119,Z5261,Z1119,Z1119⟩,⟨(R u71 Z2023 71),(R Z5733 u115 115),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3321,Z7265,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z392 1),(R Z4473 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1336,(R Z5388 u124 124),Z1336,Z1336⟩,⟨Z2233,Z5998,Z2233,Z2233⟩,⟨Z3545,Z7613,Z3545,Z3545⟩⟩,⟨⟨Z564,(R Z4772 u100 100),Z564,Z564⟩,⟨(R Z1604 u127 127),(R (R Z5501 u115 115) u124 124),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2418,(R Z6721 u28 28),Z2418,Z2418⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4212,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z5200,Z907,Z907⟩,⟨(R Z1897 u53 53),(R (R Z5641 u114 114) u124 124),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2947 57),Z7002,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z270,(R Z4372 u93 93),Z270,Z270⟩,⟨(R u71 Z1158 71),(R Z5290 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u120 Z2072 120),(R Z5768 u114 114),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3373,(R Z7420 u80 80),Z3373,Z3373⟩⟩,⟨⟨Z450,Z4525,Z450,Z450⟩,⟨Z1389,(R (R Z5417 u124 124) u127 127),Z1389,Z1389⟩,⟨Z2251,(R Z6194 u28 28),Z2251,Z2251⟩,⟨Z3591,(R Z7708 u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u78 Z683 78),(R Z4798 u127 127),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1663 1),(R (R (R Z5526 u93 93) u100 100) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2461,Z6757,Z2461,Z2461⟩,Z3818⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4259 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5223 u93 93) u100 100),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1951,(R Z5672 u100 100),Z1951,Z1951⟩,⟨(R u57 Z3019 57),(R Z7128 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4396 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1212 120),(R Z5333 u93 93),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 Z2121 121),(R (R Z5805 u114 114) u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3422,(R Z7471 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z490,(R Z4584 u124 124),Z490,Z490⟩,⟨Z1461,(R Z5438 u115 115),Z1461,Z1461⟩,⟨(R (R Z2316 u46 46) u61 61),Z6422,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3642,(R (R Z7744 u28 28) u108 108),Z3642,Z3642⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4820 u93 93) u114 114),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1724,(R Z5552 u93 93),Z1724,Z1724⟩,⟨Z2507,Z6813,Z2507,Z2507⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4288,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u117 Z1056 117),(R Z5241 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1987 7),(R (R (R Z5700 u100 100) u115 115) u124 124),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3202 126),(R (R Z7198 u80 80) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4426,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1248 57),(R (R Z5357 u100 100) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2183 u108 108),(R (R Z5845 u115 115) u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3475,(R Z7568 u28 28),Z3475,Z3475⟩⟩,⟨⟨Z538,(R Z4666 u124 124),Z538,Z538⟩,⟨Z1558,(R Z5463 u127 127),Z1558,Z1558⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z6586 u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3691,Z7788,Z3691,Z3691⟩⟩,⟨⟨(R Z779 u14 14),(R (R Z4848 u100 100) u127 127),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1767,(R Z5588 u100 100),Z1767,Z1767⟩,⟨(R Z2637 u52 52),Z6851,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3947⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4042 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z4887 u124 124),Z864,Z864⟩,⟨Z1827,(R Z5615 u124 124),Z1827,Z1827⟩,⟨(R u120 Z2912 120),(R Z6913 u108 108),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨(R Z189 u100 100),Z4334,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R Z1128 u118 118),Z5270,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2041,(R (R Z5742 u114 114) u127 127),Z2041,Z2041⟩,⟨Z3326,Z7275,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z402 1),(R Z4479 u100 100),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1341,(R Z5392 u115 115),Z1341,Z1341⟩,⟨(R Z2238 u108 108),(R Z6014 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3550,(R Z7623 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R (R Z594 u80 80) u108 108),(R Z4778 u114 114),(R (R Z594 u80 80) u108 108),(R (R Z594 u80 80) u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5510 u93 93),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2428,Z6731,Z2428,Z2428⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4224,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z935,(R Z5207 u127 127),Z935,Z935⟩,⟨(R u117 Z1909 117),(R (R Z5652 u124 124) u127 127),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2952 121),Z7046,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z289,(R Z4379 u93 93),Z289,Z289⟩,⟨(R u71 Z1169 71),(R Z5296 u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R (R Z5777 u114 114) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3380,(R (R Z7440 u80 80) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z462 u14 14),(R Z4535 u115 115),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1393,(R Z5422 u93 93),Z1393,Z1393⟩,⟨Z2255,(R Z6314 u80 80),Z2255,Z2255⟩,⟨Z3611,(R Z7719 u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u78 Z695 78),Z4802,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u65 Z1692 65),(R Z5533 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6775 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4266 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1010 84),(R Z5227 u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1957,(R (R Z5678 u100 100) u124 124),Z1957,Z1957⟩,⟨(R u57 Z3029 57),Z7146,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4403 u93 93) u115 115),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1220 84),Z5341,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2128 121),(R Z5817 u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,Z7494,Z3428,Z3428⟩⟩,⟨⟨Z499,(R Z4602 u115 115),Z499,Z499⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5445 u100 100),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2323,Z6502,Z2323,Z2323⟩,⟨Z3649,(R Z7751 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u7 Z723 7),Z4828,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1734,(R (R Z5560 u93 93) u114 114),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6832,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4295 u115 115),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,(R Z5247 u100 100),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z5711 u114 114),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3209 126),Z7224,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4432,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1270 121),Z5364,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2188 u108 108),(R (R (R Z5856 u114 114) u115 115) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3498,(R Z7588 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z544,(R (R Z4685 u114 114) u124 124),Z544,Z544⟩,⟨Z1563,(R Z5472 u127 127),Z1563,Z1563⟩,⟨(R u126 Z2391 126),(R Z6614 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3707,Z7800,Z3707,Z3707⟩⟩,⟨⟨(R Z784 u14 14),(R Z4858 u127 127),(R Z784 u14 14),(R Z784 u14 14)⟩,⟨Z1773,(R (R Z5592 u100 100) u114 114),Z1773,Z1773⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6858,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3986⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4196,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z885 u20 20),(R (R Z4896 u115 115) u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1836,(R Z5623 u124 124),Z1836,Z1836⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z6961 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4348 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z5277,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u56 56),Z5753,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3341,(R Z7322 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4490 u100 100) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),(R Z5398 u115 115),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2243,Z6078,Z2243,Z2243⟩,⟨Z3569,(R Z7643 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4786,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1633,(R (R Z5515 u93 93) u114 114),Z1633,Z1633⟩,⟨(R Z2448 u127 127),Z6741,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4235 u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,Z5211,Z943,Z943⟩,⟨Z1924,(R (R Z5661 u100 100) u124 124),Z1924,Z1924⟩,⟨(R u121 Z2957 121),(R Z7075 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z296,(R Z4386 u93 93),Z296,Z296⟩,⟨Z1182,(R (R Z5305 u115 115) u124 124),Z1182,Z1182⟩,⟨(R u57 Z2095 57),(R (R Z5788 u124 124) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3386,(R (R (R Z7449 u28 28) u80 80) u108 108),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z473 78),(R Z4549 u127 127),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u84 Z1425 84),(R (R Z5429 u93 93) u124 124),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2259,(R Z6362 u28 28),Z2259,Z2259⟩,⟨Z3616,(R Z7733 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4811 u124 124),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨(R u65 Z1700 65),(R (R Z5537 u93 93) u115 115),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2482,(R Z6788 u80 80),Z2482,Z2482⟩,Z3840⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4275,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R (R Z5233 u93 93) u124 124),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z1971 u118 118),(R (R Z5685 u100 100) u124 124),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3033 57),(R Z7154 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4417 u93 93) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1224 120),Z5345,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2145,(R (R Z5826 u114 114) u124 124),Z2145,Z2145⟩,⟨Z3445,Z7515,Z3445,Z3445⟩⟩,⟨⟨Z515,(R Z4631 u115 115),Z515,Z515⟩,⟨(R u126 Z1544 126),(R (R Z5452 u100 100) u124 124),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2339,Z6522,Z2339,Z2339⟩,⟨Z3656,(R (R Z7763 u28 28) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u71 Z746 71),(R Z4837 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,(R (R Z5570 u93 93) u124 124),Z1756,Z1756⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6840 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3885⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4310 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u54 Z1083 54),(R Z5251 u100 100),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u71 Z2010 71),Z5718,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7248 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4445 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1288,(R Z5371 u124 124),Z1288,Z1288⟩,⟨Z2198,Z5958,Z2198,Z2198⟩,⟨Z3505,(R Z7592 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z548,(R (R Z4702 u115 115) u124 124),Z548,Z548⟩,⟨Z1571,(R Z5480 u127 127),Z1571,Z1571⟩,⟨Z2402,(R Z6638 u108 108),Z2402,Z2402⟩,⟨Z3715,(R Z7823 u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u1 Z821 1),(R Z4863 u115 115),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1790,Z5599,Z1790,Z1790⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6863,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z3994 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4204,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,Z5195,Z895,Z895⟩,⟨Z1871,(R Z5630 u124 124),Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z6988 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4364 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5283 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u120 Z2059 120),(R Z5760 u127 127),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3355,(R (R Z7413 u28 28) u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4508 u100 100) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,(R (R Z5406 u114 114) u124 124),Z1374,Z1374⟩,⟨Z2247,(R Z6130 u28 28),Z2247,Z2247⟩,⟨Z3575,(R Z7689 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u78 Z629 78),Z4791,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1656 u80 80),(R (R Z5522 u93 93) u100 100),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R Z2452 u127 127),Z6750,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4249 u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z998 84),(R Z5216 u114 114),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1931,(R Z5665 u100 100),Z1931,Z1931⟩,⟨(R (R u121 Z2964 121) u125 125),Z7098,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4392 u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5321 u114 114),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2112 121),(R Z5795 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3413,(R (R Z7464 u80 80) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z482,Z4563,Z482,Z482⟩,⟨(R u84 Z1434 84),Z5433,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2264,Z6390,Z2264,Z2264⟩,⟨Z3633,(R (R Z7737 u28 28) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u7 Z707 7),(R Z4815 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1712,(R Z5544 u93 93),Z1712,Z1712⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6802 u108 108),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4284,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1044,Z5237,Z1044,Z1044⟩,⟨Z1977,(R (R Z5691 u100 100) u124 124),Z1977,Z1977⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7181,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4421 u100 100),Z334,Z334⟩,⟨(R u57 Z1239 57),(R Z5353 u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5837 u124 124) u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3469,Z7547,Z3469,Z3469⟩⟩,⟨⟨Z525,(R Z4650 u114 114),Z525,Z525⟩,⟨Z1554,Z5456,Z1554,Z1554⟩,⟨(R Z2346 u125 125),(R Z6550 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3668,Z7777,Z3668,Z3668⟩⟩,⟨⟨Z768,(R Z4842 u100 100),Z768,Z768⟩,⟨(R (R Z1762 u100 100) u114 114),(R (R (R Z5579 u93 93) u115 115) u124 124),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2630,(R (R Z6844 u28 28) u108 108),Z2630,Z2630⟩,(R Z3919 u93 93)⟩⟩,⟨⟨⟨Z159,Z4318,Z159,Z159⟩,⟨Z1105,(R (R Z5257 u100 100) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R Z5726 u114 114),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3317,(R Z7254 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z370 71),(R Z4464 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5380 u124 124),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2212,Z5978,Z2212,Z2212⟩,⟨Z3521,Z7602,Z3521,Z3521⟩⟩,⟨⟨Z555,(R (R Z4730 u124 124) u127 127),Z555,Z555⟩,⟨(R Z1600 u93 93),(R Z5492 u124 124),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2407,(R Z6690 u108 108),Z2407,Z2407⟩,⟨Z3727,(R Z7837 u108 108),Z3727,Z3727⟩⟩,⟨⟨(R u1 Z828 1),Z4869,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1815 u100 100) u115 115),(R Z5603 u115 115),(R (R Z1815 u100 100) u115 115),(R (R Z1815 u100 100) u115 115)⟩,⟨Z2843,(R Z6870 u108 108),Z2843,Z2843⟩,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4026 u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z4877 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1822,Z5610,Z1822,Z1822⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6882,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R Z166 u20 20),Z4328,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1124 u118 118),(R Z5266 u124 124),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2030,(R Z5736 u124 124),Z2030,Z2030⟩,⟨Z3322,(R Z7268 u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u1 Z396 1),(R Z4474 u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1337,(R Z5389 u127 127),Z1337,Z1337⟩,⟨Z2234,Z6002,Z2234,Z2234⟩,⟨Z3546,(R Z7614 u108 108),Z3546,Z3546⟩⟩,⟨⟨Z574,Z4773,Z574,Z574⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5502 u115 115) u127 127),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2420,Z6723,Z2420,Z2420⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4216,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u114 114),Z5201,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u117 Z1900 117),(R (R Z5642 u114 114) u127 127),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7012 u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4374 u93 93) u100 100),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1163 71),(R Z5291 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u120 Z2076 120),(R Z5769 u115 115),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z3375,(R (R Z7430 u80 80) u108 108),Z3375,Z3375⟩⟩,⟨⟨Z456,Z4527,Z456,Z456⟩,⟨Z1390,(R (R Z5419 u93 93) u100 100),Z1390,Z1390⟩,⟨Z2252,Z6202,Z2252,Z2252⟩,⟨Z3593,Z7712,Z3593,Z3593⟩⟩,⟨⟨(R u78 Z684 78),(R Z4799 u93 93),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u1 Z1666 1),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2463,Z6759,Z2463,Z2463⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4260 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5224 u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1952,(R Z5673 u100 100),Z1952,Z1952⟩,⟨(R u57 Z3020 57),(R (R Z7133 u28 28) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4397 u93 93) u114 114),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R (R Z5334 u93 93) u114 114),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u121 Z2123 121),(R (R Z5806 u114 114) u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3424,(R (R Z7479 u80 80) u108 108),Z3424,Z3424⟩⟩,⟨⟨Z493,(R Z4586 u127 127),Z493,Z493⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5441 u124 124),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6434 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3644,(R Z7747 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4824 u93 93) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1726,(R (R Z5553 u93 93) u114 114),Z1726,Z1726⟩,⟨(R u57 Z2509 57),(R Z6814 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3866⟩⟩,⟨⟨⟨Z88,(R Z4289 u114 114),Z88,Z88⟩,⟨(R u117 Z1062 117),(R Z5242 u115 115),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1990 7),(R (R (R Z5701 u100 100) u115 115) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3203 126),(R Z7211 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4428,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1253 57),(R (R Z5361 u100 100) u124 124),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2185 u108 108),(R (R Z5846 u115 115) u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3489,(R Z7578 u28 28),Z3489,Z3489⟩⟩,⟨⟨Z540,(R Z4667 u124 124),Z540,Z540⟩,⟨Z1559,Z5466,Z1559,Z1559⟩,⟨(R u126 Z2386 126),Z6602,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3692,(R Z7791 u108 108),Z3692,Z3692⟩⟩,⟨⟨(R Z780 u14 14),Z4849,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1768,(R Z5589 u100 100),Z1768,Z1768⟩,⟨(R u117 Z2757 117),(R Z6852 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z3967 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4046 u127 127),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z873,(R Z4888 u127 127),Z873,Z873⟩,⟨Z1829,(R Z5616 u127 127),Z1829,Z1829⟩,⟨(R u120 Z2913 120),(R Z6939 u80 80),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4341,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1129,(R Z5271 u114 114),Z1129,Z1129⟩,⟨Z2045,(R (R Z5745 u115 115) u124 124),Z2045,Z2045⟩,⟨Z3333,(R Z7283 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z415 65),(R Z4482 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1355,(R Z5395 u124 124),Z1355,Z1355⟩,⟨(R Z2239 u108 108),Z6018,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3563,(R Z7627 u108 108),Z3563,Z3563⟩⟩,⟨⟨(R (R Z595 u80 80) u108 108),(R Z4782 u124 124),(R (R Z595 u80 80) u108 108),(R (R Z595 u80 80) u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5511 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2434,(R Z6733 u80 80),Z2434,Z2434⟩,Z3752⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4226,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z938 u20 20),(R Z5208 u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u117 Z1911 117),(R Z5653 u100 100),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2953 121),(R Z7049 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z290 78),(R Z4380 u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1171 71),(R Z5297 u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R (R Z5778 u114 114) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3382,(R (R Z7444 u28 28) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z467 78),(R Z4545 u124 124),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1421,(R Z5424 u93 93),Z1421,Z1421⟩,⟨Z2256,(R Z6318 u80 80),Z2256,Z2256⟩,⟨Z3613,(R Z7723 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u78 Z696 78),Z4803,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u65 Z1694 65),(R Z5534 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z6783 u28 28) u80 80),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4271,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5228 u93 93),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1961,(R (R Z5679 u100 100) u127 127),Z1961,Z1961⟩,⟨(R u57 Z3030 57),(R Z7148 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4414 u93 93) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5342,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2131,(R Z5818 u115 115),Z2131,Z2131⟩,⟨Z3430,(R Z7497 u108 108),Z3430,Z3430⟩⟩,⟨⟨Z503,(R Z4603 u115 115),Z503,Z503⟩,⟨(R u126 Z1539 126),(R Z5446 u100 100),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2332,Z6506,Z2332,Z2332⟩,⟨Z3651,(R Z7753 u28 28),Z3651,Z3651⟩⟩,⟨⟨(R u7 Z725 7),Z4831,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1735,(R (R Z5564 u93 93) u124 124),Z1735,Z1735⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6834,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4306 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z5248 u100 100),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R Z5715 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7234 u108 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4434,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),Z5365,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2189,(R (R (R Z5862 u114 114) u124 124) u127 127),Z2189,Z2189⟩,⟨Z3500,(R Z7589 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z545,(R (R Z4686 u114 114) u124 124),Z545,Z545⟩,⟨Z1566,Z5474,Z1566,Z1566⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6618,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3708,(R Z7808 u108 108),Z3708,Z3708⟩⟩,⟨⟨Z811,Z4859,Z811,Z811⟩,⟨Z1779,(R (R Z5596 u100 100) u124 124),Z1779,Z1779⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z6859 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4199 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z887 u20 20),(R (R Z4897 u115 115) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1839 u52 52),(R Z5624 u127 127),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 Z2924 120),Z6964,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4350 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),Z5278,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2054 u56 56),Z5754,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3351,(R (R Z7358 u28 28) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4494 u100 100) u115 115),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1364 u28 28),(R Z5401 u124 124),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2244,(R Z6086 u108 108),Z2244,Z2244⟩,⟨Z3570,(R (R Z7648 u28 28) u108 108),Z3570,Z3570⟩⟩,⟨⟨Z599,(R Z4787 u100 100),Z599,Z599⟩,⟨(R Z1653 u80 80),(R (R Z5516 u93 93) u115 115),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2449,Z6743,Z2449,Z2449⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4246 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z945 84),Z5212,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1925,(R (R Z5662 u100 100) u127 127),Z1925,Z1925⟩,⟨(R u121 Z2961 121),(R (R Z7078 u80 80) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4387 u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1184,(R (R Z5306 u115 115) u127 127),Z1184,Z1184⟩,⟨(R u57 Z2097 57),(R Z5790 u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3388,(R (R Z7450 u28 28) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z478 78),Z4554,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1426,(R (R Z5430 u93 93) u127 127),Z1426,Z1426⟩,⟨Z2260,Z6370,Z2260,Z2260⟩,⟨Z3618,(R Z7734 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4812 u127 127),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u65 Z1701 65),(R (R Z5540 u93 93) u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2488,(R (R Z6789 u80 80) u108 108),Z2488,Z2488⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4276,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R (R Z5234 u93 93) u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R Z1974 u118 118),(R (R Z5686 u100 100) u127 127),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3060 121),Z7155,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4418 u93 93) u127 127),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),(R Z5346 u114 114),(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2151,(R (R Z5827 u114 114) u127 127),Z2151,Z2151⟩,⟨Z3446,(R Z7518 u108 108),Z3446,Z3446⟩⟩,⟨⟨Z518,(R Z4644 u124 124),Z518,Z518⟩,⟨(R u126 (R u78 Z1545 78) 126),(R (R Z5453 u100 100) u127 127),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨(R Z2342 u125 125),(R Z6534 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3658,(R (R Z7765 u28 28) u108 108),Z3658,Z3658⟩⟩,⟨⟨(R u71 Z748 71),(R Z4839 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5571 u93 93) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2625,(R Z6841 u28 28),Z2625,Z2625⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4311 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,(R (R Z5252 u100 100) u114 114),Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R Z5723 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7250 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4450 u115 115),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1296,(R Z5372 u127 127),Z1296,Z1296⟩,⟨Z2204,Z5962,Z2204,Z2204⟩,⟨Z3506,(R (R Z7593 u28 28) u108 108),Z3506,Z3506⟩⟩,⟨⟨Z550,(R (R Z4703 u115 115) u124 124),Z550,Z550⟩,⟨Z1572,(R Z5486 u124 124),Z1572,Z1572⟩,⟨Z2403,Z6642,Z2403,Z2403⟩,⟨Z3716,Z7824,Z3716,Z3716⟩⟩,⟨⟨(R u1 Z823 1),(R Z4866 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,Z5600,Z1791,Z1791⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6864,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4205 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R Z5196 u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1873,(R Z5631 u127 127),Z1873,Z1873⟩,⟨(R u57 Z2941 57),(R Z6992 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z247,(R Z4366 u127 127),Z247,Z247⟩,⟨(R u7 Z1146 7),(R Z5284 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u120 Z2064 120),Z5761,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨Z3357,(R Z7416 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z436,(R (R Z4510 u100 100) u127 127),Z436,Z436⟩,⟨Z1379,(R (R Z5407 u114 114) u127 127),Z1379,Z1379⟩,⟨Z2248,Z6138,Z2248,Z2248⟩,⟨Z3577,(R (R Z7693 u28 28) u108 108),Z3577,Z3577⟩⟩,⟨⟨(R u78 Z632 78),Z4792,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1657 u80 80),(R (R Z5523 u93 93) u100 100),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2453 u127 127),Z6753,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4252 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z999 84),(R Z5220 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u54 Z1934 54),(R (R Z5666 u100 100) u114 114),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7099,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4393 u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),(R (R Z5328 u93 93) u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u121 Z2115 121),(R Z5796 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3415,(R Z7468 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u78 Z483 78),(R Z4565 u114 114),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1437 84),Z5434,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2295,(R Z6410 u28 28),Z2295,Z2295⟩,⟨Z3635,(R Z7738 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u7 Z710 7),(R Z4816 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1714,(R (R Z5545 u93 93) u114 114),Z1714,Z1714⟩,⟨(R Z2504 u80 80),(R Z6808 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4285,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1046 u53 53),Z5238,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1981 7),(R (R Z5692 u100 100) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7184 u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4422 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R Z5354 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5838 u114 114) u115 115),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3470,(R Z7548 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z526,(R Z4654 u115 115),Z526,Z526⟩,⟨Z1555,Z5457,Z1555,Z1555⟩,⟨(R u126 Z2377 126),(R (R Z6554 u28 28) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3670,(R Z7778 u108 108),Z3670,Z3670⟩⟩,⟨⟨Z776,(R (R Z4843 u100 100) u114 114),Z776,Z776⟩,⟨(R Z1763 u114 114),(R (R (R Z5580 u93 93) u115 115) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2632,(R Z6845 u28 28),Z2632,Z2632⟩,Z3923⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4322 u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1108,Z5258,Z1108,Z1108⟩,⟨(R u71 Z2019 71),(R Z5730 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3318,Z7258,Z3318,Z3318⟩⟩,⟨⟨(R Z386 u80 80),(R Z4466 u127 127),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5382,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2226,Z5986,Z2226,Z2226⟩,⟨Z3522,Z7605,Z3522,Z3522⟩⟩,⟨⟨Z557,Z4768,Z557,Z557⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5493 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2409,(R Z6698 u108 108),Z2409,Z2409⟩,⟨Z3729,(R Z7839 u108 108),Z3729,Z3729⟩⟩,⟨⟨(R u65 Z843 65),(R Z4870 u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1816 u100 100) u115 115),(R Z5606 u124 124),(R (R Z1816 u100 100) u115 115),(R (R Z1816 u100 100) u115 115)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6874 u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4030 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z4882 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1823,(R Z5611 u114 114),Z1823,Z1823⟩,⟨(R u120 (R u116 Z2910 116) 120),Z6893,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨(R u84 Z181 84),Z4330,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1126 u118 118),(R Z5267 u127 127),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2032,(R Z5737 u127 127),Z2032,Z2032⟩,⟨Z3323,Z7273,Z3323,Z3323⟩⟩,⟨⟨(R u1 Z398 1),(R Z4477 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1339,Z5390,Z1339,Z1339⟩,⟨(R Z2236 u108 108),Z6006,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3547,Z7617,Z3547,Z3547⟩⟩,⟨⟨Z575,Z4774,Z575,Z575⟩,⟨Z1606,(R (R Z5508 u124 124) u127 127),Z1606,Z1606⟩,⟨Z2423,Z6724,Z2423,Z2423⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4218,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z928,(R Z5202 u114 114),Z928,Z928⟩,⟨(R u117 Z1903 117),(R (R Z5645 u115 115) u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2949 121),(R Z7031 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4375 u93 93) u100 100),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1165 71),(R Z5292 u114 114),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2078 u100 100),(R Z5772 u124 124),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3376,(R (R Z7434 u28 28) u80 80),Z3376,Z3376⟩⟩,⟨⟨Z460,(R Z4529 u114 114),Z460,Z460⟩,⟨Z1391,(R Z5420 u93 93),Z1391,Z1391⟩,⟨Z2253,Z6206,Z2253,Z2253⟩,⟨Z3596,Z7713,Z3596,Z3596⟩⟩,⟨⟨(R u78 Z686 78),Z4800,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u1 Z1672 1),(R (R (R Z5531 u93 93) u100 100) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2472,(R Z6760 u108 108),Z2472,Z2472⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4262,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1008 84),(R Z5225 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1954,(R (R Z5674 u100 100) u114 114),Z1954,Z1954⟩,⟨(R u57 Z3021 57),Z7138,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4399 u93 93) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1217 120),(R (R Z5338 u93 93) u124 124),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 Z2125 121),(R (R Z5810 u115 115) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3425,(R (R Z7483 u80 80) u108 108),Z3425,Z3425⟩⟩,⟨⟨Z496,Z4590,Z496,Z496⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5443 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6454 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3645,(R Z7749 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4825 u93 93) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1729,(R (R Z5557 u93 93) u124 124),Z1729,Z1729⟩,⟨(R u57 Z2521 57),Z6815,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4291 u114 114),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5245 u124 124),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1992 7),(R (R (R Z5707 u100 100) u124 124) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3205 126),(R Z7217 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4429,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1254 57),(R (R Z5362 u100 100) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2186 u108 108),(R (R Z5852 u124 124) u127 127),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3491,Z7581,Z3491,Z3491⟩⟩,⟨⟨Z541,(R Z4670 u127 127),Z541,Z541⟩,⟨Z1560,(R Z5467 u114 114),Z1560,Z1560⟩,⟨(R u126 Z2388 126),Z6606,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3694,Z7798,Z3694,Z3694⟩⟩,⟨⟨(R Z782 u14 14),(R Z4853 u114 114),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1770,(R Z5590 u100 100),Z1770,Z1770⟩,⟨(R u117 Z2761 117),Z6853,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3982⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4191,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z882,(R (R Z4892 u114 114) u124 124),Z882,Z882⟩,⟨Z1831,Z5618,Z1831,Z1831⟩,⟨(R u120 Z2914 120),(R (R Z6942 u80 80) u108 108),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4342,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5275 u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2048,(R (R Z5746 u115 115) u127 127),Z2048,Z2048⟩,⟨Z3337,(R Z7287 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z418 65),(R Z4485 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1358,(R Z5396 u127 127),Z1358,Z1358⟩,⟨(R Z2240 u108 108),Z6026,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3564,(R Z7629 u108 108),Z3564,Z3564⟩⟩,⟨⟨(R Z596 u108 108),(R Z4783 u127 127),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5512 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2438,(R Z6738 u28 28),Z2438,Z2438⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4228,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u20 20),Z5209,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u117 Z1914 117),(R Z5656 u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2955 121),Z7050,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4383 u93 93),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1172 71),(R (R Z5301 u114 114) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),(R (R Z5781 u115 115) u124 124),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3384,(R (R Z7446 u28 28) u80 80),Z3384,Z3384⟩⟩,⟨⟨Z470,(R Z4547 u124 124),Z470,Z470⟩,⟨(R u84 Z1422 84),(R (R Z5425 u93 93) u114 114),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2257,(R (R Z6334 u80 80) u108 108),Z2257,Z2257⟩,⟨Z3614,(R Z7727 u108 108),Z3614,Z3614⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4806,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u65 Z1695 65),(R Z5535 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2479 u64 64),(R Z6785 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4272,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5229 u93 93) u114 114),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1963,(R Z5680 u100 100),Z1963,Z1963⟩,⟨(R u57 Z3031 57),Z7151,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4415 u93 93) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,Z5343,Z1222,Z1222⟩,⟨Z2136,(R Z5821 u124 124),Z2136,Z2136⟩,⟨Z3441,Z7505,Z3441,Z3441⟩⟩,⟨⟨Z512,(R Z4614 u124 124),Z512,Z512⟩,⟨(R u126 Z1541 126),(R Z5447 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2334,Z6514,Z2334,Z2334⟩,⟨Z3653,(R (R Z7755 u28 28) u108 108),Z3653,Z3653⟩⟩,⟨⟨(R u71 Z742 71),(R Z4832 u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1738,(R (R Z5565 u93 93) u127 127),Z1738,Z1738⟩,⟨(R u54 Z2566 54),(R Z6835 u108 108),(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4307 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u54 Z1080 54),(R Z5249 u100 100),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1997 7),(R Z5716 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7241,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),Z4438,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1276 121),Z5366,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2194,(R (R (R Z5868 u115 115) u124 124) u127 127),Z2194,Z2194⟩,⟨Z3501,(R Z7590 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z546,(R (R Z4687 u114 114) u124 124),Z546,Z546⟩,⟨Z1568,(R Z5475 u114 114),Z1568,Z1568⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6626,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3710,(R Z7812 u108 108),Z3710,Z3710⟩⟩,⟨⟨(R u1 Z814 1),Z4861,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R (R Z5597 u100 100) u127 127),Z1787,Z1787⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6860,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3989⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4200 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z891 84),(R (R Z4903 u124 124) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1842 u52 52),Z5625,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z6978 u108 108),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4351 u115 115),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5279 u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u56 56),(R Z5755 u114 114),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3352,(R Z7373 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4495 u100 100) u115 115),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1365 u28 28),(R Z5402 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2245,Z6090,Z2245,Z2245⟩,⟨Z3572,Z7653,Z3572,Z3572⟩⟩,⟨⟨(R Z620 u14 14),Z4788,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1654,(R (R Z5519 u93 93) u124 124),Z1654,Z1654⟩,⟨(R Z2450 u127 127),(R Z6744 u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4247 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z948 84),Z5214,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u54 Z1927 54),(R Z5663 u100 100),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R u121 Z2962 121),Z7088,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4388 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1196,(R (R Z5312 u124 124) u127 127),Z1196,Z1196⟩,⟨(R u57 Z2099 57),(R Z5791 u115 115),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3390,(R Z7461 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z479 78),Z4561,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u84 Z1428 84),(R Z5431 u100 100),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2261,Z6382,Z2261,Z2261⟩,⟨Z3619,(R Z7735 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u78 Z703 78),(R Z4813 u93 93),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u65 Z1703 65),(R (R Z5541 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2501 u108 108),(R Z6790 u80 80),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4278,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1017 84),(R Z5235 u100 100),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1975 u118 118),(R (R Z5687 u100 100) u114 114),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),(R Z7163 u108 108),(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4419 u93 93) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 Z1228 120),(R Z5350 u124 124),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5830 u115 115) u124 124),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3447,(R Z7522 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z519,(R Z4646 u127 127),Z519,Z519⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5454,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2344 u125 125),(R Z6538 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3661,Z7769,Z3661,Z3661⟩⟩,⟨⟨(R u71 Z749 71),(R Z4840 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1760 u100 100),(R (R (R Z5575 u93 93) u114 114) u124 124),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2626,(R Z6842 u28 28),Z2626,Z2626⟩,Z3895⟩⟩,⟨⟨⟨Z141,(R Z4314 u93 93),Z141,Z141⟩,⟨(R u54 Z1089 54),(R (R Z5253 u100 100) u115 115),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2013 71),(R Z5724 u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7252 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4451 u115 115),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5375,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z5970 u80 80),Z2207,Z2207⟩,⟨Z3517,(R Z7594 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z551,(R (R Z4704 u115 115) u124 124),Z551,Z551⟩,⟨Z1574,(R Z5487 u127 127),Z1574,Z1574⟩,⟨Z2404,(R Z6658 u108 108),Z2404,Z2404⟩,⟨Z3722,(R Z7827 u108 108),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z825 1),(R Z4867 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1813 u100 100),Z5601,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2825,(R Z6865 u108 108),Z2825,Z2825⟩,Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4206 u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z902 84),Z5197,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1893,(R Z5636 u124 124),Z1893,Z1893⟩,⟨(R u57 Z2945 57),(R Z6995 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4370 u93 93),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1148 7),Z5285,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u120 Z2070 120),(R Z5762 u114 114),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z3359,(R Z7418 u80 80),Z3359,Z3359⟩⟩,⟨⟨Z440,Z4521,Z440,Z440⟩,⟨Z1386,(R (R Z5410 u115 115) u124 124),Z1386,Z1386⟩,⟨Z2249,Z6142,Z2249,Z2249⟩,⟨Z3579,(R Z7694 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z638,(R Z4793 u114 114),Z638,Z638⟩,⟨(R Z1658 u80 80),(R (R Z5524 u93 93) u100 100),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2454,(R Z6754 u28 28),Z2454,Z2454⟩,Z3787⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4254,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5221 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1937,(R (R Z5670 u100 100) u124 124),Z1937,Z1937⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7110,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4394 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5329 u93 93),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2117 121),(R Z5797 u115 115),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3417,(R Z7469 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z484 78),(R Z4571 u115 115),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1443 u124 124),Z5436,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨Z2308,Z6414,Z2308,Z2308⟩,⟨Z3637,(R Z7741 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u7 Z713 7),(R Z4818 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1720,(R (R Z5549 u93 93) u124 124),Z1720,Z1720⟩,⟨(R (R Z2505 u80 80) u108 108),Z6810,(R (R Z2505 u80 80) u108 108),(R (R Z2505 u80 80) u108 108)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4286,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1047 u53 53),Z5239,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u7 Z1984 7),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7192 u28 28) u80 80),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4424 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1244 57),(R Z5355 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2171,(R (R Z5841 u114 114) u124 124),Z2171,Z2171⟩,⟨Z3471,(R Z7557 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z529,(R Z4655 u115 115),Z529,Z529⟩,⟨Z1556,(R Z5459 u115 115),Z1556,Z1556⟩,⟨(R u126 Z2380 126),(R Z6566 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3689,Z7779,Z3689,Z3689⟩⟩,⟨⟨Z777,(R (R Z4844 u100 100) u115 115),Z777,Z777⟩,⟨(R (R Z1764 u100 100) u114 114),(R (R (R Z5586 u93 93) u124 124) u127 127),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2633,(R Z6847 u28 28),Z2633,Z2633⟩,Z3931⟩⟩,⟨⟨⟨Z163,(R Z4324 u100 100),Z163,Z163⟩,⟨Z1110,Z5259,Z1110,Z1110⟩,⟨(R u71 Z2021 71),(R Z5731 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3319,(R Z7261 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z387,(R Z4469 u100 100),Z387,Z387⟩,⟨Z1326,Z5383,Z1326,Z1326⟩,⟨Z2228,(R Z5990 u28 28),Z2228,Z2228⟩,⟨Z3524,(R Z7608 u108 108),Z3524,Z3524⟩⟩,⟨⟨Z559,(R Z4770 u93 93),Z559,Z559⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5497 u114 114) u124 124),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2411,Z6714,Z2411,Z2411⟩,⟨Z3732,(R Z7843 u108 108),Z3732,Z3732⟩⟩,⟨⟨(R u65 Z845 65),(R Z4874 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1817 u115 115),(R Z5607 u127 127),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R Z2850 u56 56),Z6875,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4031 u115 115),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R Z4883 u114 114),Z859,Z859⟩,⟨Z1825,(R Z5612 u115 115),Z1825,Z1825⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6910,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u84 Z184 84),Z4332,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1127 u118 118),Z5269,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2035,(R (R Z5741 u114 114) u124 124),Z2035,Z2035⟩,⟨Z3325,(R Z7274 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z401 1),(R Z4478 u100 100),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1340,(R Z5391 u114 114),Z1340,Z1340⟩,⟨(R Z2237 u108 108),Z6010,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3548,(R Z7619 u108 108),Z3548,Z3548⟩⟩,⟨⟨(R Z593 u80 80),Z4777,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1614,(R (R Z5509 u93 93) u100 100),Z1614,Z1614⟩,⟨Z2426,(R Z6727 u108 108),Z2426,Z2426⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4221,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z932,(R Z5206 u124 124),Z932,Z932⟩,⟨(R u117 Z1905 117),(R (R Z5646 u115 115) u127 127),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2951 121),(R Z7043 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4377 u93 93),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1167 71),(R Z5293 u115 115),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z5773 u127 127),Z2083,Z2083⟩,⟨Z3378,(R Z7437 u80 80),Z3378,Z3378⟩⟩,⟨⟨(R Z461 u14 14),(R Z4532 u114 114),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1392,(R Z5421 u93 93),Z1392,Z1392⟩,⟨Z2254,(R Z6218 u108 108),Z2254,Z2254⟩,⟨Z3610,(R Z7714 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u78 Z687 78),(R Z4801 u100 100),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u65 Z1689 65),(R Z5532 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6761,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4263,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5226 u93 93),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1955,(R (R Z5675 u100 100) u115 115),Z1955,Z1955⟩,⟨(R u57 Z3022 57),Z7145,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4400 u93 93) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1219 84),(R Z5340 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2126 121),(R (R Z5816 u124 124) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,(R Z7491 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z497,Z4594,Z497,Z497⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5444 u100 100),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6494 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3647,(R (R Z7750 u28 28) u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u7 Z722 7),(R Z4826 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1732,(R (R Z5558 u93 93) u127 127),Z1732,Z1732⟩,⟨(R u57 Z2522 57),Z6831,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4294 u115 115),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5246 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z5710,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3206 126),(R Z7223 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4430,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),Z5363,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,(R (R (R Z5855 u114 114) u115 115) u124 124),Z2187,Z2187⟩,⟨Z3495,(R Z7584 u108 108),Z3495,Z3495⟩⟩,⟨⟨Z543,(R (R Z4675 u114 114) u115 115),Z543,Z543⟩,⟨Z1562,(R Z5471 u124 124),Z1562,Z1562⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6610,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3696,(R Z7799 u108 108),Z3696,Z3696⟩⟩,⟨⟨Z783,(R Z4857 u124 124),Z783,Z783⟩,⟨Z1771,(R Z5591 u100 100),Z1771,Z1771⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6856,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4192,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z884,(R (R Z4893 u114 114) u127 127),Z884,Z884⟩,⟨Z1833,(R Z5619 u114 114),Z1833,Z1833⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z6955 u108 108),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4344,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5276 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,(R (R Z5752 u124 124) u127 127),Z2052,Z2052⟩,⟨Z3339,Z7313,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z421 65),(R Z4486 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1361,(R Z5397 u114 114),Z1361,Z1361⟩,⟨Z2241,(R Z6062 u28 28),Z2241,Z2241⟩,⟨Z3566,(R Z7639 u108 108),Z3566,Z3566⟩⟩,⟨⟨(R (R Z597 u80 80) u108 108),(R Z4785 u93 93),(R (R Z597 u80 80) u108 108),(R (R Z597 u80 80) u108 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5514 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2440,Z6740,Z2440,Z2440⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4232 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z942 u20 20),(R Z5210 u100 100),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1919,(R (R Z5657 u100 100) u114 114),Z1919,Z1919⟩,⟨(R u121 Z2956 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4384 u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1175 71),(R (R Z5302 u114 114) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),(R (R Z5782 u115 115) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3385,(R (R Z7448 u28 28) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z472 78),(R Z4548 u124 124),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1423,(R (R Z5426 u93 93) u115 115),Z1423,Z1423⟩,⟨Z2258,Z6358,Z2258,Z2258⟩,⟨Z3615,(R Z7729 u108 108),Z3615,Z3615⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4807 u114 114),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u65 Z1698 65),(R (R Z5536 u93 93) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6786 u80 80),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4274,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5230 u93 93) u115 115),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1965,(R (R Z5681 u100 100) u114 114),Z1965,Z1965⟩,⟨(R u57 Z3032 57),Z7153,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4416 u93 93) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u120 Z1223 120),Z5344,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2140,(R Z5822 u127 127),Z2140,Z2140⟩,⟨Z3443,(R Z7508 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z514,(R Z4618 u127 127),Z514,Z514⟩,⟨(R u126 (R u78 Z1542 78) 126),(R (R Z5448 u100 100) u114 114),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2336,(R Z6518 u108 108),Z2336,Z2336⟩,⟨Z3654,(R (R Z7759 u28 28) u108 108),Z3654,Z3654⟩⟩,⟨⟨(R u71 Z745 71),(R Z4836 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1743,(R (R Z5566 u93 93) u114 114),Z1743,Z1743⟩,⟨(R u54 Z2579 54),(R Z6839 u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4308 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1082,(R Z5250 u100 100),Z1082,Z1082⟩,⟨(R u71 Z2007 71),Z5717,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7244 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4444,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1277 121),(R Z5367 u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2196,Z5954,Z2196,Z2196⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z547,(R (R Z4688 u114 114) u124 124),Z547,Z547⟩,⟨Z1569,(R Z5479 u124 124),Z1569,Z1569⟩,⟨Z2401,Z6634,Z2401,Z2401⟩,⟨Z3713,(R Z7814 u108 108),Z3713,Z3713⟩⟩,⟨⟨(R u1 Z817 1),(R Z4862 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,Z5598,Z1788,Z1788⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6862,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z3990⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4201,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z892 84),(R Z5194 u93 93),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1844 u52 52),(R Z5626 u114 114),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2939 57),Z6985,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4362 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5280 u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2056 u56 56),(R Z5759 u124 124),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z3353,(R Z7404 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4506 u100 100) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1373,(R (R Z5403 u114 114) u115 115),Z1373,Z1373⟩,⟨Z2246,Z6114,Z2246,Z2246⟩,⟨Z3574,(R Z7688 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z621 u14 14),Z4789,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1655 u80 80),(R (R Z5521 u93 93) u100 100),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2451 u127 127),(R Z6749 u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4248 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u115 115),Z5215,(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z1928,(R Z5664 u100 100),Z1928,Z1928⟩,⟨(R u121 Z2963 121),(R Z7097 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4391 u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1203 u20 20),(R Z5315 u100 100),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u57 Z2100 57),(R Z5794 u124 124),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3412,(R Z7463 u80 80),Z3412,Z3412⟩⟩,⟨⟨Z481,Z4562,Z481,Z481⟩,⟨(R u84 Z1431 84),Z5432,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2262,(R Z6386 u108 108),Z2262,Z2262⟩,⟨Z3620,(R Z7736 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z4814 u93 93) u100 100),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1706,(R Z5543 u93 93),Z1706,Z1706⟩,⟨(R (R Z2502 u80 80) u108 108),Z6799,(R (R Z2502 u80 80) u108 108),(R (R Z2502 u80 80) u108 108)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4283,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1023,Z5236,Z1023,Z1023⟩,⟨(R Z1976 u118 118),(R (R Z5688 u100 100) u115 115),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7167 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4420 u93 93) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,(R Z5352 u100 100),Z1235,Z1235⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z5831 u115 115) u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3449,(R (R Z7527 u28 28) u108 108),Z3449,Z3449⟩⟩,⟨⟨Z522,(R Z4648 u127 127),Z522,Z522⟩,⟨Z1553,Z5455,Z1553,Z1553⟩,⟨(R Z2345 u125 125),(R Z6542 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3663,(R Z7772 u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z751 71),(R Z4841 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R (R Z5576 u93 93) u114 114) u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2629,(R Z6843 u28 28),Z2629,Z2629⟩,Z3915⟩⟩,⟨⟨⟨Z156,(R Z4316 u93 93),Z156,Z156⟩,⟨Z1103,(R (R Z5256 u100 100) u124 124),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z5725,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3306 126),(R (R Z7253 u28 28) u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4462 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5376 u114 114),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2210,Z5974,Z2210,Z2210⟩,⟨Z3519,(R Z7596 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z553,(R (R Z4707 u115 115) u127 127),Z553,Z553⟩,⟨Z1579,(R Z5488 u114 114),Z1579,Z1579⟩,⟨Z2406,(R Z6674 u108 108),Z2406,Z2406⟩,⟨Z3725,(R Z7829 u108 108),Z3725,Z3725⟩⟩,⟨⟨(R u1 Z827 1),Z4868,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z5602 u114 114),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,⟨Z2842,Z6866,Z2842,Z2842⟩,(R Z4002 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4209,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z904 84),Z5198,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1894 u53 53),(R Z5637 u127 127),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2946 57),(R (R Z6997 u28 28) u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z269 u14 14),(R Z4371 u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1149 7),(R Z5286 u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2071,(R Z5767 u127 127),Z2071,Z2071⟩,⟨Z3372,(R (R Z7419 u80 80) u108 108),Z3372,Z3372⟩⟩,⟨⟨Z443,Z4523,Z443,Z443⟩,⟨Z1388,(R (R Z5411 u115 115) u127 127),Z1388,Z1388⟩,⟨Z2250,(R Z6154 u108 108),Z2250,Z2250⟩,⟨Z3589,Z7705,Z3589,Z3589⟩⟩,⟨⟨(R Z651 u93 93),(R Z4797 u124 124),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1659,(R (R Z5525 u93 93) u100 100),Z1659,Z1659⟩,⟨Z2459,Z6756,Z2459,Z2459⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4258 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5222 u93 93),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u54 Z1940 54),(R (R Z5671 u100 100) u127 127),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨Z3018,Z7120,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),(R Z4395 u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1208 u20 20) u56 56),(R Z5332 u93 93),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u121 Z2119 121),(R Z5800 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3420,(R (R Z7470 u80 80) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u78 Z485 78),(R Z4582 u124 124),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1459,(R Z5437 u114 114),Z1459,Z1459⟩,⟨Z2310,Z6418,Z2310,Z2310⟩,⟨Z3641,(R Z7743 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u7 Z714 7),(R Z4819 u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1723,(R (R Z5550 u93 93) u127 127),Z1723,Z1723⟩,⟨(R (R Z2506 u80 80) u108 108),Z6811,(R (R Z2506 u80 80) u108 108),(R (R Z2506 u80 80) u108 108)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4287,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u117 Z1053 117),Z5240,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1986 7),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3200 126),(R Z7195 u80 80),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4425,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R Z5356 u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2180,(R (R Z5842 u114 114) u127 127),Z2180,Z2180⟩,⟨Z3472,(R Z7561 u108 108),Z3472,Z3472⟩⟩,⟨⟨Z535,(R Z4665 u124 124),Z535,Z535⟩,⟨Z1557,(R Z5462 u124 124),Z1557,Z1557⟩,⟨(R u126 Z2382 126),Z6570,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3690,(R Z7787 u108 108),Z3690,Z3690⟩⟩,⟨⟨Z778,(R (R Z4847 u100 100) u124 124),Z778,Z778⟩,⟨Z1765,(R Z5587 u100 100),Z1765,Z1765⟩,⟨(R Z2634 u52 52),Z6849,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3939⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4325,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1116,Z5260,Z1116,Z1116⟩,⟨(R u71 Z2022 71),(R Z5732 u114 114),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3320,Z7262,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z389 1),(R Z4470 u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,(R Z5384 u114 114),Z1331,Z1331⟩,⟨Z2232,Z5994,Z2232,Z2232⟩,⟨Z3525,Z7612,Z3525,Z3525⟩⟩,⟨⟨Z561,Z4771,Z561,Z561⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5498 u114 114) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2413,(R Z6716 u80 80),Z2413,Z2413⟩,Z3733⟩,⟨⟨(R u65 Z847 65),(R Z4875 u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1819,Z5608,Z1819,Z1819⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6878 u108 108),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,Z4022⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28598 ok28598)
