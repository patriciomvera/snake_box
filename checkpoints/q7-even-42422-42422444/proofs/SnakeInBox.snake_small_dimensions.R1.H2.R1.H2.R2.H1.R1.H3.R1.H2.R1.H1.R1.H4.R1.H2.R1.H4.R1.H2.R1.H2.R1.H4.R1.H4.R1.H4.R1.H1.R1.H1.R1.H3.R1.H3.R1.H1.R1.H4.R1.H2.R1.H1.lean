import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s19981 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94568201158700) (lf 155653) (lf 155653)) (node (lf 11879637157) (lf 8855446061760190873654) (lf 11879637157) (lf 11879637157)) (lf 14027448519) (lf 17248936127)) (node (node (lf 6346382602072256233604) (lf 1035945572240769110) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124835161333678096) (lf 981894675969966152) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 1794139) (lf 3522869)) (node (node (lf 810733705035423890) (lf 1116978477548601372) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 1414164371814629402) (lf 1080987063388209236) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1892455) (lf 100065759780918)) (node (node (lf 12819095707) (lf 8855337974269622157364) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 93467883945996) (lf 14161600707) (lf 14161600707)) (lf 16040911023) (lf 9060384844))) (node (node (node (lf 1335443) (lf 864791194214334518) (lf 1335443) (lf 1335443)) (node (lf 129204361732267) (lf 963872580610719802) (lf 129204361732267) (lf 129204361732267)) (lf 123709085573321) (lf 3195139)) (node (node (lf 1433759) (lf 774704902915325980) (lf 1433759) (lf 1433759)) (node (lf 1466419) (lf 8855401035659521736776) (lf 1466419) (lf 1466419)) (lf 696397) (lf 3211591)) (node (node (lf 88520954912905) (lf 8043591158634331406380) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559197) (lf 8855446079352376918102) (lf 12953559197) (lf 12953559197)) (lf 2040039) (lf 85770967351324)) (node (node (lf 123705863938193) (lf 8265105214304626065460) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026930679425286276) (lf 114359142055956) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 974947) (lf 119852807913483))) (node (node (node (lf 11074117765) (lf 105563317502016) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510458380) (lf 900825484228100160) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 6107586627) (lf 3211535)) (node (node (lf 10805715081) (lf 8855256896282189807644) (lf 10805715081) (lf 10805715081)) (node (lf 6863008549520194945170) (lf 1035945568885194828) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1008926177661403294) (lf 3424613)) (node (node (lf 8043618172539944263818) (lf 963864884029259820) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575599) (lf 8634103170363527299168) (lf 12953575599) (lf 12953575599)) (lf 131407546245291) (lf 98961684070411)) (node (node (lf 15235113123) (lf 8043645207327418089526) (lf 15235113123) (lf 15235113123)) (node (lf 1646665) (lf 765702102512386084) (lf 1646665) (lf 1646665)) (lf 2040053) (lf 981902375839809622))) (node (node (node (lf 13490069641) (lf 125354526933068) (lf 13490069641) (lf 13490069641)) (node (lf 7449600047) (lf 1116998268757901376) (lf 7449600047) (lf 7449600047)) (lf 48934106488855) (lf 3211559)) (node (node (lf 14161207443) (lf 8265042150715703230492) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 981902372551442516) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15369789603) (lf 3359091)) (node (node (lf 720662262378037388) (lf 8412697176895033917484) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 106115557105825) (lf 792708307113869320) (lf 106115557105825) (lf 106115557105825)) (lf 1957999) (lf 981886979388424203)) (node (node (lf 12148056197) (lf 1026920777310175286) (lf 12148056197) (lf 12148056197)) (node (lf 129206509461699) (lf 12751405118) (lf 129206509461699) (lf 129206509461699)) (lf 16577781975) (lf 1080989262411497483)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900884732313644) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368201) (lf 864793388137316410) (lf 1368201) (lf 1368201)) (lf 16040714443) (lf 140753999085758)) (node (node (lf 774704907278172292) (lf 1026940572009267290) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 16174686383) (lf 1117002666804346952) (lf 16174686383) (lf 16174686383)) (lf 1558295504352788506) (lf 3391803)) (node (node (lf 10256632915856606773254) (lf 8265123215508996046876) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 1053968763756265556) (lf 105015911211163) (lf 105015911211163)) (lf 13208400238163494748198) (lf 10201653332)) (node (node (lf 1564831) (lf 1008905279020564532) (lf 1564831) (lf 1564831)) (node (lf 8338874188302428700867) (lf 114358605185036) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 202317723713616) (lf 119856096297036))) (node (node (node (lf 1089541) (lf 1035927980054724662) (lf 1089541) (lf 1089541)) (node (lf 129204361715875) (lf 1053944574500307002) (lf 129204361715875) (lf 129204361715875)) (lf 132506252353681) (lf 3318163)) (node (node (lf 1140957193) (lf 8633850931400998748188) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 9150593976835685220424) (lf 3959873587) (lf 3959873587)) (lf 15101288663) (lf 3244363)) (node (node (lf 84122707067016) (lf 7896026213243641315372) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564735) (lf 8412724223781565628506) (lf 1564735) (lf 1564735)) (lf 2040037) (lf 819749693805658123)) (node (node (lf 123708011454617) (lf 8486484157588052852788) (lf 123708011454617) (lf 123708011454617)) (node (lf 98530627489893313900199942) (lf 93468555034646) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1666396739890462770) (lf 123154631229524))) (node (node (node (lf 13221798021) (lf 1080969473886650432) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 105558754033728) (lf 130304007577741) (lf 130304007577741)) (lf 14430134467) (lf 3227927)) (node (node (lf 14027202705) (lf 8264979100320919928860) (lf 14027202705) (lf 14027202705)) (node (lf 1387137825643986964) (lf 1035947767908483148) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6510223393) (lf 3408231)) (node (node (lf 18143888236557) (lf 1053936877918847020) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325087) (lf 8855491123045232099428) (lf 12819325087) (lf 12819325087)) (lf 1071986469458690250) (lf 1116991672695062580)) (node (node (lf 55528894275619) (lf 900819986669961270) (lf 55528894275619) (lf 55528894275619)) (node (lf 48933703852103) (lf 936838888352776228) (lf 48933703852103) (lf 48933703852103)) (lf 8121147495) (lf 1026940568519524359))) (node (node (node (lf 221195) (lf 136349643374668) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 8855401031261475225664) (lf 11745452199) (lf 11745452199)) (lf 118211661586583) (lf 3195179)) (node (node (lf 1220629) (lf 981870486714155036) (lf 1220629) (lf 1220629)) (node (lf 105015642841239) (lf 1053959967663112276) (lf 105015642841239) (lf 105015642841239)) (lf 15772442819) (lf 3408249)) (node (node (lf 846764701413179532) (lf 8412724198492798189612) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1153027620231151776) (lf 9127526408) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 62129856897071) (lf 105562176585792)) (node (node (lf 125906229436549) (lf 1116992771199762486) (lf 125906229436549) (lf 125906229436549)) (node (lf 1053955576127045770) (lf 13288276038) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 206716307161176) (lf 900805697582202908)))) (node (node (node (node (lf 1335429) (lf 98966247735348) (lf 1335429) (lf 1335429)) (node (lf 1450121) (lf 8265042167208377647162) (lf 1450121) (lf 1450121)) (lf 1712209) (lf 2105537)) (node (node (lf 1302673) (lf 1035951069798908000) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 1026930672914825288) (lf 106114751766673) (lf 106114751766673)) (lf 120410617757850) (lf 3375425)) (node (node (lf 118209782145171) (lf 8412724189696705167388) (lf 118209782145171) (lf 118209782145171)) (node (lf 846779546229620890) (lf 8265123247394833252438) (lf 846779546229620890) (lf 846779546229620890)) (lf 16577781959) (lf 125354527219812)) (node (node (lf 88521357631641) (lf 963869282075836468) (lf 88521357631641) (lf 88521357631641)) (node (lf 55530505183301) (lf 84672327663636) (lf 55530505183301) (lf 55530505183301)) (lf 132507192107185) (lf 123154631229516))) (node (node (node (lf 2483200005) (lf 102264782618682) (lf 2483200005) (lf 2483200005)) (node (lf 8633913990596238000266) (lf 8412697184591615311930) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1080987069898670224) (lf 3547567)) (node (node (lf 3288473609) (lf 8264952078723155656732) (lf 3288473609) (lf 3288473609)) (node (lf 12550840499) (lf 123151745450060) (lf 12550840499) (lf 12550840499)) (lf 1843407) (lf 3391829)) (node (node (lf 85232590831888008332066826) (lf 837764094328520748) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35738356211743) (lf 9150593986731289870426) (lf 35738356211743) (lf 35738356211743)) (lf 2040009) (lf 963864884028997643)) (node (node (lf 8265006124671624773776) (lf 9150593965840568942644) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127007486173379) (lf 936831191771381782) (lf 127007486173379) (lf 127007486173379)) (lf 2007219) (lf 126450682986507))) (node (node (node (lf 581639) (lf 963880281621315656) (lf 581639) (lf 581639)) (node (lf 8707709976289488486540) (lf 1053947873035124800) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 981902380672499858) (lf 3277083)) (node (node (lf 1812127763) (lf 864776895999770652) (lf 1812127763) (lf 1812127763)) (node (lf 1098981675319574692) (lf 1026943867054456908) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 1859683) (lf 3457387)) (node (node (lf 18143888187405) (lf 1008900880974118956) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581121) (lf 6272523563778688778248) (lf 1581121) (lf 1581121)) (lf 1071985919098699946) (lf 981884780365135883)) (node (node (lf 10773132750418740527108) (lf 9150485880549023481910) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 44535120437257) (lf 96768432144426) (lf 44535120437257) (lf 44535120437257)) (lf 7986798647) (lf 1026943869403299936))) (node (node (node (lf 1269899) (lf 125354526933076) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 8855419045659984740416) (lf 16040452263) (lf 16040452263)) (lf 66526426882133) (lf 3391789)) (node (node (lf 46732801122309) (lf 1080949679992700956) (lf 46732801122309) (lf 46732801122309)) (node (lf 1107989974220161190) (lf 1026940568519524436) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 195719848542276) (lf 3539321)) (node (node (lf 2080595991) (lf 8634103141776224976940) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 936823495189987336) (lf 1597507) (lf 1597507)) (lf 132507192090799) (lf 963875879145439239)) (node (node (lf 10846928735012479320070) (lf 8855401025763917086774) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5167996997) (lf 936856480538820676) (lf 5167996997) (lf 5167996997)) (lf 140754200477940) (lf 1026906487148806172)))) (node (node (node (node (lf 1597575) (lf 1035926880543096884) (lf 1597575) (lf 1597575)) (node (lf 58827831894059) (lf 1008908577555447866) (lf 58827831894059) (lf 58827831894059)) (lf 62128917192781) (lf 17248952545)) (node (node (lf 1433739) (lf 1035953268822163556) (lf 1433739) (lf 1433739)) (node (lf 16174817457) (lf 8043744296414825070664) (lf 16174817457) (lf 16174817457)) (lf 745501) (lf 3522881)) (node (node (lf 7896026205551489900678) (lf 8855464061865049227292) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12685107373) (lf 9150566962934502342742) (lf 12685107373) (lf 12685107373)) (lf 16175128805) (lf 819740903148535836)) (node (node (lf 123708011454623) (lf 1035926877187506228) (lf 123708011454623) (lf 123708011454623)) (node (lf 97926090784102505085681668) (lf 747678907909849108) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 17248952529) (lf 131950455947340))) (node (node (node (lf 10000343173) (lf 1026922979823222842) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 8855446063959214129210) (lf 26941055131661) (lf 26941055131661)) (lf 6107603027) (lf 3293449)) (node (node (lf 9731940489) (lf 8043600157037493141532) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 131948912214092) (lf 12282388643) (lf 12282388643)) (lf 1794255) (lf 3277149)) (node (node (lf 120407060603027) (lf 8043645201829859950636) (lf 120407060603027) (lf 120407060603027)) (node (lf 106115691405471) (lf 8634112174264247173210) (lf 106115691405471) (lf 106115691405471)) (lf 1630363545429098538) (lf 1026915279751708683)) (node (node (lf 2886000675) (lf 7379562420672666271798) (lf 2886000675) (lf 2886000675)) (node (lf 8486430125394151096454) (lf 10335485978) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859795) (lf 136348502523988))) (node (node (node (lf 1630343) (lf 10201235532) (lf 1630343) (lf 1630343)) (node (lf 3154468903) (lf 1026926274868314176) (lf 3154468903) (lf 3154468903)) (lf 5973385237) (lf 3227941)) (node (node (lf 12013707411) (lf 8633941003393546321948) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319459988) (lf 1117015860944044108) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 7181459523) (lf 3441009)) (node (node (lf 88521223397517) (lf 1080958476085788716) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926222913568) (lf 6493992579054663139336) (lf 175926222913568) (lf 175926222913568)) (lf 16175177957) (lf 102259682131979)) (node (node (lf 15369281699) (lf 1026920777310109750) (lf 15369281699) (lf 15369281699)) (node (lf 14027399365) (lf 11811881008) (lf 14027399365) (lf 14027399365)) (lf 16712130743) (lf 1080987065200279648))) (node (node (node (lf 80999653353768227677749252) (lf 136349643374676) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446957) (lf 9150593972437638709312) (lf 62126769446957) (lf 62126769446957)) (lf 53332287332425) (lf 3309873)) (node (node (lf 99516339658901) (lf 1008892084881096732) (lf 99516339658901) (lf 99516339658901)) (node (lf 9076653868811560468630) (lf 1117012562409111636) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15369789637) (lf 3383707)) (node (node (lf 10805829783) (lf 864790090139303988) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 84671790792716) (lf 13624713411) (lf 13624713411)) (lf 16040943847) (lf 109960223162440)) (node (node (lf 12282355879) (lf 8855419040162426601526) (lf 12282355879) (lf 12282355879)) (lf 7449747535) (lf 2007229) (lf 1116978479696379932))))) (node (node (node (node (node (lf 286725) (lf 94568201224236) (lf 286725) (lf 286725)) (node (lf 11208532105) (lf 9150593966940080570422) (lf 11208532105) (lf 11208532105)) (lf 1712335) (lf 16577847487)) (node (node (lf 702640716170477700) (lf 1053959970750283862) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11879702701) (lf 1008916274136842312) (lf 11879702701) (lf 11879702701)) (lf 6107586635) (lf 3359031)) (node (node (lf 810731505810817156) (lf 8043744272225569259548) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1414162721943142426) (lf 1117015860944044116) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 61029808136231) (lf 102264783036474)) (node (node (lf 1302683) (lf 98961684267060) (lf 1302683) (lf 1302683)) (node (lf 15235342531) (lf 765688908372852748) (lf 15235342531) (lf 15235342531)) (lf 8855513644349823500462) (lf 5637767179))) (node (node (node (lf 1597587) (lf 100065759297590) (lf 1597587) (lf 1597587)) (node (lf 129204227498147) (lf 981886979388637242) (lf 129204227498147) (lf 129204227498147)) (lf 132506252353743) (lf 3227907)) (node (node (lf 1695903) (lf 774704903452196892) (lf 1695903) (lf 1695903)) (node (lf 3691421747) (lf 9150548940839411433544) (lf 3691421747) (lf 3691421747)) (lf 696349) (lf 3227975)) (node (node (lf 720660063086346376) (lf 8486313016404165951532) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685058221) (lf 9150593984532266614870) (lf 12685058221) (lf 12685058221)) (lf 1892553) (lf 85771235786780)) (node (node (lf 123708011454621) (lf 8412679166894570913844) (lf 123708011454621) (lf 123708011454621)) (node (lf 125357547602052) (lf 9932832788) (lf 125357547602052) (lf 125357547602052)) (lf 974899) (lf 119856096297044))) (node (node (node (lf 13221601413) (lf 963875883574804544) (lf 13221601413) (lf 13221601413)) (node (lf 1351104630041640972) (lf 7896107289032050409536) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 6107586579) (lf 3293455)) (node (node (lf 14026940553) (lf 837755297698627612) (lf 14026940553) (lf 14026940553)) (node (lf 1482805) (lf 1080981565829988428) (lf 1482805) (lf 1482805)) (lf 1843297) (lf 3457381)) (node (node (lf 8043618172539877081226) (lf 981879282807177260) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953575583) (lf 8855491120846208843872) (lf 12953575583) (lf 12953575583)) (lf 130307900137643) (lf 963869282075574283)) (node (node (lf 8338730055520019054755) (lf 8412580088802280210486) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120453701) (lf 792723700276658212) (lf 44535120453701) (lf 44535120453701)) (lf 2007269) (lf 1008923973604081750))) (node (node (node (lf 13490135177) (lf 126454038577228) (lf 13490135177) (lf 13490135177)) (node (lf 11879702699) (lf 8043744292016778559552) (lf 11879702699) (lf 11879702699)) (lf 47834326425623) (lf 3227943)) (node (node (lf 12013756563) (lf 9150485866255372320796) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 1008923970718318676) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15772475619) (lf 3391859)) (node (node (lf 846764701413228692) (lf 8634058105779951190060) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 141300197630113) (lf 107761266884616) (lf 141300197630113) (lf 141300197630113)) (lf 62129856929895) (lf 1026922976333217803)) (node (node (lf 15369412773) (lf 1035927976699134006) (lf 15369412773) (lf 15369412773)) (node (lf 129207314800843) (lf 108864805060676) (lf 129207314800843) (lf 129207314800843)) (lf 16577781943) (lf 1080992560946429963)))) (node (node (node (node (lf 1106053) (lf 1026915283241828396) (lf 1106053) (lf 1106053)) (node (lf 11879620745) (lf 864793388674187322) (lf 11879620745) (lf 11879620745)) (lf 1695943) (lf 2105593)) (node (node (lf 81605370723245044590002182) (lf 1035947771264024666) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460909) (lf 963880277192114248) (lf 12953460909) (lf 12953460909)) (lf 14698569931) (lf 3473723)) (node (node (lf 10256777031044682629126) (lf 8412697168098940895260) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 855787295844221098) (lf 1117019159478976596) (lf 855787295844221098) (lf 855787295844221098)) (lf 15504007367) (lf 10201686100)) (node (node (lf 1318945) (lf 1035926877187440692) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 9395961868) (lf 1613893) (lf 1613893)) (lf 202317723713584) (lf 123151745384455))) (node (node (node (lf 872488965) (lf 1080963976328511542) (lf 872488965) (lf 872488965)) (node (lf 6862972516324592599178) (lf 1080966172667183162) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1080987069898670280) (lf 3326211)) (node (node (lf 3288473613) (lf 8855211860285916020764) (lf 3288473613) (lf 3288473613)) (node (lf 3691405347) (lf 9150666034429723279432) (lf 3691405347) (lf 3691405347)) (lf 1843419) (lf 3260747)) (node (node (lf 87971199107208) (lf 8043600165833586163756) (lf 87971199107208) (lf 87971199107208)) (node (lf 35738356244535) (lf 8486511200076538052698) (lf 35738356244535) (lf 35738356244535)) (lf 1876169) (lf 837764092583575563)) (node (node (lf 123708011454609) (lf 8634058110177997701172) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217785703672605851654) (lf 104463671476246) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2023669) (lf 125353386082388))) (node (node (node (lf 73735) (lf 1116998270905679936) (lf 73735) (lf 73735)) (node (lf 6936768500368374268044) (lf 981890277923455040) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14430134419) (lf 3293463)) (node (node (lf 7674638256168252833928) (lf 8412553052910864777244) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347742228) (lf 1053962166686400588) (lf 169328347742228) (lf 169328347742228)) (lf 17248821457) (lf 3457383)) (node (node (lf 2214830107) (lf 1080958476085723180) (lf 2214830107) (lf 2214830107)) (node (lf 12819292335) (lf 9150639028225121796196) (lf 12819292335) (lf 12819292335)) (lf 1071986469458690218) (lf 100060658843659)) (node (node (lf 29140078338053) (lf 8265042165009354391606) (lf 29140078338053) (lf 29140078338053)) (node (lf 44535120453641) (lf 108862791794726) (lf 44535120453641) (lf 44535120453641)) (lf 8121147479) (lf 1026940568519524363))) (node (node (node (lf 352267) (lf 117657945423956) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 8412697187890150195264) (lf 12819226795) (lf 12819226795)) (lf 1108003719927611542) (lf 3244331)) (node (node (lf 29139004465171) (lf 1008892084881031196) (lf 29139004465171) (lf 29139004465171)) (node (lf 100617327796375) (lf 1080981565829988436) (lf 100617327796375) (lf 100617327796375)) (lf 15772442787) (lf 3424633)) (node (node (lf 2214846491) (lf 8634085127377715462188) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595480224) (lf 7674728314962298044424) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 61030076833839) (lf 105558217064459)) (node (node (lf 8412526040113556504708) (lf 8043744286519220420662) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8634058124478159274122) (lf 13959364688) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 25233924214) (lf 85772108136476)))) (node (node (node (node (lf 1597573) (lf 963869286505037876) (lf 1597573) (lf 1597573)) (node (lf 96768164659336) (lf 8855337977568157040698) (lf 96768164659336) (lf 96768164659336)) (lf 62127843434569) (lf 17249018097)) (node (node (lf 1433745) (lf 1053965468308422752) (lf 1433745) (lf 1433745)) (node (lf 132504104607917) (lf 1053952271081701448) (lf 132504104607917) (lf 132504104607917)) (lf 794715) (lf 3408193)) (node (node (lf 6715326495144419672198) (lf 8855446047466539712540) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 855786745484361882) (lf 8412697199984778100822) (lf 855786745484361882) (lf 855786745484361882)) (lf 15503777959) (lf 126454038847590)) (node (node (lf 106113677910173) (lf 981883680853753908) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042054213) (lf 693635712381304852) (lf 55531042054213) (lf 55531042054213)) (lf 16175194321) (lf 125351037075467))) (node (node (node (lf 4630683653) (lf 963872585039921210) (lf 4630683653) (lf 4630683653)) (node (lf 8633913991695749628042) (lf 8855419042361449857082) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 8855446076609906933904) (lf 3383707)) (node (node (lf 5435957257) (lf 819740899189112860) (lf 5435957257) (lf 5435957257)) (node (lf 12148170915) (lf 125351037141068) (lf 12148170915) (lf 12148170915)) (lf 1843359) (lf 3359063)) (node (node (lf 102815008792731) (lf 8043618180232095678508) (lf 102815008792731) (lf 102815008792731)) (node (lf 11732412989545260630046) (lf 8634103167064992415834) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 1117024664420122824) (lf 981879282806915083)) (node (node (lf 8265006124671624741008) (lf 8855473082258443518004) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 127008023044291) (lf 720660608680460314) (lf 127008023044291) (lf 127008023044291)) (lf 2023651) (lf 128649974677515))) (node (node (node (lf 1122439) (lf 1008916277895102536) (lf 1122439) (lf 1122439)) (node (lf 8707709974640019669132) (lf 963875879145603136) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5704933445) (lf 3178785)) (node (node (lf 5570224147) (lf 8043645193033766928412) (lf 5570224147) (lf 5570224147)) (node (lf 1098981675319574676) (lf 1035951066443415628) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 6913040483) (lf 3285391)) (node (node (lf 2214830101) (lf 1026915279752036396) (lf 2214830101) (lf 2214830101)) (node (lf 35738356162593) (lf 6493884492663606050824) (lf 35738356162593) (lf 35738356162593)) (lf 16175177963) (lf 1026920777309929483)) (node (node (lf 10773348923200854310916) (lf 100061195894838) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 48933166948361) (lf 792726998811541546) (lf 48933166948361) (lf 48933166948361)) (lf 7986667575) (lf 1026943867054456843))) (node (node (node (lf 1400971) (lf 126454038577236) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 8412724209487914467392) (lf 16040583343) (lf 16040583343)) (lf 53332287348809) (lf 3522861)) (node (node (lf 10182981046450943836164) (lf 1116978477548535836) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1107989974220161174) (lf 1035947767908483156) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 195719848542244) (lf 3187075)) (node (node (lf 4228112411) (lf 8855464070661142249516) (lf 4228112411) (lf 4228112411)) (node (lf 5570601027) (lf 1071931485487562760) (lf 5570601027) (lf 5570601027)) (lf 16175194343) (lf 963875879145439243)) (node (node (lf 10847144907794593103878) (lf 8265123229802647207990) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436448837) (lf 1071964470836396100) (lf 5436448837) (lf 5436448837)) (lf 2105581) (lf 1035913686403563548)))) (node (node (node (node (lf 1204363) (lf 1053941279052611636) (lf 1204363) (lf 1204363)) (node (lf 90067113590792198824411146) (lf 1026922976333365306) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 62128917192777) (lf 17248952513)) (node (node (lf 1695883) (lf 1080989265095950436) (lf 1695883) (lf 1695883)) (node (lf 16174686353) (lf 8265105225299742343240) (lf 16174686353) (lf 16174686353)) (lf 794709) (lf 3547567)) (node (node (lf 7896026205551422750854) (lf 8855491083462813499420) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12685107357) (lf 8412724221582542372950) (lf 12685107357) (lf 12685107357)) (lf 15504023753) (lf 900805696441352220)) (node (node (lf 106113677893785) (lf 1053941275965423668) (lf 106113677893785) (lf 106113677893785)) (node (lf 125357748953282) (lf 93468420816916) (lf 125357748953282) (lf 125357748953282)) (lf 16174948529) (lf 136347495530507))) (node (node (node (lf 11074084997) (lf 1080966175351767098) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 8634103149472806371386) (lf 24741897609229) (lf 24741897609229)) (lf 6107619411) (lf 3195149)) (node (node (lf 10805715085) (lf 8264961085922410414108) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 136347495596108) (lf 12282388627) (lf 12282388627)) (lf 1794207) (lf 3318163)) (node (node (lf 120409073885339) (lf 900814489111822380) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953575611) (lf 8855491117547673960538) (lf 12953575611) (lf 12953575611)) (lf 1630363545428901930) (lf 1053936877918584843)) (node (node (lf 11476967587) (lf 864791189114060854) (lf 11476967587) (lf 11476967587)) (node (lf 8486466154191170060422) (lf 10738139168) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1859763) (lf 136347495596043))) (node (node (node (lf 1188959098322862084) (lf 117657945423948) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7449468971) (lf 1035933474257272896) (lf 7449468971) (lf 7449468971)) (lf 48933972254741) (lf 3260709)) (node (node (lf 14161191059) (lf 8855301932278463594524) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 1053967664244621388) (lf 1499191) (lf 1499191)) (lf 15504023779) (lf 3457393)) (node (node (lf 86322065875085) (lf 8043744281021662281772) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421857) (lf 738665111585325064) (lf 106115691421857) (lf 106115691421857)) (lf 16175177901) (lf 102263641767994)) (node (node (lf 125906229436579) (lf 963870381587464246) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490495625) (lf 891809489148756016) (lf 13490495625) (lf 13490495625)) (lf 2023655) (lf 1117015861950873696))) (node (node (node (lf 81000834017446539126980612) (lf 981902376712224854) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446929) (lf 8855464081656258527296) (lf 62126769446929) (lf 62126769446929)) (lf 66526963769429) (lf 3375413)) (node (node (lf 99516071190661) (lf 1026906483659014172) (lf 99516071190661) (lf 99516071190661)) (node (lf 1531963) (lf 1026943867054456916) (lf 1531963) (lf 1531963)) (lf 15906676933) (lf 85772108619804)) (node (node (lf 12819112095) (lf 8043645206227906461748) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 693631314334793740) (lf 14161584323) (lf 14161584323)) (lf 16040943823) (lf 109960491597896)) (node (node (lf 15503581351) (lf 9150566945342316298294) (lf 15503581351) (lf 15503581351)) (lf 5302214727) (lf 1941693) (lf 810742501127651372))))) (node (node (node (node (node (lf 548869) (lf 963864888458526764) (lf 548869) (lf 548869)) (node (lf 1368229) (lf 8855464076158700388406) (lf 1368229) (lf 1368229)) (lf 13893198023) (lf 2023615)) (node (node (lf 774698310208405636) (lf 1080981568514555990) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 132503030849709) (lf 1035937872303718472) (lf 132503030849709) (lf 132503030849709)) (lf 6107586587) (lf 3522871)) (node (node (lf 810733704834072708) (lf 8265105201110486532124) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 11584834533905444192282) (lf 1053967664244621396) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 13208400242012121219142) (lf 10201169927)) (node (node (lf 12819095703) (lf 963869282075770932) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 96766418878476) (lf 14161633475) (lf 14161633475)) (lf 1974385) (lf 9328820300))) (node (node (node (lf 1597603) (lf 100065759363126) (lf 1597603) (lf 1597603)) (node (lf 129205167038635) (lf 1008908577555513402) (lf 129205167038635) (lf 129205167038635)) (lf 132506252353737) (lf 3260675)) (node (node (lf 1695919) (lf 8043555121041219354652) (lf 1695919) (lf 1695919)) (node (lf 3959857203) (lf 8634085142770878251080) (lf 3959857203) (lf 3959857203)) (lf 630813) (lf 3342663)) (node (node (lf 720660063086346376) (lf 7379517379178834346028) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 12685058205) (lf 8855464093750886432854) (lf 12685058205) (lf 12685058205)) (lf 16175112393) (lf 1116978478555529244)) (node (node (lf 106113677861009) (lf 8486466143189543338036) (lf 106113677861009) (lf 106113677861009)) (node (lf 125357748953220) (lf 855765298966937620) (lf 125357748953220) (lf 125357748953220)) (lf 811091) (lf 123154362794068))) (node (node (node (lf 11074183301) (lf 1026926278358106176) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292645) (lf 8265042170506912530496) (lf 97318390292645) (lf 97318390292645)) (lf 102157552558725185994768402) (lf 3277077)) (node (node (lf 11879587985) (lf 837755298235498524) (lf 11879587985) (lf 11879587985)) (node (lf 169328347856932) (lf 1008926169741606988) (lf 169328347856932) (lf 169328347856932)) (lf 6510288977) (lf 3539301)) (node (node (lf 1286173) (lf 1008900880974053420) (lf 1286173) (lf 1286173)) (node (lf 12819325111) (lf 9150639026026098540640) (lf 12819325111) (lf 12819325111)) (lf 131407411962027) (lf 1026919677798285323)) (node (node (lf 1351717) (lf 8486367065097252634678) (lf 1351717) (lf 1351717)) (node (lf 48933166964805) (lf 11006574628) (lf 48933166964805) (lf 48933166964805)) (lf 2007221) (lf 1026938369496236043))) (node (node (node (lf 7379382255801213173892) (lf 128653061865548) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12819243183) (lf 8412679173491640680512) (lf 12819243183) (lf 12819243183)) (lf 12618104419557713788998) (lf 3309863)) (node (node (lf 14161240211) (lf 85767544733724) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 1026938369496236116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15504007363) (lf 3252619)) (node (node (lf 846764701413228684) (lf 8855419034664868462636) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 869299194305052832) (lf 108860778528776) (lf 869299194305052832) (lf 869299194305052832)) (lf 62129856929871) (lf 1053944574500093963)) (node (node (lf 15369281669) (lf 1053942375477051446) (lf 15369281669) (lf 15369281669)) (node (lf 129207314768067) (lf 13154058308) (lf 129207314768067) (lf 129207314768067)) (lf 16577650871) (lf 774704908015599644)))) (node (node (node (node (lf 1138821) (lf 1116987275789402156) (lf 1138821) (lf 1138821)) (node (lf 1450149) (lf 900822185156345914) (lf 1450149) (lf 1450149)) (lf 16040714439) (lf 2105585)) (node (node (lf 1187979) (lf 1053962169773539418) (lf 1187979) (lf 1187979)) (node (lf 11879686289) (lf 981894675970031688) (lf 11879686289) (lf 11879686289)) (lf 14698569883) (lf 3244351)) (node (node (lf 100615582834835) (lf 8855419025868775440412) (lf 100615582834835) (lf 100615582834835)) (node (lf 855787295844221082) (lf 1080992560946430036) (lf 855787295844221082) (lf 855787295844221082)) (lf 16040911047) (lf 117657945825366)) (node (node (lf 10625612834976808796176) (lf 1053941275965358132) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530236715075) (lf 936825694213242892) (lf 55530236715075) (lf 55530236715075)) (lf 202317723467824) (lf 123154362794060))) (node (node (node (lf 2483101701) (lf 1116992773347541046) (lf 2483101701) (lf 2483101701)) (node (lf 8633859947400709554314) (lf 8043744288718243676218) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1008921229322158224) (lf 3449251)) (node (node (lf 5435957261) (lf 810733699934355484) (lf 5435957261) (lf 5435957261)) (node (lf 3691405331) (lf 117653516222540) (lf 3691405331) (lf 3691405331)) (lf 15101255887) (lf 3244369)) (node (node (lf 87971199090824) (lf 8264961094718503436332) (lf 87971199090824) (lf 87971199090824)) (node (lf 35738356244527) (lf 8634085152666482901082) (lf 35738356244527) (lf 35738356244527)) (lf 2040049) (lf 94563100622859)) (node (node (lf 7084274890716363292816) (lf 8855419039062914973748) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 118210990497987) (lf 10067050518) (lf 118210990497987) (lf 118210990497987)) (lf 2007267) (lf 125351037141003))) (node (node (node (lf 188423) (lf 109961363947592) (lf 188423) (lf 188423)) (node (lf 8707709976289488486564) (lf 1008911876090331200) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14698569923) (lf 3162395)) (node (node (lf 1543675923) (lf 8855274910680699322396) (lf 1543675923) (lf 1543675923)) (node (lf 99517816152213) (lf 1080983764853276748) (lf 99517816152213) (lf 99517816152213)) (lf 15101206689) (lf 3391851)) (node (node (lf 15944730714125) (lf 963864884029325356) (lf 15944730714125) (lf 15944730714125)) (node (lf 12819292319) (lf 2007128) (lf 12819292319) (lf 12819292319)) (lf 1071986469458493610) (lf 100064618512438)) (node (node (lf 55528894341157) (lf 8486403093894271664182) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166964745) (lf 11140792358) (lf 48933166964745) (lf 48933166964745)) (lf 8121147447) (lf 1026940571136852058))) (node (node (node (lf 614411) (lf 119856968712276) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 8486484164185122619456) (lf 16040452267) (lf 16040452267)) (lf 53332287348821) (lf 3260715)) (node (node (lf 46732801122323) (lf 1026906483658948636) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015642742935) (lf 1117010363385823316) (lf 105015642742935) (lf 105015642742935)) (lf 8634112179769926238370) (lf 3449251)) (node (node (lf 2214846487) (lf 8855446056262632734764) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620231053472) (lf 882780299661443080) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 16175194347) (lf 105562176651328)) (node (node (lf 1368103) (lf 8265105215404137693238) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 15972810840) (lf 44535388921925) (lf 44535388921925)) (lf 206716307161176) (lf 85772108202012)))) (node (node (node (node (lf 1204359) (lf 1008905282778824756) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 102260219150394) (lf 1400875) (lf 1400875)) (lf 53331750395977) (lf 17249018081)) (node (node (lf 1695889) (lf 1080987066072694880) (lf 1695889) (lf 1695889)) (node (lf 132503030833297) (lf 1080973869248577608) (lf 132503030833297) (lf 132503030833297)) (lf 745557) (lf 3440961)) (node (node (lf 7895918115861830975622) (lf 9150593952646429409308) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953559227) (lf 8486484176279750525014) (lf 12953559227) (lf 12953559227)) (lf 131407143297191) (lf 131951596986480)) (node (node (lf 123705863954589) (lf 1008905279020630068) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042086981) (lf 720657310145576980) (lf 55531042086981) (lf 55531042086981)) (lf 16175177937) (lf 126450682920971))) (node (node (node (lf 4630814725) (lf 981886983549435962) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 9150566947541339553850) (lf 1417261) (lf 1417261)) (lf 1080987069898621072) (lf 3178761)) (node (node (lf 5436088337) (lf 819740899725983772) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 126450682986572) (lf 12148170899) (lf 12148170899)) (lf 14698602703) (lf 3391835)) (node (node (lf 120407194837147) (lf 8633913990591875072044) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691405495) (lf 8855464095949909688410) (lf 106115691405495) (lf 106115691405495)) (lf 1925227) (lf 981879286095626284)) (node (node (lf 2617548835) (lf 837769591886659638) (lf 2617548835) (lf 2617548835)) (node (lf 127008023109831) (lf 90170288537626) (lf 127008023109831) (lf 127008023109831)) (lf 2023635) (lf 131948912214027))) (node (node (node (lf 1237127) (lf 1035937875659374664) (lf 1237127) (lf 1237127)) (node (lf 8707709976289488437388) (lf 981890277923520576) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 5704933397) (lf 3244321)) (node (node (lf 10134659219) (lf 8265006121918684200988) (lf 10134659219) (lf 10134659219)) (node (lf 1098977826827436180) (lf 1053965465221333068) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 7181475939) (lf 3375473)) (node (node (lf 1946329101) (lf 1035922479140995116) (lf 1946329101) (lf 1946329101)) (node (lf 175926223028272) (lf 82472499068936) (lf 175926223028272) (lf 175926223028272)) (lf 15906726117) (lf 1035927978913873974)) (node (node (lf 11611185315) (lf 981884780365316150) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852041) (lf 11409227818) (lf 48933703852041) (lf 48933703852041)) (lf 2040055) (lf 1035951068658057312))) (node (node (node (lf 1663115) (lf 128653061865556) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 8486511185782886891584) (lf 1450033) (lf 1450033)) (lf 66526963769431) (lf 3211569)) (node (node (lf 99516071190675) (lf 963856087936303132) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107986125593821334) (lf 1053962166686400596) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1603336999258325028) (lf 3219847)) (node (node (lf 4228112407) (lf 8634112148975479734316) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 666609716570521612) (lf 5033746499) (lf 5033746499)) (lf 16175194319) (lf 109960223096904)) (node (node (lf 10847144912192639614982) (lf 8412697182392592056374) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465227) (lf 936857580050448454) (lf 5436465227) (lf 5436465227)) (lf 2105533) (lf 1053928084913078300)))) (node (node (node (node (lf 1335435) (lf 1080962876816883764) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 1053944574500241466) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 62127843385361) (lf 17248821441)) (node (node (lf 1433735) (lf 1117019161626607718) (lf 1433735) (lf 1433735)) (node (lf 132504104607889) (lf 8412679177889687191624) (lf 132504104607889) (lf 132504104607889)) (lf 794701) (lf 3178821)) (node (node (lf 88520954929301) (lf 7379508371979579588652) (lf 88520954929301) (lf 88520954929301)) (node (lf 12953559221) (lf 8486511197877514797142) (lf 12953559221) (lf 12953559221)) (lf 1892581) (lf 85767007469579)) (node (node (lf 123705863938201) (lf 1080962874132299828) (lf 123705863938201) (lf 123705863938201)) (node (lf 109964384813188) (lf 96766955749396) (lf 109964384813188) (lf 109964384813188)) (lf 141303419117745) (lf 117656804573268))) (node (node (node (lf 13221568645) (lf 900825488791502912) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 8855464078357723643962) (lf 26941055082509) (lf 26941055082509)) (lf 5839151171) (lf 3244301)) (node (node (lf 11879456909) (lf 8412535038512355262492) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 981902372551442508) (lf 12550824099) (lf 12550824099)) (lf 1761487) (lf 3375461)) (node (node (lf 6862900449933387776138) (lf 7896107278036934131756) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691372719) (lf 9150639022727563657306) (lf 106115691372719) (lf 106115691372719)) (lf 1630361895557480490) (lf 98961147199499)) (node (node (lf 11476983971) (lf 864791189650931766) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489772093574) (lf 936836689329520672) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1728691) (lf 136348770959444))) (node (node (node (lf 9740205138888510980100) (lf 119856968712268) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 1053947873035190336) (lf 4228243495) (lf 4228243495)) (lf 5704818709) (lf 3309861)) (node (node (lf 10403111059) (lf 900805692481929244) (lf 10403111059) (lf 10403111059)) (node (lf 30239992635415) (lf 1117019159478976588) (lf 30239992635415) (lf 30239992635415)) (lf 15772459235) (lf 3482023)) (node (node (lf 103914386186389) (lf 8265105209906579554348) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691323553) (lf 747672310840082440) (lf 106115691323553) (lf 106115691323553)) (lf 15906676909) (lf 102260219002891)) (node (node (lf 12148121765) (lf 981884780365381686) (lf 12148121765) (lf 12148121765)) (node (lf 936859236700815496) (lf 936845485422542896) (lf 936859236700815496) (lf 936859236700815496)) (lf 2023639) (lf 1117015862219309152))) (node (node (node (lf 95118293082253) (lf 1008923974476496982) (lf 95118293082253) (lf 95118293082253)) (node (lf 11215908654132681342992) (lf 8855491103254022799424) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 66526426865737) (lf 3391797)) (node (node (lf 99516339626117) (lf 1053928081825890332) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638576050203) (lf 1035951066443415636) (lf 34638576050203) (lf 34638576050203)) (lf 15369543845) (lf 94568201642028)) (node (node (lf 1319071) (lf 900818887158333492) (lf 1319071) (lf 1319071)) (node (lf 15235326147) (lf 720652912099065868) (lf 15235326147) (lf 15235326147)) (lf 16040943791) (lf 1008916276754251848)) (node (node (lf 15503646887) (lf 8412724203990356328502) (lf 15503646887) (lf 15503646887)) (lf 7449731147) (lf 140753864851644) (lf 837764098891923500))))) (node (node (node (node (node (lf 286739) (lf 981879286968041516) (lf 286739) (lf 286739)) (node (lf 1450151) (lf 8855491097756464660534) (lf 1450151) (lf 1450151)) (lf 1695947) (lf 1958079)) (node (node (lf 774704907479523466) (lf 1117010365533585494) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12953460911) (lf 1080973869248512072) (lf 12953460911) (lf 12953460911)) (lf 6107521051) (lf 3359035)) (node (node (lf 810733705035423876) (lf 8412679153700431380508) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 105015911276715) (lf 1080989262411497556) (lf 105015911276715) (lf 105015911276715)) (lf 13208400242012121219110) (lf 10201653324)) (node (node (lf 1302679) (lf 981883680853688372) (lf 1302679) (lf 1302679)) (node (lf 15235375299) (lf 792710506137124876) (lf 15235375299) (lf 15235375299)) (lf 62129856716849) (lf 119852807847947))) (node (node (node (lf 7158066364012550996100) (lf 963870386016665654) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102816082649251) (lf 1026922976333430842) (lf 102816082649251) (lf 102816082649251)) (lf 123709085524113) (lf 3293443)) (node (node (lf 7600842271574581133446) (lf 8412490002516081475612) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3557187603) (lf 8855446071655795523656) (lf 3557187603) (lf 3557187603)) (lf 12839366270349736509468) (lf 3195211)) (node (node (lf 87971199107220) (lf 819749695819005996) (lf 87971199107220) (lf 87971199107220)) (node (lf 12684992669) (lf 8855491115348650704982) (lf 12684992669) (lf 12684992669)) (lf 1974501) (lf 810742494416699403)) (node (node (lf 123705863905425) (lf 8265123228703135580212) (lf 123705863905425) (lf 123705863905425)) (node (lf 56630687899719) (lf 90170020102166) (lf 56630687899719) (lf 56630687899719)) (lf 811059) (lf 123151745449995))) (node (node (node (lf 13221666949) (lf 1035933477612863552) (lf 13221666949) (lf 13221666949)) (node (lf 97318390243469) (lf 9150485886046581620800) (lf 97318390243469) (lf 97318390243469)) (lf 14698602707) (lf 3162391)) (node (node (lf 14027071633) (lf 8043618171436002656284) (lf 14027071633) (lf 14027071633)) (node (lf 169328347856916) (lf 1026940568519524428) (lf 169328347856916) (lf 169328347856916)) (lf 6510288929) (lf 3359079)) (node (node (lf 18143888236565) (lf 1026915279751970860) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325103) (lf 9150666047623862812768) (lf 12819325103) (lf 12819325103)) (lf 131407411765419) (lf 1080962874132037643)) (node (node (lf 29140078338083) (lf 8855301946572114755638) (lf 29140078338083) (lf 29140078338083)) (node (lf 40136939708425) (lf 891802892078989348) (lf 40136939708425) (lf 40136939708425)) (lf 2023543) (lf 1117010364661170262))) (node (node (node (lf 106507) (lf 131951596798028) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 8486466149786613104704) (lf 16040468655) (lf 16040468655)) (lf 103367511405016791359471638) (lf 3326247)) (node (node (lf 7748434236364146507923) (lf 963856087936237596) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015642841255) (lf 1035945568885194836) (lf 105015642841255) (lf 105015642841255)) (lf 15504007331) (lf 3375481)) (node (node (lf 846763051944411276) (lf 9150566939844758159404) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1153027620231151792) (lf 114358336749576) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 62129856929839) (lf 1080966172666970123)) (node (node (lf 125906229502117) (lf 1080963973643927606) (lf 125906229502117) (lf 125906229502117)) (node (lf 981897982089117834) (lf 114362497499206) (lf 981897982089117834) (lf 981897982089117834)) (lf 2039929) (lf 819740904289386524)))) (node (node (node (node (lf 1204357) (lf 98966247669812) (lf 1204357) (lf 1204357)) (node (lf 1351817) (lf 900822185693216826) (lf 1351817) (lf 1351817)) (lf 1958095) (lf 2105569)) (node (node (lf 1187975) (lf 1026943870544150624) (lf 1187975) (lf 1187975)) (node (lf 16174686381) (lf 1008916274136907848) (lf 16174686381) (lf 16174686381)) (lf 14698504347) (lf 3350935)) (node (node (lf 118209782161559) (lf 9150566931048665137180) (lf 118209782161559) (lf 118209782161559)) (node (lf 855787295844155546) (lf 1117024657037197396) (lf 855787295844155546) (lf 855787295844155546)) (lf 16040911015) (lf 119856969080922)) (node (node (lf 10625756950164884652048) (lf 1080962874132234292) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55531042021443) (lf 675621313871790100) (lf 55531042021443) (lf 55531042021443)) (lf 16175194349) (lf 123151745384459))) (node (node (node (lf 2483134469) (lf 102264782553146) (lf 2483134469) (lf 2483134469)) (node (lf 8633913991695816810634) (lf 8265123232001670463546) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 1080978823360086160) (lf 3482023)) (node (node (lf 2214731785) (lf 810733700471226396) (lf 2214731785) (lf 2214731785)) (node (lf 12282405043) (lf 119852807913548) (lf 12282405043) (lf 12282405043)) (lf 1843415) (lf 3277139)) (node (node (lf 1269787) (lf 837764093791649836) (lf 1269787) (lf 1269787)) (node (lf 35738356211759) (lf 8855446081551400173658) (lf 35738356211759) (lf 35738356211759)) (lf 1974473) (lf 94563637493771)) (node (node (lf 8264866511433774596240) (lf 9150566944242804670516) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 118211393151171) (lf 7305766419586253045782) (lf 118211393151171) (lf 118211393151171)) (lf 2007251) (lf 126452897726548))) (node (node (node (lf 319495) (lf 109961364013128) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 1035933474257207360) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 14698569875) (lf 3195163)) (node (node (lf 5570207763) (lf 864776895462899740) (lf 5570207763) (lf 5570207763)) (node (lf 103915996881045) (lf 1117012562409111628) (lf 103915996881045) (lf 103915996881045)) (lf 140752589553824) (lf 3441003)) (node (node (lf 1946378261) (lf 981879282807242796) (lf 1946378261) (lf 1946378261)) (node (lf 7084410014100092207262) (lf 6051162634893771505672) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1062978719843958954) (lf 963870384875814966)) (node (node (lf 55528894275589) (lf 8855337975369133785142) (lf 55528894275589) (lf 55528894275589)) (node (lf 48933703852101) (lf 882796792335859750) (lf 48933703852101) (lf 48933703852101)) (lf 7986798679) (lf 1117012563684425818))) (node (node (node (lf 1155211) (lf 123155503644756) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 8634058116775067467840) (lf 12819226791) (lf 12819226791)) (lf 48934106603593) (lf 3309867)) (node (node (lf 46732801187861) (lf 1053928081825824796) (lf 46732801187861) (lf 46732801187861)) (node (lf 855784546461073558) (lf 1008926169741606996) (lf 855784546461073558) (lf 855784546461073558)) (lf 1876069) (lf 3473785)) (node (node (lf 4228128799) (lf 9150593961442522431532) (lf 4228128799) (lf 4228128799)) (node (lf 1153027620096835744) (lf 891787498916200456) (lf 1153027620096835744) (lf 1153027620096835744)) (lf 132507192090831) (lf 105558753935371)) (node (node (lf 56628540203047) (lf 8486466144289054965814) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436448843) (lf 891820484265033796) (lf 5436448843) (lf 5436448843)) (lf 25233924184) (lf 963856092365504540)))) (node (node (node (node (lf 1335431) (lf 1026919681288339508) (lf 1335431) (lf 1335431)) (node (lf 58827831877675) (lf 981886979388571706) (lf 58827831877675) (lf 58827831877675)) (lf 62127843418185) (lf 17249018049)) (node (node (lf 1302667) (lf 1117015863091724384) (lf 1302667) (lf 1302667)) (node (lf 12953460881) (lf 1117002666804412488) (lf 12953460881) (lf 12953460881)) (lf 745549) (lf 3473729)) (node (node (lf 7896026202252887867526) (lf 8634103132980131954716) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12685107381) (lf 8634058128869695373398) (lf 12685107381) (lf 12685107381)) (lf 9076870067985174806694) (lf 136349643497592)) (node (node (lf 106113677910169) (lf 1026919677798547508) (lf 106113677910169) (lf 106113677910169)) (node (lf 55531042021381) (lf 90169885884436) (lf 55531042021381) (lf 55531042021381)) (lf 132507057660081) (lf 128649974611979))) (node (node (node (lf 9463472261) (lf 1008908581313708090) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 8412724206189379584058) (lf 26941055131685) (lf 26941055131685)) (lf 5839167571) (lf 3227913)) (node (node (lf 5436219409) (lf 7896026204447548293148) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 128649974677580) (lf 12550856883) (lf 12550856883)) (lf 1794263) (lf 3178845)) (node (node (lf 102814874558611) (lf 864785692092792876) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 9150612001129799385178) (lf 106115691405487) (lf 106115691405487)) (lf 1630363545429098570) (lf 1008900880973791243)) (node (node (lf 2885984291) (lf 8043618185729653817398) (lf 2885984291) (lf 2885984291)) (node (lf 7896134315035445444742) (lf 93468823470106) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 2023603) (lf 131950724382804))) (node (node (node (lf 1368199) (lf 1117002668952191048) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 1008911876090396736) (lf 3288719403) (lf 3288719403)) (lf 5973385285) (lf 3178789)) (node (node (lf 10403094675) (lf 8412580074508629049372) (lf 10403094675) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 1080987063388209228) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 7181492323) (lf 3408241)) (node (node (lf 88521223397525) (lf 1053936877918912556) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028256) (lf 6272631650169745866760) (lf 175926223028256) (lf 175926223028256)) (lf 15906726061) (lf 1080963973643681803)) (node (node (lf 12148056227) (lf 1008906378532192310) (lf 12148056227) (lf 12148056227)) (node (lf 13490512009) (lf 114361021104176) (lf 13490512009) (lf 13490512009)) (lf 16712130775) (lf 1053965465221333003))) (node (node (node (lf 1155085) (lf 131951596798036) (lf 1155085) (lf 1155085)) (node (lf 62126769446959) (lf 8855446067257749012544) (lf 62126769446959) (lf 62126769446959)) (lf 66526426882121) (lf 3244337)) (node (node (lf 99516339626131) (lf 981870486714220572) (lf 99516339626131) (lf 99516339626131)) (node (lf 1107989974220062870) (lf 1080983764853276756) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 195719848296484) (lf 3416479)) (node (node (lf 10805829787) (lf 8043600170231632674868) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 82472767504396) (lf 13356277955) (lf 13356277955)) (lf 16175194287) (lf 109960491532360)) (node (node (lf 12282290339) (lf 8634058111277509328950) (lf 12282290339) (lf 12282290339)) (lf 5436465223) (lf 2007277) (lf 1080949682677350428)))) (node (node (node (node (lf 1597579) (lf 1116991673835913268) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 1080966172667117626) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 101553310987325458780586000) (lf 3162371)) (node (node (lf 1695879) (lf 1117024659184746608) (lf 1695879) (lf 1695879)) (node (lf 8855301943827497320592) (lf 8634040106774604464200) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 794653) (lf 3342661)) (node (node (lf 84122774184073) (lf 810742496564248620) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 8634085150467459645526) (lf 12953559213) (lf 12953559213)) (lf 1974503) (lf 85771235721244)) (node (node (lf 106113677893777) (lf 8043744285419708792884) (lf 106113677893777) (lf 106113677893777)) (node (lf 1026930679425286276) (lf 104463537258516) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9445818464107209818288) (lf 117657073008724))) (node (node (node (lf 10000375941) (lf 105563317436480) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510458404) (lf 8855491099955487916090) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 5839151123) (lf 3162383)) (node (node (lf 14026940557) (lf 8486322014807327686684) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 1008923970718318668) (lf 12550824083) (lf 12550824083)) (lf 1761439) (lf 3391845)) (node (node (lf 8043492070650799079562) (lf 94563637755948) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953575607) (lf 9150666044325327929434) (lf 12953575607) (lf 12953575607)) (lf 13355938164155175485482) (lf 98965106884660)) (node (node (lf 12013887651) (lf 7896071254737473241142) (lf 12013887651) (lf 12013887651)) (node (lf 8486466157489704943750) (lf 93469494558756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1108019663920054450) (lf 981902375571374166))) (node (node (node (lf 10268844169) (lf 123155503644748) (lf 10268844169) (lf 10268844169)) (node (lf 7449468967) (lf 1080969471202066496) (lf 7449468967) (lf 7449468967)) (lf 12544182333624451366932) (lf 3162407)) (node (node (lf 12013723795) (lf 900805693018800156) (lf 12013723795) (lf 12013723795)) (node (lf 34638307581975) (lf 1117024657037197388) (lf 34638307581975) (lf 34638307581975)) (lf 15369789635) (lf 3539313)) (node (node (lf 88521223348365) (lf 8265123224305089069100) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 6494019600652427411464) (lf 141300197744801) (lf 141300197744801)) (lf 1080994218402152620) (lf 963872583899070522)) (node (node (lf 15369347237) (lf 1008906378532257846) (lf 15369347237) (lf 15369347237)) (node (lf 99739700883462732043010058) (lf 108864402407486) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2023607) (lf 1053967664244621323))) (node (node (node (lf 95118293049477) (lf 1026938372986011734) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124826914795126800) (lf 109956800544840) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 66526963769417) (lf 3473717)) (node (node (lf 702645114753925252) (lf 1080949679992766492) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1414164371814629418) (lf 1053965465221333076) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 9003074083391570215076) (lf 98966248153140)) (node (node (lf 10671579287) (lf 7896107282434980642868) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 738667310608580620) (lf 13624729795) (lf 13624729795)) (lf 16040911055) (lf 5637767175)) (node (node (lf 8486322024707295297670) (lf 8634085132875273601078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 14027448523) (lf 2105583) (lf 900814493675225132))))))
set_option maxRecDepth 524288 in
private def p19981 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x123603884b10956029c00a813e81cb123407246758aaa1b4a1c1c4eb0ce90e061c183810b7d307e19282d086c71974313436186c60d842fe4c1d855e0b42608c40b077d1be601f8c588def154c2cec56d0a99165e2ce85970bf9194605486508deb13340d846f38c2218220c4c189069d091e05e8041048e3162376c3270ab6094a19cc339014d099613281890dc518de0db821d0c6e074a372c0ff020e036416846e181aa046a36ec37d07411b4e26e854e8ca300ac328465388020eda2ccc2c50cfa1a4c1aa45958b3216542fe408b8116194a368c0f703ae009a22dc45b01e51b2e07986c78c8a18921fbc46907ed1b0e2068377077119ee2d4867a8d83155c126424f81aa044a125c24f0bf6092a31ec0bb18b1110e01080df05a607aa03cc079088618f235dc03f01110df61be837b0b7d191e3288647183919663058c108c6f196433542f7818e10b2041c03f01050bbe17785b705ed110e31b86508883110422143f780b2307a1d5c039020504261fb83aa80bb0964084404b809601720f8c04f03e101ee033807a843b01ac10e413180d204c203cc06700f10ea602883a883eb013c0fa410b809a042a1efc06d07bd087e035821e8d371bb436046718dee19c2311c6e50c451966372865881171bcc04546998d361a62340c69b0d0119ce34d86728d731b7436846b78dba1b2a357c6dd0d8516a637c85a88d3f1be4363468f8d1e1a7a32ec6bb0cb918ae369862a888b1b4c22246218dea18822d4c6e10b51129e35b84a68c571ae425344458d5e1112004c62b0011189e31380088c4b189400446238c460022310c6210011016e057804b00b53076068804d18a930660398c2e8c3f01cc30f469d80e61a721f3c07507cd0226037808885ab171416a42d78b8a0b5a1f4c07507d107fe02b81fe846701cc119422b80e608aa116c073045908be039822e980701cc601423180e608c21dcc0590771044e02a81128233015408c411b80aa046a032c05300c902060378080810f01bc043411780aa045a08ac055022913fe2e184fe85a7171416942d98b8a0b62168c5c505a117c62e085f081cb01c4072413f80e204fa09ec07102790eee02c83ba877b01641de43b780b20eda5fcc5c518391a361bf8c18831b015c5fc408382be020a0bcc60f0bf9016e0c6805a823b05e402a811d18a519d627480268cdb01540c381128cd319d43344663806e02e462b408380de02ec04146518096016a000c0b100010efe02c83be86db19b432843338666198c372868c86cb0db42fa8364800305d4000464d8de61932633c067015608f401780788ccb0024633866498d7043407341f3809e07ca628c03701723162371c0c90dbf100c05346c9850e029a144c289014d191636986448d4f1b7c34d869906b11a8628280070d91192e35086f50d4d18fe0398263014d0a5614a80a687d701d41f543ab80960f2c1d5408b8c7e022a003c6f70dc616a2001c6370ced000602580010d7619940f8800700063142000c04b0c72192c00046418012022c32086208cdf1aec33746a58d1e1a92634c81b06b1063632a818c843701ac10d46898dee1a22336c6d30cd9206e37586948feb206c43a80ef0fe9319e35d86268d6b1bdc35a46eb8dda1baa321c64301151ac637b86b08d0f0a94163463386aa18cc343420184020bc2632cc3f0589318e15282c498c3134c60046db8122025c36d4c5f8dca198a32ac6550c6f1b9431b4c4f987e17aa610c0391841310662085ea8c771bd431d408580de021235ec5a9189e1af2084c06b009e06e4084821d0cc21bd43344c5d83460dba042c0bf0109316e02781088d4702ac11e827e8cf31b943514109837207ca000c05b0002042233ac6f50ce9192637286488c5318a433c4c5980de021262bc06f010531560b881088cbf1bcc32f464f8dea193a320c6f50c81194e329818e828301c40a04c5381aa044a628c10900b6191e32386f30c69313e37c86e0989b01cc62646cd8dee1b32626c26b045d050e03880dd02851b6e01f80808c5f18bc36d4c4b83c630a2342c071028518c631886849893043c17a4c478b9217a261acc350d0d31161528c438bda31061638c3f8dd219f637b867c8d231714348462d8dd618b434a8354987b031c0d844658b9e0e9c2324691855e0b4a319c6330d2130ee1ab82e30d221a0e37c868298730a8c163496992d2126c4a94c378baa182261ac6f90dcd30ce0d184ce8d671be435942bd861a0c3c15e822c9863008401184ec985f0704136822c8d3b09ac115461f84d208b2221c439088610d61cc80090d3a1bcc30f442b8856025421a4c2d801e008c1ce4c2b861a0c4403981bb04d608b2605c37f181530a62e2831d05a1309e18c8310984b184418f85fc9847025405181ae9843014c060812100c9307e1dc850b0a2216fa60ec31705620b4260dc09b013e009a60cc059080a0eda60bc0db08a130560be84c09827035407f4c118b8217542f84c0f880610ca606c0c5053d302e03a840507cd302626585fc8b5f112422585bd0b5e0b44603c1e903b6009a602c3210bf9300e0de822a980317ac27986bf8dd2109e37b86be8843108421380a681cb039409f4b2198022c042388b20980311d423d8aea97ff17342f64bfd84f216325fdc2a906560bfa5fcc1bd04d207fa11fc279047d2fde20b841b15b1) (ReplayFast.packedGroup 6 0x2a403c4d13864634ca3edc3270c321f6a62dc19b064218441b44bf5807a0f6c0324bf38b92134c68985ea97df35342f540b98a0602e25bdcd590e19051e0a8814716f52f8e04f808f1a712f3e30685fc9037206c2f74b7989421c1a5b9c27906b1016e0b6805a80f708f403d4b6f8dde17ba5b1c1b503e12d7610b8bfa96ab0c6c09f43d396aa2d941e98be296ab0f341e28b62899b172c2f643d187962faa1d0c3d107420f341e58beb07a20e841e683c716ba2f921d0c3d100b20e8426683d587aa2f9a266c05917d1132e12c8c5a874301645f483d1078201641e983a117c50f461e8805900a62d945b483c916cd0f461e8805900aa014c26584cd16ca2d545b4812b1a76337c38b847d0e110e8604783a096bb023c1e083a1813e10bc00c800b07411f6e2ad85fc8fab17343e8cc4f18711e6609d82b7061914662ef8d3487a30f443cc86590fb60f0404f808f00ae014c3d2847d16de2d746a98b6d07860e4c5b887d108662de428c8b730fa92dbe3cc86590fb61e9423e83d107820064005839d078e0f2c1e0809f011e015c5f88bcf17e6355c21943d18f3219643ed83c1013e023c02c80531aa61e9423e8b6f17de0f441c98bf50fa2149c2194d598e1212a4387c4950e1d355e281851f0fa9354e1e0801900160e726a6c5a90dcd34ee230870c8f33130c6a686590f32354c1e080531a762dc26aac5b90b6611aa5f9cbf116f22fca6a8c61b1a2135363cc83c1013e023c6a880590f320f0404f808f079a35326a8c42d17d535362168be68f3335441e883d51a9a105420d83c100b22fbc00c800b07421e626a8c6591aa2354e23f84790f7135466a6805300b22dba6a6c41b1a9a10543cc4d4d87860f2c1e480531a9a2db26a7c37507bd0cb619682fe9a9b006400583c10743149c1d04d4b8cfa0b126a4c4d309e133de67b85ee9a8f073427b4d439a862d926a2c43708c9350e1e583d117c535062ae85fc8b330a8c2cc4d3f8cf60b1269ecd0319612dce02c805316e6140c5b74d3b813e023c2164d398b2a10ca69bc31b0276058a69ac05700aa0d1415b82f89a6715740f38ca5994a0b4261dc05700aa0abc17a4b79813e023c5bc417382e205cc61d4d3186320c320f9c1b50173097c0f94037806e02e40324c1b98360ee2697c4e30aa134b61bc83e69a57177c3044d29863617f2693c4491a4b0e1c2df4d2382b6041a690c7b10bdd05760ae81069a3f029c0ca80bf1a3b0c9c68dc16502d2035c3424d15895e345268ccd19092e125455c4d1995ee345e2508acc9a2b172c57584a11585205e40b87f101de21c2689c6e9084e13c2688c3150bf9343e2f285be9a1b17642f84d0b8726342626a84f0987f0e4427842c99a121abc27985a10b4e17ac61f82c89a1319fc37782c90b4617aa37cc5fb02ca1be40b14d078ac6135c29b46d98086022234dc69b0db1341626a84f31a071a043624d0180de01cc2ae81e704a533fe0ee824a99fb077416c4cfb86521822672c23d17012ed61ba864096f3164c219479196f208ec5da472383520dba38fcce50f221c7c39184a50f091c8e672879109461c7e39184a10e3d16762a9859c8f2333bc3d484a10f21339624f8ce499f307346314ce599f2339424d870a99f3126c3914ce580de01c46724cf78dd219f43434cf58d5e19fa679c06f00e2059a677c32100de01c46774cf18dd219f46314cef834605923c8c79109361e12674c32319d133b618f806f00e633b2345c6b90d1518c617186310bd5167603a80730b3933b6145825099d713542794ce983ba094a673c5cd05c617b4318c6310de1325e2e28c9699cb0c840cd816499c701bc038819d02c93386037807102c9337e2eb85f099bb15b42cf4b7d8bae185c2f8414d829a2df20dfc1bf038216fa62bc085064e315a66dc0c9086133660da81d082f705ec05340c5818a05f40534cd797ca0f445f54cd5881a0ef2122c263048a334e0dd822a807700ec0324b3f892a2cfa668c495166d333e27b8ccd8d7e17aa27ac4d509e9332e57a8cc9892e2ada663c49516792b3e2508ace998b31cc29c4cc38b16330631786ee997f1ec45ff4cbd93ca12544fb4cbb892a209222dc3e70aa100ce019845a997301cc13580a68cd313942f185be84fb095c13e8669043532de0bf80dd0235184e2028612996b0abc19282d286130604184826b069d092612480bd18b132ce1b78265099d32c626984f2995f03e41694cad841e04aa655c1dd05a132a630b85fc820f035c09e4101820e003c0804ca78aa617f2309c37f07710e9630985fc87370e6c00983a48d031a041624ca58b7613fa651c2b106213286033806b0481327e0f382d6993b0c740f182d8993718642fe4c9980c604b2212c619084a133a64bc31d0bf9325615782d49927179408782f2992308946134c8f89ba1522646c1a306d1322e30d829906dd322637485ec990f186c2fe453b89c2137c013429580da01ac29d4285850a0a52642c577014d320e2e585ed0f63206c1ab419583420654053424184f209023cac79509421ec2640c1e305a131fe194835698fb08942a54c7b844a0c2a63cc2a5060531de0dd822c98eb01b40358c5498e71bac3674c7185160d9a637c605061931b62018429014d315626a853c98a701bc05d80a6985f010c62b46f5818e1bd236fc17d018e1b7a369c4e30a91)) (q (ReplayFast.packedGroup 6 0x2ab20b7c13b0636127449f8a491572274c13c82a30b9a05ba076c31b158a04ec70084b7179e14ac076416f8bda310c37880e90d3236cc0b140ed844e03b424d8dfc81db27b42f686ef0c5e2a3c37886990dd219f43c784a115aa25143c58a83149a2b5c55f89d704f210dc1518da917fa162c1ac8355000e310c0e581c708261074130816f09b203b43204a8f951e25445588a571602105c13c8e209bfb38ac24e847f127e29246fe8ab89c5f127455b4e2d8dde1adc283463d82c618f40b34ddb802200941ce4ac5958a376a715ca7f093a2a3a714c2790c59389e23d847d10a5331666285ea9c47125424d89f29a9b172426b8d4d188d387e501847913a12a8e52b847f14812a6e4ef847d13952a5e44b885708f221e2545c4d70ac6370a113ca9b15462a2c54b4017802e070c11380a69537388c54d8e1e9c4b124c57c4e2395c62c0c23b8a8e9c4316345804a9b88e211f454d4df380e200746f94001975a2f345b48bd917c2097416f80009c3f2aa42378b22952f2bb42398a9689c313840ec84fe8efb0e843ba849d0ef9387626b85630a71269e4d38e1b893a124c4c34e1980e201cc1874e1788ea11fc4284ce1811a025c0d98ce0826f04dc6f94e138636380409b8e129c2b214c23b887c9c270c6c7008e0902660452708c5cd0b9626fa15ec30f061a01cc2db82bc9c1f0cec1b44e0d82c6059c05d81b2857b184419d82bd061e382e136860893db172c2e689ec9c130adc1a285df1bea0be2703c5f30c11151618585450b7d2f3e2e18559179d38160cf836a9c0710341db495f92be125c4a24e01856e0d141864dff856e0d141854ccf839a333c22e82c89bfb09e420d8d3a9a9709e40e685989a8f300437485a71a95333e0e68ccf1a8e340e2d18d029bf7055c09f4df98ce21ba2596cb2d1bef12742498aca965b2cb424b8ad489cf178c27385be934f262424b89a69beb02a41854df386220c34135822c9be313cc67ac6bf0bd12456023839e922317842df44f599ea13d2479c91111e6127448a4911894a127c56c48b19162127424f88ec91ab244452684a511a9244624e849f119d22c656884a5122122b64568989094a22c2456c49d093e22b26f7c9dd0926277a6f6c94f09262542472c49711c937ae4e9849713b90a4e2ad82929bd337a4249849911f137a6577849f11ed18b631685ea9bcf29546f2c4971491378e57984971569378657884971565377e15b8312999b33346844ddd892e2aea6edcddb092e124c5584ddb955e12745774dd99326125c4c14dd7886e2c62484c4a31211375624a84a1158d373e2508dce9ba712542508aca9ba3125424d8b2c9213125424d89089b9f12544a14dcd892a3732644c2a3000e32226d2c1fd1b49373625089869663126c24a8b309b97125424d89a6958b1254250849b158922be4c184a5115d372625088f291df128447749478942251a6e3c4a1094622b26e1c3a708ee370a45dc49b1175370e6e185ec9b8b1a7c3734dc38dde1adc2824c7f831631fa6e0c4d30b9230026dfc2a30ba216a26dec29906cd33d667a82ca9b77178c17a4db9814206b26dbc1cd1b2f365c5ff4c65854631942f64db58bda1ba4213867d09ea11741654db383160d6214dc47d17fd0a2614d82889b6312945594daf894223b26d6c5c90bd536ae0e68da985460b12692c3851a492c6e238847b1635369e18a82b7066a0c326d2c5e31abd23ae4758da311ca127447c4da3893e129455848eb8942126c25188ea9b4324042528aba9b3f292425288d09b3b09d41264d9b86520d526ccc3ff0812167a202c37f080a0fa26bac3791ae9241623889049b2f0a8c6324d958bba16fa6c9c5e10a2d35de18f8d769b23169c29e4cbf865632fa6c7c12f18f1363601180130205362e01086849b1311240134c6998d217b26c3c5cd0bd53616142859e97df135c2e48bee87d7102413683ea9b07176c28b43eb846600941f54aa588f611f45524aa788f611f455340c7818e10ca6c0cc650bdd2a2e23a847f1515206e40d83589aff305c2df4d7d889616fa66bccd716d10e962e083a49af716ac2fe46e18dc204aa148c29104a932a62e08ca89af30e9c2824d7785160952149c2930c3d35d60ef84fe9ae70e843bc426980c604920dec1bd04d208ca551c47908f611b45514d7188f211b44284d6f88ea21aa6b6c1770361356614682548da30784368444381aa110a246c1830919354e2dd8d5288cf172c233407b805e01ea66cc02d19b132be1928cae98af02fc62b46f582fa1bd26abc6111ab134061588d56991f15546474cdf8646340261bc61519bd306607c8cb481cb060c07245458a8a3062601c60b186d1e9e1348c028f1f1e3c25087a69ad7147c29783b89ad31d8c6b3c06900d631e26b2c40f04da029a6b1c1cd048535866b087390aaa1cea6b0c55d0aae1f7a6afc2b705e1357620884ce9ab70cec3044d59867e34aa6abc31706151bce2ee86f29aa70c341898319183134ee2c68cc10bdd2ece158831706191b8608c86e1025923a624a88e888cf11c421b846691d3128c25088e8829b1fb43f4847d0ff1051e0a3814d176501e603c885d892a128442e407990da12643f6402b805601e269cc1b504ba07c269ac03901aa047c07f41078306041a699c4e7004d187e30d859e895b06740ca84ad022902a60de861e80f3) (q (ReplayFast.packedGroup 6 0x2a7a537ca9308ee2ba2501ca4108ee294a4fbc9f708fa11c454c49f795c211dc5464125996e04924d5c85708de221a336c66d08d5258e4a4849712c5266e65b8162933308f4015497783ee0bd22c8c19d099d04de26784b1032904ce26a8536802f03b409b861d03460c6c00b85b10b6e17f42c880ed026e187418d80170b6238ea00bc0ed026e33bc30e81a3063604cc19d830b06d602a4131822d038206ec2588297002d146630e84ad8abe325a09bc4ad026e0adc1588db516de25dc4cc84950a31266624a899a895b12b409b82b7056236d45b78dcd133226a60e68dce9333365c27ac49509422752256c137056e0ac46da80ed095a13542558a6e895b2c0c70d4137933236d45b789a9026e12b427a849512ef27dc4d544f5826e26a45b7849509aa03b427a8921095e2bba27ac4a1191225dc0e684af140613d2644cbff0dd219f46d58986895b266409b8db5135212b44cd851992ae36dc4f244ad96de266409b8c891c4904de09980ed0c3204dc18d8df31c12177c28c8d03095a34ca644cdb513322dbc4d484d514de2c0e24b8983039a365c4e94a6f9326384c4a749a996de32244d48dd3092a12844ea8bff0dd2109c685852f150126a66448b6f199626a424b8caf10b126a626a8aaf13ba2ffc3748427187e14bc546499996de382c6da80ed133234546fa8a6f1352125459d4a6f892a25924d4cb03092a26b24cccb6f1c1636d45378999135212544d58ccf12c526a624a84a11286135413c8e13092a03b425780ed0c1e267c2e585e90dde1bc431786990b1615842b18d9b135126664cc899b12ae07346c085a70cf526664cc8e25929e386e24b893e9333135413c89991c27073433d499981da12bc076860f1322172c2f486ef0de218bc34c858b0ac2158c4cc8d9b8bb6366c3044a6f9b6a2dbc7058e1b092a25ec5378e131271386e4bc8a5d126e384e0e684d89c1703b418d8e018b8a37de2af81789beb2bdc24b8ab89bdb26c41684439887210dc5314c8981da12bc644459186760dac2c88608935f12544d74ddd8942266a6eccdcd1bb133ce006810319e535e62b18d7895972b2c664c49519912b2e56584a115e9372e24b8aac9b7b081417a4db596de38fc567c349092a37721a4cacf15f104ce18d834902660c32699cc6d099d340e1a385770c112bb621c843b15d9322660c8e1298cb0d1c705830a96df12ac0764b4588ea2b924ebc9df0942275a4fbc9f71b6e258a598c49b093a274a591cd0309e52c7e2f085bf162313946994b03839a13d2273c4e7004d19ee33d84f295df253c495895b086e24b2568c61b1b792ace23a847b12990d6613c8bfd09920d62501c5cb0b9a27aa4d8c1d703c2009a0b7c4490cd103b60b789b101da27ce5688afa936305bc721496f89362aca339c673047d19ee3578b6e82df05bc320c4b7158913666fa85ee82df19ec18d816f057a04ec26c8641092a2c42320c16f0c82136418d82bd027619ec5988471086e25bc4d8849513e526c649684d51ba125be33d816f06360af409d8e391b9519ee18d816f057a04ec26c86411c7a2bfc581895115c62bbc4ef84d513da10ec71c867b1329136624d84d8925b173464445d3842a158429c43fd87fa0f7a26cc16f06360af409d8e3909b2174c70d464186760c6c32045d3925a174c6fb492d89262b822e9c5cb08ea174c0e68e4e8ba7124c4a744d986360af471e8e2482df38e40b78e3d063631942e984d90d0224b44b58b1f13fe07342388d96925b27b426a84f5039a25744968471086e322227acdb508ae116427a44d99c7a38e40b784d918c9174e71e831b168a25bc59189b1039a174c3408a0298cb2bfc5818951132a39445714681868a19062ef8d3e82df126c71c8e3d0c8205bc3408e010926386c6f68e4b15c207342e6847518c93806306831b068a177c7008609026615d42604681863604ec700849d1312274c55682a30b9a11d42f686f1127e0734340416f9c7a38e4320816f0926386c6fb8ded15c239460e684d50b9630020b7ce3d1c72190418d813b1c0205bc4c44e2582763892727c5e91beb1afc675487d88e221f2598ce3d1661174e15184d5086e174a568c4a115a134fe15b8df51abd19ee0e682a31a7d04de18d8021026d174e2e9867b1b5138f62e080ed0636182c71e4e4d825e058a725c49b1bdd3926249849b129d1b1626a85388ce733ac33986c49c8f0a8c0e68d048d4f1a9c2c6469784f22ff434b83549c8b103c6014e43893603b4559c49d156539066d5893e9c7f182c2e0831b1c7b14b471dc55f0bf932060b18165007e040a076cc811c7603b44ca831b05622b1409d8c2b05ae03e44374e3b81da38e44c44abb9576213a71cc31b158a04ec1588c2b17f1320624d8c8101da136256ccad910a5320618d82b119012a2e2e58a8a9c6f37dc57f46978c5e1a5a71ac0a3085938ce20784c08de71bcc2604e318bb61822710c329180537f62248d949b670ac46254c43889216fa5e7c15b05ad2b66237887c957711cc43540ed858603b2547c04302cd1b5613c858a8d3f1a7c36a478f89422b5a076c5290f1e03b44c4c49b093a260a3c7c0ed0f17265426cc4a1131110763c5841c81db2b1418d813b01da0af619d82bc81db03b426c878b8936190624e8aba89b303b420ecb0309422b621f4c40707d105be0b78475093a) (ReplayFast.packedGroup 6 0x12843ba479f8f3e11c423d87c28f3f1e7c23a87a896b316f42484b5397fe30d45fd414980de01cc6744147828e0522376c06f00e61bb23d1c00d003a2d4a3c4cba1172e2e745cd80b704f91e163c487a3092e1e125a9c28f03d50c4618a8310969f01d40398d2e8c67085c319423d87f62ed211cc23d04722d3c11b8b52847308e411d8b588133026404b871f069d31c630d8c9680e301cc03883451bbd2d5e039807116ad2d7e18f8c7096af0c541874b5180e601c418b8ca2847b2d445ab823d16bd3a960ee8a44874b156c1d248c99d4a232424d88c49d4b127c2518a249a0334042484ea399ea3422463c8c70932125446248c7918e128c51142a780e601d433a42818646077412640eb854e03ac16340c1818200ea001c0030501313e2e68c4f1b513a862d382c485270a4c0764e9f817e0ffc21746bd8d7a13c274ec4a510b13a6e0ff82129d3306a46454e978b9a1ec274ac4291d212ad624e8ab49d27066c0964e91834e133a747c217060539162ab84e30a95331626b85631989387e19d8e4518060c543088e1f1549367610a8d9c9d1b01f412a4e8b8c220c7c19f8c709d130cec1b34da5868a3692083c107092133ee1aa856119f53a1e0e68b229d0b15e46ab487d90fa21ba741c85f094221ba0d7c0c1035d36066c08026818b103c06248e7892e239a740cd0b08fa33d203dc4a500f539fe01f80849cfb058462b81629cf717e40b14b958d3a08b46e78c8f03d52e4e207858296eb10041de463397f60cac319414996ea2e4c0a48b949cf333042c6464f8c9e04c273bc497114939d619081649ce706fc1154e71880e34b2024c4fd009139760df869c9baf0244051842e97bf003c5ef430185520c02680c183027904660c3811884fb06dc11b827c97bf008c1cf4bcb97960b7c5ef40dd81ba375a172c5551cb90136026804f05c9192601b8212819b1924311843d019918fe18a83371a0218fc1b34d47821e04aa591cd470b422c8a6a3cd470bd539be0cd83211915012602481ea9cdb2514735c49b127d39a66b8802701ea0b4a1c3c5b909220e1c1f44e67880e0f9a404c80908f6200a732c805101919a62e286689b33105c1c885890d3613c22b7cd990ade1522731c31d1839398618e8e5f83c63072539c19b06c90ea6539849b14b10dd60bb813c86bf373c34e422f87f60dd41d441c1845e08ac0e0854886b70d7c1ad85fc9cbb13742a54e5b8ada152a72ccbcd05be2f8272bc4e318f931be2db813b063631ba0f7c1ef0a0d1c8624d849f0e4139560778c389ca70a9418046558caa012a3c0c78d093612743c04e5189361ee2725c19b025537a624d878c998333042f54d39854a16a235fccb10d7e311a3d2c60d1a550b86154832b05c11e363c684a10f4931ee18c8c7a98fb155c63e4665836a199469c4aa58c222a92522c3251489368e18e8c8a9213128c6d14547921237a21f5c54707d501ee055807a9b9f0c5c6e746158bb218542f8417382d605ca721c047185a03fa71fc03900c932ae1918caa9c7b176c2c086089c730c8c2fe4e35856a0b4a715c60904da319418780e3027d32160d58e0e8f631ec42f545758aea321270fc367018b099c0624e0f86860d040534aa5862a383a549caa5152611fc57f429180fa0a4270bc07100ea124270ac111077211aa6c0cd331b01384e08682f49c1b283c2484bd397a6292c2508a548f13125425087889bcb16ec2d982f2838707dc0e14d8b8642068c0b44d7d8bca043c23544b5892212d40c180a693d338ac24d84a11505272e4e589e899cb05dc3424c43808e040a576c2bb0d09290e2f28c4283d307a45764669855e19a2501ca0308e211f45214bd3892a37925e8c23706a92f0e5e18a2f092e28625e1c493093a285a5e0c5e11af90c46038807306212efe2fa8168970f2f446728bbe9707362c1154a0f80ea283a5bfcb7f17a62e1c11d8bc296ff2dfc11b823d17052dfe5bf82391781382e24d849d1491343e2238d0e9c13098c133854a9beb098c1154df3812238d26ebc17f0229373e15882d294230da40c0c1810d09283e1bc80268217042c508847d1449042e23d8a0e819b03340854837906e11ec4184385870a0f9a54dc2f505e2061408a49cb953611fc4e54aed864a373a1dcc40b077127465768dd715f1272e4e489cb08f627426e7cc071ae203dc1694db786ee35c26dace171c29283e23f8a0e9b370bd4070c0e10b7d36062f28d7c8ae3153c2b8822a9aeb03dc0134d7185660ad40134d3385720aec0134ccb880610b2429c84f08f6214a5b7cccb1c19212e5b7884a9893179422582bb0b7d2a8e0b4816703221a1253cc5e51891291e08782ee80572da40158b8a948b03e416c49e99c3e27a223cca45148e298423c8a78948b2a8c23e847b14890d4e5f08bd906a62eea55dcd7115753476023839d02060abc1be4d038c0e061c1774cf3826a124206cc0d901b616fa667c2bb05e1332e0be8162991301f40b24c25832a029c03e8d1c86730c9c26e8557044a152c19c813b0c0e0c3a204c5c318490ce611284dd0aae153c2a584091aea0f9a19bc337067110960ce842496df21042388842960721b4238887a95df0e8c1ee488390ea11c444149ab935621e2574c47d10d52a7e00d8cf2900b200c2388804927b2a6423e847112792a664a68477127529be537847d08e2)))) (q (q (ReplayFast.packedGroup 6 0x9f431780b70b110fc621386cd1a120fc468341a78b923312065c05f034e032a63bc4290b3d06e60dc82590439088e2ab84eb0446152a4adc32319f90c4e4ad8312989b1e9c62682f095af11c443b4913922623c424f8ad681cf113c073453780e635921f6c3ed0a6d31ce67885e898bf0cec18a830a986b311c6398e1c985f11dc23e894c97cf0bb41374b6b91461284450482d905a36823fbc7f701de2072416c4a31b91209e412882d08e2209a42bc0c90865192e6da8856800b2fb45e28beb17d200145e643fb87f6192c1174b2f8c220cec1b54b13838a318a57cc4d3187d070e11184eb03852ba602f821294970d2c71e49ab9a3e145a487c2bb18d505060c1814091ef15e436948e5892a243a082c00b002a014c082481f903e12642528a4a91a70ee46aa4105820a04a2468c49915f121e647288f6903f234c24a88d08ff321e43fc80ef103d1f962e487e492271274252891286030cac18046a5854a34121c3c5fb09fe2fc41c34677840e06f412546638cc6084a0ffc18d03fe09c4172466784ae18da31ac5b70b6216f40df40df81be2e8222dc57908b515ce2718ae883e309740f84571864238122b7cb511c3d15a62a9856e85230c84148401789de005a1fdc3fb1a9d14562d685688a07130c2b944b58c1a2c4a206c5150819110e2a98e5a82ff055c597414382fe050a1e2cc2d1a390e7e1a38e2a860f111c25a42bd8576366a127c5530ae107ce2e58dc28213003c22140bb909e26aa05cc315057901ee05d8c2e805f015403981bb01aa0114013826b0d3a061463b8307049e37ec08a4005805e00145c5402f836a02e432f8635005e30d45b4807b04222f62002c1b50172317c33b825f038a07b40028bd9042602dc2c38ca318a1010e0218379073d001628181f30cbe18d40848005186a0f12084c50303e6199c3528109078b08445b443c397ce0f0c1e683c9078a2daa5f3cd4317cd15a62d985bb165509de13b85690b153ad61908e4d852e067c1b743a5864e0e92659c61d064232cc6464e0d83f207f42c14cc3998617aa6eec0e91c9935060fe82ee98cf170c6a0498d9bba263231dc34b1a550dd62de82b7057204f470640e3856e038c1ba407b8cc218ec03d8c669d6712e40534eb1897212ec0534ae98af21b4c2a885570f4d2b662ef8a9a90a30c6c09d863c909f213c23b8ae8909f213c238885095772aec56c886e9a1b182c6864eaf842609be13781fe9d5b185c18e85f185a216dc2f84eab867636da754c1a51d4d2fc62aa8bf09d13184418a8e889d430aa40034cc18b9233042c444f3839a109c33e8ea109e53a9e14b836e9d2b12fc2ba4db98c2e0c741b44db78c220da41b380c5818a18226c4c0591b6d347e1c083b699eb004401080fe831309bc0c44c93812636e23f9c7f310e603bc40c40878176021a5aac61d1a210ffe1ff83e68d17059401f8162847b01b411e41b1811a025c0d84669842e387206dc0db1b1114e60fc833d148d0bfe29c868b05fd139e157866909cd2cbe06b8177027d2cae1c083ba962b1774306860889ef33d427b4b138ada1822516c39509e127ae18e82d8933f0c7473180450d2121ee15780fb05a91f061578c928f7f2b142b9c5cb095e15cc4cf85cd13d621ec60c8e948ae712bc2e5887b0ae612bc2e585cd13d6171c307860909661f043df84b10696029c0d3805f145a03a40964af3864e058a516c5cd0b9615cc25789eb0b8e183c25987c10f7e12c4304834b014e017c19f8a630b922c5428e8b1303fa0ca42d182c70cfa1a4c1aa8275042607141644581855e29e22bfc32303ba30722b9cb2b0ae62cbc579857f1589080618e82af1cc608041b3457f8afe148c753457f8b9615fc2578b168aff12bc2bf85cb0b9a27ac531833f191a3a522bfc3c10ac2172c2e685a10afe181c25789eb145a0adc2c089f70bdd256e5aa830a8b031ba437786cd0c5e14e42c5821504f20c2c18c895a8aff15fc2c085610b96168417d8ea90822162436b86cd0a72085c25784b30f7e1f044ad8d1f1d293aa6307857f0b02172c25784b30f7e1f0405384cf034e21ea595c5cb0b922cac2578b149d4f2a04546c4a115193a5648184a515792bce2e4857915e61724564c4a115912cbe68a8b2e9c7f17cc2fd83669adf21f444b887908da221a576c2b715d921f643e847b1add21a642c885f08f621a271cc5b50b7a0bca713c20706c9323630e8321191937ee2748a429bbf183c2588e95014d303e0648c0e993f0c8c15a80f7193d37162e28e389ae7158c2c44d3f8ac20b92698c5570a91266e4cd81229a5f13544964b8382ee2e0c6e780d71bf509ce2dd85b305e105ee139817a990f0c84643436b86420daa674c31d0d21328e11a827e986b0f2c025465d836a00b402581d30c73197431c4bf189ba13fa5dac2670dc507c616f81f0815334c40548312837f06fc1194ba1830a046a206c271081a160a070c0df01c102ce0c38114809702cc0254b9d863605a25cbc32700fa05a25b6c60d014e15d4201859e952f177c3068345062e18242b68d3e87870f0c5b683cb17e10f0e1e183c716e1214e54b880d90a6389c23f886e90130b44348804501fd1fee24c8ac68fcb36b46e284d30a111f0e404880c8cb7200c3f280ef0ff51916322865a8f471e8c12940c3818638fa3d4cc97064204023bac3a11ae6) (ReplayFast.packedGroup 6 0x38cc304426386762d5c3878bb31d122a946e78263032e0694543817e827f0a5c36440e581ca04fc15f85448dc70cec5ab861103462cbc14384cf09661b8a29bc33b17661c3c1588e89154a32ac1438b828003000429b4b1f8002347a58ac00117112c460008cf0889f00042274a8d8002350a062c00101892a1e0008eb286eb00041ba4a81800232ca53fc0011d61283e0008db693630004755428980020a2206dc00101b5237e0008b108f73000458f44e78002139a3d7c0011bbd1eae0008b148f5300045da417b800205ea3cec00116d914ee000853a8d930004364456f800215ba3ccc0011c1d1e360008c848c7f000431f4781800239a22bac0010ae90c1e00083068efb000450741e9800207a219bc001066d1de60008d708eeb00046994769800230923afc00113611d6e0008cb8850b000414247558002314a0cac00103291d3e0008c6c8dbf000436f46d180021b42132c00104c91b8e00086e28e9b000460345af800216ba053c001014d10860008420804f0004013473f841a167a390c8df094a29fa38dc4e91bf904de000860f026d1c5e3468516853b0004190860d0ada154c2ce8ca70b5616b425c84b50a92383c247829d033e39ec6448e751cfe167a36bc4a30dad1c260e28cea85ff085c17f464d89aa3a82253c5df0e110d5e15483010656339c0b9835701a2052c098864d094d1b6636c84ab13d11c562db85bb05661c4e25a869d08851c463068d4e8e1b0cac2cc470980020cfc6db4703800218342588c6d1b091c0613581c1070a39720b2c0bd02c9063e37b818f08851bfe27185790aa11bf62ed85791c0e23da36cc6d91502125453f46d9892e2a3236bc4a111b9180618c86008113022436c804117e11a6e36b86d48cab300c2a0830e8b1b1284543438380020e0a246c0f507450f762bc8e56874700046f643a18002075c4d884e919e10d1e1a3857d0c11063e2748e6682db085469f40ef8bf61ea2070c33f18b501662ab85fc80ab33940b44053800203f46ba401981aa045200ac0e10229000632c80008017135c6bc40018032002c00083a30a561dd2000c77500a614ac00a820d000230a42db85bd0eea148c7318bf901de016402a87170e121c4438987030e021cfc0b6846b0ca905b62698c470dd2109c75084531a91014e0778775002a0004145829904ea016402983dd0822148c29587150dfa1c4437f87130b1a073434d8cb0820b187461940ef80020154029870d091a03ba047c31d00af18740d48368802b000402a8053002a392c38d83a10a5e023c0c78708802b005402a810502d90056000831d002a1874392836f035205b200ac78d0e3639443c6805300ae084c0e281e30e9a148c39f80150bd21ba4213849b0e9d00563c6847b0e120054390474f8f5632c43d7474d80020c742e28be28e93079c12a473f8b8e30ec39f448d802a123239fc5cd0b92148c3aa471b87420164029871b07ba006400583a28e3714ac1d0c77d00021c941d0877909461c6a392c61d06423172077c00100aa03bc0cd81048e33155c2a5470d835204aa00ac00100aa014c0cd80148cab1954386470f8562317a383c12f06011bee2b186d48d2b0c6c3cc465588e21c2204fc32b17a22fea047c09f011e10c2266c5c90ac6330a246c7210f1911862578546813b183c718400180020274384416d8e0e129437d409d8f02027400084af0f3902760298055025606740b684cd00021da404e808f0e7e35543a6865508c20cac246875a8cab062c3b483291d2d1336029805502560674161810482db000432c87b880031964000816d0e921c5c5c280f90e4905b60b68b78831f12ac387416d89361e343b4805700aa014c5c28baf025603e40c5818f099a11c40b68bad179a0b7c2518718899b2e145d780f900a6015409584cd06521da404e808f095e1d3c195875f091b12345d944cd83161da41ab86950dd617ac2578bd6831f126c3c68d55175d05b62388c8281df0154029812a802b03e409140018eea19643b480151bd203c407780e9000102be05780b118d1000626183c1170a1c5c5bd805500a6172c23884cd175a2da43788699000205b40578655031d000602b805500a631a41ab82750652000200ac2c3002a002c5f08bab09361e345d7870d020611c45d14baf80aa014c5d74bab8cb20b0c02a80530e2e04ac5d5810497c3126c257878c975f2ebc0954bcb9cb22eb25d7c19d02092eae0ce8de888c301545d78bab08c22f82392c4a30e492ebe02c805700aa2f2c5d74d558bbe30ea6a7c55b1b8932462698e2c8edb138c2bc8d828ed31db425087689913067c6444a8f808e2a3a300c557044a324418785b10b7617f43008c7c9a870c5419d8e191d552f5e2e585cd0e9d2e267078db6970b014c02a8128942715242a7826d1ce528365c28a0d0832284a5c2c4150836287a209c565082616221f6c56307da162258ace951c1e2c52559c34509692576559895d08e22542056c023002a32d43688c1c815702ac5c480b7170902ae05580ad17ad122e5a38aa716010e1624584070709347e2f2846b1aaa16f45218d809a3b10ec52a4cc5998a1302682c60f1c7933c62df844f889e33c267ec19d15e533c622680268b0f2fb42c38bd8998b183c3044ca3894a2ae22e9c5fb0be60d146ff85d30c1109f62e485631b5a069c6e08cc30dde)) (q (ReplayFast.packedGroup 6 0x25a42e685e90dde18bc6788bfd083628da085ca2f160e080c2e685e90dd2109c34486cd02162cb468583031061042e1d48b531461026604c83cf02160c7438f84bd11ad0f3e5a88910821712bc29180990db214040858171064a32bc07c8a45056a071425b8a2f15462c1c10180770b9a090c6fc85e88217179c23c89cb152611f423f810b065617344a88afb199a0f3c34b40998bb628f418e871f136222f43088a0f097a026414b836f033e295251eca3d14ee03b452ac4b70a8d28f625785db0a0205c41928ce100a6008c1d98a3c946328dc2498a30941711fc741464d8d122d7421c864d14d5121e2e685e90dd21b3434488031062254c43a830385522d7410b8303090e29521acc5e71ade17342f486f10d321bbc317880310ea085c5058359144928be1018b1b1ba2085c5174b1b9c6e085c511849314492c1e7118dee94ef0c5c70048d991b2128c52e48c988a622ee68e8a52914f229c53b43a38ef20e8a0b8c8bb0a8e235446485cd09020cac15485eb1d2e1ba437386890d062fec180817105c1246e25e879881af068c6c580d71ce9076e0ed82d6920f128451048db9c5e2bfa3c0c2a91d1d117e250845f086e2b021d1c78100420e8a46bc6110bba2e0a466c0f9171122f630788bc8a331c9414585189197117c2508437158522f62ed84b11a2d229e25188bd122e229c48388d7119611c467848ab9182246c45588db16ba2332246c317091a373a047c1a9011e2bf63708185025523b60f080fb13d51fee47684a50ff52b5e2388906910b2b5c4424acd895623f6474887990f2129424c8aae91df2b3447788fc959b128c2528ab690f323a443c474d9a661d324d0c47b08e2268253dc31f05161c82327cb0708e22c92265c5cb0b9a27c20b8c4cb05c605c40a580d10c9e1982513cdd51bc1286e51384a1143529de4a98a2693ff2c6c5a2495393c22c144a98b5d14b124362e4890c931315642e18c868f1726243c549bb937a12844dd49d79662275a029c97303c2075c02949e593fe126c4f24a3d889219b2502c5bd056a19b24b9c325183e0b6407e877880a70c94029877905a5233e6cf84a30942233a45dc8bb1a3d0b5e15982d6916722cc4e984a5116922ce25184a1116524362e585cd13dd23c64b988f1092e24324b9c4a509322b320c1cb49140a25cc51e8cf114f503960c180e49473078c52249d993b2125c4fa4a0195fa28da47fcb41093e245a3a6cca311fd112e225874c92db03b45a18a77140225b46788a389a67128c25088f09a3f277c24f88b49177128c45d4d17941e2c543c68ea69a0b11dc23e8ae499e3085c5a94ccb8126332a576c4a113b124462e282b117f2373c0eb81e101ea237c48840dd81ba0be657682f899cb128424b894e97af0c9c633495f98a205a2101ce4912bd04a60868bd7040604a265cc2e50cea15ec1f340d981b203fa020c041008a05a2602c4b108412a9e2ef82f903f22e123d2c44b191115de1a585770f49122e2f384af09162a9c23f8a9496031874602489190e6126c4484ab5956a2b4a3c7cb0109361e3a0ecc1e503b2009a659c4951a2d09961b48265099d1d262ae874899370c9464d40a981aa035c0544c498b8613746244a2188f611c455f4905944211d451248f9920a23e2644c5e51c293216093812900be35b261ecdf31879234e26f88d2980730c406c487f980621fa5f0cbe111f736c447d4881910221ca641c4a110c5293e52d84a1149d22062388880956b126c55a4c338ac21e9234acc330d29223e447847b10e12bf624d8a2695a72b4c2508afc98ff11ec5734a7594ea126c52d4c6d862a0cd45684c69801e3162345c68b18b239d262fc5490a960f9c012822a98bb205c0e6865a968b2d1457d4c5b8696029a54ec2af022a03541694a91953a11c45484a2f892a126c5174c53902211c440948af9b8e22ba623ce9d0fd930ee06e8d5296032c0424e8ab8933b12c43d58420931f2674250898e986731fc69b4c25881e355a48cc91909462c1a603c1ab15070a5c1b248ed9216125c47644218c1e12cc2108a82980711c443844e78bc607f45eb85c510f6139a5f1c5f5099d2f862518dae97af0aec70949f3826e12cc210496f92de27ca5e8c0dd05f12ed61a2869497670abc6748bb301aa0bd215ec2bd153521ee0f0887a97671d7c731491181b624423dcc4490f712ebe0d58ea68b0f161c5f54bad856232aa5d5cc3913192e261928b88975306a41b24ba787ca1522391c28b0c9235da1b5c61d03460daa390c61d0e451b5e36b87209503068c6778a80971306740b18143024d1c5e38b86d2815302a417c418f8ada154c0c784b48e03085c3624487890e31520c7c701031d2e165c9860897073aa458a4a839d22029a470c01505dd237646e84a5093e2a0a46ec8e1093a2372146c283051a029a471ca89094a238a5bdc095014606b22e9c5df0ba52dde5bb8ba704762ea2062c61106ba031204cc33f01321e6202ac05502cd2de619084a696db1a1473a4a8781d231124d5c4b109660d043b4499b89661da23d5c34b1a091c3e09681290322046a364c20f133515c62dc85bd13550b5e67a82d685270cec5ab86110ae20a4c2a2c4bd0f550a4e19d8b570c220dac2b88293032631bc2ba860885270cec5ab861106d615c40c985750a8a1bcc2d984030ad20a4a2a2c33b0c22) (q (ReplayFast.packedGroup 6 0x148c295827b103234bc44c427b89ae24b4250880e80a3148c05b8bff0dde1adc37486cd0cfa1734297887310ee204426b81ef0ac6341c26682a31b5230e449685070a0a09ec0da8031087e118c028833119cd02de70885e90dd2109c05b827d137a26e468589c30a3a26e44df8e110bd21bbc35b89c50016149c4e3427d9c2217a437480b7084e09f428e86d91082342c422427d908638442f480b70dce1acc37786b71082211c41e8437045f135c5f783a70a120b7423340b79376148c1e08e110bd21bbc31786b70dd21b34297827d09860fec5298a6714d2135c2b18d07099a35cc28283f5045e02dc33c86ad0942107a1fdc52f1c2214ac31f8a4e84fb14bc1e08e110bd21bbc35b86e90d9a14ac53a84d70c9e294c3b98a650ee229a42508e4f1d4609f40d385631a0e00d40db8ea10a0a11041fd464f8a56384431fc5e90dd2135c4208849108a10dc31f464d8b8a326a1f7c5631a0e0fbc2c4415582aa25c2324c649094a126455e464991ce240a31fcea104f907be26b856b03dd18d626d89ce8c57247437d89808c331bbc31789b312462ff420b898a8b9f077c26d45b5849a09540c686488ae3207400588128a33230445b800b117d136e26b81a70ac6133410a850704ea092c0f6864886eb136c46942e98c3231da056c3250159037e17480de81a706ec5ca40cd81a60332027c04f0cc908f615d837480a3014411e44f7855e2022273cb510c7d0e7e050839e81df17d407744d191022272005c5cf001507a60f4897289970e6c1018be482ab027c51d414f8a4601e40808ba30a3a205c3fa86d902022e8c2f786e9084e342c3f6815302aa053c5dd8b8b1772324c5bd81770ea9123647c847b08ea23d2245c0470dc9060e0ee81830dc911fe420847d107911e64188471106502662da857080f3026403c8ea5050501e604c81dd17f201e2141cacd11d5060e01f80390cee084a03cc3cf0a46026428e839b195616f436c818300f20a0c1efc3df11d50a0e65585bb0b7a256c29181dd00a603f423f847880f3179c29180bb0a3a0e6c28f86d90506084403c842b19ad11fe291851f0cee144c10483891d3e0f0a23cccab03ba084c01b806519fe024c31a4079895612c44cd807887bf12ac03c43cf895e1902101c3930722216204cc51d0131060e70b87848133147c04c417190e21284430410987260e4450a409982e2042460c80990e9905c60b8831d0e3e22f404c878e82e3042404c81710996080c1e785e90dd2109c344818305622fe465781c50a46246423c86d88307060c26c84a311560c9407c8a45033a07140b18ceb025e281c51f830114f90f3e10184cb0c9e0f7c58684d5180207145fc83ce87bf132c2388457199a2c9a1e7c4ab0a461b6446684128407244c23f8b2109cd05c60848099095e0f3c48984e70a46122a084c09902e2178c15781fd05e20bd40c28203063a398c54e8109101214641ef87b709361f62101c171055e178c0fe82f105ea061404c85c5091a045415e802301aa134464a81c50406221468a8df11135123615785c502de12bc101c2031225114e26a8ccd08a616a223fc0ed122505c60b88099147a13dc2e2848d110a136424a84ab08fd13de442891301da139e4b6849b09b3297c4f38b0d12b233c4515448d862e37da23fcb3b14e227e45198cf112c911e627b8ceb07262c321efc99f055e178c0fe82f11766237c1d986071b25044615785e303fa0bd42e2811102de1d7a1d4c70914890e362e28e3a8133148c2ed8099071a0ea425883df08f212ac3c2447983fa0abc17885c509ce181c2b8441388ee11f425588f509322b821efc5db01320e3429183a9055e07f4178834d05ea179c54e8ad9064a035464a84ab038a02ec47788e909b223ea1d4c38d013207f429183a9183223aa1d4c2af0bb60bc41a682f50db2171454e8ad9002a282c19280d509a232540e2867b11610e3625785c501320abc0b781fd14f2176c178833f14aa080e1928ce100a502660b8809882ff078402382d882e3184425640998a4602640b88a7705620c5c5a885db0b8a080c2468dcf17f2009400984e518562c4465b817f1959080e07682030b9617341c689ec8407080c07686d90bd21bbc31788d51d06127c24d841b17fa228a101c5e7044d05c604c85db0a461b64101817107520f7c25588cd0826128c24a88b88827277424c88b487bf12ac30784c3119a17342f486e90d12229c46382a907be23642f486e909aa3a8c464800687bf0aa42e685e90de21a6437386830dde18bc374868916a632fc195830106060134170806b06aa052c0b588a904b209ec209808a8753183c36c847708fa276c2e68a03185e0c0c2f54171840602640b8438d893e22da0b8c50102e232bc07c8a45056a083c387435992d6127c45442038132176c29186d90406213c255838d197a27641ac8e111d0226f21acccbb06b10e362e685e90dd2121c24a8835111a3a04326896086b3183c281892b0bd20c0e37886990dde18bc13c8cfb0da9080e36c85011416042c4f285cd0bd21bbc3178e830936106c52e8bfd1005042e085848102e20514101830306b2126c20d89bd1a7609e4493435993da3a044ef430393c2126c4fe42038b9a17a437486ef084e1b343178413040613546848d0b187e0e341ac880318aa0f7c355862b08362ff442042038752) (ReplayFast.packedGroup 6 0x333422b80af872e26844c884751329001e2e685eb0dd219f40038c3913fe03a4057816111f6395456b40af9a0a2a4201ac2dd016e0e5445784c317c217342f586e90cfa30e462780310dce1a0c151804d0de21a64366868909aa3a8c63a80351c8e0724099892d094a03ac24c8153015e10f41ab8d210c460cbc33586a904361b141fe8c54872b0e5405b83a9872e0e662558dcc872f260c24b84ab13250e5605b85cd05ba17ac374867d187203a40a28035002e06742e682dd0bd61ba43448a27072a34dc67e870714350e562e682dd0bd61ba43448a271a6e286c678894712a502de05b88ad016e0b744588909006902de4b7814505ba1e2c01ac5cd1c9e3a8c01a85eb0dd21b3463a84d50dce1a0c344867d054630e40e4892d0266013405b843d087e1b2a1c7ca0119e225a21c5c43911750b760a6828f89562f4a134c5c3071d05860ce8269196e058c0b085f5099e061c62b800f023508be51c8016829b382c52b84a1149900ce2e685e90dd2109c1d440178066005c43a847b112612bc0198883002d00ce01982dd104900ce1ef8033002e0a3c0a684af0b9a17ac37486890bce1f0c0768b5d106d053600b85e701760534295887e829b005c2e685e71ade333422b8859092e12ac4364033802e179c117838b006614ac0a6438b845e00cc2e685eb0dd2109c3f887ed09aa28b43f540338946311a004c3230b8a05e2003c5cd0bd61ba433e8c39189e00c437386830546013436684d518ea33340e480330946001c07584a509320dcc3128009088a1a3c23b839884ff216c23b884c84fb1fbc23b87e8845f0c9c13e85c504fe08bc13f85cd04fa12bc2f586ef0c5e1ba4366801710fe13546668711071611c41ca885a8717179c00b888510b20fb403c84d084ff17342f38017101a14ac4478ccd10d20e5413f428f802e11fc42085cd051e14ac422428f999a0e5441f427d802e0a3c13e80170b9a17ac374867d187205141518da90dce1a0c02680330716170c147838f864e08ba1c5c45910e100ce01885eb0dd21b3426a8c75199a072400380cf06e61b1c019428f851e0ab6408847b10290a3e2e685eb0dd219f42f38c3910d2116413fc49d10dd09f62578c5281170cc4045425b876619b2117c55d02f1080e46d84a103eb126c56a41f3980603fa0f7ca51094229720dac5891a3105c620d8d72829f1254538413397fe1b9c2e6813280a314bc02841338546114a00bc3cf002d042e25788ea821316dc50283ad0ef102de6d580af806a31d426a85cd054630e40e4892d009a0dcc06786270c4a19bc2228483090a04cc62a830104b6086a028c28f0ab616d200bc01710ea12844324017802e014405b85ef0dde18bc057851d0a4e04241cb810b105617bc37786b7001620a2085c9cd124a1bec4e741098a3a243429384ef0bde1bbc35b81df0aba04244f884db13dd04262f786ef0d6e24340858bc5046a04240a785b5064e128c28c414f8422081c5b48bcd005a06d40e986570cbe07d45b184d70ad607ca085c635139904264e489db13c62a2c4f340af8bde1ba42138051002e1b641c78d0b15d9005e02880b717fe1bbc31780170212042c03c80af029e12840b882ad158505c65ff86e70d661bbc35b8863086e1734117414f97fe1bbc31787ff0942163437d8a84815f042c05780790212005c5ff86ef0d6e1ba435885cd00a20c8c0f182d91a2603a41c588cb09b6117a085c109002e02dc5ff86ef0c5e1adc2e68051015e1474085810117461fdc3f986fb0b9e196a085c051016e02bc28e8109002e042c0a7817117fe18645ff86ef0d6e15c20b8c49517fe1ba433e82a3187211546a688910956222a0a7cbff0dde18bc374867d10aa135c315892d08aa30e2085c327015e15740ef80510a3a2d340848bff0dde1adc2e681790f1e136c55a41098a4e02be00b85cd00a21b647408170802f02dc5ff86ef0c5e1ba43668427002e01e413e8c470a4e02bc05b805110e217340848ea2815f1c4400bc0b717fe1bbc31786b70b9a179c02880af10ee005c080814f174614cc3f985cf0215005e02880b7015e21dc5ff86ef0c5e17340f780170a3a21cc085c4d70df6158c49d8dc31299005e43b85e70a661b644388501002e042c255848683df0144057887717fe1bbc35b85cd03de14740ef84db10e507be02886d9099621c2057c051016e2ffc37386830dde1adc37486cd0b9a161428f852710e2393c26a8ea318ea00d4101810117461fcc40881ef05460724743892d18ba01341b980cf051e189c5ec862904fe1a8c0578b8b006e2da2101c5cd10e23a8c101810997fe1ba434480170db2200c5ae810884070e6c5f28b4d0fb627a41018870872f27c44f786fb125101461cb805105b90e5e0288824871f274c4eb8363892e12ac4ee42dd8942208a028c05110d6128442d42ad95821bec4a042ab893a2b8a0e8c4a11309014605b8bff0dde18bc37486cd084e014403c852f04fa09ec21b852b19060c941618bff0dde18bc37485cd09ae2fbc75082a1055a0aac0e8889b10721bec0d384cd1016085413a81dd19fe2f3c61341d197fe1bbc31786e90d9a17347278ea318ea12841c7839703a2005c41d86fb0ff9074611a81d10e0a0d8a13ec87310ee135c37d81a7099a200c10a8275050221642ae83ed1a1221c213dc4a109461faa028c051086e))))) (q (q (q (ReplayFast.packedGroup 6 0xcb618e820d06590e265f483d116d1031e2a5854d00ea0e0a040c31d0c2e0dba001c31d018e000c0408da306b3308416c4081863a020400182d71cc6031c090c61b0532147c142408796b62f241e58bc680070204063831d0006030464540038102031c0ee852d0176048410283590b1e021c001436387861b621accc71018d04866d180c681bf0c7406f83688103031c18e8081041e0b640908c8a8103031c30d831d0532147c0408e6306af30a415982848103031c18e8e9911ba031c476861b063a3aa40ee8081040a14b474c82270a3e149c14c8357000633541cd83c280070a642c2835100050d5e1a885850b26000a0c3c22719ad031e477831d0b8a061c063820f18520b642db85bb00720362171c023002603fa0edc6e505b1031e0638187063a0b8c0ed807903c632747308c4b0e3e1b942db8047194a17cc14288eb018a09920c3c187063a0cbe108832d8e4223aa17fcafd06c9061e0c381a911d5061e17f831d183a04ac0c386e085ff078c06382e38bce01e4299421d855e087216ec7a90ca6145a06fc2d301be048a142ceaf06cd09ee30e8bae84af225c239888684a309445b383c916c909461e683d48433105c20d8abe81ab16ec1c440c784a2031c32c80ba818f035447180c701aa0c7410c871f1179086618e853303c632743728013008e00e41dd818384322f9206ac27b04ae17542b780d5063a20943858831141e0aa41948521030621cc40184d70ac60bfa12bcd3310ed031e55d831d04ae031c55d82570cb2238c44b841b181e2faa063c61106ce0dbc61180c70c0e161a12bc659113d094612882571059097e12f84a311c9097e468890084af0c74390861d0c2a17c4105808e84a31964479422f882a2b7a058c42b17d5000e5f68b6917b22f345c5825f0162000c32840c790ae031c1b7421d85a20b4c0228c128437099c2c1421996d20f1c5f441f5872610dc35e41ef89160b620c1c31d0516256c5d6818281ab0c747318ce9055e176427b80d51b79074e0b8800b157d07464038497100105ce0b984a51ced05ce45084991285058649984951261055610c832c829f0714121401789ea37aa003c017000e033606680f38942125425589d4819b0d8c4e9405d98c626da026c1c51645005e4eb8007809a058400385cd002e07bc2f586e90d1223bc0ce80f9064a03343838162809b001c4c682a30b9a31040748161009a13bc00b81ef00ba23bc066c19d159634dc50e84a1145101762e685eb0dd219f46d486f10d321a2404f81d2809b001c477804d002e05840e884af01e501362e6814f0bd61ba433e81d1000e005c4c6805d009a033448b8e55160903362e685eb0dd219f474388a91caa255a026c04d0546173462080e9033a34dc0668b33092e2b6a066ce8712c5017600381d1029e263402680ed11fe3a1c1ac404d989e17342f586f10d321ba434481550b9a17ac37486890dce1a0c1518c41189e00c40268e8703921cec49a832b06022fec170862d05c605cc12b821d00ba19ac26980cd1a71074e2e685eb0de21a643748689189e0a8c620803106562fec333835483a3074400388ee83a3001c0e9801702c2053c2e685eb0dd219f40e88cfd0d1204bc1808a1d0276374c55b41d3829e17342f586e9002e0584003867d03a233f42e685eb0dd21a240978301000e125c2508a2902762bd20e8c0e901f22eaa0b0c161000e07d42508161800e236a0a7c00703dd01be039806f04a502be2ad807300de1e8c1284007815e12bc0034125829e297a057c641000d00ce37682851d1a029a003c0af002e001c01980f3159900ce05780330b9a0b742f586e90d1225745ae890711d603b448240f3833a03e4192816901e6058a057c125015e2b32019c161159a00ca0b0c007064a00cc00b819d01f2058c65b8169015e3144091403391d600cc11780068067001c16e8017024a23ac0768033071d049605788ea81e7314409240af802e3a940034035806a11f423b8990806b25fc238897c800f001c01a80af08e20742003c007006a2b342e685eb0dd219f424684a51caa022e55884751559001e07981450b9a0b742f586e90cfa30e40748035000e005c0e984c302c2086c22c826901162a62134caeb08ee2a5210dc19d19fa32dc09341d38bce14ac11341338606247a01ac035159a04ca01ac133000e0b7400b80350a4e074c4c7819d0b9a17ac377862f0732247c5fe860f1ab9074e0038269026500d60998017033a0514261800709de173416e85eb0dd219f461c80e90a4e09a40e9808b006a128424a84ab1285022e2e685eb0dce1a0c151804d0de21a64377862f0dd219c46508b730daa09e45fe80b50ace1594045862c806b17342f586e90cfa30e40748145006a24fc69b8ce483a7074c2508cb3129634dc6788a1e83a72ae426c84971a6e2bda0a9c32702f104ce47580f3000e13bc16e8145026603b43c5878f02a6147455a41338f160c9c003855d01e6313c0e2851d0f1e2ad40998d9d186906de250894482a717342f586e90cfa30e4377862f0dce135c37d8dbf08aa00d2099cab5099a1e3a01ac035126103ce293800681d7127450a40b79432287c4978a0d17f900d662785cd0bd61ba433e8c3900620a8c37386830d1233c4195830116a60b8c06881b703a619140794007802e00d400380b7134611c44cb40b78b9a) (ReplayFast.packedGroup 6 0x398c38f82b3063a0114109852304de283a022c003185216dc143831d0e3e2fe4159828b04560a5c2958611162a12b401dc5bb0af6101c2a84003808a000c18e827b00760844390403b8076019401c82d880b7092c12a8557037d01164758003063a01140cd80f91d4a257a022c71f00a6004c001831d00b6021a001c045150202042938045010633a404080f700061794157899f0b8a1b74047801d003e023404d851f183610b41e180c0811f011404182af000617942e2808119d2014c6d184491a4e055c2488ac48103020c2bf80831cc2020c00182af133e398c2e2808f010103063bb84a10ef5023e2f286dd011a026c219801f13d20f0c2f2820507ee0bd2040c083133e0abc00185e5008a171467480f71cc6014c52184e9030e185c100820d01fe0202041c04515020114001831d0106030404781e7193e344c66f85af148a307c4b983770b6e19b2060c61b1a9d023e38f8083008a3a94041804500060c7402981dd19560a2c0128023089216dc0bf4083811e36cc38f8045011e07a4012831d000616bc041819b018a03040f18611050903060018045011e1c7c0cd8193033e0a1c62580a70b6e102c5024083863a020c0478c9d0e3e011404781e9004a37d426f801300460c7400180f901820a1c14b820d189616dc5028113080a13fc18385f314221be2062c0230bc2096a060c395059a0302047c08f0a5a031404786d9063a011430d836f0336171442985950241023e022831d011e0b4c07e80f705a21c7c00185c5030e175c65486d1089216fc274855e830f171429987b900a5023e0628045063a023c0cd8082811f0ad42db85bd0e3e0114001805316fa023a0bfc397042619b42898532818b083414c80c481bf0e441c9893e81b30c1c56240c5808a307c2db831d00061c7c522897305b203dc06c8297018a246c6dc40d98b6e16f4047c08f0cd9011602280030bca0abc47580d901be0bd418e872103fa13dc08ec0230f49037e18e87210439036600180450bca23ac30e80d906ba080206cc0d911d5011600188eb02fe0c7430e836f0356011438f8544808b0474475861d00060c7438f817f0e420dbc0cc80df008a0b4c2de85b7056a11ac0018c3703c61d7c047c3b30a650116475817f0e3e0474022831d0e4218741b7819901be000c61b81e303ae036c29985e1011d05fe106811d91d6000c0bf871f185216dc2de831d05b218741b7817b023a023e047846a82ff23ac38f817f06ba0c740fd40d98c3a0c742e280d882ff0a1c18e82d9185223ac13d871f0b6e16f430e800306d204740cc846b014e0ed41d783b8811f17140bf8045059a075c285808e82ff144c109417b863a0d5a093cc230105044e0bf8d8881bf047471a811281b3133c064859701a7100c21740c18b8a36546fe844a811f2f043dc802680b703041ac4003811e016c001831d19d20b64169820b056a034c1b78365177e2e84093803681a7066c060408f80b6000c18e80f901fa3084043c065052e020e308836e80b7196400182311502034c18e808f02fe037c2e2842b073613ec27e8c2d073a398c16c811706ee27a40a28351010e03645b88bb1005a016c5de808306c22e344cc8b6117ba0f2c5ed408f811e0c7472f808f00061c7c0f484df02f617cc0f184fe82f7023c0018d130e3e07a4009802504ae041411384ef063a061c0f1851d17e23294142817b0492081c5b48beb178a2f545c58bcd047619720c3c00304ae04140c3425780062a0406f842a846303e4749408f81be023c118861d030e1b62118c61d0855023e0018a8101be10ac18e85c5000617f4299871f00a608c410681dd06de0d9c2af819f06c61394012868d0762023a118c0df0a66000c38f805309ca00945fc86d907861a34286851304260a2c6fa823084a32aac54484191551037e293839b063a186c00180df15022aec2e2859519ae1b6206fc19b01f2037a118c5510abd08b6128838881b3036444a841710bd07be10b81a682f708b411880930142029427340ff8abe0d6a069c0d30c95036620a841b10cd034e6da82568007000c18e80d305b2171461485bb007216dc19780d881a7083c001408f866e1a742a785510be605ec1b7400380060c742e2838f04ca023c001831d05ba034c73182d703de0e5c5f8853281a7078c1cd86d70006023c13282dd03c2077406982ff0785034e34683bb077a335428a8023014a15242a880ff01a638fa17fc2dd16ea0f4c0c142dd84ca023c001831d09c60b740f78bf905b2084c36c86e50a26143c009803f07860bfc3d3855107fe12ac21542ff8aae35da16ec51d07361b6416e81dd03ae0784047800304ca0f0c34684e30b8a143428886d30aa203641af8e3e85bb023c18e851d0a4202ec215827b073610bc20081830db109960478003063a0a64145820d05ae07bc6148bf905b22fc42db85bb1bea1b94009826505ba3ab429942dd8e3e0a6436c83c3040e375c16e42658d1a380c2a841fb8c3a0992090c39b19ad023e18e832d1cc630a4159812111da0cb4731871f18521de41598bf900060c740478213072e0bfc0d2819703f607fc29941fb83f6029c1f08572872f185c2908284811f000c476832d185216ec15a82b317f20a2c6fa83950736398c1cb86d90a66023c21583c30d1a14342a84397865a3ab21cacbf10efa19d21c7c61b194d)) (q (ReplayFast.packedGroup 6 0x32bc02f83e50105017e00184ab0ada154c306873f0b3a1d7c07a84b90dea326402f4079831e0ffc0614053801a000c00385530ada2fe402980110042009427580c70a921e9c1148e6700c316741f184bb05122ba40534053948a2fe42ce85530c1a15b4001802f05aa03ec07a80c70706009c34e8df50a92167c1f286f506a6207a017c5b70b761c4a006c02f00c20abc2e2800d0bc607f46dd807909c616fc02982bd08d215e428b405380f207f42e282af0bce29e427181fd0bc615e46c1852307020edc2588226803b09a4238847d154100360438061001a0c5c340400d803a01842ef8087005e0abc2f385c501360044006800f0026014c27685bf024e1184228409b803a021c0178061055e000c0948c1f038a026c2f3802f024e12bc5624129803a01842ef8087005e0abc2f380030b8a049c0f982d5038a151c257809b8bce11e4441887f1096399404d8884803b01842ef812918320abc04380030b8a05bc0c9801d003e13b42df84510b0212bc0d882091a8d064e03082af02de30640c285e70a8e12c4210853282530abc07a812905a906162ef834b03f20bc20b7c061183203ca043c061010e2fe42ef8345040a357a040c1d7089e02043af4087805e018415785e70b8a021c093816f0e3606143c28052830b179c017812708c105be2f3802f010e05bc0e2887f1b8213420b7c087005e018415785e70006325460f812708c2177c2f38d6f1096399444284d10966172400c82f3065238a2093c4ab0371021e030802f10f6179c043812703ae05bc07a82af0b8a1e142ef80270706349410282f10d3a181c2a8416f8bbe0abc2e286910bf604a43c280f6824f21ec15785c5192a307407a85fb024e1f042c087a70c0e031a093c5df0f0a0e0c07b85bf004a305a089c2f5022334d410940f78706009c69285490a9e15f4115408790f630642ef82af0006171425584b7044e021c07b81d70742113c07a810d190a31aa07bc06310f60abc00185c5192a307407a85fb07062c4401281f70426049c04a80c9077e2bba04dc2170ce500be03082af0b8a044c60c8cb5064a307c07b85e303fa36ec03c82f1030a2a74271802f022205bc687809b08b503de07b8061055e044c60f81c5032506fe2f48e4f0dd2109c6588b39092a2c220c9c1890d7e289a0c4cde3092a2b2207bc061055e044c60f8cb501ee306425b820515b1048626985068227018400185df01e623ac30785ef103e05cc18188f081e712ac47540618bce000c2e2800701e62d441588bf9038a06240298caf0e36064c0898003000e171407982b116a206240298bf9032632bc03084ab037e289a089c87f09a2243463040f380c2000c0c480f3064a32bc5228121064a044a0c4cacd00c104c62ed857909c602740c484af0966145c1a785230d1a09ac37f40618006001c07f88eb00c204c42f38ac512de2ad46e081c5148a06e625b8d6e80c3000c2ed857909c62d3c0c480530a2e00941bf80610d3a1bf2098c003000e03fc4758145000e14d4562878f13ae25bc55a84810bde370437486e7029a0714344868302622914100418989c615e42ed87a70a960624703416b9cba18220a5c5dd096e063a079c0f30bce12bc425880502f6209c23c85cd065638a2079c14b01e605ac50a84970956288a0b5c495094212ac50b40f3851e001c29a80f310ce128443b40f3828a17bc37486e70d121a0c07980cd0b9a0cac0988e291c3503ce3448145092a03cc098c5cd197e0aa45a9832b06020b846738e2901a305ac068813106da06e20a5c8cf0e9a22cc2f786e90d12052c10588c5094a2852105c4a30942230a0a5c5cd197e0cac1808e2902962daa100c82f03f712740f3c4a1144906fe5e980171a3221745ff86ef0c5e378c5f981bf092e21620dfc94f155e0fcc5fe41998736023207fcb5111d603fc029419389d2176c2bc8381040a360a0c3cb0b09422b720bfc9e716a628aa0bdc885113d057e30986c30a91055e2ab8280825b0b8c48a41279c120a7a05bc0b7141104860f081dd056a0b3425480550c7a31640488684822703e4522819d0d9103fe562813b089a0f9424840518a3e014206ac5bd01a901460ee8ea500a103160f18bf0810713a4041405f885a0bdc02f812c818716cc04140c197ee0942047cbf10aaa1df4509403b8142024401d408d8186060a041c553049e1522032c3531796208201dc29f1d35000e18e871f000609ec01d8c8d09621e6201dcacd000700ec041808d0006018c308831d0a5601940ee838c80cb184418e85c500ca0a2c71d403b800614bc18e86110076077404681e30719023638f8611063a030447682631d520e8c04785b7195630a406280250119031630880c4811f13a40128b15011e15ec1f08d30811f2a345078b150d3a023a060c03b03ba075c38f831d018223ac02980ff18de14da07fc6111c9a0314046c6030d3a02343cc40c5841a0d9a060c03b03ba075c38f8611063a2a34507869d11d6014c7268b15011f15ec046c3e100c1021e3cf87bd0fba11b43e340838a5e000a040c3e51a01019618e8c1d0006148c0bd406189d2154202dc49513f5011659f8b0e8077000c29785c5063a0b6461485b705661c7c022800300c214ac2de8bf900ca18445078341162a0dbc093815f192e016c34e803b0abd01961088045800614bc0018c290b6e) (q (ReplayFast.packedGroup 6 0x170c0a98282805f0a0c0178a81000d03de672894281eb261c2508992805f0a0c2e1855517e212ac0bc831b00120a9c1ec8e71005e04da079c09f04ee18da073c31b02f1036e1938af3177e2e5c09c813500fe020c111808681ab088412640cb810a0412063c56d05c903160d48063095e12cc37040c3846e251204dc197034a026a056c2590c6d02964a6894f1276255421d8464801315545f884dd1bb630b4052857d001208ac1ca40a585ca323c11580a51a5902860c484d3144d026e1538082811b138c38b40898ab6181c38140878aae02042fe40838afa15ec05340818bfe014a03cc49d1cd5019619280f9033627ac1b7824702d100ce2ad803280bf154c2b6861e80a317341548630809739940bd84d108f207bc441402d8af2391404e82210059010e2238d94801b006420e40038cb2000c006841c807f14b420e400d8956003201dc4b309620a240538429019500e665c83790ce9003632c800c805b12cc1a7401989562b3a008c54102d500360018ace8013004c008857d0af608ac1f3854e800b152c2a684e907cd000e00680030afe001c2ab800511ee138c2ed85790a4600241038d830e2e12dc6054009801a0774001857f000e155c002851d0292147c29186d906460b444ad857911ee138c2ed82551d3e010c01f877906fe145c10483c2800b00342bf832300120144002800d0afe000c0038557064600242f381dd05a205244ad80fd148a00640848532800b00342bf85c50006001c2ab8323001205e42f381dd148a35bc16885bb029225cc00f8019046a0b0c29983c1000a336c103821116d22f345e28beb19b200b431c804a800b00342bf85c50006001c2ab8323001205e42f381dd148a35bc00c853305a216ec0a48973003e2fe412a815700fa06341108431014e084c25d83db07ae03541f58004803f0f842bd8548801323ac00680030afe001c2ab8008803300340ee80030afe001c2958557018a149c0a483230072011c5fc82d10b7a0acc15a81ff072a1df410a8c8f0ac215ec00f8a39007609d41468107097e179c48680190966089a00cc5e90dde18bc2c5801880770c8c0ee86630e91007e001800d0afe001c062832303ba00e416882b3008e0ad43be8c8f0af616f42ab81490a5617142da81db051a05e400f403992b6003200fccf3158900660928cb302fd0036006851d007200340f1801f192a397c2fa85fb055e2fe42ef81850076149c27f8b85069a05741c3801910f603d43c2853a803300e400681e3003e2fe401d8e5f192a177c2fa82af030a149c5c2834d02ba0e1c2958c4d183e042c35d85e7003202ec17a820716fe05ca01dc01f055e00342e285df06fa078c64a80470a560e7201cc00d003e078c64a80c5008e14ac1578c1f17f200e407a8ddb00be0e5201cc2af03c63254062852b183e390a00fc00d03c62fe40068003000e13740f1852b0aaa03142e28039003e177401d804709ba0a9c6ed8c2d01b6023a01dc5dd0b8a0b542de84b7142612f4696403989ba155415385c503d2307c1bc837b0b6e284a00fc00d03c6000c003852b018a376c616801f05aa011c1ca877d045600be2be8c8e803f000c003800d03c614ac0628ddb03fe30b4044852709ba15542e285bd0b6e284c0478379008e00f401d8213027a046c7048c0d0246399c1a784ab10fa2f2c0a387e6801b003428f801e804712cc2ba401f879e007c0178023055e171410280651832003429786d90bce00e42098226807300bc00f80f3007101962ef8ad918620af201cc1c511d600e4030c5cb0b92140c24a8ae6807306fc3fd401f80460abc60f810b0b8a008c1578c95183a307c017800d0006177c2f3852f07361b64595801f03e602ec01c8182803f177c2978b2b0db20e6c00f82f50226047c2cd83c2803f177c2978b2b0db20e6c2bb85f503ee082403084b309561ebc00f84ed1afd01861e18593187a34ac176812a80bf1e9c34e8df502220bba029c0c700e60e0c5d38026805f00342a98023055e171454b85df0aee15b4306859d096a0d3401781d703c21cfc07b874f015a23aa017c00d00462a5c1578c95183e00bc2ef84b5069a18342b6859d0aee154c2f38cf505c608ac37b8407014e0a24174852f0b3e35ac429812d011a1b62017cc950bbe12d42ce856d0aee2a5c2a982af0b8a21ec07a80c701ee1e9c72e81c1004a29e40308450804700342f38003000e15b43068553005e014c39f80231b9e03fc257852f084602ec36c83bd0331008e0068003000e00bc02985e700f2075c2a980030b8a052c0c7805f0b66008c04183e10886045c3d38cd3048a021c34e852f0126028432680bb035a019203cc60d0b8a01e41678ca680f312ac25b87150ada154c306873f03c21674169832501020464073848f0dee07042978cca80a700bc0068003000e17145fc871505aa307c003814b05c633d400385e700a6017e2a9860d0ada01e40c7859f0b6637d4221405385c616742a9860d0ada12ac6b784bb09723044144859f0a5e066436c402f805e003400180070b8a177425b84af01fe063a017c5e7001a00bc029805f148a23f202fc4ab0a5e089a017c00d0006001c2a9860d0ada171439f802f062e302407f402f8ada154c306873f03ae000c2e2802f195e017c0c785b30886334c050820f0dea1b82043ccd30142130202fc1d7005e) (ReplayFast.packedGroup 6 0x29a010c021057207dc54d400f800600dc00782830c220a2c0648a810bce19046b7400f801e0a0c01b8e87150219044ae400f806e1844141800f0516032415681a319de0dac2558b2f1355003e141878b0346041425584b1096602141b58b2f001e035a01bc2830c22037c14580c90bde1ba433e868901b200dc02f885f09362162064c3210191017e1458321034629ec1b58b2f065203e4417403780be036406f8611006e0cec5af40378bde1ba4213867d0d12128407d828b05061e3c07e8c63038a2b1424e803715fe34241f8801f0a462b4a01bc3210aae035401b40fd893a289207dc28b05060c840d18a7b06d62cbc194883101f31a1c6ee8e5281bf17bc37480d90506037c54084f31cd9037e06c85ef0dd2128427980df093a254206fc4f30956339206cc3a90f1501e603c81b712a1034e06980d90d09017e02f82830e3e03f42ad82990c363ad41a183410f39017e29785e7050603e402f8e6f0db2214c28f89d70b9a17a437484270f1613cc06f8d0901f503f61908ad080bf0a641498e6f0c360a742a9856d00be14bc6f9885301fa0d045a6818f0b6615a462f40fd88061bca07cc0f9050503ee4ba8af9129103e614c836b06860d040d18b2f19de0224255834301ae0d04677800f026d031e30680c681b7183c06d40e1869607e469582670425036e25980831a5612c462d40c78aa63372046c5df0af207f4291808c817f177c5594055896615b42ce857700a902ce7438936805b0f7401640a986062482052c33f0bbe021c6ab857d03f203e4470408783fa350466780b2810b0a5c143871f014d01562ad870280970afc05440438bf6195201ec1a506c900e606f8bf2806f155c1488ced14fd003e05f808501a6003c0c0401191ee1bfc2fb8010805f15e404e402b8fae12743cb401f87221b6200ec51d001314ac004801d0a4e179c01585ef158a1bbc31786b70dd21b3400f402b8c82089a00fc4b701f500261418009003a2fc401780370bbe170c6ed8c2d003e0f14562832717e20a9c2aa85c318ce021c06d807f151e05dc6ac81b2803f2fc46168ddb0012179c01782830aaa13740af801d0056007c01e8226803f2fc401c8221042a30b4193804b09ba155400185ef134e1ba43448bc319ee31e4074812f151e0154579839d0322007c3aa403d821e35f40708e3880570c9c11a8bf1028a170c25b8087044e01fc01e802a80130a0c00e855517e213740af802f0086012c00484b70bce089c2158beb17d21e3c55a89e9074e0862025c02f176a2b12021c4dd0aaa177c2e1860d0aee031c2b684b50a920d141c28bd71ce50076141801d00860294257860f17ae00bc25985c30bce041c08580fd0095042e255860f033a133c208810b0ac234ac1a5878513e5042e0c48cc11a31041e141860f17ae010c05280370bde1bbc317810709562f4c56581891a321bec0e841078bde1bbc317860f033a12ac2678411159606d40c485631a310296292801d8506183c5eb802f0966010c01b85c30bce149c257801d01fa12ac05d80a4803b12bc259860f095603cc0528a6f140624f400e8279099a0622052c5ef0dd21bbc37386cd0c5e1acc68c8acb17a6062408386fb0149042615b8bd10619041e24a84a1128632cc0c48dd30cd2285a021c2830b8615540bc831b064e14ac02140fd8bbe0adc1a28d2b154e30ec00a40f38bbe0adc1a28d2b154e2e14086826d0625038630383850a9103260cd836e80f7050c17c40378a5600bc2f38037067e01ec070885306d6149c064407b8bce00bc03d8037067e355c61280f30a4e214c1138e0d148d03ce017807b006e12bc6ab833f01e62ea407e40c98192041207ec27d094a09fa01bc07b005e00dc6ab80f384ce0a6428e8b9281b331a406b40d383460c8434540c98192034a040c20704e500de28e807b005e03f419080d90aba093412a808114e60d9401b81590426369c0de4081867a0cd404040d981e601ec29380d90bde1ba437786cd0d6e18bc07dc78f040627a455a83ef03a5036601780fb01e600bc03d80fd01c20c8400185c3020e13fc27085b909be0dd464483e901b22f9c1098c5107560d6c0b440d986420d941398a9f033e07e406c410781e600bc07e80e10642000c2e18c2d188613e4083810918a22fd40cf81688213084c1738d0f1589041e190861106cd03fe66780b305dd03f607988ea81af068c06b8b6c81f70cfc71f40f98b6616ec19f8185170903ce3928acc80f700bc03d82a716f101ee03d88ea81872164238885a80f715542e18b010c3a2fc4061828b063e095403d836e818715542e1852b16aa010e2558008805f010c01789d6810308cc2958ddb09c1010e0408043016e001a021c0f9010200bc06185e705060c9c19c84dd17e2157400185c30a5614746ed8c2d03fe021c160807f151e010c1298cb70612089c5e540c3810202de2ae84088103000c01780810506147400389890b9a17ac37486ef0cfa1b34317878b1b521e3c1018ab5099a069c05b823700f102de26681a707de030a040c0f90b9a03ec01785270bd61bc434c86ef0c5e1ba4344867d17e2155429a82830006170c277852b0a3a376c61680810f161f446d480310f1e02dc0a68ab501e62fea05bc6ef0c5e07ec05b4081863634a409d8a8f010103ee2aa82830b860c8430885fc81f32b14017c02f0aba)))) (q (q (ReplayFast.packedGroup 6 0x116455783ef0a360622032c0070c3a0194513801d002e02446ec408380c6332424b849500f2002c513801d0106030c2e18a39038a172c4c18c4f0bd6274c374867d0d9a318c1628a150b4e0c6c2e9817880c7018c6648085962e11c457a40638016018c22b84950a063332031c4d501c601e400587850106172c23b85eb18021b9c0e286d90006183c2ef8dd91d0e021458189f300c60382042c60f092e10ec49f85a91a7227cc19382a118ca2852041cdcb15c10206581842513ed01e603a864900ea11c443c40758956002a039c1631cfa2f8a02cc32700b101be049834b01b62a9a02fc0e50281014e259808880670c9c019405184f200da024c0e910a1010e11f816d0da900fe004898c80631c0459e4029820e003a013c4b30aee1d3a012c5fd0b620c2a010c5590b86354200dc01b1319007e20780a68017007c0a68ac5001623ac001878b0052275c018878f04f200fc0248027063604ec010841d0b8200942cc83290c16010c2fe402580421074001800b046a0354012402180061e2c01489d700163a1c01040498016007c0a680310f1e09e4001878b0052275c195870d0d2e352c0e2896f0a5614a400e80c0807f002c00f814d00621e3c13c802913ae08d447580ed040618cc0134031807e000c3c5800b1d0e149c4b7402980061e2c00f814d001600c420e852d0f1e09e4014896f01f613cc2b086931c420d52014c0030f1600a4018c01f029a2b1400588eb0bce3a1c029896f0dd21bc400e867d0d3207141658c6301d21a54013401f8016007c2f380030f1600c40838053004e3a1c374896f0cfa2c4c00e403180061e2c00f800f13ae008607f896e803f02ec014896f11d60c8400f8ca90839007e20e8ac511d60c8400f802102760cec082402180160734010867f0d5e32c42908ab48043009c67c800a803f002c0e6823511d603b410186a5004d002e00580790cb21074745800f0041002e4758ac500922ed40138ac5096e002c03c804900a61ba4028867d00061e2c63181c50d0e109c101841d003a25bc68481c9029a1a2415281551ace0b6c02f8ab50062148c00f40318092002c20e800300f2014c374867d0f16318c0e2801d00a2080c34386891ace25bc0e488eb084e342422e84d500621b9c0a2877f155a172c69c80cf06e61b2a02fc427038a00744b78d0908ba00c45f780cf06e6017c3bf8aad086a18841d3866116c61f9202fc4271a12007c1f8852f0f1d014e562841d0bd617bc2e584b700be241c15540518aae2b1447583270cfa1a2402880030f16318c34381c501d201bc052805304a6059c10a8d8e80a7155c193807f00fa056422784bb16de020c07c40518cfa155c56288eb064e000c3c58c630d0e0714074806f02c605a45cb8139026a01fc052808300a501265628481029a002c20e807911d6051400389d70a6a17342f586e90dce1a243418047004e0cac0288bfb06020b840688e96808f04ec3004037806e1324262881a806f34ec26386a6804303f44b7400b80f22b14010800a804f02c40f38a18801714840138d0d000623ac193860b096e080c3c789d70f162ad463382a30ba2158c26b896f0a621b646cc80370936002c5564037956207d455f402791d60c9c2e0860b00b10096294896e804301e41d288ea802711bc6a240018eb600046624009854e000c009802118920022009c013054e006c6ab809901360362009c2a7006d0026153852b0a52006c293851d0012076400182a70042149c28e8012801300244298046802731242aa84dd0b86179400d8107004a004c2248a43004e0bac042808f142610ac1078613045a27a2013c0130b86149c2aa84dd054e04742f28027004a0cfc58f82ef06fe0ddc0248548804f009c3ba897680370cfc00d405781a623f200dc4af0036015c5d485fb007a01cc03a80810a9d006e001802100e6006c03a8097022a0bbc6f2854f040e38fa083c315056e0c442534105861e0c342a18b588203155468840ff81de313a07ec1df003903ee279869a81df071400e40eb896212cc3d580a681c7003c00340bb80061e2a058c49b01d502ae0dd800303d502460e28c4e810f024c048834e809310341028bf080430084024408583be1c8a024c5df067e03fa014c529083900860148020808f03040584021804214ac0fe80210a5202ec5d180470a522de43fc4047840a0022010c085004100a65bc81008043008429885df094e355c19f8b790ac203fc04381ed1ade03bc5d187f30ff2205c2e48c910bd100862ef833f01fe081c2ef8a8d1d160cfc07f87a703f2021c61283bd00421b645bc808506a20d9460a817d0dbe1d540d780ab0786012407e82f301c608f4014804701f6196c16d8239170e2ddc323879081fb2f7c08a40fb973e2e6c5c882fd0f1103e64878052807715dc01d408d89ae1a82008c1fd011a1db42f985f70816004206fc4b10ed103666ab833f09762a0c0414015802a30c408a4099984a0cfc6ab8c1501321302052c2b9014902667138d02802307f42ef808d0eda15e429185570d1a0264008400b82e21a7c00540d58f16073403c40c181822d1c1178aaa81930adc1a28c7a814b07540e1408b8bbe2acc0c74085894e17e4011c61d095e355c19f8c250966301c01180a5014d017e510808a807b0cfc61284b3027e2ea201bc539067e309425f813f007a) (q (ReplayFast.packedGroup 6 0xae2f585ef079e17242e5802b18fe2c72015c02b0bde0f3c4ff85ef079e179c28d82268057000c2f783cf00c617ac2e485cb005626942bc8037068a020a01bc5eb0b960f3c2f780630006172400889a4805700ac6d285ef079e018c008802b8bde0f3c2f585c90b96168c2d0802b058e19fc35784f108ae2b9a015c45915cd00866d48021092a26d2012c3270aae12ac0bc8d7b009216b438c84b1000100260048d190a5e1b62011c9ad12ca3a1c59a40098046009407e8008804336a402e400980460094010802b0db2002c01b8009009a140c3078585050600f42578b03007e011e18c860f0bbe0d1406481091a5612c47064009806e2c8c0e28503006e0a0c01e84af1606011c258800305060c9c54f84b3009203ac06d85df05b62c0c30785030b0a029c1a5863b0002158410d82710496093406e807f0bee0054037877505760dc46c68c81031600241648c45171e2e645d281c900c9002600485eb0dde1adc373883518e6073c5e9818901421ec40908d39019e013a024c093012a1da2023c60f007f001c5a68058807b0c9c2f586ef0c5e183c671859113e6104473c858904ea158431d800704421b0201bcac709422bc2010c03d01fa00dc010403d816e3a2c53d800f111100de745800e804b00941a44023804a2b3c011803d005603dc74386d9007e1584295803714d500fe01f83451a5614ac3078e8714d60144594403f9d0e001c29a852b14d627d400485cd04f23a1c3e482fb189e18b43ea85eb198639e40e38261066203a437486f107f219c434c8b73031602d4321866f043e090403b8151173a242a01bc279006e330a01ec02500561b6401e852b12ce2cdc51a81cd054a00fa01ec02b0db214ac07b8e87144d00de01b87be804700ac01286d90a56008a018cc63189e26da011c0310f9a011c5bc84a7121617e401e8023009100f63e68b79121600f4024c49f1651011e44480c5004100c6018800f13f60a8c4b381cd007f34f42918186806300c439a8e870f9d00c66ab85610bbe2a345bc803f12ce28d40e682a518c634f433f81870d723a14018403f9d0e2294251894e8057000c07a4029801600b400340258a621b62010cb29093a2b1a004c07900121ba42f585c90f2a1474010807900121ba42f585cb00060f3c3e28e870e85008603c80090dd217ac2e585ef00421cc4257873708f61cba010c07900121ba401285eb0b921e5401080c9079e0042012c0090dd201e46c380cd001500260128783004a002424a868900421e1c001873d1ace128c3ac80470e390026014803f00121a2424a81c5000619f40f2873d0f0e359c25180690596012438e4009805219c4004806700d61cbc12085270f6900a63c9867100ce01ac3968d6300061cf2012c4a1001612ac040402180421e5c25087b28043002c0108c750d9e1bac0124021810a1e5401486e90d9a1a24001806d00d600840478088804300842e180850f2a00a437486cd0ce201e4004806700d6025c12081a70e76358418c81790055025e293806d00d61f8c047c4d70a790086042879500521ba43668689000601e40048351000e01b403587df0042069c26b83450fc230cc29f408580521ba4344807900120d4400380030a3a1f7c01083450d9a0a542b08083813a002a014c00b004b01e42f7801b895e018a004c079001217ac03c85c90f2a0024041801b0bde0f3c7428062803701e42e680750ea2125c3a5400981061ba400d800900061a240128029010a1d746b38740810b1a24250873d1ace1d62014c02900f100963d684a10f2500866b487448013000c01286e90d9a19f4004802100f21d1c04787568013002463687470fc600fc0e2806d00d636441624025804a149c3b340698e5619c4033806b029d009600186e90d12359c293898e80371ba4344808300f2006c007808500d202dc3088003046a358418f87df0e8a359c3b1833b044a0092047c0ef1b5101a6366806d00d614f470e82950b4a169c3ca85610d6a1a24034806d00d618442ed860906520cec244830500ea1d82042c079001e1ba4366868900d201ac0428e1d052a1e542b0808f0ea61ce43c086110bb6356c3b1408f80f200740e280030d9a0a542b0806b1c3a1e54344808f0e4e18442ed8d670c120cec395408f8ce2019c0358242810b01e400780850e723584394801d0dd219f40e2808f0e66025c30e84930e6d025e64b8da90e4d023e396849d09561cda042c08f00060212047c079001e1ba4338806700d6090c0e2808f012e19c40358067048607143448d6700f2003c33e8283003a0c843a987630f2630e409d849d01d2058c0d187d2812f01e400e87ca811f01e424b801d0f25021603c800f0dd219c4033806b0e8a053c01fc01d00f1006e03c86e90d9a020c01f8c75010a002c74380030035021604186e9007e1a247458084811326346b38764810b13bc03c806900ce01ac014872b1ace1c9c4cf8e6319d202ac5c08bb71a46056c36d403f80061ba40428089007e1ba404281070d12359c0048764811301e403581a70a3a1e52042c68900061d146b381070ec5020e3b584a10edd020624b87a080f319643dd84a10f35007e0be801e80cb09740ba82df066607c2031c00b0956002c03c80630106140c5818081010a17ac37486ef0cfa1b343178065160630644fb8a27003a34646ec81c50596) (ReplayFast.packedGroup 5 0x3c00384af0ada12d42a9800509660c2400081a1010e0ba418d8164804f12ac01787850aee12cc21384b10a4e2b342558003032a029c01380351bb2374c6ea803719d500d605f80c7011602f42fc8d1a805f149c255801f8006376451384f31c49006600680290606253a006c003001612ac0068dd8802f2d4c04f80ad05c100360068019001612ac017801f0016183c2d5801700b20a0a00bc035001a006400584ab0bbe005c01bc9a9144d00d6006800b0956177c01a801d038a005e6cb8016806b00340058019095600be23e8036801b1754006401f8baa17742ed85df00160064255800713a2007c01a8187005e171c01c86d919a20e4c35e82a300b500e600584ab00320f0401bc495001100d600384ab000626ba003c00f000d007e005852709561754022800b0956175400c8003135e002c25585d50032177c02d800b095617542ee8019003e125458c401f801617542ed81870956006400f8563198d007e15185d50bb6061c00584ab0bba27442e3801f00122cf41d3808c803f125400cc00b0baa006400580350956177c2d5800f000e155400f80e711f9007e01a801d038a177c00780070006007c0058527005212ac2e380218bd61ba437786710cfa18bc01b8c63004100de48f8043131d007e01a80fd0baa002c307803517ae007a01ac00b09561754567800b095637842ef800f0b8e00d42f686e9000e002c30784ab0bb616ac0018283007e016436c803709e6376201bc03912a900d62ef800f000e002c30785dd0b56000c01b828300b200fc49e8e87006900fe005860f0bbe003c00382830b56016400184ab0b8e0f0400485eb0dd219f424b8dd91c82005a01bc00b0956289a017c4d309ae2d2a00fc4ab04bd003e00780fd001601d400f802f012a028c02b402f803e1c7c007800b003a01d401783430f1a23f419080d70082032a017c00b00ea323447e401f805e184419d8b570c1200dc01f80ed068e2a940cf801e807f003c0178611067618242e1831500ea017c08080b8806f00bc308833b007a2d5c18a80750dc612cc1cf80a703562a92017c283005e003c00e800b0b8601d419081790dc601042598d1b049218141b5402f801601d40d188fc801f00bc007803712dd00f62078608806f2a04141402f85060cfc646800a8057002c2558de6805300ac520802914b626f42e885eb0dd2109c5248af914b2000c00e809112f100a6014851d14b100a600189790a42298401480b2805714ac2988a6114b226f42e685eb0dce002c00184ab095e25e41c582a31d0e16a449b84d30052296a008c5ef079e018c0158037005e0d140084037879e17ac01584ab00c1))) (q (ReplayFast.packedGroup 4 0x14ca002cacd0956003c0068005003e140c01085eb0dd219f400b8019003a004c01b8da8803b183c25580030055006600784ab003e001428180210bd6183c00c40178c1e12ac4e083031255004e255800908fa001c00e800f0a0617ac374867d006213bc37886990dce1a0c34485350faa03c40098933002e24e2009c01d0dce1acc25580090c1e0c0c257813114c6004c5364021959a0004002801f001e000c25580090a06001c29a898f13f2008c57b8a7112ca313c14d84ef003a11f40e586e90dce1bc451986890d061a6400b401f895e009c0178495003e001400780290006001c00084ab01de0082017c0050b96173424a89da804f00140038acd003a125400fc003004e172c25585eb003e1ba2013c94d13223a1c572401d8b8615540734005801a2b34002831b0c1e0adc6328071068a00f40ca86090ac20044377862f003a35742c4401d800212ac68c4005804e001400886e90cfa000430784ab001e003400e8bd31a3207141818c6302c1009e00880010c1e12ac007800d0006263c0138495005702a44bd4027801a000c099802a800b004437480030956007c6ec8dd5006e2c8a000cacd001a000400886e9004e15dc259800d0962149c2558003064e00cc0578055032a029c3b4805300822e5c03e804b0076040a000c4b10956) (q (ReplayFast.packedGroup 3 0x263c5438a2a802b0014566860f0002000c1938019000e003c00984af002e12cc5eb800d002a12c40028003159a0c9c00c84ab000e12cc000801f0092183c053863b069609c417740138966183c2558a4b0962267400f8768801f2b3400280070002179c00e86d8800f003c5668001000a000c19380190c1e001c0168bd70bce14cc00384af002615f44f940138c1e01642d68c7d09660092004c4ab00122b3400280010bce0074009401f895e011a00ec003064e00641e084b30c1e2f5c25585331496369406f401999c62a7a00bc0c9096612ac02480da802712ac00483c1001e2b34307800517ae00042f38007005a) (ReplayFast.packedGroup 2 0xb0cb212ac567800b00062b3400283270032001c00b801b169a2b34000800500060c9c00c8007001e004c00886ef0c5e005c00d84b30012183c255800d002a0674602859101e6346c31d834b04e2104403f856100f6162403984951a2a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19981 : (runProg 6 (evenMask 217) (s19981,get4 s19981 0) p19981).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h64 h84 h92 h102 h106 h108 h111 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s19981 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4773 u12 12) u102 102),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z997 84),Z5491,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u71 Z2010 71),(R u127 Z3246 127)⟩,⟨⟨Z294,(R Z4871 u12 12),Z294,Z294⟩,⟨(R Z1207 u20 20),(R Z5655 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2295,Z3570⟩,⟨⟨(R Z489 u106 106),(R Z5019 u106 106),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5771 u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2613,(R Z3990 u12 12)⟩,⟨⟨(R u71 Z745 71),Z5360,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R (R Z6972 u28 28) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u127 Z2869 127),(R (R Z4514 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4800 u12 12),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1053,(R Z5542 u106 106),Z1053,Z1053⟩,Z2061,Z3319⟩,⟨⟨(R u71 Z330 71),(R Z4926 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1235,Z5677,Z1235,Z1235⟩,(R u62 (R u46 Z2365 46) 62),Z3644⟩,⟨⟨Z583,Z5200,Z583,Z583⟩,⟨(R u126 Z1542 126),Z5799,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u116 (R u84 Z2701 84) 116),(R Z4082 u106 106)⟩,⟨⟨Z799,Z5383,Z799,Z799⟩,⟨(R Z1762 u106 106),(R (R Z7132 u28 28) u92 92),(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R u57 Z2939 57),(R Z4559 u106 106)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4828 u12 12) u106 106),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5588 u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,(R u57 Z2100 57),Z3384⟩,⟨⟨(R u71 Z365 71),Z4963,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1282,(R Z5720 u102 102),Z1282,Z1282⟩,(R u111 Z2449 111),Z3778⟩,⟨⟨Z649,(R Z5259 u102 102),Z649,Z649⟩,⟨(R u127 Z1588 127),Z5839,(R u127 Z1588 127),(R u127 Z1588 127)⟩,Z2749,(R Z4275 u106 106)⟩,⟨⟨(R u65 Z856 65),Z5435,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1818,(R Z7508 u108 108),Z1818,Z1818⟩,(R u126 (R u121 Z2992 121) 126),Z4592⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4853 u12 12) u102 102),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1149 7),(R Z5615 u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2198,Z3500⟩,⟨⟨(R u65 Z428 65),Z4995,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R Z5753 u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u121 Z2542 121),Z3833⟩,⟨⟨(R Z700 u110 110),Z5286,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1646,(R Z6835 u108 108),Z1646,Z1646⟩,Z2825,Z4391⟩,⟨⟨(R u84 Z904 84),(R Z5467 u106 106),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1909,(R (R (R Z7737 u28 28) u92 92) u108 108),Z1909,Z1909⟩,(R u121 Z3058 121),Z4683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4777 u12 12),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5510 u102 102),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u71 Z2019 71),(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z298 u102 102),(R Z4877 u12 12),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u84 Z1215 84),(R Z5661 u102 102),(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R (R Z2321 u47 47) u61 61),Z3591⟩,⟨⟨(R Z514 u12 12),Z5029,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1487,(R Z5779 u106 106),Z1487,Z1487⟩,(R Z2637 u52 52),(R (R Z4010 u12 12) u106 106)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R Z5366 u102 102),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1706,(R (R Z6996 u28 28) u92 92),Z1706,Z1706⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4524 u102 102)⟩⟩,⟨⟨⟨Z35,(R Z4808 u12 12),Z35,Z35⟩,⟨Z1062,(R Z5547 u106 106),Z1062,Z1062⟩,Z2076,Z3326⟩,⟨⟨(R u7 Z335 7),Z4933,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z5691,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u111 Z2428 111),Z3665⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z5213,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨Z1553,Z5817,Z1553,Z1553⟩,(R u116 (R u84 Z2707 84) 116),Z4195⟩,⟨⟨Z803,Z5392,Z803,Z803⟩,⟨Z1787,(R (R Z7228 u28 28) u92 92),Z1787,Z1787⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4835 u12 12),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R (R Z5598 u102 102) u106 106),Z1118,Z1118⟩,(R u121 Z2123 121),Z3425⟩,⟨⟨(R u71 Z370 71),Z4972,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5727 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u46 Z2469 46),Z3786⟩,⟨⟨Z654,(R Z5264 u102 102),Z654,Z654⟩,⟨(R u127 Z1595 127),Z5857,(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R Z2766 u125 125),Z4306⟩,⟨⟨Z873,(R Z5444 u106 106),Z873,Z873⟩,⟨Z1823,(R Z7557 u108 108),Z1823,Z1823⟩,(R u57 Z3020 57),Z4625⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4857 u12 12) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),Z5622,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2230,Z3519⟩,⟨⟨Z440,(R Z5004 u102 102),Z440,Z440⟩,⟨Z1379,(R Z5757 u106 106),Z1379,Z1379⟩,(R u121 Z2550 121),Z3859⟩,⟨⟨(R Z704 u110 110),Z5292,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R Z1655 u92 92),(R (R (R Z6844 u28 28) u92 92) u108 108),(R Z1655 u92 92),(R Z1655 u92 92)⟩,Z2832,(R Z4426 u102 102)⟩,⟨⟨Z910,(R Z5471 u106 106),Z910,Z910⟩,⟨(R Z1920 u102 102),(R (R (R Z7750 u28 28) u92 92) u108 108),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z4739 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4789 u12 12) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5525,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z2030,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u71 Z320 71),(R Z4884 u12 12),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,(R Z5666 u106 106),Z1222,Z1222⟩,(R (R Z2346 u110 110) u125 125),Z3614⟩,⟨⟨Z535,Z5036,Z535,Z535⟩,⟨(R Z1498 u125 125),Z5789,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u116 Z2647 116),(R Z4026 u12 12)⟩,⟨⟨Z785,(R Z5373 u106 106),Z785,Z785⟩,⟨Z1724,(R (R Z7058 u28 28) u92 92),Z1724,Z1724⟩,Z2908,(R Z4528 u102 102)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4816 u12 12) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1074,Z5560,Z1074,Z1074⟩,(R Z2080 u102 102),Z3339⟩,⟨⟨(R u7 Z340 7),Z4945,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1268 121),(R (R Z5710 u102 102) u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u127 (R u111 Z2435 111) 127),Z3708⟩,⟨⟨Z621,(R Z5225 u106 106),Z621,Z621⟩,⟨Z1559,Z5821,Z1559,Z1559⟩,(R u116 (R u84 Z2712 84) 116),Z4219⟩,⟨⟨Z808,Z5401,Z808,Z808⟩,⟨Z1803,(R Z7283 u108 108),Z1803,Z1803⟩,(R u121 Z2953 121),(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4840 u12 12),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1126,(R Z5604 u102 102),Z1126,Z1126⟩,(R Z2131 u106 106),Z3446⟩,⟨⟨(R u1 Z398 1),(R Z4981 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1336 u92 92),(R Z5732 u102 102),(R Z1336 u92 92),(R Z1336 u92 92)⟩,Z2507,Z3806⟩,⟨⟨Z663,(R Z5270 u106 106),Z663,Z663⟩,⟨Z1606,Z6719,Z1606,Z1606⟩,(R Z2771 u125 125),Z4339⟩,⟨⟨(R Z885 u20 20),Z5452,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1831,(R (R Z7633 u28 28) u92 92),Z1831,Z1831⟩,(R u57 Z3033 57),Z4650⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4862 u12 12) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),Z5629,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2245,Z3528⟩,⟨⟨Z460,(R Z5009 u102 102),Z460,Z460⟩,⟨(R Z1389 u92 92),(R Z5762 u106 106),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3864⟩,⟨⟨(R u7 Z716 7),Z5299,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,(R Z6874 u108 108),Z1659,Z1659⟩,Z2855,Z4433⟩,⟨⟨(R Z938 u20 20),Z5478,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u46 Z1929 46),(R Z7808 u108 108),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R (R Z3120 u92 92) u108 108),(R Z4745 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4794 u12 12),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1038,(R Z5535 u102 102),Z1038,Z1038⟩,Z2044,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z325 71),(R Z4889 u12 12),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1226 84),Z5672,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u62 (R u46 Z2358 46) 62),Z3619⟩,⟨⟨Z544,Z5044,Z544,Z544⟩,⟨(R u126 Z1535 126),Z5794,(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u116 Z2693 116),Z4062⟩,⟨⟨Z794,(R Z5377 u106 106),Z794,Z794⟩,⟨Z1734,(R Z7103 u108 108),Z1734,Z1734⟩,(R u116 Z2921 116),(R Z4542 u102 102)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4820 u12 12),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,Z5569,Z1079,Z1079⟩,(R u57 Z2089 57),Z3357⟩,⟨⟨(R u71 Z361 71),Z4958,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R (R Z5714 u102 102) u106 106),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u127 (R u111 Z2441 111) 127),Z3746⟩,⟨⟨Z632,Z5239,Z632,Z632⟩,⟨Z1582,Z5828,Z1582,Z1582⟩,(R (R Z2741 u54 54) u61 61),Z4231⟩,⟨⟨(R u1 Z823 1),Z5431,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1814,(R (R (R Z7358 u28 28) u92 92) u108 108),Z1814,Z1814⟩,(R u121 Z2961 121),(R Z4582 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4849 u12 12) u102 102) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5611 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u46 Z2149 46),Z3491⟩,⟨⟨(R u65 Z421 65),Z4987,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1340 u92 92),(R Z5736 u102 102),(R Z1340 u92 92),(R Z1340 u92 92)⟩,(R u57 Z2524 57),Z3828⟩,⟨⟨Z680,(R Z5274 u106 106),Z680,Z680⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6795,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u126 Z2809 126),(R Z4379 u102 102)⟩,⟨⟨(R u84 Z894 84),(R Z5458 u102 102),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u116 Z1856 116),(R (R (R Z7693 u28 28) u92 92) u108 108),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u121 Z3048 121),Z4664⟩⟩,⟨⟨⟨Z268,(R (R Z4866 u12 12) u106 106),Z268,Z268⟩,⟨Z1197,Z5636,Z1197,Z1197⟩,Z2253,Z3550⟩,⟨⟨Z478,(R Z5014 u106 106),Z478,Z478⟩,⟨Z1393,(R Z5766 u106 106),Z1393,Z1393⟩,(R u116 Z2589 116),Z3881⟩,⟨⟨(R u71 Z736 71),(R Z5342 u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R (R Z6922 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u127 Z2862 127),(R Z4474 u106 106)⟩,⟨⟨(R u84 Z948 84),Z5485,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u7 Z1987 7),(R u126 Z3206 126),(R Z4749 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4774 u12 12) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z999 84),Z5492,(R u84 Z999 84),(R u84 Z999 84)⟩,(R u111 (R u71 Z2012 71) 111),(R u127 Z3255 127)⟩,⟨⟨(R Z295 u102 102),(R Z4872 u12 12),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u84 Z1209 84),(R Z5656 u102 102),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u46 Z2300 46),Z3572⟩,⟨⟨(R Z490 u106 106),Z5021,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5772 u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2632,(R Z3994 u12 12)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5363 u102 102) u106 106),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨(R u65 Z1701 65),(R Z6978 u108 108),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2874,(R (R Z4515 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4802 u12 12) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1056,(R Z5543 u106 106),Z1056,Z1056⟩,Z2064,Z3321⟩,⟨⟨(R u71 Z331 71),(R Z4927 u106 106),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1239 57),Z5678,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u62 (R u46 Z2367 46) 62),Z3645⟩,⟨⟨(R Z593 u92 92),Z5203,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u126 Z1544 126),Z5800,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u116 (R u84 Z2702 84) 116),(R Z4084 u106 106)⟩,⟨⟨Z800,Z5384,Z800,Z800⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z7133 u28 28) u92 92) u108 108),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,(R u57 Z2941 57),(R Z4560 u106 106)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4829 u12 12),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5589,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u57 Z2102 57),Z3388⟩,⟨⟨(R u71 Z367 71),(R Z4968 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1288,(R Z5722 u102 102),Z1288,Z1288⟩,Z2454,Z3780⟩,⟨⟨Z651,(R Z5260 u102 102),Z651,Z651⟩,⟨(R u127 Z1589 127),Z5847,(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2755,Z4279⟩,⟨⟨Z859,Z5437,Z859,Z859⟩,⟨Z1819,(R Z7518 u108 108),Z1819,Z1819⟩,(R u126 (R u121 Z2996 121) 126),Z4596⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z4854 u12 12) u102 102),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u71 Z1158 71),Z5617,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2204,Z3501⟩,⟨⟨(R u65 Z430 65),Z5000,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R Z5754 u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u121 Z2544 121),Z3835⟩,⟨⟨(R Z701 u110 110),Z5288,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1652,(R (R Z6840 u28 28) u92 92),Z1652,Z1652⟩,Z2826,Z4399⟩,⟨⟨(R u84 Z905 84),(R Z5468 u106 106),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1911,(R (R Z7741 u28 28) u92 92),Z1911,Z1911⟩,(R u121 Z3059 121),Z4711⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4778 u12 12),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1008 84),(R Z5511 u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u111 (R u71 Z2021 71) 111),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u7 Z317 7),(R Z4878 u12 12),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1219 84),(R Z5663 u106 106),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u111 Z2332 111),Z3594⟩,⟨⟨(R Z515 u12 12),Z5030,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1495 u125 125),(R Z5781 u106 106),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u116 Z2642 116),(R (R Z4012 u12 12) u106 106)⟩,⟨⟨Z758,(R Z5368 u102 102),Z758,Z758⟩,⟨Z1712,(R (R (R Z6997 u28 28) u92 92) u108 108),Z1712,Z1712⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4525 u102 102)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4810 u12 12),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1070,(R Z5548 u106 106),Z1070,Z1070⟩,(R Z2077 u102 102),Z3327⟩,⟨⟨(R u7 Z337 7),Z4934,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1250 57),Z5705,(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u127 (R u111 Z2430 111) 127),Z3666⟩,⟨⟨(R (R Z597 u92 92) u108 108),Z5214,(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨Z1554,Z5818,Z1554,Z1554⟩,(R u116 (R u84 Z2708 84) 116),Z4199⟩,⟨⟨Z804,Z5393,Z804,Z804⟩,⟨Z1788,(R (R Z7248 u28 28) u92 92),Z1788,Z1788⟩,(R u121 Z2949 121),(R Z4566 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4836 u12 12),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1123,(R Z5600 u102 102),Z1123,Z1123⟩,(R u121 Z2125 121),Z3428⟩,⟨⟨Z386,Z4973,Z386,Z386⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5728 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u111 Z2488 111),Z3789⟩,⟨⟨(R u46 Z656 46),(R Z5265 u102 102),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u127 Z1597 127),Z5858,(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R Z2767 u125 125),(R Z4327 u102 102)⟩,⟨⟨Z881,Z5447,Z881,Z881⟩,⟨Z1825,(R (R Z7590 u28 28) u92 92),Z1825,Z1825⟩,(R u57 Z3021 57),Z4627⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4859 u12 12) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),Z5626,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R Z2239 u108 108),Z3521⟩,⟨⟨Z446,(R Z5005 u102 102),Z446,Z446⟩,⟨Z1381,(R Z5758 u106 106),Z1381,Z1381⟩,(R u121 Z2551 121),Z3860⟩,⟨⟨(R u7 Z707 7),Z5294,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1656,Z6858,Z1656,Z1656⟩,Z2838,(R Z4427 u102 102)⟩,⟨⟨Z915,Z5473,Z915,Z915⟩,⟨Z1923,(R (R (R Z7759 u28 28) u92 92) u108 108),Z1923,Z1923⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4740 u12 12) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4790 u12 12),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R u84 Z1017 84) u92 92),Z5529,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,Z2036,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z321 71),(R Z4885 u12 12),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1223,(R Z5668 u106 106),Z1223,Z1223⟩,(R u62 (R u46 Z2351 46) 62),Z3615⟩,⟨⟨Z540,Z5039,Z540,Z540⟩,⟨(R Z1499 u125 125),Z5790,(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u116 Z2649 116),(R Z4030 u12 12)⟩,⟨⟨Z787,(R Z5374 u106 106),Z787,Z787⟩,⟨Z1726,(R Z7064 u108 108),Z1726,Z1726⟩,(R u116 Z2910 116),(R Z4531 u102 102)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4817 u12 12),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1075,Z5563,Z1075,Z1075⟩,Z2081,Z3341⟩,⟨⟨(R u7 Z341 7),(R Z4955 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1270 121),(R (R Z5711 u102 102) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u127 (R u111 Z2437 111) 127),Z3716⟩,⟨⟨Z628,Z5227,Z628,Z628⟩,⟨(R Z1579 u63 63),Z5824,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R u116 Z2713 116),Z4223⟩,⟨⟨Z809,Z5409,Z809,Z809⟩,⟨Z1805,(R Z7303 u108 108),Z1805,Z1805⟩,(R u121 Z2955 121),(R Z4575 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4842 u12 12),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1127,(R Z5608 u106 106),Z1127,Z1127⟩,(R u46 Z2141 46),Z3469⟩,⟨⟨(R u1 Z402 1),Z4983,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1337 u92 92),(R Z5733 u102 102),(R Z1337 u92 92),(R Z1337 u92 92)⟩,(R u57 Z2509 57),Z3823⟩,⟨⟨(R u46 Z665 46),(R Z5271 u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1614,Z6720,Z1614,Z1614⟩,(R u126 Z2800 126),Z4347⟩,⟨⟨(R Z887 u20 20),(R (R Z5454 u102 102) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1833,(R Z7639 u108 108),Z1833,Z1833⟩,(R u57 Z3034 57),Z4651⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4863 u12 12) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),Z5632,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2247,Z3534⟩,⟨⟨(R Z462 u12 12),(R Z5010 u102 102),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1390 u92 92),(R Z5763 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3866⟩,⟨⟨(R u7 Z719 7),Z5300,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1668 1),(R Z6880 u108 108),(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R u127 Z2856 127),Z4435⟩,⟨⟨(R Z940 u20 20),Z5481,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u46 Z1935 46),(R Z7814 u108 108),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u126 Z3201 126),(R Z4746 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4795 u12 12),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1044,(R Z5536 u102 102),Z1044,Z1044⟩,Z2047,(R u126 Z3305 126)⟩,⟨⟨(R u71 Z326 71),(R Z4891 u12 12),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1227 84),Z5673,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u62 (R u46 Z2360 46) 62),Z3620⟩,⟨⟨Z545,Z5051,Z545,Z545⟩,⟨(R u126 Z1536 126),Z5796,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u116 Z2695 116),Z4074⟩,⟨⟨Z796,(R Z5378 u106 106),Z796,Z796⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z7108 u28 28) u92 92),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,(R u116 Z2923 116),(R Z4547 u102 102)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4823 u12 12),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,Z5573,Z1082,Z1082⟩,(R u57 Z2095 57),Z3373⟩,⟨⟨(R u71 Z362 71),Z4959,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),(R (R Z5715 u102 102) u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u127 (R u111 Z2443 111) 127),Z3756⟩,⟨⟨Z635,(R Z5248 u106 106),Z635,Z635⟩,⟨(R u127 Z1583 127),Z5832,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R (R Z2743 u54 54) u61 61),Z4239⟩,⟨⟨(R u65 Z843 65),(R Z5432 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1815,(R (R (R Z7449 u28 28) u92 92) u108 108),Z1815,Z1815⟩,(R u121 Z2962 121),(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4850 u12 12) u102 102),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1145 7),(R Z5612 u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2151,Z3493⟩,⟨⟨(R u65 Z422 65),Z4988,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R Z5739 u102 102),Z1341,Z1341⟩,(R u121 Z2535 121),Z3829⟩,⟨⟨Z683,Z5277,Z683,Z683⟩,⟨Z1635,(R Z6802 u108 108),Z1635,Z1635⟩,(R u126 Z2813 126),(R Z4382 u106 106)⟩,⟨⟨Z899,(R Z5464 u106 106),Z899,Z899⟩,⟨(R u116 Z1860 116),(R Z7714 u108 108),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u127 (R u121 Z3055 121) 127),Z4666⟩⟩,⟨⟨⟨Z270,(R Z4868 u12 12),Z270,Z270⟩,⟨Z1202,Z5640,Z1202,Z1202⟩,Z2254,Z3563⟩,⟨⟨Z480,(R Z5015 u106 106),Z480,Z480⟩,⟨Z1447,(R Z5768 u106 106),Z1447,Z1447⟩,(R u116 Z2598 116),(R Z3974 u12 12)⟩,⟨⟨(R u71 Z739 71),Z5344,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),(R Z6928 u108 108),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u127 Z2865 127),(R Z4476 u106 106)⟩,⟨⟨(R u84 Z950 84),Z5486,(R u84 Z950 84),(R u84 Z950 84)⟩,(R u7 Z1990 7),(R u126 Z3208 126),(R Z4768 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4775 u12 12),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z5496,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u71 Z2016 71),(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨(R Z296 u102 102),(R Z4873 u12 12),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1212,(R Z5658 u102 102),Z1212,Z1212⟩,(R u46 Z2302 46),Z3579⟩,⟨⟨(R Z491 u106 106),Z5022,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨(R Z1473 u61 61),(R Z5775 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,(R Z2634 u52 52),(R (R Z4005 u12 12) u102 102)⟩,⟨⟨(R u71 Z748 71),(R Z5364 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R (R Z6982 u28 28) u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2878,(R (R Z4516 u102 102) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4803 u12 12) u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1058,(R Z5544 u106 106),Z1058,Z1058⟩,Z2073,Z3323⟩,⟨⟨(R u71 Z332 71),Z4929,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1242 57),Z5689,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 (R u46 Z2368 46) 62),Z3651⟩,⟨⟨(R Z594 u108 108),Z5210,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u126 Z1545 126),Z5804,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u116 Z2704 116),Z4114⟩,⟨⟨Z801,Z5385,Z801,Z801⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z7141 u108 108),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,(R u57 Z2945 57),(R Z4562 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4832 u12 12),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1103,Z5591,Z1103,Z1103⟩,Z2105,Z3417⟩,⟨⟨(R u71 Z368 71),(R Z4969 u106 106),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5725 u102 102),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u46 Z2465 46),Z3783⟩,⟨⟨Z652,(R Z5261 u102 102),Z652,Z652⟩,⟨(R u127 Z1592 127),Z5848,(R u127 Z1592 127),(R u127 Z1592 127)⟩,Z2758,Z4291⟩,⟨⟨Z864,Z5438,Z864,Z864⟩,⟨Z1820,(R (R (R Z7527 u28 28) u92 92) u108 108),Z1820,Z1820⟩,(R u126 (R u121 Z2998 121) 126),Z4599⟩⟩,⟨⟨⟨Z189,(R (R Z4855 u12 12) u102 102),Z189,Z189⟩,⟨(R u71 Z1163 71),Z5619,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2210 u47 47),Z3505⟩,⟨⟨(R u65 Z431 65),(R (R Z5002 u102 102) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),(R Z5755 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u121 Z2547 121),Z3854⟩,⟨⟨(R Z702 u110 110),Z5289,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1653 u92 92),(R (R Z6841 u28 28) u92 92),(R Z1653 u92 92),(R Z1653 u92 92)⟩,Z2828,Z4407⟩,⟨⟨(R u84 Z906 84),(R Z5469 u106 106),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1914,(R (R (R Z7744 u28 28) u92 92) u108 108),Z1914,Z1914⟩,(R u121 Z3060 121),(R Z4734 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4782 u12 12),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5521 u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u71 Z2022 71),(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u71 Z318 71),(R Z4879 u12 12),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1220 84),(R Z5664 u106 106),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u111 Z2334 111),Z3609⟩,⟨⟨Z522,Z5033,Z522,Z522⟩,⟨(R Z1496 u125 125),(R Z5783 u106 106),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u116 Z2645 116),(R Z4014 u12 12)⟩,⟨⟨(R Z779 u12 12),(R Z5369 u102 102),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1715,(R Z7027 u108 108),Z1715,Z1715⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4526 u102 102)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4811 u12 12),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1072,Z5551,Z1072,Z1072⟩,(R Z2078 u102 102),Z3333⟩,⟨⟨(R u7 Z338 7),(R Z4941 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1251 57),(R (R Z5708 u102 102) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u111 Z2432 111),Z3691⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z5215,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨Z1555,Z5819,Z1555,Z1555⟩,(R u116 (R u84 Z2710 84) 116),(R Z4211 u102 102)⟩,⟨⟨Z805,Z5394,Z805,Z805⟩,⟨Z1793,(R (R (R Z7253 u28 28) u92 92) u108 108),Z1793,Z1793⟩,(R u121 Z2951 121),(R Z4567 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4838 u12 12) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1124,(R Z5601 u102 102),Z1124,Z1124⟩,(R u121 Z2126 121),Z3441⟩,⟨⟨(R u1 Z389 1),Z4976,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1322,(R Z5729 u102 102),Z1322,Z1322⟩,(R u111 Z2489 111),Z3803⟩,⟨⟨Z657,(R Z5268 u106 106),Z657,Z657⟩,⟨(R u127 Z1598 127),(R (R (R Z6554 u28 28) u92 92) u108 108),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R Z2769 u125 125),(R Z4330 u106 106)⟩,⟨⟨Z882,Z5449,Z882,Z882⟩,⟨Z1827,(R (R (R Z7593 u28 28) u92 92) u108 108),Z1827,Z1827⟩,(R u57 Z3022 57),Z4628⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4860 u12 12) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z5627,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2243,Z3522⟩,⟨⟨Z450,(R Z5006 u102 102),Z450,Z450⟩,⟨Z1384,(R Z5759 u106 106),Z1384,Z1384⟩,Z2556,Z3861⟩,⟨⟨(R u7 Z710 7),Z5295,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1657 u92 92),(R Z6859 u108 108),(R Z1657 u92 92),(R Z1657 u92 92)⟩,(R u127 Z2853 127),(R Z4430 u106 106)⟩,⟨⟨Z917,Z5474,Z917,Z917⟩,⟨Z1925,(R (R (R Z7765 u28 28) u92 92) u108 108),Z1925,Z1925⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z4741 u12 12) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4792 u12 12),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,(R (R Z5532 u102 102) u106 106),Z1023,Z1023⟩,Z2041,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z322 71),(R Z4886 u12 12),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1224,(R Z5669 u106 106),Z1224,Z1224⟩,(R u62 (R u46 Z2354 46) 62),Z3616⟩,⟨⟨Z541,Z5040,Z541,Z541⟩,⟨(R u126 Z1530 126),Z5791,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2658,(R Z4038 u12 12)⟩,⟨⟨Z788,(R Z5375 u106 106),Z788,Z788⟩,⟨Z1729,(R Z7078 u108 108),Z1729,Z1729⟩,(R u116 Z2916 116),(R Z4535 u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4818 u12 12),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,Z5564,Z1076,Z1076⟩,(R Z2082 u102 102),Z3351⟩,⟨⟨(R u7 Z343 7),(R Z4956 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1271 121),(R (R Z5712 u102 102) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u111 Z2438 111),Z3735⟩,⟨⟨Z629,Z5231,Z629,Z629⟩,⟨Z1580,Z5825,Z1580,Z1580⟩,Z2719,Z4224⟩,⟨⟨(R u1 Z814 1),(R Z5421 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1808,(R (R Z7310 u28 28) u92 92),Z1808,Z1808⟩,(R u121 Z2956 121),(R Z4579 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4844 u12 12),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1128,(R Z5609 u106 106),Z1128,Z1128⟩,(R u46 Z2143 46),Z3471⟩,⟨⟨(R u65 Z415 65),Z4984,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1338 u92 92),(R Z5734 u102 102),(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R u57 Z2512 57),Z3826⟩,⟨⟨(R u46 Z670 46),(R Z5272 u106 106),(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6754 u28 28) u92 92),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u126 Z2803 126),Z4350⟩,⟨⟨(R u84 Z891 84),(R Z5456 u102 102),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1836,(R (R (R Z7648 u28 28) u92 92) u108 108),Z1836,Z1836⟩,(R u127 (R u121 Z3045 121) 127),Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4864 u12 12) u106 106),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z5633,Z1182,Z1182⟩,Z2248,Z3546⟩,⟨⟨Z469,(R Z5012 u106 106),Z469,Z469⟩,⟨(R Z1391 u92 92),(R Z5764 u106 106),(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R (R Z2585 u54 54) u58 58),Z3868⟩,⟨⟨(R u7 Z722 7),Z5303,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R Z6897 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u127 Z2859 127),(R Z4470 u102 102)⟩,⟨⟨(R Z941 u20 20),Z5482,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1981 7),(R Z7823 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3203 126),(R Z4747 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4796 u12 12),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,(R Z5538 u102 102),Z1046,Z1046⟩,Z2049,(R u126 Z3306 126)⟩,⟨⟨(R u71 Z328 71),(R Z4896 u12 12),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1228,Z5674,Z1228,Z1228⟩,(R u62 (R u46 Z2362 46) 62),Z3632⟩,⟨⟨Z573,Z5196,Z573,Z573⟩,⟨(R u126 Z1539 126),Z5797,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u116 (R u84 Z2696 84) 116),(R Z4079 u102 102)⟩,⟨⟨Z797,(R Z5379 u106 106),Z797,Z797⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z7118 u28 28) u92 92),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,Z2924,(R Z4554 u106 106)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4826 u12 12),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,Z5574,Z1088,Z1088⟩,(R u57 Z2097 57),Z3375⟩,⟨⟨(R u71 Z363 71),Z4960,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R Z5717 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u127 (R u111 Z2444 111) 127),Z3775⟩,⟨⟨Z646,Z5249,Z646,Z646⟩,⟨Z1584,Z5833,Z1584,Z1584⟩,(R (R Z2744 u54 54) u61 61),(R Z4271 u102 102)⟩,⟨⟨(R u65 Z849 65),(R Z5433 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1816,(R Z7479 u108 108),Z1816,Z1816⟩,(R u121 Z2963 121),(R Z4584 u106 106)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4851 u12 12) u102 102),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1146 7),(R Z5613 u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u46 Z2154 46),Z3495⟩,⟨⟨(R u65 Z424 65),(R Z4991 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1355,(R Z5745 u102 102),Z1355,Z1355⟩,(R u121 Z2538 121),Z3830⟩,⟨⟨Z684,Z5278,Z684,Z684⟩,⟨Z1640,(R Z6814 u108 108),Z1640,Z1640⟩,(R u126 Z2816 126),(R Z4383 u106 106)⟩,⟨⟨(R u84 Z901 84),(R Z5465 u106 106),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1866 u108 108),(R Z7723 u108 108),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u127 (R u121 Z3056 121) 127),Z4668⟩⟩,⟨⟨⟨Z287,(R Z4869 u12 12),Z287,Z287⟩,⟨(R Z1203 u20 20),Z5647,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2256,Z3564⟩,⟨⟨Z483,(R Z5017 u106 106),Z483,Z483⟩,⟨Z1461,(R Z5769 u106 106),Z1461,Z1461⟩,(R u116 Z2602 116),(R Z3982 u12 12)⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R Z5353 u106 106),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨(R u65 Z1695 65),(R Z6942 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u127 Z2866 127),Z4486⟩,⟨⟨(R u84 Z952 84),Z5488,(R u84 Z952 84),(R u84 Z952 84)⟩,(R u7 Z1993 7),(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z4770 u12 12)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4776 u12 12),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5503,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u111 (R u71 Z2018 71) 111),(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨(R Z297 u102 102),(R Z4874 u12 12),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u84 Z1213 84),(R Z5660 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u46 Z2304 46),Z3589⟩,⟨⟨(R Z492 u106 106),Z5023,(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1484,(R Z5776 u106 106),Z1484,Z1484⟩,(R Z2635 u52 52),(R (R Z4006 u12 12) u102 102)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R Z5365 u102 102),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨(R u65 Z1704 65),(R Z6988 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2888,(R Z4523 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4804 u12 12),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1060,(R Z5545 u106 106),Z1060,Z1060⟩,Z2074,Z3325⟩,⟨⟨(R u71 Z333 71),Z4931,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1245 57),Z5690,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u46 Z2370 46),Z3663⟩,⟨⟨(R (R Z595 u92 92) u108 108),(R Z5212 u106 106),(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u126 Z1546 126),Z5811,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u116 (R u84 Z2705 84) 116),Z4191⟩,⟨⟨Z802,Z5390,Z802,Z802⟩,⟨Z1773,(R (R Z7205 u28 28) u92 92),Z1773,Z1773⟩,(R u57 Z2946 57),(R Z4563 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4833 u12 12),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1114,Z5596,Z1114,Z1114⟩,(R u121 Z2121 121),Z3422⟩,⟨⟨(R u71 Z369 71),Z4971,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5726 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u46 Z2467 46),Z3784⟩,⟨⟨Z653,(R Z5262 u102 102),Z653,Z653⟩,⟨(R u127 Z1594 127),Z5850,(R u127 Z1594 127),(R u127 Z1594 127)⟩,Z2761,Z4303⟩,⟨⟨Z869,Z5440,Z869,Z869⟩,⟨Z1822,(R Z7548 u108 108),Z1822,Z1822⟩,Z3018,Z4616⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4856 u12 12) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),Z5620,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2213,Z3506⟩,⟨⟨Z436,(R Z5003 u102 102),Z436,Z436⟩,⟨Z1378,(R Z5756 u106 106),Z1378,Z1378⟩,(R u121 Z2548 121),Z3858⟩,⟨⟨(R Z703 u110 110),Z5290,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R Z1654 u92 92),(R (R Z6843 u28 28) u92 92),(R Z1654 u92 92),(R Z1654 u92 92)⟩,Z2829,Z4411⟩,⟨⟨Z908,(R Z5470 u106 106),Z908,Z908⟩,⟨(R Z1919 u102 102),(R (R Z7749 u28 28) u92 92),(R Z1919 u102 102),(R Z1919 u102 102)⟩,Z3071,(R Z4736 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4788 u12 12) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5522 u106 106),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u111 (R u71 Z2023 71) 111),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u71 Z319 71),(R Z4883 u12 12),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1221 84),(R Z5665 u106 106),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u111 Z2336 111),Z3613⟩,⟨⟨Z529,Z5034,Z529,Z529⟩,⟨(R Z1497 u125 125),(R Z5786 u106 106),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u116 Z2646 116),(R Z4018 u12 12)⟩,⟨⟨(R Z780 u12 12),(R Z5370 u102 102),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1720,(R Z7049 u108 108),Z1720,Z1720⟩,(R u116 Z2905 116),(R Z4527 u102 102)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4815 u12 12) u102 102),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1073,Z5559,Z1073,Z1073⟩,(R Z2079 u102 102),Z3335⟩,⟨⟨(R u7 Z339 7),(R Z4942 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1265 121),(R (R Z5709 u102 102) u106 106),(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u127 (R u111 Z2433 111) 127),Z3703⟩,⟨⟨Z599,(R Z5224 u102 102),Z599,Z599⟩,⟨Z1558,Z5820,Z1558,Z1558⟩,(R u116 (R u84 Z2711 84) 116),(R Z4215 u106 106)⟩,⟨⟨Z806,Z5395,Z806,Z806⟩,⟨Z1802,Z7258,Z1802,Z1802⟩,(R u121 Z2952 121),(R Z4570 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4839 u12 12) u106 106),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1125,(R Z5603 u102 102),Z1125,Z1125⟩,(R u121 Z2128 121),Z3443⟩,⟨⟨(R u1 Z396 1),(R Z4980 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1331,(R Z5730 u102 102),Z1331,Z1331⟩,(R (R Z2506 u108 108) u110 110),Z3805⟩,⟨⟨(R u46 Z659 46),(R Z5269 u106 106),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1600,Z6717,Z1600,Z1600⟩,(R Z2770 u125 125),Z4334⟩,⟨⟨Z884,Z5451,Z884,Z884⟩,⟨Z1829,(R Z7608 u108 108),Z1829,Z1829⟩,(R u57 Z3032 57),Z4644⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4861 u12 12) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),Z5628,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2244,Z3524⟩,⟨⟨Z459,(R Z5008 u102 102),Z459,Z459⟩,⟨(R Z1388 u92 92),(R Z5761 u106 106),(R Z1388 u92 92),(R Z1388 u92 92)⟩,Z2560,Z3862⟩,⟨⟨(R u7 Z713 7),Z5296,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u92 92),(R Z6865 u108 108),(R Z1658 u92 92),(R Z1658 u92 92)⟩,Z2854,(R Z4431 u106 106)⟩,⟨⟨Z935,Z5476,Z935,Z935⟩,⟨(R u46 Z1926 46),(R Z7799 u108 108),(R u46 Z1926 46),(R u46 Z1926 46)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4742 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4793 u12 12),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1032,(R Z5534 u102 102),Z1032,Z1032⟩,Z2042,(R u126 Z3303 126)⟩,⟨⟨(R u71 Z324 71),(R Z4887 u12 12),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1225 84),(R Z5670 u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u62 (R u46 Z2356 46) 62),Z3617⟩,⟨⟨Z543,Z5043,Z543,Z543⟩,⟨(R u126 Z1533 126),Z5792,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2665,(R Z4042 u12 12)⟩,⟨⟨Z790,(R Z5376 u106 106),Z790,Z790⟩,⟨Z1732,(R (R Z7085 u28 28) u92 92),Z1732,Z1732⟩,Z2920,(R Z4539 u102 102)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4819 u12 12),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,Z5566,Z1077,Z1077⟩,(R u57 Z2086 57),Z3353⟩,⟨⟨(R u7 Z344 7),Z4957,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),(R (R Z5713 u102 102) u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u127 (R u111 Z2439 111) 127),Z3742⟩,⟨⟨Z631,(R Z5237 u106 106),Z631,Z631⟩,⟨Z1581,Z5826,Z1581,Z1581⟩,(R (R Z2740 u54 54) u61 61),Z4227⟩,⟨⟨(R u1 Z817 1),Z5423,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1813,(R (R Z7333 u28 28) u92 92),Z1813,Z1813⟩,(R u121 Z2957 121),(R Z4580 u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4847 u12 12),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5610 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u46 Z2147 46),Z3488⟩,⟨⟨(R u65 Z418 65),Z4985,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1339,(R Z5735 u102 102),Z1339,Z1339⟩,(R u57 Z2518 57),Z3827⟩,⟨⟨Z679,(R Z5273 u106 106),Z679,Z679⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6794,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 Z2807 126),Z4359⟩,⟨⟨(R u84 Z892 84),(R Z5457 u102 102),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u116 Z1854 116),(R (R Z7692 u28 28) u92 92),(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z3047 121),Z4659⟩⟩,⟨⟨⟨Z247,(R (R Z4865 u12 12) u106 106),Z247,Z247⟩,⟨Z1191,Z5635,Z1191,Z1191⟩,Z2250,Z3547⟩,⟨⟨Z472,(R Z5013 u106 106),Z472,Z472⟩,⟨(R Z1392 u92 92),(R Z5765 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3875⟩,⟨⟨(R u71 Z733 71),Z5319,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),(R (R Z6907 u28 28) u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u127 Z2860 127),(R Z4472 u102 102)⟩,⟨⟨(R u84 Z945 84),Z5484,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u7 Z1984 7),(R u126 Z3204 126),(R Z4748 u12 12)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4797 u12 12),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,(R Z5539 u102 102),Z1049,Z1049⟩,Z2052,Z3317⟩,⟨⟨(R u71 Z329 71),(R Z4901 u12 12),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1232,Z5676,Z1232,Z1232⟩,(R u62 (R u46 Z2364 46) 62),Z3641⟩,⟨⟨Z574,(R Z5198 u106 106),Z574,Z574⟩,⟨(R u126 Z1541 126),Z5798,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u116 (R u84 Z2699 84) 116),(R Z4080 u102 102)⟩,⟨⟨Z798,Z5382,Z798,Z798⟩,⟨(R Z1761 u102 102),(R (R Z7128 u28 28) u92 92),(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2928,(R Z4556 u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4827 u12 12) u102 102),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5581,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R u57 Z2099 57),Z3382⟩,⟨⟨(R u71 Z364 71),Z4961,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),(R Z5718 u102 102),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u127 (R u111 Z2446 111) 127),Z3776⟩,⟨⟨Z647,(R (R Z5258 u102 102) u106 106),Z647,Z647⟩,⟨(R u127 Z1586 127),Z5835,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R Z2745 u61 61),(R Z4274 u106 106)⟩,⟨⟨(R u65 Z854 65),Z5434,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1817,(R (R Z7502 u28 28) u92 92),Z1817,Z1817⟩,(R (R u121 Z2964 121) u125 125),Z4590⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4852 u12 12) u102 102),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u7 Z1148 7),(R Z5614 u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2160 u58 58),Z3498⟩,⟨⟨(R u65 Z427 65),(R Z4992 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1358,(R Z5750 u102 102),Z1358,Z1358⟩,(R u121 Z2541 121),Z3832⟩,⟨⟨Z689,Z5285,Z689,Z689⟩,⟨Z1642,Z6818,Z1642,Z1642⟩,(R Z2821 u102 102),Z4386⟩,⟨⟨(R u84 Z903 84),(R Z5466 u106 106),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1893,(R (R Z7734 u28 28) u92 92),Z1893,Z1893⟩,(R u127 (R u121 Z3057 121) 127),Z4679⟩⟩,⟨⟨⟨Z290,(R Z4870 u12 12),Z290,Z290⟩,⟨(R Z1205 u20 20),(R (R Z5653 u102 102) u106 106),(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2259,Z3568⟩,⟨⟨(R Z488 u106 106),(R Z5018 u106 106),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5770 u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2611,(R Z3986 u12 12)⟩,⟨⟨(R u71 Z742 71),Z5354,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R Z6955 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u127 Z2868 127),(R (R Z4513 u102 102) u106 106)⟩,⟨⟨Z969,Z5490,Z969,Z969⟩,(R u71 Z2007 71),(R u127 (R u111 Z3245 111) 127),(R Z4772 u12 12)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19981 ok19981)
