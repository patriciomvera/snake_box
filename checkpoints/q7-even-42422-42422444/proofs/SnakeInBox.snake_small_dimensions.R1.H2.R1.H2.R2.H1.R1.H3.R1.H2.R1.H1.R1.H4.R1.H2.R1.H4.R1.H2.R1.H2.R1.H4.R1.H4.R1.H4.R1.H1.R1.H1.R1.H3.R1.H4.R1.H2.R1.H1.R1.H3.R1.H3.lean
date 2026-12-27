import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s29281 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 6863008534118911098904) (lf 286725) (lf 286725)) (node (lf 6863008549520194945170) (lf 8855446060660679245876) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12691792317210438467608) (lf 1130496974353940492) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17248821441) (lf 7969876226739257507860) (lf 17248821441) (lf 17248821441))) (node (node (lf 5570207763) (lf 1008900880973791260) (lf 5570207763) (lf 5570207763)) (node (lf 106115691405495) (lf 8486367067296275890234) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789603) (lf 138001863180336) (lf 15369789603) (lf 15369789603)) (node (lf 3522871) (lf 972888576092618788) (lf 3522871) (lf 3522871))) (node (node (lf 14563877015) (lf 1053959967663112220) (lf 14563877015) (lf 14563877015)) (node (lf 56630687883331) (lf 9371999937318829768768) (lf 56630687883331) (lf 56630687883331)) (node (lf 1974509) (lf 909809593067159560) (lf 1974509) (lf 1974509)) (lf 3482023)) (node (node (lf 10773348927599370608674) (lf 139649520484396) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 14027448523) (lf 9150666042126304673878) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 7305577262904345001996) (lf 2007221) (lf 2007221)) (lf 1080963975187660854))) (node (node (node (lf 1597603) (lf 7896071238244798824472) (lf 1597603) (lf 1597603)) (node (lf 11437512780695877238806) (lf 7379562420672666271798) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6107521051) (lf 134700241027094) (lf 6107521051) (lf 6107521051)) (node (lf 3547567) (lf 972859988789985302) (lf 3547567) (lf 3547567))) (node (node (lf 29138736029715) (lf 1116991671687872540) (lf 29138736029715) (lf 29138736029715)) (node (lf 9371810785588751548574) (lf 8265105217603160948794) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 61029808365607) (lf 138001460740158) (lf 61029808365607) (lf 61029808365607)) (node (lf 3195205) (lf 1071961172301299760) (lf 3195205) (lf 3195205))) (node (node (lf 981871590588432522) (lf 1144040757645852700) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1646665) (lf 9150566955237920948296) (lf 1646665) (lf 1646665)) (node (lf 140203907735759) (lf 972865486348091400) (lf 140203907735759) (lf 140203907735759)) (lf 3416479)) (node (node (lf 129204361732267) (lf 9150638997438796218412) (lf 129204361732267) (lf 129204361732267)) (node (lf 15101206729) (lf 9372026978707803340900) (lf 15101206729) (lf 15101206729)) (node (lf 17114783927) (lf 7231844329804901122060) (lf 17114783927) (lf 17114783927)) (lf 1053952273028038728))) (node (node (node (lf 4899151881) (lf 8043744270026546003992) (lf 4899151881) (lf 4899151881)) (node (lf 16711688345) (lf 117659958689846) (lf 16711688345) (lf 16711688345)) (node (lf 1576329145255452758) (lf 137999447015456) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3162395) (lf 936831192174034966) (lf 3162395) (lf 3162395))) (node (node (lf 1252030384833749010) (lf 12482723868) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1153027620231151776) (lf 109964048269376) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712081639) (lf 134704670687320) (lf 16712081639) (lf 16712081639)) (node (lf 3277139) (lf 8781532989073698357310) (lf 3277139) (lf 3277139))) (node (node (lf 12819112095) (lf 7084369473998944649260) (lf 12819112095) (lf 12819112095)) (node (lf 13490512069) (lf 123159932829786) (lf 13490512069) (lf 13490512069)) (node (lf 62129856716849) (lf 111055640854536) (lf 62129856716849) (lf 62129856716849)) (lf 94567328481308)) (node (node (lf 1351106279510458404) (lf 8043618184630142189620) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 52232775721031) (lf 137998775795720) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056379) (lf 7969669061156398088212) (lf 2056379) (lf 2056379)) (lf 1008923973335646294))) (node (node (node (lf 1695903) (lf 9150620972045170425880) (lf 1695903) (lf 1695903)) (node (lf 9224218816401005428890) (lf 9150566945342316298294) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140752589619408) (lf 134703462531108) (lf 140752589619408) (lf 140752589619408)) (node (lf 3162411) (lf 891800691847594016) (lf 3162411) (lf 3162411))) (node (node (lf 18143619768341) (lf 1144019866924613660) (lf 18143619768341) (lf 18143619768341)) (node (lf 8338874188302428700867) (lf 8043744292016778559552) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1630363545429098570) (lf 765693303332175880) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3359079) (lf 8781623070961850581072) (lf 3359079) (lf 3359079))) (node (node (lf 123158188531870) (lf 8486367059599694495788) (lf 123158188531870) (lf 123158188531870)) (node (lf 15772377291) (lf 136354743648356) (lf 15772377291) (lf 15772377291)) (node (lf 2007267) (lf 909835981346619400) (lf 2007267) (lf 2007267)) (lf 963864887317676076)) (node (node (lf 7583703085) (lf 119858847760436) (lf 7583703085) (lf 7583703085)) (node (lf 972895731106496662) (lf 134703462531080) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1720444884563509310) (lf 81367081992212) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 963853888912588824)))) (node (node (node (node (lf 1106053) (lf 8264961083723387158552) (lf 1106053) (lf 1106053)) (node (lf 169328347856916) (lf 9371981916323250487348) (lf 169328347856916) (lf 169328347856916)) (node (lf 136904298930377) (lf 1103489670241091596) (lf 136904298930377) (lf 136904298930377)) (node (lf 3195139) (lf 891794096388620308) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 1116987273641295900) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117047) (lf 8486403096093294919738) (lf 140200686117047) (lf 140200686117047)) (node (lf 15772442819) (lf 134704133701680) (lf 15772442819) (lf 15772442819)) (node (lf 3473723) (lf 1071961172301299750) (lf 3473723) (lf 3473723))) (node (node (lf 972865490711134356) (lf 1053962166686400540) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1468229559387750471) (lf 117661166649416) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 1941677) (lf 720660604922314760) (lf 1941677) (lf 1941677)) (lf 3424627)) (node (node (lf 161631833481250) (lf 9150566939844758159404) (lf 161631833481250) (lf 161631833481250)) (node (lf 16040714443) (lf 9150593986731289870426) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 6272568601973985820684) (lf 8121147479) (lf 8121147479)) (lf 1080966174210916410))) (node (node (node (lf 1409359877) (lf 9371810764144247308312) (lf 1409359877) (lf 1409359877)) (node (lf 1499317) (lf 8265006136212335362102) (lf 1499317) (lf 1499317)) (node (lf 137453651968154) (lf 1103489670912180246) (lf 137453651968154) (lf 137453651968154)) (node (lf 3260681) (lf 882787994900496406) (lf 3260681) (lf 3260681))) (node (node (lf 29139004465157) (lf 900819985864507420) (lf 29139004465157) (lf 29139004465157)) (node (lf 1581121) (lf 8486511182484352008250) (lf 1581121) (lf 1581121)) (node (lf 13208400238163494748198) (lf 1103496271069052996) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3211591) (lf 909835981346619440) (lf 3211591) (lf 3211591))) (node (node (lf 18143888236565) (lf 1117024657037197340) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933703852103) (lf 8855491107652069310536) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411994799) (lf 111055640756232) (lf 131407411994799) (lf 131407411994799)) (lf 3441023)) (node (node (lf 102816082649251) (lf 6863008549512073887796) (lf 102816082649251) (lf 102816082649251)) (node (lf 1728595) (lf 9371999958209550696550) (lf 1728595) (lf 1728595)) (node (lf 9372063017957162926262) (lf 8781370831999322030092) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 14362402902))) (node (node (node (lf 1400971) (lf 9150548914451132366872) (lf 1400971) (lf 1400971)) (node (lf 34638576050203) (lf 126456051843126) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690018385) (lf 1130507970812559392) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293467) (lf 7231844337501482516506) (lf 3293467) (lf 3293467))) (node (node (lf 118207768879251) (lf 1080966172666970140) (lf 118207768879251) (lf 118207768879251)) (node (lf 5570601027) (lf 8855337980866691924032) (lf 5570601027) (lf 5570601027)) (node (lf 1892553) (lf 720652908340805640) (lf 1892553) (lf 1892553)) (node (lf 3178845) (lf 7969930293024530235454) (lf 3178845) (lf 3178845))) (node (node (lf 855771900802187414) (lf 8633895976193365557292) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 14564270277) (lf 131956025983066) (lf 14564270277) (lf 14564270277)) (node (lf 17248952559) (lf 882809985133166600) (lf 17248952559) (lf 17248952559)) (lf 1105948)) (node (node (lf 130303739125901) (lf 8855274923874838855732) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232641470487) (lf 137999446966280) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105589) (lf 7305604288900155785236) (lf 2105589) (lf 2105589)) (lf 1144031962157006934))) (node (node (node (lf 270349) (lf 9371999915328597213208) (lf 270349) (lf 270349)) (node (lf 12685107373) (lf 9150611981338590085174) (lf 12685107373) (lf 12685107373)) (node (lf 1153045214162190496) (lf 16442064934) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3309867) (lf 7453340377673756033056) (lf 3309867) (lf 3309867))) (node (node (lf 48930482233367) (lf 1053952271081603100) (lf 48930482233367) (lf 48930482233367)) (node (lf 1459205866317692932) (lf 8634058116775067467840) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407411962059) (lf 891794094777597960) (lf 131407411962059) (lf 131407411962059)) (lf 3359083)) (node (node (lf 2617548835) (lf 9371810775139363586092) (lf 2617548835) (lf 2617548835)) (node (lf 15906513099) (lf 136354877866086) (lf 15906513099) (lf 15906513099)) (node (lf 2023651) (lf 1071965570347876360) (lf 2023651) (lf 2023651)) (lf 900818890580885556)) (node (node (lf 3691421747) (lf 128654940913716) (lf 3691421747) (lf 3691421747)) (node (lf 1108003719927611542) (lf 134704133701640) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1153061709118619838) (lf 7969759133148945661972) (lf 1153061709118619838) (lf 1153061709118619838)) (lf 1143997876691763224)))) (node (node (node (node (lf 1597573) (lf 9371765728147973521432) (lf 1597573) (lf 1597573)) (node (lf 12685058197) (lf 7896044233139708969014) (lf 12685058197) (lf 12685058197)) (node (lf 1008925627905540248) (lf 1103496267310956556) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3260675) (lf 936830092662407188) (lf 3260675) (lf 3260675))) (node (node (lf 10403111059) (lf 864790088797028380) (lf 10403111059) (lf 10403111059)) (node (lf 105015911309471) (lf 119859250413626) (lf 105015911309471) (lf 105015911309471)) (node (lf 55531981545509) (lf 16845094960) (lf 55531981545509) (lf 55531981545509)) (node (lf 3350935) (lf 972891874627551270) (lf 3350935) (lf 3350935))) (node (node (lf 1270046982634954770) (lf 1053965465221333020) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 127008023060679) (lf 126457259802696) (lf 127008023060679) (lf 127008023060679)) (node (lf 69826572574823) (lf 87963346403336) (lf 69826572574823) (lf 69826572574823)) (lf 3408249)) (node (node (lf 1400875) (lf 8634103141776224976940) (lf 1400875) (lf 1400875)) (node (lf 62128917192777) (lf 8855491117547673960538) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800631) (lf 7010456379322219577356) (lf 8523800631) (lf 8523800631)) (lf 963875882433953856))) (node (node (node (lf 4630683653) (lf 119856968712216) (lf 4630683653) (lf 4630683653)) (node (lf 1499289) (lf 8855301946572114755638) (lf 1499289) (lf 1499289)) (node (lf 794653) (lf 1130491477735243802) (lf 794653) (lf 794653)) (node (lf 3211543) (lf 972859988790083606) (lf 3211543) (lf 3211543))) (node (node (lf 83572884127876) (lf 1008906378532012060) (lf 83572884127876) (lf 83572884127876)) (node (lf 175926223028256) (lf 8855473085556978401338) (lf 175926223028256) (lf 175926223028256)) (node (lf 16040911047) (lf 1103496271203270726) (lf 16040911047) (lf 16040911047)) (node (lf 3457353) (lf 936859778536783920) (lf 3457353) (lf 3457353))) (node (node (lf 1946378261) (lf 6862999537914772619308) (lf 1946378261) (lf 1946378261)) (node (lf 44535120437257) (lf 119861129461846) (lf 44535120437257) (lf 44535120437257)) (node (lf 140203773452463) (lf 111055640772616) (lf 140203773452463) (lf 140203773452463)) (lf 10201653272)) (node (node (lf 8633913991695816810634) (lf 8043600170231632674868) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12470404365078690807826) (lf 9372026982006338224234) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 206716307161176) (lf 972854491231944716) (lf 206716307161176) (lf 206716307161176)) (lf 15301927012))) (node (node (node (lf 94567463469188) (lf 9150566928849641881624) (lf 94567463469188) (lf 94567463469188)) (node (lf 105016045559979) (lf 139650191573046) (lf 105016045559979) (lf 105016045559979)) (node (lf 6510288929) (lf 1103496268653133856) (lf 6510288929) (lf 6510288929)) (node (lf 3260709) (lf 909811792090628122) (lf 3260709) (lf 3260709))) (node (node (lf 118209782145171) (lf 12885426204) (lf 118209782145171) (lf 118209782145171)) (node (lf 13356277955) (lf 119859653066816) (lf 13356277955) (lf 13356277955)) (node (lf 2040037) (lf 909804095508938760) (lf 2040037) (lf 2040037)) (node (lf 3342687) (lf 7969930296323065118788) (lf 3342687) (lf 3342687))) (node (node (lf 53330676293661) (lf 7379535393577343860780) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979607107) (lf 126458870415456) (lf 58829979607107) (lf 58829979607107)) (node (lf 1153054011731837136) (lf 972881979022753800) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 125353386082332)) (node (node (lf 1062952877763674252) (lf 8043645206227906461748) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 103367511405016791359471638) (lf 16844636168) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 2007229) (lf 7010483405318030360596) (lf 2007229) (lf 2007229)) (lf 1117019160485757030))) (node (node (node (lf 401417) (lf 810742494416699420) (lf 401417) (lf 401417)) (node (lf 864795044787683500) (lf 9150639002936354357302) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 6778806339) (lf 138002265882662) (lf 6778806339) (lf 6778806339)) (node (lf 3178801) (lf 7969876233336327274528) (lf 3178801) (lf 3178801))) (node (node (lf 48929945329673) (lf 15033171996) (lf 48929945329673) (lf 48929945329673)) (node (lf 15369543875) (lf 9371954901322555981888) (lf 15369543875) (lf 15369543875)) (node (lf 9224444023324234498218) (lf 81370168852488) (lf 9224444023324234498218) (lf 9224444023324234498218)) (lf 3539307)) (node (node (lf 15235113123) (lf 117659287601196) (lf 15235113123) (lf 15235113123)) (node (lf 14027366541) (lf 139653681234026) (lf 14027366541) (lf 14027366541)) (node (lf 2056403) (lf 972891874627551240) (lf 2056403) (lf 2056403)) (lf 1144013270727770164)) (node (node (lf 12550840499) (lf 8043744285419708792884) (lf 12550840499) (lf 12550840499)) (node (lf 53332287348761) (lf 16845094920) (lf 53332287348761) (lf 53332287348761)) (node (lf 17249067249) (lf 936830091722620948) (lf 17249067249) (lf 17249067249)) (lf 94568200896536)))) (node (node (node (node (lf 1204363) (lf 8043618169236979400728) (lf 1204363) (lf 1204363)) (node (lf 34638307581975) (lf 8633913996089433210934) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087627) (lf 134700106907668) (lf 6376087627) (lf 6376087627)) (node (lf 3326211) (lf 7674566193072293806102) (lf 3326211) (lf 3326211))) (node (node (lf 14161240211) (lf 981883680853491740) (lf 14161240211) (lf 14161240211)) (node (lf 140200551833775) (lf 128655343566906) (lf 140200551833775) (lf 140200551833775)) (node (lf 15369789637) (lf 1130514569895690302) (lf 15369789637) (lf 15369789637)) (node (lf 3473729) (lf 972870984309342250) (lf 3473729) (lf 3473729))) (node (node (lf 120407194820755) (lf 1144039658134208540) (lf 120407194820755) (lf 120407194820755)) (node (lf 8486430125394151096454) (lf 139651399532616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203907735787) (lf 882793492458504200) (lf 140203907735787) (lf 140203907735787)) (lf 3506553)) (node (node (lf 1342130966025822242) (lf 8855473077860397006892) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 15101206735) (lf 8855491120846208843872) (lf 15101206735) (lf 15101206735)) (node (lf 17114800375) (lf 8781343810401557757964) (lf 17114800375) (lf 17114800375)) (lf 981894678989979720))) (node (node (node (lf 13221666949) (lf 128653061865496) (lf 13221666949) (lf 13221666949)) (node (lf 1482905) (lf 8486403093894271664182) (lf 1482905) (lf 1482905)) (node (lf 69825498701911) (lf 1103489671180615706) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326231) (lf 7674737329858134196246) (lf 3326231) (lf 3326231))) (node (node (lf 98966248267908) (lf 1116992771199516700) (lf 98966248267908) (lf 98966248267908)) (node (lf 106115691421857) (lf 9371999934020294885434) (lf 106115691421857) (lf 106115691421857)) (node (lf 1108016365720846534) (lf 1103496271471706186) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3260747) (lf 1071975465952673840) (lf 3260747) (lf 3260747))) (node (node (lf 1946329101) (lf 8486313016404165951532) (lf 1946329101) (lf 1946329101)) (node (lf 12101460469257547055112) (lf 128657222615126) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9372026984762365821102) (lf 909820588183601160) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 1035911486239457304)) (node (node (lf 26941055131685) (lf 7084387492795500675124) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569923) (lf 137998104625160) (lf 14698569923) (lf 14698569923)) (node (lf 2040025) (lf 5903633724897170210836) (lf 2040025) (lf 2040025)) (lf 16107233392))) (node (node (node (lf 1302663) (lf 9371954879332323426328) (lf 1302663) (lf 1302663)) (node (lf 105015911211163) (lf 9371909859828724056118) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345441489) (lf 16844636196) (lf 141302345441489) (lf 141302345441489)) (node (lf 3227943) (lf 972865486348124192) (lf 3227943) (lf 3227943))) (node (node (lf 7896026202252887867526) (lf 1035933474257109020) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 13624729795) (lf 128655746220096) (lf 13624729795) (lf 13624729795)) (node (lf 2040009) (lf 693635708220506120) (lf 2040009) (lf 2040009)) (node (lf 3391845) (lf 972886377472131142) (lf 3391845) (lf 3391845))) (node (node (lf 123708011454623) (lf 8633913990591875072044) (lf 123708011454623) (lf 123708011454623)) (node (lf 14698537163) (lf 139653010145376) (lf 14698537163) (lf 14698537163)) (node (lf 811059) (lf 936856480001851400) (lf 811059) (lf 811059)) (lf 136348502523932)) (node (node (lf 16040452267) (lf 9371810779537410097204) (lf 16040452267) (lf 16040452267)) (node (lf 119311441649815) (lf 16844718088) (lf 119311441649815) (lf 119311441649815)) (node (lf 69826975096895) (lf 7969714097152671875092) (lf 69826975096895) (lf 69826975096895)) (lf 819738698689249304))) (node (node (node (lf 663601) (lf 900814488306286620) (lf 663601) (lf 663601)) (node (lf 69823350956087) (lf 9372062982216054931510) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181459523) (lf 1130507971483648042) (lf 7181459523) (lf 7181459523)) (node (lf 3473717) (lf 8781623044573571514400) (lf 3473717) (lf 3473717))) (node (node (lf 10330573015638421438472) (lf 16107044892) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1026930679425286276) (lf 9150620994035402981440) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726117) (lf 82465922400264) (lf 15906726117) (lf 15906726117)) (lf 3375473)) (node (node (lf 55528894341157) (lf 126455380754476) (lf 55528894341157) (lf 55528894341157)) (node (lf 114362766885004) (lf 8634058128869695373398) (lf 114362766885004) (lf 114362766885004)) (node (lf 1728691) (lf 666609713215078412) (lf 1728691) (lf 1728691)) (lf 963870384875814966)) (node (node (lf 12282388643) (lf 8855419039062914973748) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 1103469879031496716) (lf 66526963769417) (lf 66526963769417)) (node (lf 17249018081) (lf 7674701299961603538964) (lf 17249018081) (lf 17249018081)) (lf 9150359763266782461976))))) (node (node (node (node (node (lf 548883) (lf 7084369463003828371480) (lf 548883) (lf 548883)) (node (lf 1482805) (lf 9150593965840568942644) (lf 1482805) (lf 1482805)) (node (lf 123709622509769) (lf 134699570036748) (lf 123709622509769) (lf 123709622509769)) (node (lf 9482770504547611443392) (lf 8781532965983954173972) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 1812127763) (lf 1035922479140667420) (lf 1812127763) (lf 1812127763)) (node (lf 106115691405487) (lf 8855301948771138011194) (lf 106115691405487) (lf 106115691405487)) (node (lf 15772475619) (lf 134703462531120) (lf 15772475619) (lf 15772475619)) (node (lf 3359035) (lf 118753564753956) (lf 3359035) (lf 3359035))) (node (node (lf 10805780629) (lf 1008926169741606940) (lf 10805780629) (lf 10805780629)) (node (lf 1468220762355195970) (lf 9150666030031676768320) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 16175177901) (lf 936831191234035720) (lf 16175177901) (lf 16175177901)) (lf 3539313)) (node (node (lf 10773348923200854310916) (lf 8412697176895033917484) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027448519) (lf 9372062999808240975958) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 7969660049559096819724) (lf 2023543) (lf 2023543)) (lf 1116992772206690358))) (node (node (node (lf 7158066364012550996100) (lf 8633941001194523066392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819292311) (lf 105565330604086) (lf 12819292311) (lf 12819292311)) (node (lf 52232909840411) (lf 137998775926806) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 972859988790001686) (lf 3383707) (lf 3383707))) (node (node (lf 29139004465171) (lf 1144013269854748700) (lf 29139004465171) (lf 29139004465171)) (node (lf 9371810785588751483038) (lf 8265123232001670463546) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 61029808136231) (lf 1130534361105285182) (lf 61029808136231) (lf 61029808136231)) (node (lf 3227973) (lf 891820483057057840) (lf 3227973) (lf 3227973))) (node (node (lf 981886983952621706) (lf 1080992560946429980) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 44535120453701) (lf 8634112164368642523208) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735727) (lf 87967238717448) (lf 140203907735727) (lf 140203907735727)) (lf 3359103)) (node (node (lf 102815948431523) (lf 9371999926323713490988) (lf 102815948431523) (lf 102815948431523)) (node (lf 16174948553) (lf 9372063007504822370404) (lf 16174948553) (lf 16174948553)) (node (lf 16577781975) (lf 7305631306099873546252) (lf 16577781975) (lf 16577781975)) (lf 1080973870792310856))) (node (node (node (lf 1188989885655097348) (lf 8265105198911463276568) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 2039961) (lf 119858981978166) (lf 2039961) (lf 2039961)) (node (lf 1843297) (lf 1130496975696117792) (lf 1843297) (lf 1843297)) (node (lf 3195163) (lf 8781623039076013375510) (lf 3195163) (lf 3195163))) (node (node (lf 1252047977019793426) (lf 981886979388424220) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 1597507) (lf 8043681241621995257920) (lf 1597507) (lf 1597507)) (node (lf 16175128777) (lf 666609712007053320) (lf 16175128777) (lf 16175128777)) (node (lf 3342675) (lf 7674737351848366751806) (lf 3342675) (lf 3342675))) (node (node (lf 10671579287) (lf 100067101294636) (lf 10671579287) (lf 10671579287)) (node (lf 14027399367) (lf 125358956118106) (lf 14027399367) (lf 14027399367)) (node (lf 202317723713616) (lf 114354578391048) (lf 202317723713616) (lf 202317723713616)) (lf 98965375057948)) (node (node (lf 1351104630041640972) (lf 8264979113515059462196) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 52232775720983) (lf 134700509380616) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105595) (lf 693635709025861652) (lf 2105595) (lf 2105595)) (lf 1035945571099918422))) (node (node (node (lf 1695919) (lf 9371981900930087698456) (lf 1695919) (lf 1695919)) (node (lf 9224227823600260169882) (lf 9371927874227233570870) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709555343520) (lf 138002265882660) (lf 123709555343520) (lf 123709555343520)) (node (lf 3195179) (lf 909815090625511456) (lf 3195179) (lf 3195179))) (node (node (lf 13745439023113) (lf 13422362652) (lf 13745439023113) (lf 13745439023113)) (node (lf 1613893) (lf 9150548936441364922432) (lf 1613893) (lf 1613893)) (node (lf 1630363545429098538) (lf 81367081844744) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3408231) (lf 1071975465952723032) (lf 3408231) (lf 3408231))) (node (node (lf 1008911880453079192) (lf 8633941012189639344172) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 129207314768067) (lf 139653278580836) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007251) (lf 936857579513495560) (lf 2007251) (lf 2007251)) (lf 981879286095626284)) (node (node (lf 7583834161) (lf 123157382692916) (lf 7583834161) (lf 7583834161)) (node (lf 1108004270019068054) (lf 138001997414408) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 140204310388927) (lf 972858889278373908) (lf 140204310388927) (lf 140204310388927)) (lf 1035911484024258584)))) (node (node (node (node (lf 1138821) (lf 8633895965198249279512) (lf 1138821) (lf 1138821)) (node (lf 169328347742228) (lf 9372026952319524274228) (lf 169328347742228) (lf 169328347742228)) (node (lf 123709622395033) (lf 1103490769752735756) (lf 123709622395033) (lf 123709622395033)) (node (lf 3219847) (lf 8781541973183208931348) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 1144008871808172060) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117039) (lf 9150485882748046737466) (lf 140200686117039) (lf 140200686117039)) (node (lf 15772442787) (lf 138002668585008) (lf 15772442787) (lf 15772442787)) (node (lf 3522875) (lf 972885277557686310) (lf 3522875) (lf 3522875))) (node (node (lf 1269787) (lf 1080983764853276700) (lf 1269787) (lf 1269787)) (node (lf 1468229559387742274) (lf 119860189937736) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1957999) (lf 891797393312530440) (lf 1957999) (lf 1957999)) (lf 3473779)) (node (node (lf 161635054706722) (lf 8486511174787770613804) (lf 161635054706722) (lf 161635054706722)) (node (lf 16040714439) (lf 8634103167064992415834) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 675616913140924428) (lf 8121147447) (lf 8121147447)) (lf 900825487650652224))) (node (node (node (lf 2483101701) (lf 109961363914776) (lf 2483101701) (lf 2483101701)) (node (lf 1581239) (lf 8412580088802280210486) (lf 1581239) (lf 1581239)) (node (lf 1126020317460381850) (lf 1103490770423824406) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195157) (lf 891795194289455126) (lf 3195157) (lf 3195157))) (node (node (lf 10182728842672787832836) (lf 12214255644) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 35738356162593) (lf 8634085135074296856634) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040911075) (lf 1103500669115629636) (lf 16040911075) (lf 16040911075)) (node (lf 3293511) (lf 936857579513495600) (lf 3293511) (lf 3293511))) (node (node (lf 18143888236557) (lf 1144046255204073500) (lf 18143888236557) (lf 18143888236557)) (node (lf 44535120453641) (lf 9371999941716876279880) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203773485263) (lf 118753161674760) (lf 140203773485263) (lf 140203773485263)) (lf 3473791)) (node (node (lf 129205167022243) (lf 7084369478396991160372) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107619411) (lf 9150666050922397696102) (lf 6107619411) (lf 6107619411)) (node (lf 2039929) (lf 7010528436916257636364) (lf 2039929) (lf 2039929)) (lf 14630871130))) (node (node (node (lf 1663115) (lf 9371909843336049639448) (lf 1663115) (lf 1663115)) (node (lf 1414164371814629418) (lf 128655075131446) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690018337) (lf 1103489671583268896) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391773) (lf 7305631313796454940698) (lf 3391773) (lf 3391773))) (node (node (lf 118208171548823) (lf 1116994970222805020) (lf 118208171548823) (lf 118208171548823)) (node (lf 5033746499) (lf 9150485886046581620800) (lf 5033746499) (lf 5033746499)) (node (lf 16712081637) (lf 76969035268104) (lf 16712081637) (lf 16712081637)) (node (lf 3342685) (lf 8781587032269226901566) (lf 3342685) (lf 3342685))) (node (node (lf 1318945) (lf 9150404810258172526636) (lf 1318945) (lf 1318945)) (node (lf 14564335817) (lf 136354072559706) (lf 14564335817) (lf 14564335817)) (node (lf 16175194321) (lf 891817184522125320) (lf 16175194321) (lf 16175194321)) (lf 1138716)) (node (node (lf 103365704237196) (lf 9371783757939645825076) (lf 103365704237196) (lf 103365704237196)) (node (lf 52232641372183) (lf 16441966600) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105581) (lf 7969687075554907602964) (lf 2105581) (lf 2105581)) (lf 1117015861950873696))) (node (node (node (lf 401421) (lf 9150666008041444212760) (lf 401421) (lf 401421)) (node (lf 12953559221) (lf 9371972910223507357750) (lf 12953559221) (lf 12953559221)) (node (lf 1859683) (lf 16844718118) (lf 1859683) (lf 1859683)) (node (lf 3391789) (lf 7674701306558673305632) (lf 3391789) (lf 3391789))) (node (node (lf 48929945346057) (lf 1144024264971190300) (lf 48929945346057) (lf 48929945346057)) (node (lf 11953940559313576148996) (lf 9150566950839874437184) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407411962027) (lf 909808493555515400) (lf 131407411962027) (lf 131407411962027)) (lf 3391851)) (node (node (lf 2885984291) (lf 109962706092076) (lf 2885984291) (lf 2885984291)) (node (lf 14027415693) (lf 139653412798566) (lf 14027415693) (lf 14027415693)) (node (lf 2023635) (lf 936859778536783880) (lf 2023635) (lf 2023635)) (lf 12080701492)) (node (node (lf 3959857203) (lf 131953475846196) (lf 3959857203) (lf 3959857203)) (node (lf 1777753) (lf 138002668584968) (lf 1777753) (lf 1777753)) (node (lf 1153061709118554302) (lf 882786895388868628) (lf 1153061709118554302) (lf 1153061709118554302)) (lf 6715389545532692463640)))) (node (node (node (node (lf 1204359) (lf 7084387477402337886232) (lf 1204359) (lf 1204359)) (node (lf 1098981675319574676) (lf 8043618185729653817398) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1117012018962432152) (lf 1103500665357533196) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3285391) (lf 972858889681436692) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 900818886352863260) (lf 12013723795) (lf 12013723795)) (node (lf 140200551866551) (lf 123157785346106) (lf 140200551866551) (lf 140200551866551)) (node (lf 195719848542276) (lf 138004682096688) (lf 195719848542276) (lf 195719848542276)) (node (lf 3375425) (lf 909820588183650346) (lf 3375425) (lf 3375425))) (node (node (lf 1270064574820999186) (lf 1117015860944044060) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 127008023044291) (lf 128656283091016) (lf 127008023044291) (lf 127008023044291)) (node (lf 69826438324327) (lf 87963480621064) (lf 69826438324327) (lf 69826438324327)) (lf 3424633)) (node (node (lf 58827831877675) (lf 8855464070661142249516) (lf 58827831877675) (lf 58827831877675)) (node (lf 6510223433) (lf 9150639022727563657306) (lf 6510223433) (lf 6510223433)) (node (lf 7986798679) (lf 7231817308207136849932) (lf 7986798679) (lf 7986798679)) (lf 13422878792))) (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (node (lf 2039991) (lf 9150449851752004452406) (lf 2039991) (lf 2039991)) (node (lf 191321466421276) (lf 137999044362266) (lf 191321466421276) (lf 191321466421276)) (node (lf 3227927) (lf 7969849206241004863510) (lf 3227927) (lf 3227927))) (node (node (lf 98966248267922) (lf 1035927976698888220) (lf 98966248267922) (lf 98966248267922)) (node (lf 1441187619047604256) (lf 9150620990736868098106) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 16577781959) (lf 1130517868967493702) (lf 16577781959) (lf 16577781959)) (node (lf 3490121) (lf 972888576092618800) (lf 3490121) (lf 3490121))) (node (node (lf 18143888187405) (lf 7379508371979579588652) (lf 18143888187405) (lf 18143888187405)) (node (lf 48933166948361) (lf 123159664394326) (lf 48933166948361) (lf 48933166948361)) (node (lf 9372026984762366017742) (lf 118753161691144) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 10201686040)) (node (node (lf 8633913990596238000266) (lf 8264961099116549947444) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14698602707) (lf 9372063010803357253738) (lf 14698602707) (lf 14698602707)) (node (lf 25233924184) (lf 7453340366678639755276) (lf 25233924184) (lf 25233924184)) (lf 15436144742))) (node (node (node (lf 1302667) (lf 9371927857734559154200) (lf 1302667) (lf 1302667)) (node (lf 105016045559963) (lf 8043744286519220420662) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510223393) (lf 1103500666699710496) (lf 6510223393) (lf 6510223393)) (node (lf 3309861) (lf 972862187813339162) (lf 3309861) (lf 3309861))) (node (node (lf 118209782210711) (lf 963875879145439260) (lf 118209782210711) (lf 118209782210711)) (node (lf 13624713411) (lf 123158187999296) (lf 13624713411) (lf 13624713411)) (node (lf 1876169) (lf 936825693675814920) (lf 1876169) (lf 1876169)) (node (lf 3490145) (lf 8781623064364780814404) (lf 3490145) (lf 3490145))) (node (node (lf 4362346521) (lf 102266124582956) (lf 4362346521) (lf 4362346521)) (node (lf 181425458995266) (lf 128657893703776) (lf 181425458995266) (lf 181425458995266)) (node (lf 974947) (lf 104459913379848) (lf 974947) (lf 974947)) (lf 126452897726492)) (node (node (lf 1062952877763674252) (lf 8265006135112823734324) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 119311441748167) (lf 134701583253512) (lf 119311441748167) (lf 119311441748167)) (node (lf 1941693) (lf 7231844334202947633172) (lf 1941693) (lf 1941693)) (lf 1117024658043895920))) (node (node (node (lf 663561) (lf 819749693805658140) (lf 663561) (lf 663561)) (node (lf 1564735) (lf 9371999931821271629878) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 138002668584998) (lf 7181492323) (lf 7181492323)) (node (lf 3375413) (lf 7674737335355692335136) (lf 3375413) (lf 3375413))) (node (node (lf 48930482233353) (lf 15301640220) (lf 48930482233353) (lf 48930482233353)) (node (lf 15369576645) (lf 8634103152771341254720) (lf 15369576645) (lf 15369576645)) (node (lf 9224444023324234301610) (lf 1071938082556772360) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3244399)) (node (node (lf 124256760709283) (lf 119858310889516) (lf 124256760709283) (lf 124256760709283)) (node (lf 15906513037) (lf 136355548954736) (lf 15906513037) (lf 15906513037)) (node (lf 2056371) (lf 114355518177288) (lf 2056371) (lf 2056371)) (lf 900819990092513334)) (node (node (lf 12148170915) (lf 8265105214304626065460) (lf 12148170915) (lf 12148170915)) (node (lf 66526426882121) (lf 134706147213320) (lf 66526426882121) (lf 66526426882121)) (node (lf 17249067233) (lf 972858889278455828) (lf 17249067233) (lf 17249067233)) (lf 7895981166252251250712)))) (node (node (node (node (lf 1597579) (lf 8855274908481676066840) (lf 1597579) (lf 1597579)) (node (lf 65424633159703) (lf 8855274924974350483510) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376087579) (lf 137998641790996) (lf 6376087579) (lf 6376087579)) (node (lf 3449251) (lf 7969714098252183502870) (lf 3449251) (lf 3449251))) (node (node (lf 7748434236364146507923) (lf 1008905279020367900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 140200551833759) (lf 131953878499386) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906676933) (lf 1103496270666399806) (lf 15906676933) (lf 15906676933)) (node (lf 3522881) (lf 891817184522125360) (lf 3522881) (lf 3522881))) (node (node (lf 120409073901723) (lf 1053968763756265500) (lf 120409073901723) (lf 120409073901723)) (node (lf 8486466154191170060422) (lf 8265123239698251857992) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132507192090831) (lf 891800691847462920) (lf 132507192090831) (lf 132507192090831)) (lf 3539321)) (node (node (lf 1342130966965346338) (lf 9150620983040286703660) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 16174948559) (lf 9150621013826612281444) (lf 16174948559) (lf 16174948559)) (node (lf 16712130775) (lf 720652908743622668) (lf 16712130775) (lf 16712130775)) (lf 1008916276754251848))) (node (node (node (lf 107762072780933) (lf 131951596797976) (lf 107762072780933) (lf 107762072780933)) (node (lf 2039989) (lf 8855337975369133785142) (lf 2039989) (lf 2039989)) (node (lf 69825364451415) (lf 1103490770692259866) (lf 69825364451415) (lf 69825364451415)) (node (lf 3408153) (lf 7969885235038023893014) (lf 3408153) (lf 3408153))) (node (node (lf 1237015) (lf 1144014369366392860) (lf 1237015) (lf 1237015)) (node (lf 12953575585) (lf 9150666026733141884986) (lf 12953575585) (lf 12953575585)) (node (lf 16175128805) (lf 138002266046538) (lf 16175128805) (lf 16175128805)) (node (lf 3293515) (lf 7305793463174249873470) (lf 3293515) (lf 3293515))) (node (node (lf 10477894764999764770828) (lf 8633886968994110799916) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12101460473106039095304) (lf 131955757547606) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 9372026984762097385646) (lf 104457765781512) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 1080947482513244184)) (node (node (lf 26941055131661) (lf 7379535397975390371892) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569875) (lf 134700106678280) (lf 14698569875) (lf 14698569875)) (node (lf 2089211) (lf 675621310516346900) (lf 2089211) (lf 2089211)) (lf 16107266160))) (node (node (node (lf 1433735) (lf 9150611964845915668504) (lf 1433735) (lf 1433735)) (node (lf 9224227824150620029098) (lf 8265123229802647207990) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123709622460577) (lf 138000118136868) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260711) (lf 972865486348140576) (lf 3260711) (lf 3260711))) (node (node (lf 7896026205551489900678) (lf 1053947873035026460) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 14161600707) (lf 131954281152576) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664420122824) (lf 720657306387382280) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3424613) (lf 972888576495386698) (lf 3424613) (lf 3424613))) (node (node (lf 123708011454617) (lf 9371783753541599313964) (lf 123708011454617) (lf 123708011454617)) (node (lf 15772278987) (lf 126459138850916) (lf 15772278987) (lf 15772278987)) (node (lf 679987) (lf 972885277557686280) (lf 679987) (lf 679987)) (lf 900814492534374444)) (node (node (lf 16040583343) (lf 109963242962996) (lf 16040583343) (lf 16040583343)) (node (lf 135804250415255) (lf 134702925594632) (lf 135804250415255) (lf 135804250415255)) (node (lf 69826438225983) (lf 720657310548230164) (lf 69826438225983) (lf 69826438225983)) (lf 837753097467166744))) (node (node (node (lf 1204243) (lf 11543085084) (lf 1204243) (lf 1204243)) (node (lf 69823216705591) (lf 7379562422871689527354) (lf 69823216705591) (lf 69823216705591)) (node (lf 15504023779) (lf 134702925594672) (lf 15504023779) (lf 15504023779)) (node (lf 3522869) (lf 909831583300042788) (lf 3522869) (lf 3522869))) (node (node (lf 10268893333) (lf 16643981340) (lf 10268893333) (lf 10268893333)) (node (lf 1630279) (lf 9371981922920320254016) (lf 1630279) (lf 1630279)) (node (lf 1941739) (lf 82466593488904) (lf 1941739) (lf 1941739)) (lf 3408241)) (node (node (lf 55528357404677) (lf 128654404042796) (lf 55528357404677) (lf 55528357404677)) (node (lf 129756332376204) (lf 9150611998930776129622) (lf 129756332376204) (lf 129756332376204)) (node (lf 9224480056518695862450) (lf 6272559594774731063308) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 981884783385329718)) (node (node (lf 12282388627) (lf 9150566944242804670516) (lf 12282388627) (lf 12282388627)) (node (lf 53332287234073) (lf 1130491476795719692) (lf 53332287234073) (lf 53332287234073)) (node (lf 17249018049) (lf 7969849205141493235732) (lf 17249018049) (lf 17249018049)) (lf 9371720692151699734552))))) (node (node (node (node (node (lf 548899) (lf 100065759117336) (lf 548899) (lf 548899)) (node (lf 29140480991253) (lf 9371954894725486215220) (lf 29140480991253) (lf 29140480991253)) (node (lf 136904298930391) (lf 137998104920076) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162371) (lf 7674737328758622568468) (lf 3162371) (lf 3162371))) (node (node (lf 5570224147) (lf 1053936877918584860) (lf 5570224147) (lf 5570224147)) (node (lf 106115691405471) (lf 9150449853951027707962) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504007363) (lf 138001997414448) (lf 15504007363) (lf 15504007363)) (node (lf 3391803) (lf 111055640854566) (lf 3391803) (lf 3391803))) (node (node (lf 14563877013) (lf 1026940568519524380) (lf 14563877013) (lf 14563877013)) (node (lf 1468229558448218178) (lf 9372026958916594040896) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 1941733) (lf 972859988789870600) (lf 1941733) (lf 1941733)) (lf 3359091)) (node (node (lf 10773348927599370608644) (lf 8486484153190006341676) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 16040730831) (lf 8412724223781565628506) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 5903633720499123699724) (lf 8523817079) (lf 8523817079)) (lf 900822189115768890))) (node (node (node (lf 1089541) (lf 8855301930079440338968) (lf 1089541) (lf 1089541)) (node (lf 16577388695) (lf 7896071254737473241142) (lf 16577388695) (lf 16577388695)) (node (lf 137453652033738) (lf 134700241125398) (lf 137453652033738) (lf 137453652033738)) (node (lf 3178761) (lf 765694403246637078) (lf 3178761) (lf 3178761))) (node (node (lf 15944596496389) (lf 837769590141796380) (lf 15944596496389) (lf 15944596496389)) (node (lf 9371810785588483047582) (lf 9150566947541339553850) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 13208400242012121219142) (lf 1103490773510832196) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3342661) (lf 909834881834975280) (lf 3342661) (lf 3342661))) (node (node (lf 981886983751221386) (lf 1117021358502264860) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 48933166964805) (lf 8855473093253559795784) (lf 48933166964805) (lf 48933166964805)) (node (lf 140203773485287) (lf 93461307228168) (lf 140203773485287) (lf 140203773485287)) (lf 3383707)) (node (node (lf 129204227498147) (lf 9372026947921477763116) (lf 129204227498147) (lf 129204227498147)) (node (lf 16175079633) (lf 8855491124144743727206) (lf 16175079633) (lf 16175079633)) (node (lf 16577781943) (lf 7453205258689818394636) (lf 16577781943) (lf 16577781943)) (lf 1117002667811340360))) (node (node (node (lf 1155211) (lf 8412679151501408124952) (lf 1155211) (lf 1155211)) (node (lf 1116998272919437464) (lf 123157516910646) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 6510338137) (lf 134700912214048) (lf 6510338137) (lf 6510338137)) (node (lf 3244315) (lf 720660605325017114) (lf 3244315) (lf 3244315))) (node (node (lf 1252047979033059346) (lf 1008908577555300380) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 4765294659) (lf 8486403099391829803072) (lf 4765294659) (lf 4765294659)) (node (lf 1974503) (lf 675616911396012040) (lf 1974503) (lf 1974503)) (node (lf 3359063) (lf 7969885257028256448574) (lf 3359063) (lf 3359063))) (node (node (lf 12819095707) (lf 8264961094718503436332) (lf 12819095707) (lf 12819095707)) (node (lf 14564270279) (lf 126458467762266) (lf 14564270279) (lf 14564270279)) (node (lf 202317723713584) (lf 118753161773064) (lf 202317723713584) (lf 202317723713584)) (lf 102263641554972)) (node (node (lf 1351106279510409228) (lf 8486340042399976734772) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 48934106488855) (lf 137999044263944) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056429) (lf 7010456383720266088468) (lf 2056429) (lf 2056429)) (lf 1080981567373705302))) (node (node (node (lf 927837191354269830) (lf 8855491081263790243864) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 12953559227) (lf 8486511180285328752694) (lf 12953559227) (lf 12953559227)) (node (lf 140752589619360) (lf 134704670638116) (lf 140752589619360) (lf 140752589619360)) (node (lf 3244331) (lf 936836688792387616) (lf 3244331) (lf 3244331))) (node (node (lf 48929945346069) (lf 981894675969933340) (lf 48929945346069) (lf 48929945346069)) (node (lf 55530236715075) (lf 8265123235300205346880) (lf 55530236715075) (lf 55530236715075)) (node (lf 1630363545428901930) (lf 855765297221763080) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3424615)) (node (node (lf 123158188531864) (lf 8855301941074556616748) (lf 123158188531864) (lf 123158188531864)) (node (lf 8634058124478159274122) (lf 128658296356966) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 2007219) (lf 972886377069330440) (lf 2007219) (lf 2007219)) (lf 837768496066019380)) (node (node (lf 1369155863667154988) (lf 125356405981236) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 9076770979996205891734) (lf 134703730999304) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153061709118619886) (lf 765693303735009300) (lf 1153061709118619886) (lf 1153061709118619886)) (lf 1053925882802176024)))) (node (node (node (node (lf 1204357) (lf 8855256894083166552088) (lf 1204357) (lf 1204357)) (node (lf 12685058227) (lf 7379535399074901999670) (lf 12685058227) (lf 12685058227)) (node (lf 136904298930329) (lf 1130512367516958732) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227907) (lf 7969903248337021779988) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 819754091852234780) (lf 12013707411) (lf 12013707411)) (node (lf 140200686117023) (lf 9371846811632964010042) (lf 140200686117023) (lf 140200686117023)) (node (lf 8634112179769926238370) (lf 134704670638128) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3211583) (lf 972886377069330470) (lf 3211583) (lf 3211583))) (node (node (lf 32437539397651) (lf 1117012562409111580) (lf 32437539397651) (lf 32437539397651)) (node (lf 118210990497987) (lf 123158724870216) (lf 118210990497987) (lf 118210990497987)) (node (lf 62129856929895) (lf 909811792090447880) (lf 62129856929895) (lf 62129856929895)) (lf 3252619)) (node (node (lf 161635054829607) (lf 8634085127377715462188) (lf 161635054829607) (lf 161635054829607)) (node (lf 1071971074416656582) (lf 9150612001129799385178) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 8523800679) (lf 7969669056758351577100) (lf 8523800679) (lf 8523800679)) (lf 12886007872))) (node (node (node (lf 4630585349) (lf 9150485864056349065240) (lf 4630585349) (lf 4630585349)) (node (lf 12953510041) (lf 8486367065097252634678) (lf 12953510041) (lf 12953510041)) (node (lf 794715) (lf 1103492969447112726) (lf 794715) (lf 794715)) (node (lf 3277077) (lf 909809593067372566) (lf 3277077) (lf 3277077))) (node (node (lf 10182836931262867980292) (lf 963870381587218460) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1441187619047604256) (lf 9371954898024021098554) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007367) (lf 1103492972668338246) (lf 15504007367) (lf 15504007367)) (node (lf 3342663) (lf 972886377069330480) (lf 3342663) (lf 3342663))) (node (node (lf 2214830107) (lf 1144050653250650140) (lf 2214830107) (lf 2214830107)) (node (lf 48933166964745) (lf 9372026963314640552008) (lf 48933166964745) (lf 48933166964745)) (node (lf 140203773485231) (lf 130849265975304) (lf 140203773485231) (lf 140203773485231)) (lf 3539327)) (node (node (lf 6862972516324592599178) (lf 7379517383576880857140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839151171) (lf 9372063008604333998182) (lf 5839151171) (lf 5839151171)) (node (lf 206716307161176) (lf 891789696731316236) (lf 206716307161176) (lf 206716307161176)) (lf 15033491552))) (node (node (node (lf 1155085) (lf 8486484142194890063896) (lf 1155085) (lf 1155085)) (node (lf 1414164371814629402) (lf 131953610063926) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332689952801) (lf 1103490771094913056) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178789) (lf 7969714100451206758426) (lf 3178789) (lf 3178789))) (node (node (lf 118209782161559) (lf 1144016568389681180) (lf 118209782161559) (lf 118209782161559)) (node (lf 5570650179) (lf 9371846814931498893376) (lf 5570650179) (lf 5570650179)) (node (lf 16175112393) (lf 882782497342062600) (lf 16175112393) (lf 16175112393)) (node (lf 3244383) (lf 7674737355146901635140) (lf 3244383) (lf 3244383))) (node (node (lf 35736342732825) (lf 9371765739143089799212) (lf 35736342732825) (lf 35736342732825)) (node (lf 972891882211819716) (lf 139652607492186) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16175177937) (lf 909831583300042760) (lf 16175177937) (lf 16175177937)) (lf 117656804573212)) (node (node (lf 129754989961386) (lf 7379562419573154644020) (lf 129754989961386) (lf 129754989961386)) (node (lf 103367511432038939215151174) (lf 16844619784) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105533) (lf 720657306790133780) (lf 2105533) (lf 2105533)) (lf 1035953267681312868))) (node (node (node (lf 663565) (lf 9372026936926361485336) (lf 663565) (lf 663565)) (node (lf 12953559213) (lf 9150620988537844842550) (lf 12953559213) (lf 12953559213)) (node (lf 6913040483) (lf 134703328296998) (lf 6913040483) (lf 6913040483)) (node (lf 3440941) (lf 8781505950983259668512) (lf 3440941) (lf 3440941))) (node (node (lf 18143619751945) (lf 14362001436) (lf 18143619751945) (lf 18143619751945)) (node (lf 1459221259480481796) (lf 9371927879724791709760) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 131407411765419) (lf 936830091722391560) (lf 131407411765419) (lf 131407411765419)) (lf 3441003)) (node (node (lf 2886000675) (lf 8043681230626878980140) (lf 2886000675) (lf 2886000675)) (node (lf 13624713357) (lf 131957099724906) (lf 13624713357) (lf 13624713357)) (node (lf 2023603) (lf 972888576092618760) (lf 2023603) (lf 2023603)) (lf 12080734260)) (node (node (lf 3557187603) (lf 136351522422836) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348809) (lf 134704670638088) (lf 53332287348809) (lf 53332287348809)) (node (lf 1148555360443678910) (lf 891794094777827348) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 6862963498122637312024)))) (node (node (node (node (lf 1335431) (lf 102264782405656) (lf 1335431) (lf 1335431)) (node (lf 1499191) (lf 8264979114614571089974) (lf 1499191) (lf 1499191)) (node (lf 1117015867454455960) (lf 137998105296908) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3293443) (lf 8781623037976501747732) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 12080021532) (lf 14161207443) (lf 14161207443)) (node (lf 140200551866543) (lf 125356808634426) (lf 140200551866543) (lf 140200551866543)) (node (lf 195719848542244) (lf 1130511271360757822) (lf 195719848542244) (lf 195719848542244)) (node (lf 3408193) (lf 7969849217236121141290) (lf 3408193) (lf 3408193))) (node (node (lf 1270064576834265106) (lf 1144037459110920220) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 127008023109831) (lf 131954818023496) (lf 127008023109831) (lf 127008023109831)) (node (lf 1648379043718709350) (lf 87964151709704) (lf 1648379043718709350) (lf 1648379043718709350)) (lf 3449251)) (node (node (lf 58827831861283) (lf 9371972904725949218860) (lf 58827831861283) (lf 58827831861283)) (node (lf 7583965257) (lf 9371999951612480929882) (lf 7583965257) (lf 7583965257)) (node (lf 7986798647) (lf 7305604284502109274124) (lf 7986798647) (lf 7986798647)) (lf 13422911560))) (node (node (node (lf 10000375941) (lf 125354526933016) (lf 10000375941) (lf 10000375941)) (node (lf 16711606425) (lf 109963377180726) (lf 16711606425) (lf 16711606425)) (node (lf 53332690034775) (lf 137999044444186) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277079) (lf 7305793441184017317910) (lf 3277079) (lf 3277079))) (node (node (lf 810731505810817156) (lf 1053942375476805660) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 175926222913568) (lf 9371981919621785370682) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526599) (lf 1103500669249847366) (lf 131407143526599) (lf 131407143526599)) (node (lf 3195211) (lf 972891874627551280) (lf 3195211) (lf 3195211))) (node (node (lf 2214830101) (lf 98967589650476) (lf 2214830101) (lf 2214830101)) (node (lf 48933703852041) (lf 125358687682646) (lf 48933703852041) (lf 48933703852041)) (node (lf 9372026984762366017710) (lf 6308544520) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 963853892201398296)) (node (node (lf 8633913991695749628042) (lf 8855256909476329340980) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134467) (lf 9372063014101892137072) (lf 14430134467) (lf 14430134467)) (node (lf 2040055) (lf 7969849200743446724620) (lf 2040055) (lf 2040055)) (lf 15704580202))) (node (node (node (lf 1433739) (lf 8634085116382599184408) (lf 1433739) (lf 1433739)) (node (lf 103916399583387) (lf 8265105215404137693238) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287299617) (lf 134700912590880) (lf 53332287299617) (lf 53332287299617)) (node (lf 3162407) (lf 7969849208440028119066) (lf 3162407) (lf 3162407))) (node (node (lf 6715326495144419672198) (lf 981890277923356700) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 14161584323) (lf 125357211287616) (lf 14161584323) (lf 14161584323)) (node (lf 2040049) (lf 972854491231649800) (lf 2040049) (lf 2040049)) (node (lf 3514795) (lf 7969930297422576746566) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293657) (lf 8043618180232095678508) (lf 53330676293657) (lf 53330676293657)) (node (lf 181426532737090) (lf 131956428636256) (lf 181426532737090) (lf 181426532737090)) (node (lf 974899) (lf 1071961172301299720) (lf 974899) (lf 974899)) (lf 128651921014812)) (node (node (lf 129754989961356) (lf 8486367063997741006900) (lf 129754989961356) (lf 129754989961356)) (node (lf 119311441748119) (lf 138000118136840) (lf 119311441748119) (lf 119311441748119)) (node (lf 1153058959936815292) (lf 7305631310497920057364) (lf 1153058959936815292) (lf 1153058959936815292)) (lf 774702701744455704))) (node (node (node (lf 401441) (lf 837764092583575580) (lf 401441) (lf 401441)) (node (lf 35738356244535) (lf 9150666024534118629430) (lf 35738356244535) (lf 35738356244535)) (node (lf 6913024067) (lf 16845094950) (lf 6913024067) (lf 6913024067)) (node (lf 3391797) (lf 7969885240535582031904) (lf 3391797) (lf 3391797))) (node (node (lf 10330573015638421454868) (lf 15435874332) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 13490495621) (lf 9371972915721065496640) (lf 13490495621) (lf 13490495621)) (node (lf 9224435015574619766954) (lf 693636807732150280) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3285391)) (node (node (lf 55528357404707) (lf 123156845821996) (lf 55528357404707) (lf 55528357404707)) (node (lf 15906414733) (lf 139654083887216) (lf 15906414733) (lf 15906414733)) (node (lf 1859795) (lf 118753564753928) (lf 1859795) (lf 1859795)) (lf 12214919222)) (node (node (lf 12148170899) (lf 9371909858729212428340) (lf 12148170899) (lf 12148170899)) (node (lf 48934106505241) (lf 138004682096648) (lf 48934106505241) (lf 48934106505241)) (node (lf 17249067201) (lf 1071938082557001748) (lf 17249067201) (lf 17249067201)) (lf 8264916047727113371672)))) (node (node (node (node (lf 1335443) (lf 9371783742546483036184) (lf 1335443) (lf 1335443)) (node (lf 11437512784544503578662) (lf 9150422830154240180278) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6107586635) (lf 1103489670777962516) (lf 6107586635) (lf 6107586635)) (node (lf 3482023) (lf 765694402843934742) (lf 3482023) (lf 3482023))) (node (node (lf 1220629) (lf 1035926877187244060) (lf 1220629) (lf 1220629)) (node (lf 7084410014100092207262) (lf 136351925076026) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1099008066820260036) (lf 1130517868430622782) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3547567) (lf 909831583300042800) (lf 3547567) (lf 3547567))) (node (node (lf 120409073868947) (lf 1080990361923141660) (lf 120409073868947) (lf 120409073868947)) (node (lf 8486466157489772093574) (lf 8486484168583169130568) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 132507192090799) (lf 909815090625380360) (lf 132507192090799) (lf 132507192090799)) (lf 3187075)) (node (node (lf 96218878664867) (lf 9371981911925203976236) (lf 96218878664867) (lf 96218878664867)) (node (lf 123709085573321) (lf 9150639028225121796196) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114783975) (lf 720652909414711308) (lf 17114783975) (lf 17114783975)) (lf 1026930675263766600))) (node (node (node (lf 1237127) (lf 136349643374616) (lf 1237127) (lf 1237127)) (node (lf 1581209) (lf 9150485880549023481910) (lf 1581209) (lf 1581209)) (node (lf 1576312652513886294) (lf 1130514567479771162) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3424537) (lf 7969903249436533407766) (lf 3424537) (lf 3424537))) (node (node (lf 47830433718291) (lf 864793387331960860) (lf 47830433718291) (lf 47830433718291)) (node (lf 12953559201) (lf 9372026955618059157562) (lf 12953559201) (lf 12953559201)) (node (lf 15504023753) (lf 134704133816400) (lf 15504023753) (lf 15504023753)) (node (lf 3342667) (lf 7674728344649111994430) (lf 3342667) (lf 3342667))) (node (node (lf 10805829787) (lf 9371756731943835041836) (lf 10805829787) (lf 10805829787)) (node (lf 12101460473106039078920) (lf 136353804124246) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 9372022478413690945710) (lf 107756703318024) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 1116976279532273688)) (node (node (lf 24741897609229) (lf 102266661453876) (lf 24741897609229) (lf 24741897609229)) (node (lf 981902380672499858) (lf 137998641561608) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056427) (lf 7231799298206673846292) (lf 2056427) (lf 2056427)) (lf 16644104312))) (node (node (node (lf 1695879) (lf 9371972893730832941080) (lf 1695879) (lf 1695879)) (node (lf 9224227824150620029082) (lf 8412697182392592056374) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345441441) (lf 16844718116) (lf 141302345441441) (lf 141302345441441)) (node (lf 3309863) (lf 855771894291759136) (lf 3309863) (lf 3309863))) (node (node (lf 7896026205551422750854) (lf 1080969471201902620) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235342531) (lf 136352327729216) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 81366276538376) (lf 1925227) (lf 1925227)) (node (lf 3457381) (lf 8781623067663315697738) (lf 3457381) (lf 3457381))) (node (node (lf 105563922088088) (lf 7379562415175108132908) (lf 105563922088088) (lf 105563922088088)) (node (lf 14698504387) (lf 128658162139236) (lf 14698504387) (lf 14698504387)) (node (lf 1666396739890462770) (lf 107758448312328) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 11543830572)) (node (node (lf 4362477613) (lf 9371846808334429126708) (lf 4362477613) (lf 4362477613)) (node (lf 118211661586583) (lf 138001460477960) (lf 118211661586583) (lf 118211661586583)) (node (lf 1720444884563640414) (lf 765693303332306964) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 864774695634042904))) (node (node (node (lf 1543675923) (lf 963864884028997660) (lf 1543675923) (lf 1543675923)) (node (lf 1432179870104240182) (lf 105565599039546) (lf 1432179870104240182) (lf 1432179870104240182)) (node (lf 15772459235) (lf 138001460478000) (lf 15772459235) (lf 15772459235)) (node (lf 3359031) (lf 972881979022753828) (lf 3359031) (lf 3359031))) (node (node (lf 10805780631) (lf 17046683676) (lf 10805780631) (lf 10805780631)) (node (lf 56629748359235) (lf 8855491103254022799424) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906726061) (lf 882787994900283400) (lf 15906726061) (lf 15906726061)) (lf 3441009)) (node (node (lf 55528894275589) (lf 131952938975276) (lf 55528894275589) (lf 55528894275589)) (node (lf 129755929673868) (lf 9150621006130030886998) (lf 129755929673868) (lf 129755929673868)) (node (lf 2040053) (lf 666609713886167052) (lf 2040053) (lf 2040053)) (lf 981884783653765174)) (node (node (lf 12550824099) (lf 9371927873127721943092) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769369) (lf 137998104821772) (lf 66526963769369) (lf 66526963769369)) (node (lf 17248952545) (lf 7305793440084505690132) (lf 17248952545) (lf 17248952545)) (lf 6715425574329711493144))))) (node (node (node (node (node (lf 1161964990027153412) (lf 7896026202248525037592) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 169328347856932) (lf 8855473082258443518004) (lf 169328347856932) (lf 169328347856932)) (node (lf 123709622509721) (lf 1130507969470382092) (lf 123709622509721) (lf 123709622509721)) (node (lf 3187075) (lf 7969885233938512265236) (lf 3187075) (lf 3187075))) (node (node (lf 5570256915) (lf 1080958476085461020) (lf 5570256915) (lf 5570256915)) (node (lf 140200686117051) (lf 109963645616186) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504007331) (lf 138002265882672) (lf 15504007331) (lf 15504007331)) (node (lf 3440955) (lf 118753161773094) (lf 3440955) (lf 3440955))) (node (node (lf 14563942553) (lf 1035947767908483100) (lf 14563942553) (lf 14563942553)) (node (lf 12027736550504451858498) (lf 9372062987713613070400) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15906676909) (lf 82469680496648) (lf 15906676909) (lf 15906676909)) (lf 3391859)) (node (node (lf 56628540137507) (lf 8634058105779951190060) (lf 56628540137507) (lf 56628540137507)) (node (lf 13893198023) (lf 8855446081551400173658) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 675616912335618060) (lf 8121147495) (lf 8121147495)) (lf 981886982408585274))) (node (node (node (lf 872488965) (lf 9150449835259330035736) (lf 872488965) (lf 872488965)) (node (lf 1107989974220161174) (lf 8043645207327418089526) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 137453652033690) (lf 137998776008726) (lf 137453652033690) (lf 137453652033690)) (node (lf 3211529) (lf 7969759134248457289750) (lf 3211529) (lf 3211529))) (node (node (lf 29139004497941) (lf 864791188308672540) (lf 29139004497941) (lf 29139004497941)) (node (lf 9371806279240076607646) (lf 9371927876426256826426) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 13208400242012121219110) (lf 1103492972534120516) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3162439) (lf 972885277557686320) (lf 3162439) (lf 3162439))) (node (node (lf 8043618172539877081226) (lf 1144042956669141020) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 40136939708425) (lf 9371981927318366765128) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407411994831) (lf 3221520392) (lf 131407411994831) (lf 131407411994831)) (lf 3408255)) (node (node (lf 129205167038635) (lf 9372062976718496792620) (lf 129205167038635) (lf 129205167038635)) (node (lf 1080987069898670280) (lf 9150639029324633423974) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16577650871) (lf 7969714092754625363980) (lf 16577650871) (lf 16577650871)) (lf 1144024265575612488))) (node (node (node (lf 1269899) (lf 8634040080386325397528) (lf 1269899) (lf 1269899)) (node (lf 1531963) (lf 125356540198966) (lf 1531963) (lf 1531963)) (node (lf 6510338081) (lf 137999447097376) (lf 6510338081) (lf 6510338081)) (node (lf 3277083) (lf 7010483408616565243930) (lf 3277083) (lf 3277083))) (node (node (lf 100615582834835) (lf 1053944574500093980) (lf 100615582834835) (lf 100615582834835)) (node (lf 5033730115) (lf 8633977051981774651456) (lf 5033730115) (lf 5033730115)) (node (lf 2040039) (lf 693631310173929480) (lf 2040039) (lf 2040039)) (node (lf 3277145) (lf 7969903271426765963326) (lf 3277145) (lf 3277145))) (node (node (lf 12819095703) (lf 8412535047308448284716) (lf 12819095703) (lf 12819095703)) (node (lf 14027399365) (lf 128657491050586) (lf 14027399365) (lf 14027399365)) (node (lf 202317723467824) (lf 6308626440) (lf 202317723467824) (lf 202317723467824)) (lf 109960223064092)) (node (node (lf 103915460059277) (lf 8633913994989921583156) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232641470535) (lf 134700912082952) (lf 52232641470535) (lf 52232641470535)) (node (lf 2056381) (lf 7231817312605183361044) (lf 2056381) (lf 2056381)) (lf 1117010364392734806))) (node (node (node (lf 106505) (lf 9150638986443679940632) (lf 106505) (lf 106505)) (node (lf 12685107381) (lf 9371954895824997842998) (lf 12685107381) (lf 12685107381)) (node (lf 140752589553824) (lf 138000118136870) (lf 140752589553824) (lf 140752589553824)) (node (lf 3260715) (lf 972865486348222496) (lf 3260715) (lf 3260715))) (node (node (lf 18143619768329) (lf 1035937872303685660) (lf 18143619768329) (lf 18143619768329)) (node (lf 55530236715013) (lf 8412697187890150195264) (lf 55530236715013) (lf 55530236715013)) (node (lf 1630361895557480490) (lf 882786895388639240) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3457383)) (node (node (lf 1335331) (lf 9150449846254446313516) (lf 1335331) (lf 1335331)) (node (lf 14027415749) (lf 131956831289446) (lf 14027415749) (lf 14027415749)) (node (lf 2056439) (lf 108857959956488) (lf 2056439) (lf 2056439)) (lf 864790093830291508)) (node (node (lf 1466419) (lf 126455917625396) (lf 1466419) (lf 1466419)) (node (lf 1108004270018969750) (lf 138002265882632) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 9445881521099734106302) (lf 7010528441314304147476) (lf 9445881521099734106302) (lf 9445881521099734106302)) (lf 1080947480969052184)))) (node (node (node (node (lf 1335429) (lf 9150404799263056248856) (lf 1335429) (lf 1335429)) (node (lf 12148170901) (lf 102266795671606) (lf 12148170901) (lf 12148170901)) (node (lf 1117015867454570696) (lf 1103492968776024076) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3252619) (lf 7969930269934786052116) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 837768490630152220) (lf 14161191059) (lf 14161191059)) (node (lf 105015911309487) (lf 117660227125306) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 138003205521456) (lf 1876069) (lf 1876069)) (node (lf 3244351) (lf 972888576092618790) (lf 3244351) (lf 3244351))) (node (node (lf 50031738724379) (lf 1035951066443415580) (lf 50031738724379) (lf 50031738724379)) (node (lf 118211393167559) (lf 125357748158536) (lf 118211393167559) (lf 118211393167559)) (node (lf 69826572574827) (lf 972862187813158920) (lf 69826572574827) (lf 69826572574827)) (lf 3375481)) (node (node (lf 1324114369164140578) (lf 8486529189186280128556) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1712209) (lf 8634112174264247173210) (lf 1712209) (lf 1712209)) (node (lf 8523800663) (lf 693631310979350540) (lf 8523800663) (lf 8523800663)) (lf 12886040640))) (node (node (node (lf 2483200005) (lf 117657945423896) (lf 2483200005) (lf 2483200005)) (node (lf 16711688375) (lf 8633941017687197483062) (lf 16711688375) (lf 16711688375)) (node (lf 745501) (lf 1103469879971020826) (lf 745501) (lf 745501)) (node (lf 3162391) (lf 936831191234248726) (lf 3162391) (lf 3162391))) (node (node (lf 810731505810817156) (lf 981884780365135900) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 175926223028272) (lf 8634112156672061128762) (lf 175926223028272) (lf 175926223028272)) (node (lf 16577847527) (lf 1130514570432561222) (lf 16577847527) (lf 16577847527)) (node (lf 3424585) (lf 108857959956528) (lf 3424585) (lf 3424585))) (node (node (lf 15944730714125) (lf 6715425585324827770924) (lf 15944730714125) (lf 15944730714125)) (node (lf 48933703852101) (lf 9372062992111659581512) (lf 48933703852101) (lf 48933703852101)) (node (lf 140203773452495) (lf 3221536776) (lf 140203773452495) (lf 140203773452495)) (lf 900803497418096664)) (node (node (lf 8633859947400709554314) (lf 100067638165556) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839151123) (lf 9150666053121420951658) (lf 5839151123) (lf 5839151123)) (node (lf 25233924214) (lf 909804095509233676) (lf 25233924214) (lf 25233924214)) (lf 15033524320))) (node (node (node (lf 11610988677) (lf 8634058094784834912280) (lf 11610988677) (lf 11610988677)) (node (lf 1414162721943142426) (lf 136351656640566) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288977) (lf 1103492970118201376) (lf 6510288977) (lf 6510288977)) (node (lf 3195173) (lf 909811792090529818) (lf 3195173) (lf 3195173))) (node (node (lf 100615985488019) (lf 900825483422728220) (lf 100615985488019) (lf 100615985488019)) (node (lf 6644392003) (lf 117660629778496) (lf 6644392003) (lf 6644392003)) (node (lf 1974501) (lf 891789696731021320) (lf 1974501) (lf 1974501)) (node (lf 3318163) (lf 7969885260326791331908) (lf 3318163) (lf 3318163))) (node (node (lf 53328528777241) (lf 7084387488397454164012) (lf 53328528777241) (lf 53328528777241)) (node (lf 1663051) (lf 125359358771296) (lf 1663051) (lf 1663051)) (node (lf 17248952529) (lf 936853181466918920) (lf 17248952529) (lf 17248952529)) (lf 123154362794012)) (node (node (lf 129753983303820) (lf 105565196386356) (lf 129753983303820) (lf 129753983303820)) (node (lf 103367511432038939215151126) (lf 16441982984) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007277) (lf 720657307461222420) (lf 2007277) (lf 2007277)) (lf 1080990363466727526))) (node (node (node (lf 270345) (lf 9372062965723380514840) (lf 270345) (lf 270345)) (node (lf 12685058221) (lf 9371981917422762115126) (lf 12685058221) (lf 12685058221)) (node (lf 7181475939) (lf 134703462531110) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 7305793446681575456800) (lf 3457325) (lf 3457325))) (node (node (lf 48930482233365) (lf 14630469660) (lf 48930482233365) (lf 48930482233365)) (node (lf 13490495683) (lf 8634085138372831739968) (lf 13490495683) (lf 13490495683)) (node (lf 9224444023324234498250) (lf 972858889278226440) (lf 9224444023324234498250) (lf 9224444023324234498250)) (lf 3457387)) (node (node (lf 12013887651) (lf 9371846803936382615596) (lf 12013887651) (lf 12013887651)) (node (lf 15906513093) (lf 136355146301546) (lf 15906513093) (lf 15906513093)) (node (lf 2056419) (lf 1071967769371164680) (lf 2056419) (lf 2056419)) (lf 1116991672695062580)) (node (node (lf 3959873587) (lf 139650057355316) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769431) (lf 138003205521416) (lf 66526963769431) (lf 66526963769431)) (node (lf 17249067257) (lf 909808493555744788) (lf 17249067257) (lf 17249067257)) (lf 7084324427007554584600)))) (node (node (node (node (lf 1597575) (lf 7896044216647034552344) (lf 1597575) (lf 1597575)) (node (lf 30239992635415) (lf 8486340043499488362550) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 134700106809364) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 7231844335302459260950) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 963869282075574300) (lf 12013756563) (lf 12013756563)) (node (lf 140200551866527) (lf 126456320278586) (lf 140200551866527) (lf 140200551866527)) (node (lf 195719848296484) (lf 1130512370872401982) (lf 195719848296484) (lf 195719848296484)) (node (lf 3440961) (lf 7969903260431649685546) (lf 3440961) (lf 3440961))) (node (node (lf 102815008776339) (lf 1035953265466703900) (lf 102815008776339) (lf 102815008776339)) (node (lf 7896134315035445444742) (lf 136352864600136) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507192090855) (lf 855771894291628040) (lf 132507192090855) (lf 132507192090855)) (lf 3473785)) (node (node (lf 1342104577746755618) (lf 8634112148975479734316) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 14027448521) (lf 9372063002007264231514) (lf 14027448521) (lf 14027448521)) (node (lf 7986667575) (lf 7969687071156861091852) (lf 7986667575) (lf 7986667575)) (lf 963880280480464968))) (node (node (node (lf 13221601413) (lf 126454038577176) (lf 13221601413) (lf 13221601413)) (node (lf 1581237) (lf 8043681236124437119030) (lf 1581237) (lf 1581237)) (node (lf 69825498701915) (lf 1130507970409906202) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 7969876227838769135638) (lf 3293463) (lf 3293463))) (node (node (lf 98966046916740) (lf 1080963973643681820) (lf 98966046916740) (lf 98966046916740)) (node (lf 12953575613) (lf 9150639005135377612858) (lf 12953575613) (lf 12953575613)) (node (lf 135805726941383) (lf 134703462727750) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244363) (lf 118753564753968) (lf 3244363) (lf 3244363))) (node (node (lf 2214830093) (lf 8043591158634331406380) (lf 2214830093) (lf 2214830093)) (node (lf 12101460473106039095364) (lf 126458199326806) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8855513644349823500462) (lf 130849265991688) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 1008889888475185176)) (node (node (lf 1417261) (lf 9371765743541136310324) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 134699569741832) (lf 14430134419) (lf 14430134419)) (node (lf 2105593) (lf 8781505939988143390732) (lf 2105593) (lf 2105593)) (lf 15704612970))) (node (node (node (lf 1695883) (lf 8855446045267516456984) (lf 1695883) (lf 1695883)) (node (lf 105015911276699) (lf 8486466144289054965814) (lf 105015911276699) (lf 105015911276699)) (node (lf 12986944728738332016672) (lf 137999447474208) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3211559) (lf 972862188216320026) (lf 3211559) (lf 3211559))) (node (node (lf 7895918115861830975622) (lf 1008911876090232860) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 15235326147) (lf 126456722931776) (lf 15235326147) (lf 15235326147)) (node (lf 1974473) (lf 675621309442588680) (lf 1974473) (lf 1974473)) (node (lf 3375461) (lf 936857580453101638) (lf 3375461) (lf 3375461))) (node (node (lf 123705863954585) (lf 8486340038001930223660) (lf 123705863954585) (lf 123705863954585)) (node (lf 181426532859979) (lf 136354475212896) (lf 181426532859979) (lf 181426532859979)) (node (lf 811091) (lf 891820483057057800) (lf 811091) (lf 811091)) (lf 131950455947292)) (node (node (lf 12819226795) (lf 8855301945472603127860) (lf 12819226795) (lf 12819226795)) (node (lf 135804250415303) (lf 16442064904) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089087) (lf 7674566191972782178324) (lf 2089087) (lf 2089087)) (lf 810731499300290584))) (node (node (node (lf 663585) (lf 864785690750451740) (lf 663585) (lf 663585)) (node (lf 69823350956091) (lf 9372026953419035902006) (lf 69823350956091) (lf 69823350956091)) (node (lf 6913024035) (lf 138000118186026) (lf 6913024035) (lf 6913024035)) (node (lf 3424565) (lf 7969930276531855818784) (lf 3424565) (lf 3424565))) (node (node (lf 10330573015638421454856) (lf 15704342556) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 15369543813) (lf 8855473088855513284672) (lf 15369543813) (lf 15369543813)) (node (lf 16175177963) (lf 720658405899026440) (lf 16175177963) (lf 16175177963)) (lf 3309935)) (node (node (lf 55528894275619) (lf 125355869110316) (lf 55528894275619) (lf 55528894275619)) (node (lf 129756332376260) (lf 139654620758136) (lf 129756332376260) (lf 129756332376260)) (node (lf 1859763) (lf 1071975465952673800) (lf 1859763) (lf 1859763)) (lf 12214951990)) (node (node (lf 12550856883) (lf 8265123228703135580212) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882073) (lf 1103466580496564236) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249018097) (lf 7231979442191768993812) (lf 17249018097) (lf 17249018097)) (lf 8633850929201975492632)))) (node (node (node (node (lf 1597587) (lf 105563317338136) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578646) (lf 9371783759039157452854) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6107586587) (lf 1103492969312894996) (lf 6107586587) (lf 6107586587)) (node (lf 3514795) (lf 82466593603606) (lf 3514795) (lf 3514795))) (node (node (lf 15944596496403) (lf 1080962874132037660) (lf 15944596496403) (lf 15944596496403)) (node (lf 9371810785588751548590) (lf 139650460008506) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1892455) (lf 1130522266477199422) (lf 1892455) (lf 1892455)) (node (lf 3178821) (lf 972881979022753840) (lf 3178821) (lf 3178821))) (node (node (lf 837756402512576650) (lf 1117019159478976540) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8486466157489704943750) (lf 8634058121173113978952) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 140203907735783) (lf 936836688792256520) (lf 140203907735783) (lf 140203907735783)) (lf 3219847)) (node (node (lf 102816082665643) (lf 8855491092258906521644) (lf 102816082665643) (lf 102816082665643)) (node (lf 132506252353743) (lf 9150666049822886068324) (lf 132506252353743) (lf 132506252353743)) (node (lf 17114783959) (lf 7010483400919983849484) (lf 17114783959) (lf 17114783959)) (lf 1035937874518523976))) (node (node (node (lf 1630343) (lf 139648178307096) (lf 1630343) (lf 1630343)) (node (lf 2040001) (lf 9371846809433940754486) (lf 2040001) (lf 2040001)) (node (lf 12913288357932669026390) (lf 1103496268250480666) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3490073) (lf 7969930271034297679894) (lf 3490073) (lf 3490073))) (node (node (lf 47832447000599) (lf 900822184887795740) (lf 47832447000599) (lf 47832447000599)) (node (lf 17248559265) (lf 9372062984415078187066) (lf 17248559265) (lf 17248559265)) (node (lf 1892581) (lf 138002668699728) (lf 1892581) (lf 1892581)) (node (lf 3227987) (lf 7969876249829001691198) (lf 3227987) (lf 3227987))) (node (node (lf 10805829783) (lf 6863008545114027376684) (lf 10805829783) (lf 10805829783)) (node (lf 114912455614661) (lf 139652339056726) (lf 114912455614661) (lf 114912455614661)) (node (lf 1974385) (lf 108856349163528) (lf 1974385) (lf 1974385)) (lf 94567060045852)) (node (node (lf 26941055082509) (lf 7896044232040197341236) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 134700240912392) (lf 1761367) (lf 1761367)) (node (lf 2056411) (lf 7305586274501646270484) (lf 2056411) (lf 2056411)) (lf 981902375571374166))) (node (node (node (lf 1433759) (lf 8634112137980363456536) (lf 1433759) (lf 1433759)) (node (lf 9224227824150619963546) (lf 8634058111277509328950) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345375905) (lf 134703328296996) (lf 141302345375905) (lf 141302345375905)) (node (lf 3326247) (lf 882793492458635296) (lf 3326247) (lf 3326247))) (node (node (lf 1253401) (lf 1116998268757737500) (lf 1253401) (lf 1253401)) (node (lf 15235375299) (lf 139650862661696) (lf 15235375299) (lf 15235375299)) (node (lf 61030076604459) (lf 81366410756104) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539301) (lf 972891875030270032) (lf 3539301) (lf 3539301))) (node (node (lf 123156108132504) (lf 105564659515436) (lf 123156108132504) (lf 123156108132504)) (node (lf 15772246211) (lf 131956697071716) (lf 15772246211) (lf 15772246211)) (node (lf 2023669) (lf 1071964470836232200) (lf 2023669) (lf 2023669)) (lf 11543863340)) (node (node (lf 62126769446957) (lf 117659824472116) (lf 62126769446957) (lf 62126769446957)) (node (lf 1108004270019068102) (lf 134703328296968) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1720444884563640382) (lf 81367081975828) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 10200776728))) (node (node (node (lf 1812111379) (lf 981879282806915100) (lf 1812111379) (lf 1812111379)) (node (lf 1432213955031851062) (lf 8043645209526441345082) (lf 1432213955031851062) (lf 1432213955031851062)) (node (lf 15369789635) (lf 134703328297008) (lf 15369789635) (lf 15369789635)) (node (lf 3424567) (lf 1071961172301299748) (lf 3424567) (lf 3424567))) (node (node (lf 119307817394327) (lf 1008923970718318620) (lf 119307817394327) (lf 119307817394327)) (node (lf 56630687899719) (lf 9150639008433912496192) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175177957) (lf 891795194289242120) (lf 16175177957) (lf 16175177957)) (lf 3457393)) (node (node (lf 10773132750418740527108) (lf 136350985551916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 129756332327052) (lf 9371981935014948159574) (lf 129756332327052) (lf 129756332327052)) (node (lf 2007269) (lf 7010429357724455305228) (lf 2007269) (lf 2007269)) (lf 1035927978913873974)) (node (node (lf 12550824083) (lf 8486511179185817124916) (lf 12550824083) (lf 12550824083)) (node (lf 66526426767385) (lf 137998104838156) (lf 66526426767385) (lf 66526426767385)) (node (lf 17248952513) (lf 7674728321559367811092) (lf 17248952513) (lf 17248952513)) (lf 98966247473176))))))
set_option maxRecDepth 524288 in
private def p29281 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e561d285509723163c21c85e0971f07ac1034b8b8b0a16ba57ec13d1ec126860f7827b04991c8e39287231ead267e0f5824d133b1a0c392870f0b5d26667848bc492770e1403246ff80a61bfa153c5bb0b820a9c11682a28de70184330c53d098a14e2307c71d0cc1088e30782231801183e0df81bb18b5128679f824c86af1c94341412786ae049c4cc84a106ad182e169837e894301c40358beb06d62ee2093c35700ea01c409382bb1791049e093893b02da2fd426f83570b8216f42dd829f042a08cc7af86570cb2182c30786630de606640dc81dd03c22bfc5808afd0a2a161426784a11e0a2bca4cbc207130f3d3c2d7493b92763d9c4ac8c4300de2f524acc5c10b76050415d829f0462057249dc5c70b8a07341ab81d71ee619c603a80711791088e0dc8bfc824f2fd41ab81270ce2319c26f8c230b8e17142e085bd0b76088c62082bb053e08c4119822917a2073462c81b9134626844ac87f71276161407181eb12af3d442d7467183ae3dcc620822380de2f42093c5c10b76051c1118357024e19c4638807900d631cc1b58bfe8ce3255c0938357133a2fd42518caf17ea128c1ab867106d601ac606467186ae01e465941e5842a3d7a093c35703ca051c0938071178907965fa898703ca137c4cb8c7483cb2fd44c384df12ae0d5c13984a1133e07940dc84210b7e16f42dd8b950a222e4426a84cf17262e2c24a8f570c0f3bdc36b41e582da137c2e385c50b8216f42dd81990cc2198c303860b0ce2195c7af8215053e0aa40f28511039a268a4d2c55d1eda1b5a4cfcbf5130e137c4cbc4230b7e16f45a34987934a0d5a4abc357133e051c4ab812717ea0d5c4cb899d09be2c7c619898718e92c7e0b686130332195c558c71f0cc5261e5fa835712ae051c4cb899d09be06442e385c50b7e16f421181cd130d26762de85bf1e4a26660388be6932f0784093899709be1454379860f0cb226643098c74933316fc2de899d098a26645c7499d8b7e16f45c889998c26108c6194997837216f42df8f2518c52616022805092af051c0938bf506ae17142e1856f0ace12e458f899d12ae06e40f089850aa20dac4cb84df18c5265e2df85bd171e1454379860f0cb2184c619842118e126162e085bd15622e924abc5c70b8a2c7c0c881cd133a2c7c2b3856f0972051c0938bf50b8a170c2e085bf0b7a26144ab89971332137c2a8836b187a043c441499d86ae3d94035807517f526662de85bb132e26742878998963f0d5c4cfc99f134b01c45ea4917910622740bc8916933f051c2e085bb0447075c11182a68c6b197436786aa8c2705b40c5435797ea267c3098c6b028e3dac63b816d024e30d401e80450b8216fc2de85bb17b201cc6458c9106ae182c32b8f630316085424f84a3054e32140318f2506863c1c643831d1902137c21183d9163e0ccc64743578d6a0dac64384df08460d5a309cc6b184e3dfc7b58c7702da2f640378c471ec2269461a81890106196c309863501823e1606f8f8385760572558c19315613dfe0a08f7e9f030f2c1854f6b8b8216ec0eb8f6b05453d8e2e085bd03123d7c0b38c7703ae06d24d2c5c10b7608547b1499f980a019c5ec4127808e049a4ccc5bd0b7626644cf851313493dfe623806f17b13df60258f7b87020192319c70d0c652fae03c807117d53de602286fe8c5f1c743174f778dea191a32ac71d0ca93dd638f86428d4f1c7435346b98c8e1bd435c4f738b8216ec0a082bb05453dc631a86f50cb53dbe38f862a9edb1c943824f678b8216f40248f669ed708ac15346178c2e19727b4c7270dd71c8437541278b8216fc0934f6783ae06c27b2c5c10b76088c7b1c2bb053d3d862e085bf0247011c0914f5f82da06225facbf51925049e048812697eb01c45fa46ff806a014230ec61d0dfd188e2c286230bbd3d761c783769df717042df8681808e049a150c5851df50a7e150805f053d188631086809e7f3cfc3414f5b9e8e188e31187229eb3161c2d64f578b0a178279ccf390d053d560f58f538b623d461048f4f8e2219d639086748c371c4c30d8697055d188e311870f0b613d362c982ff07993d2e2c285b09e93188c3494f478b2217827a2c6230d260ac27a1c2b1043e1a4c33ec7250cf919de33b82b10c361a5a7a0c7231e7f1c943394f3d83d2082279dc0bf043d1c26384855c8c7f16ec2cc85e68c3f187c31f4f398e4a1c3a79bc61b0cfe087a362c7250d893cd638a86769e67007400f848c9e6305c40ec81ae879f02fc1e74f2f83c6054c15a4f2d85d2001c34f871d0c093cae27d836106ed3ca639187250df13c9e143825c9e4b012c1c382d906c909862e0826904c13c8e2e082609e4316ec2fa8f1f84da175278ec06102bd3c6e37a86349e3300fc1c38f17863212b4259857a87c3168c1f0803f070e0c6278ac03f070e0c5a789c5b9020e10524c9c5010a12264a788c08f07793c3e2b4857507c53c3602c816087cf0f9c2b583e09e17117c2ea4f0997ce108c5f84f07870600fc19f82d106313c162d784951e071c4436cc7210db13c062b885631dff14242ea439d873a019277ec5850972142c77dc5af0bbe3be63878ef78e4a1c8a77ac58907ee16c2779c09902413bc65aa83ef16753bbe2c585b09ddb16c42aa82069dd7077c2a34ee983de09d41254ee783be0702772c2ff066d) (ReplayFast.packedGroup 6 0x16ec2f3425d8b8209722f2c5bb0bc917a62dd85e8884f16fc21344f58b7a13d2214c5bf085110962df8424863300fc18c40d5807a035206dc03d01b5037601e80dc81b300f406c40d7807a035a24ec57f093913ce2de84f289df16f427742638b82098a12fc5c104bd096e2e0825a97d7011c7794121808e048208fc047023d04960238124885716fc215431b807e0c6a18ec03f06390c5e01f831697cf0b6478a4be3804e2fc25eec02717dd2f560138be29783009c5e04bbd804e2ef24e3c3730ba91ad62f985d48d53076c49d46498d52192474e86b500ea39a235ace9d17aa01ac6d946698a0a1752324c64912b201c40358cd08c931aa435a8e511d0a3a4c124816d033619a43678649138e398c5ee8def01f62f746f78089007a2f9a5eec07f025204424e3c03d027e03f406a800d0126022413189c68d6b1ad43794bd98912008a5eac0fd027e00f406a800d00a118ae38f862b015519be380866e8d6b1aa45ea8bdd13322f4435a80fb17b12f764cc8bdd17a12f9e06a8089006a02bc37f821115f92f7635a8bd9011200d405846b582da01fc35a812900e234725ecc07119d52f5635480fd027e00f406a800d0126022413189c717a301c46864bcd8372393a028c04500a205742848bc984da07324e3c045049201440af815d0a12180413685d50b02158460f84f5181a271a5e2c26f15fb14240e646b584921ad40884aa78c0209b477f46bd8a120dda354c6a90d79287e0dc8e7a8d5328443548a1f1a1a01c47284a1f8cb21bcc7494a119d0a26660388d3092b335040338dae90333aa418fc03f063d1966124816d0336199438686591ebd1bce0388d388d7b3a740388d4c8d6b066c323cc3d0c8d1aa610c8e2d00e23402347c6590e1a1a3a346c6910d79190638e864083cb0e141bd400383ca000a32ec007180219720f2cafd03c919c603e80e10181199e01389988cc30b4417c40038006009c5e2400380060d92316c1d90a790d960138bdc8007000c5fa802713322fc42ed85bb0b7e2d32001c3650b7a000c0ec85bb0de50d962de8003009207642e081b5002a01941c28beb0f0d079633887868007000c03085bb0b7a017c3304003804e2f9c35a862d0f0e009c5e8836513322fc40b6800301fa1c7c32b868d0cce07945534667807a092401382a917f6085406a807b022a191c37a86670d511e1e0138bd88d6b170c2e382c1004e16fc2e08bd517b22f244cc824918091aa60cb81b91799198e20584688c87229413c88bc86cb15cc2b38227004e16fc2e08bd117822f744cc836480071ad433186430846009c0018bdc8c5b009c5ea41678dea18b2013c02702ce287a013c0271ec1059e037807102ce256462342178e061a7434d82b482cf085c03881670b7e16ec63e8c931922176c5a6416780e2085c01385bf0b8230541c28a1118fa09243c38c6b02ce32146188aa7142631cc11e80db103203541ec8089191e03c460d4167982a0e14038802702ce17042df8217142231f4124878718d60dac64382cb18622a9c5098c73047a036c40c80d5077e010403d8303022a3dd43544c31804e01c40378c470ae6159c113822b184f03f40ae4c1580e601c46454c05855629fa576c15d08c92a9e5538aec942331dc0ec800486cb092410c8a1286a30114025837a8007000c1a942cf8e3e1ad213fc5bf0b7a086e0258364842f106c10b8073197e0dac0338c14842f106c2108cba82cf01c40338c04800b16f42e08049036a00540248064800709240018005022a0d440cd4027804e04fc6404027804e01c461340278ae6159c05d8c95004e059c1398227186a01c413980bb195e052464880830432085c0c4816918b9085e2df865d0cb21b3c38686370d1e031413f843908762bb40ac8a5a82cf32bc63a8c3700de312464a80bb0ae6159c113805f18ae316c0388c72804f01bc657805f1422009c61b8f731861009e02f80bb00de284462b8c950ae6159c63a8227004e01cc64e40279892316c10d821702ce020c05d82cf0316197436786ab192e009c64c4c9780c2014c2df85bd1e4a0d9464b82c31f010b3e030805f00b2159c2dd85bd0ae2127c29e8ca30946325c1a1831d07c60ab622d8f12804f18540388027055a001c34a82cd059e1c1e39087070ab9316e0b380830b7e16ec2de81890cba1b3c31b8c5b018a03ac1e58c9f192e3c9464c842314c601cc21c8c9d08b6296a63ac05f1ee6320262bcca11ee6315a508cc95017615cc2b38273044e28440388c90942308645088c35995e287e0388c34942309cc05d8caf029231d42dd8a1104ee043c45d4a118176159c2dd85c10ae2287c21b843b142a28440ab83e3080620040208a0c954f16fc2dd85c118ea09d413c8aa695db16fc2dd85c1144e2bb413d8a7e992b01c46354c07820a02ba5fdc24904f9009e013802d192a301a0b3c05f00a616f42e0816702da2fea64ac371192932be09e8c8180de31e63388c4698eb16fc2dd85c114c609dc5094c7398fa08646134c718c661912633c6cf0cd11a8e38686a28d5b1a443564c6398660ad262dc083018131661248196988709dc1574c418e4e1a163908684987b1bd43334c338e261a5a611c9e9181b20e405388f698031b3c30a46839e8a1a0a389c7150e252ffe070820897fb07ac1044bfb836a31e25dcc2af1e921a0a5d2cf4f040d)) (q (ReplayFast.packedGroup 6 0x9e41584a11809601245084fbf8d3a1bf27dec46f092a36ce6d986de9f7709cc2f3454b8a960e9a7dcc54d074d1eae3a5842f1f3a1eaa7dbcef70bbd3eb602580490dea011400d800b09f63eb27dac50b0bd52fd627b8bf49f6713fc2ea4fb18a16177a7d7c7110cea2ff27cfc5011f3d3eb61be837b07420be27d5c4951f531b4433c4fa78e2216ba7d2c26d1f2b01140248f949f4707a405382089f4309ec1504f9f809601141d2837a9f3b012c02384289e771d2c39980a70ed9165e2cb8f3a895712ac2bd4f9b84de074a7ccc26d03a3011402481d09f2b140c0e84f8f8dc21a225fac04b00922fd26c8c46f092935fe6bf8d9081bb3e3c06e4f378b163e526e8c15b08c90376029801901ba3d0c3d54d9f9bf604bc6da4d7f9afe37440978d9e9c8f3cdc3944d919b22391a7cbc5f50bd11886310821e9f2b087c2d886218c421c6a135c58104d53e4e1d3837a9f1f10bc3a54f438096011c7c74dc58b1607bc13a8f429b2337140998d909aff04a40958d7e9f2304bc6d34f8f876610aa7c6c16f02e215ea7c5c06b00ea33227c4c16902fd3e1e2c685de9f0b050403247238e461c3a7c0c4971eff3c0c2d74f61807a3d827b6cf1900ca011c7914f6b990e138a7b3c5451ecb187438b4f63993a3bba7b0c03f07cd3d6e1c585e485bb0b742f284b506313d4621183529e930cd41988e369e8b137c1aa411181060442798c0fd07c53c9e01880aa9e3301240eb80649e2f13ec2784f158be61792784c4851e0f16942bd4eff8a0a1272779c14301220372727c3871c9d3ac62718ea984e63a960c8825a9d473cd434b4e9d84f63d6a749c46d09293a162fd85d481730ecc21340b3817200340594e7b8a1e177a734c1d70549398e2be85f71799394627b85d49c9f0b6418c4e2d8d3a1bb26f7c5f70ba936ce33d82069b5f0d8462b4da583e23c8a6b5c5a707d135362fe85d49a7307a413c821e84d709ac2ea4d3187423caa694c361085534360d3826099d711f42774cd186c2109265fc2f306fd32ee2bf8668995f32bc1044cb385c6124a657c5550b61328e2b58424994309a42ea4c9f8a46019264ecc33056132660a58466992f076c29b4c9584a61752649c273056132460d384f0991f069c12d4c8b83d6093a643c7130dd9321638985b089cf11bc2734c81808a019263ec5d306ed182e305821a98ef120c2774c7598e63ab41998ea298e70c9c1968ea698d731ac68e80671b4931ae037806919a131760a18091023d316e04b81f1023d030610c80c098af0ecc2124c498116311e09e811e8deb13e437a4099823e048c04c8424987b19740c54c3788ba17525ecc48b17b112de25a84b70af530d602f815c986316842f242db85ba0b6c2bd4c2787060c6260fc5210bc9306e01e814700c930562cf8c058be617a2600c4fb09e92fee27b8bf58a3213ca5f8c5b908292f4615281f71e450a161428064979b14042ea4a11890613d24acc2c50605146e28d80648d53051c01e86a890330b5417c46f588fa13d2123c4f709e9066e0cd824712b118d60f5824a833718d41238e851a82066c0378e628de70e0c18b4301840e19d434a82ae833739447498a110dea38b46f780e300521bcc04182bb028205b45e680430c4a18bc32a819b0c0a030c309806305860efc180849f10312f3615d814102ba041c1b88eb306663a9250fc54f0a9a1752379c0731d61091e12386f28deb050437a4a11857605046134247848e2f424cfc5b9082526660ed853a848f01d41234725818631c408947158e2a0a72386c0ab0c1f059c308424780e21c320cdc16d0caa183c0c4819b042a091c14e472187160b4418c471f8b0215f4122470d9a3a1c3431a81411f091c7614f829d0b3e1c560ed85e48e1b01ac6688d1d133218d40a0816d1a5206e458f870d0dea33aa386cd29037206643328633093e01e46b5807f005e1834161870b01fa340406183bf060235841c1831e8e170aec0a0815c8e13051c0e7c08901a9072e0e785d303951c16081815c8e030b441a082f88def13ec2ea42d78d360ac216ac2d705aa15ea37ac10300a119662f986498b3e179231aca110006192410a86350cb21bca028c03500a1196650880030c9208540b686591ebe195c5588a1f0331196610a816d1ebe195c558819b033209245e646359d3a394432c8e92860b18d418246ef8b16267a374c03f1e2d0f861f083e28dcf0b6478c46e58b823c9a36dc7150e111b5638a86e48d5f1c54357467f8e2a19fa31ec7150c791a7638a86da8cd71c84335464b8e42192a1d8c70d07611836386860c8c0b1c74302469b8d3a1a6a345c69d0d1519ee34e867a8da71b5436946b38daa1aca370c7010ddd1b7638086e68d631c0435846d18e021b72361c7250d851b3e39286e88d7f1c9437046918d221afa360c6910d811b2e34886d08d4b1a4435246c98d9e1bda329c6cf0ca5186637a86188d8f1bd436346098e3e1822350c71f0d41193e38f864e8abb1c2c2ae46c38e0a1572219c6c908651afe365843287631afc1d846c18d860ec230cc6c10761001e30c80068c2b185400346118c22001a306c60d000d182630480068c0b18140034bef80923cc24c9c5051325084e2c0821289e316f427841b5809206d20d6c049035906be02481ae836301240d841b3809206ca2f6c5bb0bd917ae2dd85ea8bcf) (ReplayFast.packedGroup 6 0x143e2476180e2088a26fcf61007e1d8480983211ec21d8402e83a7004e0c9c80a8a1f09be4014038806f1ccd1d8619087370f160fb41f982430f95088e66b822f1ec20c8411187610e6e040c3c383c10f151e1e01f803d20351d861908d4517da2f7402e83a7143e401403a8d208447335c1178f6100b600fc01e80152042088c6a28d651a0a0f2c3c3850909f60dcc3b081af1a4a33523c3cf6117da2f7450f87c51c0a078c3c84223845e088c66b42ab80ba016c00b827f1ee6000a111d0211ec2016c01f803d002a088c5ea8be11a7e33fc1e182ab0baa142427d83730ec206bc6928cce8557016c02c803f0b6e18042f9845f0f8e1e4468d83ff0556402c39a42239ec20f043d44005871e017402d805904820dbc1b881d50ec21f242ea800504461e1a3e4c5b70c0217cc3e387910f923bac7b28b8aa0431734802846499af08bc7b08321007e00f45de8ce319d22eec66b8cef07960c94673836f20421e443c583a503c61f123c5c32100ba0e9c3e0853f07f21e2c3e350219ec2017401e8e05074e1cdc50f82bd0211381630085d5057a11925f1c03f17c6408470383351c094086196901f8656383a5f1c03f17c633a280ec44b1a3d406e67f8d1b0786112c3e05019996a0ccc65250178026002413780aea02b09046554ed789361752117ced70a9608ba757c78d03be1ee260ec1911dd1152e01f80711d5e0cb475b422f9dae152c1178c1ca017352c11882a4a00b040c009800920094026134811e9ae700244c24d5d8b16351e4c38f3c9a6b084469a4d25837606fc6924d358026002405b4241802e00242bf82f8845f00fc6ba8d671ec2090419483251ae6357411785cb0b9a18042fe87910f8a351c1b881df03aa1d82117cd7504823d8469a805908ca040c39a83ff0f8e08bc0ae5005842202ba76bcc1d1c23004c004810501613826009800901be02c22a5c54b0f59376e3888cf18cea3cf260ec03f1c1233c4196832706560c846ed8e11183a2ef426f4ddb99e20cb41958e131c22116c0378dda9c9716b46d1c6c30e1d2f8e677832919d9152e2218be30ef2368c2a58cef1c96041c769ccdb00ea338a725c3210829152e6d184430ef22f8c190803f0a9640246b24da38886368a2a5c3210ef2402402e832117c6392c1d3854b0ef2402c6bb8d3309463a1e26287b2867b16cc19e86b38d661c62725c3930ef2392c8058d709c8311ec24e4be386421de45f1900907264054196900507260c847209015065a0c9c1c983210ef2005c00484c50fa23a1c76b8ed10a963b4a743c32d094601c474350158ef2402c01f901380e23ab2802c5b30e321b4c03784569c970c843bc90089bd717fc7ea4be397c600fc6f0c0711bd92f8e1c98be29baf01648024be3865a2f8c1908327183a373e26f8e0f1e2601bc6eb4c1d802e00242bf82f91839137e02e83a70a96137c28ac0711bd5137e29f836706e2287c26f851498d7041c7ff44df98d6137c7ff81071af701c46f94c6b80b209b40b080711b9e01a46be451580e2378226fc4df00e237d226fcc6b0946016c00a82cb0a2a137426f81af00ce35ea6d1c779201536566ca8e4b025e368a6cac13302523652808c1031ffd403e2c285dca01b0d84277500b87f21ef2804c1050829401e190840ea00b041c0b14f5784ee3d5a7d7c2cb06a53b6600b80091daf133c17c4d0988da124a66ccfaf0b65331e6638cdb198604ac66c4cc7998e33240978d08998f04cc0948cc68ef316e43bc4e238cee2ff26ddc6a10c4d354e1988e349a4700fc691832b066237f2691c03f19d20c8c6734799885a1e623c5c4d50f89126e00b800909360be23bcc7791a461e2c01f8d7506563b623c5c4d904861de402c803d00260024397823f0476058c3c58e1b1a42038c05a8dd88ef3090c26c8778860307a41804d238486348a695cdb31d25348e2dc823f00ba01640b184d909aa0e9c3bc8d7100de39da3bcc7790e6133e67108d2b01ce396266fc03d1a66388c0738e5a8f3700f43cd8cf901e236ea3cdc0eb01ca337a39bc7370f361f041fd87968f370fc41fa879a8e6f1cdc39783ed0e691de63d683fb0f25090601f803d1aea341c1e28d66845f00f46838241045e1cd43bc80e91aa60aec6914e41807a00fc1f3805d074e3b7c7208ed7065a0f143cb50038026002405850018baa3ee602e8fb89fff01640af4ffd943e0e9a6a9c03d1a0e08646a94ffb84f23d1c7fcc2af1fef1a6c396478b8f361cbc0aa878a9feb099c2ea4fd99fb21cc22a5c05d0a953fce2ba857902e53fc60fb8fef84d2097260fc16903151a8e1a982e90d461ada1c5c38b06311b262f88c1e8d7716842f3451586aa145436486ba818b020c0624fed876a0b7c2bd4725810604a407087249fd705547f4cc9d0b65306e60d8fe69fcb32641584c1b9fca160c7ce83b30172196462b8389182a05140ed8c1b07d200fc0324c1b9fca19641c48c1503b6306a7f3cb49085e23e27f2c58916753f8e2aa8553084e1094085834f049a3e3c2704fe1853601927efc9e511e6029c41a4fdd8bfa0e942344fdb807a056c0844fd98e92029c3b54fd78e221b642494fd58b8209942ea4fd38a3e3f462ce85e49f9f169c2bd4fcd8c023c7a7e5c46f09253e5e2d082891f2d3f261d984251c9e0fa27e3c1411e313f161b0837c9f87143423984e09f83))) (q (q (ReplayFast.packedGroup 6 0xe9c2a5807517ae287a2a5cbc7143d0a9e02d8059054e000a1e2c4590ba9072602882bf0392009c0838075045d0ef6118829c857f009c0838051064e0afc03783bd06e201c472f43bd80de009c083806700e2367215fc051004e0cac083807100de3992111c3bd0af5009e00282bf01c6014404e803d004e0424111854a86df04cc0948d9684470f2c2db402780a20afc00280e31ec2009c39a83cb0a95009e002809d004e3f6c7b0814b00a20afc196854b0796088c3c885b30e361a6c03882b484470f2c3a64027800a0afc071805106de009c1e58f610e9a1cd2013c05106de0afc196800501c60cac04e803d0ef21cf408483c504460c841968327202a009c3e543c580b20af40b0436f857e01443b0832100ba0dbc76c83a686df00fc01e83e700a20afc195832d06de0f2c76f436f800a0afc0718051065600a4196807d013a00f43e087350b66042438c814b0da6115c63a84310c5618c215fc2bf00a20f141b7474d84861f1a2dbc03f007a1f1215fc2bf1a4201d46a242bf8b6e0afc5f68bdd00a20014190805d0e9a0e9c66985ff057a4002669c00500a20afc3a68f0c97ab17c42ea474d80fa016400984431ec235d41e58c750c721b2c3a6843d082e0484687812f084633541b58d6c857f2fb45ee8051000a0c8402c80df01c234846698d5b064635c40ae82bf057a2f548004ce78ad615e41134cd3864200140708d2117da2f7466982bf057a3b5a669c00501be0384690805902b93336329818298eb0f2c06142ad986616ca028c051007e0ab463a8ccd1d5a0cd4755803f06e2019c6d64c7580a201cc63a4c8380b23e0a63ac051190600fc69f8d248a9b175415e8cd2855b320c028803f000a0ab467381070a9a038c398454f83be0ad22a6c03f007a354c71c42ad807e34fc63a854f055a15342848bd51d5e1d725eac15b046e3f62156c54f007e2f541568d3f1c0a33fa2a7c03f055a0c8402e8fb9074e33fc2a782bd1a4534fe083845b1ffd0ab619082ad2031348e01f8bd50ba933fe01f8cff00e231d267fc45b1bad339e673833506663b32673cecf06623b52669c059199f041c0ae4c83807e320c7308ccd80e20142641c06f00a1301e1c98c06986f0164009800920122612603c1330e9d267e19087cb80ba3ff2333c5630849014602887cb007e199a3e5c03f0e6e3594083803f00b2057c22d8d3f00f2358a3e2c3e70e691cde1f5836f807e00f41f387a880a300fc01e8cff00a20dba359c2bd02b9014602883bf08230c844cf4051807e01440838d6300ee346a028c03f00a21044333cd1b007e145603a8d3e882300fc01e8cff08b60dbe6b383c31ac901460288243007e00f467f836f1aca0efc80343398b5a1acc19c436f87860fb41f987790f95014619083bf007e1cdc2088d64800b001428a805106423c4c6be8ed2845f00fc68c8d1f0646346a0e4cd3d0646350a028c51506de00141178059007e1f1460381c917aa346c674810708b630dc6b1805100da333a0e4cc0700b2199c0e48ce71a32041422d8c371ab201440368ccc8393072422d8d150392116c66d810508b2199c60387bf0baa320c7c547bf86e63e2a0e4c3230cce301c02c87bf1a3e041461b805119a601ac6a140519ef2072402847c58a2a001401f87c51c2233a24e3c459138d320e80b8d728f8b052c28a8c830b96119c3e2837300d2330a676c14b1f1601a46654c83845e0dbc28a8005180e199c64185d508b238443dfcd2319d9199e02e8059007e00f400b80130ae2159c2df8bc104fe3bec1f483cb0cce1efa603c013001216046038bba9b9f3d942a14dbd807a34d60348cc4990701d469a8ce28a2b14540028c831b7a116c037803f1c2237526dec515000a0c84037803f1e2637546bec10517e1320e64183310a2a00fc6924c37a00a30da6bdc07100de3982692c0711d55320e28a836f007e320c0398ecc990700fc1b78515000a37f4082832117e20dbc28a803f007a38d4002845b1cde039c1c78dfd020a0fac19b85b90d621cf438b85b28a2b145406f832b064e0dbc6418d250a2a0c9c1b78005007a116c6bd8dbd01ce374a6bdce090a29349628a80df000a335e1908bf08a2b00141b783270e62041428a4c83a00637fa639c43d17c71b2c31c436f800a38440028be306de31cc676837108b6330c0348cda98e72f8c0338bbd06e2320a5dec0711af90dbe5f18bbd06de0c8412082e3000a0fac6e78c72990701c46f84c7399da0dc4661806b19c52f8e1b7832b00f2338a3e4c16903111f1670880048f17064c77447878a221292382c03f007a15d42b483e889bf144413c8f8686df0014708803f1bc233a2002c22f000a2f8c1b784df0b6f351403c8d7089bf16dc7b0832106520f0426f87370f82040c80e44df9ec2137a2dbc03f1ec200f46b18d6519fe11241e187c109bf118423185b702061f1c1ff873486df3d8401f803d06de137c19a8e3901d60f0c39a824302061f1c23183f90f81137e01f84df202201bc73a44df80b2118423186010e090dbe196832b044701c475a4005807a088c1b7832d000a01c47184005845e0dbc11184df065a35ec1e58321065a0c9c80a80271ec2408450f87c5000a1d860388c7286df088c01f803d06de01c4715436f845e088c26f80271ec20c8401f87611bda31d47568c8320420dbc1e185d50a9e) (ReplayFast.packedGroup 6 0xb5e16b872c97a304845e847798ef217a271aca4304f22d32717c1f70522096a715c269039932862e08ca09c5316ec2cf857a9c33168c25c4e1784da0752708c21b07020dfa704c061054937fe0a887e49bfb05346eb4c858d0e16146424df184da335a6f7c6ed0d3a3f2a6f6c2751ec537862f78c309bb700143d24dd784f23d8a6dec0050f4101760878c8a802f005c02e4dad8afa17e42ea4da3876a008a631cc630b59367e2c882790bbd017602e821a8bdb0a4c2f64d9d8be63f426cbc3a50bfa15426c2c38f0a8535f63008d2e80a311cc2c380508bdb16842f64d739e7e18d26a9c27717163ce431a4d4397fa3d3c5c54d3f8712076469f4d418b3a12e269fc1b50042086a39ac5870e6a3f0a63ccc790e5134f60a18d35812204825d2cba50b6519de33b8f3c986f0a1c61b4d2f87421182693c5851a4b1d843764d239fda086a68ec6eb0df6150a68cc58d0a22177268bcb6d0a222d92592c50f0a262c9268ac50f0a262d9a689c3ef07f22c22156c2ad0569344601181ff076f0edc2bd4d078d9217c467a4d038b820a5c67e4ced84d217042fe8cff0baa3f1c6764d018afa37ba67fc5fd08cd33f62f885e919eb157c2ea4ced8aca3fba675c2770bbd30de2fa8c3699af15f47424cd38be217aa665c50d16d51c8e39185b096530bfc252441188222ca2664c50f0c452e461f78b90998b376c7774cc18dc21cac2ef4b9197223be47774c8385ee127263cc713171531d636d86ec980f0e942308467180e31ae0ad841298ab14447c34c53827a01923b4c0050ed131062c28f048e8f00143a34c3d800a1e4a61bc5eb0bd216743154c318b3217a2614c3ef105d301e2a884c30c592fc60cf811b00c92fbe13d89a1089b31042ef4449889a112422a8c54978314447d049c78b0a162c4db444d98a61134660499f87fa3faa16ec3d705b91f2e2c88e9c8f0f16343c346a3858e1a8a153c4fd054d1f1e0158f888f8b17cc23247c184f23d1a372c2650dc90a262fa82888e9b07c43a647bf89f233aa3c8c5f11fa513ae2758bee8c7f17bc31f47798ada096a0e1c17903851d8638985ae8e9f067c032428985121aea3a6c26704b51cde006801f05f11cd664385b08e0b151c7b285b28d7307c4133825c8d670b14183462b8712076427685368a9b05b40c7454b8b3e0ecc1ef45359b3e39521b7c36f1f223932299c5930b12163c5d6449b906210bc3ef445d88222c9c2868b2a882314442878b2287e3121c01143bd85a21bca1c9c5ff0aa10e2e163835286eb12c41c54373854630c414e433d89f612241af84ee856f14cc0318534854f069c0e642418a22177c394867f0daa08742ac84a6845f00dc4c240c187e20fdc5ab406d82be3f340ae405b8b0e11b47eb85ae80a3368c2d740278946062a002c03d00a2009c002805b065a0c9c1958e371c7e0dc40338d8c80b700f46828d07078200f439b8d04800b00f4013805100b2016c0368005045e030467b422f86420c9c120803d178201747fe832b007a016470c80c1820e057a002c06f004e00f4036805b000a03046818393026a1d3a060c03d177e2f044cf406d80b6009c028803d18d601b41938cf700ea33ea036c05b18d600f4013805100da33dc67e80c11a060dc469a40c1804e00f400283930182331461b8cf502521d3a060cc07000901b6635803d065601b401e8d3f01820dc4037822e818300f40388e2880b7009c028805b054e0302120c03d048230a2153c32708b600f40378e1706e208be0338d848183016c22d803d004e2f040288005177e33dc68380c1078a0a9c1178cc4854f00f41b88c3719fa0dac67a82c51a0201fc094842306a61ae4089422f807a009c02d845b00d233da060c45b007a33dc1b98dbc80b7009c02d803d1a0601e467d405b80a2009c195805a80db01bc70c405b807a01c47174027800a009c07182b6804f01b40608027000a01f40288321056e03842dc8cd70822016c22d8d190e0a0b140188d150f7e0e9424e82a680b7009c0608411007e00f402d81c98ac6157c1f4405b800a009c060806d056e038466b8411045e1c142dc81c90642017402d803f067a140428284fb09b6168c25c85391906305219ec45d0a990ade060873080db030401383eb000a0b8c03685b9056e038439e833d00de0ade19081c9004e090415b85b90182016420a845d09360ef215bc06d0182001439880e31a3e0dc415b42ab884e086a0e4c2ab18f101b603b83210182009c5f8806d00a20cac19080c1004e072422e82410a960dd403c8cca8a970aac02c83bd8d6617520e4c32b03910afe32b8188854f344c26d849f077a3442060c027057e0304153810700ee07221dec16918790a9e1538107009a01a415bcf8b1a290a9e08382a706e20adc66442a7820e347c03a8d42839301e468a40c1857e009c08381c901820a9c1b58cec856f01d466542a79a2a0dac7c540c180a2009c15f810701be001415382b70596030468c80751a79030603e8031077a344c68b80c10c6218240b48d10877b00c403e80751a7634bc06086310c1205a469342b79a3a01d46a042a780b6016415382b70a960ef400482691309152e2e9837c854f0a9c01382bf0392041c190854b0c563ee41be462b854e041c22c862b0baa33b43df8d148c57173c1be454b8a96271c2dbcbc700ea2f5a2a5c32100ba)) (q (ReplayFast.packedGroup 6 0x40b60b5860d0cca065a815c155056940a62cf8bd49eef3ddc3084f078afe11ec783502783be186a7b5cf6b0b5d40962c585871491408e2c885dea04310b4585501d96b20ff441f42418b22090280dc1e90b16087280cc58714113e4e022804b00ae3e4a689c4730a1a1b7a397c0050e5d0fb680c8d1307d906a60fe825a802b00540b981a900c940665998b5707e62c321f6cb3d07da2c5a4f8c5850b16161c5374439871230da21bc4730a1a138a21ac43713fa10d44fa4437887210dc4f8501784ba097c02481fca02b011c024825e83fb07f40ff8022a02712040b94a258b16162451246e58dca2f52708ce1106f940460ef82ae94ab0eac52a500b83b2179a804c5890b1629525eac5f5050e17a227fc57f09fe2f52803c5851ea540162bf85c103fa12042bd4eb188e6144c7588f86a0073fe42ef422d850207dc113822d01ad40067b38b8a9fff14442a14ea583ee3a927fecb8b0e1e3bdc20c85dc9fdb07dc149825c9fd707dc149825a9fb72d4c21888f69c7305e42c28fda986f17bc71c4b9184ca30dc2fa8b909fb73c4c5c54db38aaa36ca7ebc9491f461fda7e9c50319413ee621888a29f57029c0a6867692273eac5c4842f12253eae216843112193e46791825d03ae06ba7c5cf8b113610bc4fb4f8b885a10c444c48d791aa10b446b4f898aee096a7c1c3eb0b653dfe78185ac9ee7168c2bd4a03940610c44504f4f83ee0a3c12d4f3f84f21304228844505623fdc7a344c184f23bbc6eb870f088e3bdc7a34017802e1304786cb47085e23da00bc4d5002d3bee21789e09ddb144c6038f691f0d3b7e28083929a0725cc21689748437140c1c940179a06130400b85f10a02086c67e461b8c3616ba681c4cf1a053ad65688e65885e2342681c4c11a0638b65a5842f11f5340e716846f1a060e942fe834f0a0211841f58e650b0a16c438886eb1df539962608e4b969a10bc47e4e2d8982341e5a1842f11e5340e2608cfc84c707dc1314cfd99fa10bc21688f0860309e41804cfd968210c4477460b9efe3f2a10dc3a50435005e28084c1002e170402582691a0e33f4681829500c9086e732821b0c1600444c24d279a4e301a2eec5130b1a1772680c1e91c9533fe0d7825a97a304845e8825e898314042604b91850e1de2260c4cf09811b7e17f83f319fd132e37686d50949130626085f11d6a397c3c88b91099625ec5ae8b651926292a265c5f10996142c72f87910b820d3c76f8c311a02094c21383a91dda07a47868e2d16b611cc36f4f0d92ee25e423786df8b2a1b7a776c34f128638b45234edf869e3b7c7764ef982360a5c213856b0bd13b7e7168b5b1dbe2d82716c46f02f213847168d909dbf11cc76f4eed92ee25fc4bc846f1dbf38dc64384e09d6b1304265850b0f220d3c4f489e708e6138437687130f22279c71b84d513d933fe67f85b09d3b1afc3874cff8e2e325636e84a4992705e42368c759f5633b2620c14b19251ed623685871e091b7e63a84e089cb07a42ca86c2899717c42e08cd30bca15ac2af8c95084d13065c8834f0dbe13042bf84cd1bd6238c47e887b11ee225446884cb11f61ed447883a50bfa118467f83eb029613923dac34f0b0a0fe42d887110dd6301c25d88f489831b7c5c8834f112a1ed447e887b11ee23cc0bc846f0982125475a88f48f6b1b7c47b8b910dbe225443d88fd11e6310447d46df899e1b7a3aec43116ad1b7e1ac8b911dbe13542fe83a508c20fac67f804b069e1b7c776875d1df205e478687b51d3a2b62786c5fd074a0d3c7864ef9874a33fc3d88e9d15a91d761d28cff0eba3a744af4eed874a33fc3b58e9d139d1b7e36f8eed1df225ec5ae8b6f02f216142d88f138e2219d410385591e093be60a58ef909ca2d840bc8f0d88de364436b86cf1df713845d2c50b0aa113962c285b10e221c6c375869b056a154428584e109ca15640dc8ba49df325fc2c285b10e221bac60384c512f13bb636f89e913da3d2c38886eb180e13144f346df93de2dc44c08b6316ee05e46c886df0da219ec38b8eec9dbf2e441a78ed71dbe3b642188b53169e25d40bc846f0982125475a8b509dbf2e4476b8ed908622d4c5a78b5712ea31060bc846f18813b6621889e29daf10c45ac4ed39ff2367a75ac6d70d9e301a757cea304153a761328deb0aca0564032839305063a72755c3a508cd3a760ec825a9d0b0e942304e6f8b460c441ef4e398b32179271bc5870b5d34960bc8ced83d2081a66bc26519ad333e0bc820a980f11cc28984e097e309940fb828104b92e462e0834f04d234045c885f11cbe33f46818ca10abe15fc2f2850b1c6e1ec43da87bd0eea11bc2c58d2509c12e4671583590b8209a4680804b033e301c21888fd11f61d240328bf11c7202e4139829111da2e444554c07809609a41ae83590b8234046768e6f199e0e942fe8fcd180e3c041c984610abe100c05c837517e200f41f44ced8b8209a468087bd19da2d5a667c2691cde0e942fe8f0108c233fc213811b199d39be0d1819f03220d641ae8e6100960d3c5ac87ad13c62d4c2c2806500462fc471c842705220ea42ba8a45190607a45a7846f18ea139a676c3a517e233b233bc2790ced39961c083890aa139861dd811d084d1b962b686e49cbf0a4c2d085e89c9b17040fb8f089c73109c2bc8fee9c6f012c1c481db00c9) (ReplayFast.packedGroup 6 0x37827e2cfc51dd144e62158c5d07d144d60ef9134a26f077c2d787170e36187434d91358a8a0abc7ddc50b1f7544ce0bc8db2a26314941444ea786623a9a852d0a5004544be2cf85e8a25b01c4896496192d2258462a8964a25b01d403c8d1ea25716fc2ea512984f607bc12551278a1e138a892c08b011e109a6c7c3a506ed2bee28b8c76927701240ec893a950304cc0948d8e945b2bec540827b14593d962f482b69c9307640da4dd987060c725dccee904ea2ee26e4c5f521b617a26e1c55b07a136867fb8fc097f32fe4617813317ed2fe6097812917f1364e6c9812f025236826c9cd93026639226c0cdc91b0135e66e18d789b9b18042324d839b06372c0958dd89b9337540958dc89b87370c0958dcc8a8f3d942a34cfb99f603cc0738e3099f7449467d4f759eea044a892c0e91a89030e04180c2a247020c08950bf9f1a06b212cc14504b2026248ac34f084909360f7824c8403008400f820105a9234e04890be863f0e1c16c831e904320840aa81510fc12086410814f11a5216642c8af11052053c4704859a24624540a68858a24705540a887e8a21313e4884438b871641aa5e4c503179144663179119075a1812890c6330c1a0eb485c40fb81f6447e04480d89e27051c06d4db39e26154c6d94f139e2616ba88ec3af0c11446e1338212a233030c11051178af215b41f15115a0f625fa7dfc5431f7e124a889c6dd0e5544461dc836386c61092887c50f21d5443603c85448c0f31543038e92a1d71b848754f4784da17fc1604d1d9a3a1382723c5911c8e3d1a7bdc13d008e3dea1e1c2c700661842181c3c321710b2e1658302836301fc0894171836206b40b884eea2170b1419282e8a21311f42785101a2021a521e5c03f007a386c1e58e748eff13243bf473b89ae1cea883c483192144160f59006a20709d487d402782d2009a880c68521f543fe3d690fd88621d225c8c501172143ee0f5824ca1f3042c4d050f78d0a322a87ac59f007e00f41d983e89ecb3d942d750f381c20ac2878c1eb0d8543be2f886baa1db07bc13a821ca1d7412c7e2c1910399323e1348c8e992313f4648465d82d219743e444ff8b7613fa69fc509190513b62768d3e854f09a41534c3189f63f12182c5ef1861009e2518305004d43a62f98466986316642f281db1861439e0a688b4a1cb167429885e6a1c7142c2a150e184de175286fcc9d0b5d0ace0ef82b2a1bb07ac7a9c0a71ea5327e2908c9ea1b70a3414580649d473a8c858453980be018429c50d9808a012c1be50d7808e012c21550d59c9e309c1bb50a5a1424292869c56b0ada026a868c6450c660312867c481216707e40b94b7d8b0a2df2400c27710011a060fd8680a11f42cc583503b8b4e40ea299c533211d4336112857aa19714742a850c98a3a13c20e0c1930381431e0dc82ae876f168c1db50c5808e012479150bb809642ea861c27904ee24fa860c27704993f3e1d98fcea17f050c06b40d58286024406a50bd828a1a0285dc2d3004542de85b8dd919de039c6e050b980fa030a85bd0b71a0a03b470d50b781c2038c6904a5594aa296a85ac1d7036909fe13f800296fb14cc5be453d83b614f2853d0a7134d34e62c88d38a1672afc13a8a78a16309dc15850af86ba0dda310c5850c423d2a84ec5a5214215ea50eca1d213942b613a8ab8a1570b4485150a9812a15ea853cbb303262afa852c5a7076d428e0f981f5004542860fc90a087b7018418c43d587b60f542bd50a183f6008a84fc82b07fa2c3284eca8504f628ca1fdc83d07f62d5a559cab70a262aca843d08715b93d361d5843b1e99426e13b824aa13309d440e509794fa09ec5114a1d84f209dc50e509594a22a7c7748ade811b0234047857aa12707ac0f48a14a12309dc62a508f8b0e2dfa80cc5af17164062807cc79201d188e2f1857a850b09e4311428385060a12846cb3f107e0fd458c508b959e2b041fa881e9d533aa473d508987ee20ea843cacf07ee207a842c83107ee2cc2841c279054142064b583ff0fe141fe58983ff107141f61ff882ea0f725c41fb87f0a0f32ce41fb8838a0ef25c41f9896aa0eb2c4c1f98b38a0e72b041f98acea0e32cf441e83f5162d41be2c2858b14ed2df62c68b7ca0db0b4418d506b88de1382834c3a106990f3e21d83ce9d533aa4825506784f20aba832c50f1ece3d2a1e7c3ab079d418e171805a9653143459450618be6118282fc3a10825400e0ef9002a0bb3fdc2ef505b84f20b5c6cf46638742198a64cd0591931402e14a900b04b541661cc806486230fa41888414a0af0fbc59a4db39b661252242c5a30af60fc624283f08e471614391505583d2164436d50538a020dfa6f7cdef20953c0e78185b29a03162c68050518b5a3c0e7818d90979b17c45e64fb79f6e1be2769c2790a1e3b4a7fcc1df1ff1413e2878cc0a09b11b43834cc19982412e23784e2a09333b47d4cfa91b21411e0f4904582f23ef210bc2170a8d410e0ef8eeb208340fc1574ea39d46082231dc6750c7502d601a80b49a27162468943fb87f62c5a81fc61d0d3140f62ce85e68c7f142c139863e8e9b09cc0c8874c9ebb0d3c7ae503b876a15ea7fec50f2001349e7fe8d26a0730d3c1718376a06f143c6cf4e699e4639a412e503583be1512819c50f03be4002818c7170dba129a817c50b0bc9)))) (q (q (q (ReplayFast.packedGroup 6 0x12402586f4861b09bc0e6430984ee4174858430783da028c104430384ee440485842cb8712266215dc34f20d5029625c84da813f01cc0388c888063162c4c38cec805315641034015802a3bc41f5857f0abe16042b18fdf1fb200a401882bb22860ffc1fe809f014e238c47884c90596135c47a88fd11f211b471b87170dba1e1c17d83de813f450c10a85811fb215fc7ef8ef1112a276c4f180a5013e132416589e713de40642c3846d0e221c5c36c86dd09ae27ac2888e930f0e016c25382c50cb90aee00a858105761ffa165cc1520c20a6c14c839c857700543ef82bb058710c441942bb802a00a401883eb05760b0c262883a858708ac40f91430b023f642bf8fdf0ba2173c89987f1039a0644161883f1716354c38b8815221e0a9c60642c3982a1964830829b12750aee00a87df2286028c05485810afe3f7c41b858708da16bc38886d91d26016c10281770e0e10bc16480ef8d82001a03ec9a5092500c600a80290b02450c03e80310ffe03941fe80ef01e2278c2be8581048a26bc2b285d1177e2f1c06a82bb182a09745ed89ef04f626f203ed1430fbe03941fe80ef01e223c445585650ba22efc5e380d50e16305412e8bdb11fa09ec4604031802a450c01485810afe3f7c05380a9014620142c58031105601f424f8db302ee0b0c305907f1b5e126a161c33305ca2f3c3048657183d01f641583f9106615fc2be90c509b5010e0bc8d2a806300542c0857f1fbe450c05381e90b1617442e784c909ae20dc41d85af22661c443f88685039a06447b58c0d054e2054098824e8053160441788ed014e277a00ac23d002900960ad8dcc802b037c0149147002a0094018807d0586010c3128655046215fc2be858109b6127c1658b1713b62c3c51a858b03d216bc6d987110e1e05dc248867d0e0e307c04091188597127c6368c1f18bd0b0e1998335195101f600a8029006201f4099c333019701c463f407d81be00a48a38015004a010c31486c700fa0e0c2008443074d01f600a80290062451c01280df0afe15f48a580430c4a1a9c32a84db093e0c246378c1f18c100c68a3802501be0fac2af856305c600c403e80fd07c60ef409983070c4a0cb43178c2b060632da03ec37100fa0cb40658c4d00d2302a065c3eb0b920e0c23283a680fb0dc404e83eb02120d9c06f856300861894353807d077a032c2128d3517f2238a03ec07d00d22fda03ecc0b0596303a018c03100fa0cd4161830787d6157c2b180fd07ca2c22161c3eb0abe17242be856308d20f7c1f6407d81be451c01282e3006204cc3128cb1065a01f2018c3eb004a17242e79145006e0dec72782c308d200c4586833518a201a460842c381be03f41618335008618943178655060e42e46104307893e01c460f8c68858730440358c888267010c19a832d00ce32c46528371181501f6353857f0afa136c24f8308805300540148bdf1796451c2bf857d09b6127c01280df07d62f3c5eb81690316195c32d865f0d8e1ab409982c3065e2fa403e82e180d62eda03ec3830b920e9c1b58be5058e182403e8bbf01fa1192161c57f0afa136c2588bf317ae2c5458484010a820c5422183a717d104ce5ef8be122961aca014cbcb228e00542bf857d09b6127c5e78bd702d2062c32f86ad00d62edc01b80290e022f82014c029064a0ca45ef837117d100a62bf86b3060e2f7c16182f8804b00a40178bca802b037c2228133002a00941f585c908d223c4018c3eb08920c34628402586420d0c1a382e100620092170cbdf00de312a012c02517c201bc6264025858a0dac17486270d3e010c35382cb17c9005604e83eb088a04cc264823102120c8406f834108aa0d1c00a8c4d18961d3c5e3401581ba00f419085610aca158c094839706d60b845e1814318ba024400a8023004a189c0218bdf17ca2f8461782cb0d4e1a7a313c6250c4e1a9c3508c2f194a0b2c6534c2fa2160ba41638cac978730e45e18c3b0e9f00c48858dbb0085115622283eb046204cc26483410642037c1a6836d08aa44b45eb44558052010c31286a708aa0b2c0398cb088ab01cc65c434187d6027408480dd007a17442e7834106860ddc18f8387019630fc22a8c2f039a1d3c62e4c3f978e01cc6284c2f82522f0c0398c3e88ab15f41f585c908d215fc2c0830d13c62d5c5a7844ba26625d2186c44b08aa32f2099c445061a04ca5fbcc4d0596313a187d13310f504ce2e885cf178e2edc0998bcb03aa2f5c0df887a861b02741f584450462042406f830d17f22fdc01483210086189c7b7807f01550c3604e80dd007a0fac2af856302863bcc62e809107be0c3c18685610aca0d0401d801500452fde617806917ed2e0623684e4888b11141f5855f0ac63cc2222d14f228e15f45c08b330296157c2e48acf167a132459b8e370e1e1c6c77b869b056209cc2f48b3f088a34628a7c3eb0b9234ba864c5610b9e43228a3d147218b0fac2e48e8480ab15942e88055218a0a728a6c15708c9452e8a58ca5065a2f7a8a5c32506662f828a3c4d7228d45262c590dea28f13148a38e4f0ac6109467e514787d615f41f6855f0ac60f7a8a2c57f0cc1450e2be8581228327b441e80a711f53bc62c08f3a8197157c2b180cb07c52e062be8ef1170144fe2d28226a27b13f424184f09ed711cc2868f6a8dcb04f4372513b850e) (ReplayFast.packedGroup 6 0x15942b98579182137fe2928f169b43311c23143cd875610ec1e64a598b16161452c4d8f8b1a4032314c35d0c5132fe2828cbe8a3f110c28f4ca98a1232a202ac5f11b41014e02980549b1314046c741b1825206c25bec5d716f914ce2d585328a5f17cc2974afb89ee2bea6b1c5890dbd0f3e2c783ce9ab316fc7e74d5789ee432a299c5850a6532e66c49070945b31cc85c43bd97ce0ef41bd432f865e28b41968329064a3562197ccb91aae0ccc1978d629aaf3b3419a8d56997332e476748db8a0a0e841798376904717f4742414f9046053c0aa88da904737fc411510b84ea44026c0c0bf1b013ece2bf8fb2a20307bc2cb4f679ece16ba870c511054141f6191907ca19b14442c68f8e9a5f102c69750c584e63fa2861c275049a04a47b150ab870a204a854cc151026196284fceab074a14042fe909982ae327c2a8508f986642c2755c5fd1d5541f623684a4997332e476a505d85f200dc1bd5041972e043c4965021a0422eac2898baea043143c2888ba6a0332eb45da850d176540362398513094d3efe1b08425077602c47dbc0391f6300d46184f9ba2261e1a7c9c4f509de14ee0ec853a84d718041354f8f9f6e150a658c511196136266c483f320f9362641583f7161106ee01c82f8809b01340dd8d889f0b08c411480b28c7702fc31d4f83835605ca7bfc42f12d93dc628890009edf10c443d4f5383de1c1a7a2c4c7152d00a60bc86d90cea00a424a455388d6154c7d884f09e8320a4723c5751a51111e13b8f4b0e461c6c2238e468bc309dc2c28bd90bc21c8c39684511c8f1a6c85847259c8e1c9c39686750d0a1a6c3928bfc97b3111c05c810b06051c9685887252181091e5ec82469e6300146ed82a10f4d3bc607380e919a93bb605388d09873141461c4e258c0217e4122452f8b3a14bc2f249978b0e265a70ec03f2155013602681bb1c3a06fc7124ed185b60c5a751c00f003a02c274ec0391031394647a8837014e279a70fc6011fa9338e287904a99c316742f447158e2a17a266ecce119c606e466e4ddf832610da6d1c08f1b4518b62718f8f049514f6316853d04b518ee05380f50c763cf26e6c5fd1b15074e27a836d03a536ee27d900c954f157c2b38aa69b7300840d681b303b20cf25fdc36117f5369627e81a704d2074a6a6c5011a99368628c85e69b3709d46cac14d2291362e2de8e508a3b33b47a08d9e8a37147428d4d8784de428c1094b418a3e2d025c3c14d1fd1147e2c48b870a3e19645984d818b6603d430f8718993317348a6451f8a3e2e1e2c28b4c8ef709bc109451f9b02147c5c3877b16813106820854495c314246534a538a12072c0ea826909da0dea3becc991fd11dee29785310b1631045298c1515c21df43bd8a27051a0192570cf9715a1294e62085890b16294c7cb8ae08567077c159903f0a89310628585831b0e0e3c2a186fd0e061c4c34d8c0518823e0c3e24d878be6160c602846108ce09cc1f58d8382963fa26c0c58716892e1e60d8b869ae323e405389ea998723bc05389e08183030466183fd166534d61d0837e9987030459e4c29985220f2340c1f70d0130a66148832997b35d46bb85db1aa132e651683311ac932de241847d09b532c62368fbe8493042c124842b069e3bb2656c1e91ea532a62df8ca78b024382644c50d0a8531c6283849c98df142c8844c61a25226840cc86478c8e044a310c27b03de02fc1fb862098a3064c8944c4f89fa0732626c4fd034e13d2414c36118011d763ae88fa9027076c7c2480181160482338c801105209e413d8812831b08643388f710319312e1638f44987f07c488d4c3b85a20c5a61cc47d093930be0da8fef035d30ae27d8c7683f707ec04a90cc98430c8c4ac4bbd977a330a608cf8d0369063e0b68219031e3dc40624c0f812642a255ac3430de50c2e18584a30d56185c60f430b89460b141854111818a31c408844ab895e12aa535c6c900c928b65168d5b06563b42516c323064e35c21fdc3fb07f3427c1ff83f9106503ce71b8e9d01e5285e5168ab504ea29ba1ebca2d04f209dc50b43d387ae0f4c2bd495b92b625044a7827b12d1256e861894d04ea256a414c801213220a2400c8011021287650e908e84c33bbc53540f388da12a2078c0eb01e203cc6dc41bd84d209820ddc1bb037a06e46c541bb9b0e06ec70f4ab1827a109a318c63115623162328c1670ca12fe601c80b6900700dc8a2426184c2051412d48019002200a5fbc2770c5d2f6e13b827914292f1e04b811e978723b41fa88e2977f294454f827515bd2b968108b1a934b09cc80d404b80960124123499983be2ee24c3ceef1e723ba249dc04500923e6a1b7c36f1b051ebe3a584311f3e1eba46ccda10f81235e02280490b9617340e948c5837a06ec6ef474f8a123282385c3ab09c91b1e0f58ea28d8314147c982f321b11ad6024804703ee0982097c12f1b351ace6ca8d8084bf0124023826904bd1a9e024804704ce369232ec04b008a0e841bd465b9c9e309c1bd462f918210c4549462987721092313c8dd11c2315446c462595a610c446844559efe3f2a224c50f0b0a16b48758716888b10c44794401952210bc46043e58b761ad21cec39d154610c4461439d885e10b4462439791ae10c42178ae4868f09a41a381a303510d1e011811d202d0d061ac8424862b)) (q (ReplayFast.packedGroup 6 0x101c2e6846501be110c1df81b705be0dac0e383c301fa10fc27684471d32108c71344ed9d063884211c42318e6030a223c0df077e05ac62c86650c6601c40618d04887f3a5c7408e3d02d618c406143c380e2354217dc42308790b7e062840700d6063a16cc5cd0ba63df416c8f251a5e06842788529184d063e0388cd4822b2bbc470827b114d038e6618830818b09bc05980c501c60b7c1a283bf04d209b42e686e708c21194576813f0282045417d818f1c6614d404180c306d6071c1b88f1b1d8e3a5473e8ebf02d60f0a0c7c26d04d20b7c06286e70b9a1194576813f028209bc1a280e3022a445c2eb818e85f7445c2eb8e55031f19c42d38226822b17342328aed0282052c05981151cae39546e585d90bb6029c17d8309139d04562e6846515da04fc1f3814108c202cc1df85d3022a043c6618dfb04ee09ec5138233088d045617d8dfb1b82063c0418a7f022a09e486842fb814e26f20c7ce131b82176c2118e151c1a13b4792835f06d637a41d0865b093e063c6f140c581c60b7c2218345077e09bc134826d0b9a0bec373846515da04fc0a0912f107e029c0598adf1b9637ec6e08e13080209d408780c517c610fa17dc0e305be0d14137826d0b9a11945768141225e044621789fc81c709bc44a85cd0b8e1744136826904de0b7c2f087df0ba61b9c2308465029601b409f814107ce0efc059811111a20bec1c790b104ee1b1c34b8e330d5e038c1a1833b11c5044645e90b91b8237ec6e5827902211786232815d028244bc47e45b18bd2418485587c48943052c23242df868a09bc134840509421784392889511f61f7c20085850b621c4433a8bfd05be1c8c20d8cc28e4b1784250840504de0d14134877d0ffe053439289ec8efb1df40a680a70d8e10023bec77d228242e416f810f10611df641e9105102917862508405068a09bc13485cd0bc21df43eb8273182a10bc5a647d78fae20c441e8815021e43ec34387130b651f5e0a680a70fae10bc5a547d785621a5434b86750e2632ba3bec9ef13da1ffc2cf85e9029a43123a5c14d193917861378895080a100c3a384a104d2173447e88c111f61f7c3a5859f0bca17a40f581db04e633642f085b10e361a6c158814b01c2119c79b83851fc222aa2f0c27303b61d2c2c588ab05361df2250c405068a09bc134826d0bc223442e689cf15a2207c56f8a7d014e167c2f481eb021e2ff413984a08bc309b41378269088f1f5c468434584de09a4136900d05ba0d1405c84470bc21b9c1f587db11c2237c45e88910fba07ac77690068fb70fac16e8adf0faf207c4e78a7d10aa2b72373c5d10b8e17342e98465027a01b22f0c269068a17342039112888f0d14223840707d609a405c810b04da0b7413785e10dce1f5c3ed87ff107e0b7c85c47db814e280a3ebc7d7145242e416f88fc8dcf17841a28447080e0fac137826901723174085826d05ba1b9c3eb87db1453228c4478153211d1f6e134826f04da0b741a280b90216111c1f584070bc2317437387db19b223323edc2df11811f5e3f487d705be1f6a373c0b902161b9c3ff883f05be2052373c6e7140727bc0a68725a11e26f2373c14d0dce3d2c8478677200e1c6c50781e70d36169c1588273044d1b9e66c8a9e8bc340341348345088e101c13784031bb602e462e8c5704da0ecc2e885c7048a35ac3738345080e09bc1d982690172317462b8d6b05b2173405990d7012e4284767836b06ce00ea223c5cd04d2444c1a2d00d04da09a41378447068913064dc89a11355111e16e8ed7088e10c43ae88c10bc22342223c43111290d1613789e304d22a4c1a285a704da403413482dd1dae2b4c5ab8a4517b602e408586ee870f04b415843458766109c1d9826918ba0fa41f18345070d03ce2c380f2870f13041d9842504d231741f482d9070e00fc1f183eb021609b416e90d704de17442e386e903ce428450185b30e22111c392862f05be1892392c3eb04da09a416e87250b661c443428c8b0322013c0e544478d0a432c22389c32182274a501d00d0eb91c96556843111991306136826905ba0ecc62e83e307d6042c806826f0982280c3928a05136643e44e1472584da09a416e826f1f7209bc134826d088d13061368269201a0b741f584c116ae1c945568af114ce440c79c8eee8e4b18bc16f90f91451130616e8417077e10c426088cb1172237c4968bd90e491306218911b0b1616c438886850982233488188e0898310c44d084c11179446e45288bb05be229a88cc2750499111e218888f088e2242865cfb914092bbe13b827511750b762e680b90b3e17a416e8aee9db33b6444a4bf797ee189276bced711f9403613484d91d9a166c2638fc88f830ecc3e04c85829a1b1a25acad70a262b6216fcc851d090b762d383b30ba2173432480b90bd2403414c829b219610941c48c5d05be13a408f8d6b003a0b7425a848d099a14da847d08f1e9543e62c885b10e2202e434290f8a173230405388148f8342e4212472584ea07bc39287c0a22718a462b8461074242e2865c3b30172167c62e83e295df051438a491182a2452242ac58521b9053e0a78aef1222053442a50b9876602e462e83e0a0e304a4858472384ee1c8a806c3b30172167c2f48e29028a2f1a7e7cecd1f913b3e05c8c4708cd3b3662e80b89d0b09dc87d4c118ada) (ReplayFast.packedGroup 6 0x1cec01f873902aa142c2878e19090613243d0415589920552185c4c9004e0efc2d580b7082505562d5802707d600143c6803d0e723cc4142827304ee1e143b981f7227d009e002878d02aa0c2c39d87890f3e0bec013838f1ec21e043cb47898f1a00140aa830b0e76136426487d1004e0e3c7b087c30f0316240f185468e771e8c26487ce85f7131c26487a4804f00140aa8163004e0bec7b086208e7313243d3462189921e5a17dcf610f85058e25f84d30f3d009e01385890b5e1c5c30e8109918a1512013c1630b12055405b803f0a160bec1a682e309921ce41fb8a670f1a16bc38886d902aa001426487cd0212124c2388027178e34ca17dc5890b5e1c6c34d85ab061602dc002803f0e5e136c6de82fb155a120c3ad87a709720a9c2d287850c421dca0b1c5890b5e1c4436c8155016e001401f873b0e5e1e741fb8d910c16058c53382c5004e34cc0398e9082c716bc38d869b016e1cbc17d81628e7700fc1a682e30c1613243e641638b5e1c4437580050f3a1d6c8258191178a058a185ce8702ab055418587bc88af33dc0728cda861713640aa8ddb0476058e3b480b70e5e1e3402c803d002600240b14155987a134c0aa87b085f71e3401e81df19f6153a0aac5870f1a11b471b87110e2e1c3c34286dd0cfa309c39d82fb02aa1294253822906161e040c3805b1e0a0b1401984570f1209d40f791191ea6165c077c087083e03ba369c275218e3ba222bc0b7002600240588c3e87970fdc0a68d808617135c61e42fba0c61e3405b8059007a004c00487b90ed2058e0ae8747015e029c17d90b682ab1e3471b8c270e761c6436980b700b200fc8318c3d069a0e3c1d087ad02c60ff40aa845719be396473a8e7107960c2a39dc0b70e761cba613c53f091e16ac24f84db1c6e1c4436c846d09260b8c3dcd0ff007e41a205bc231016d1e4e2c3850d1ecd02de00280b70f2504267c087cc816f08e40098009016e090c61384d70eea1e3401e810908161d243dc81510f59309e0a584d70eea090c3dcc7bd0b161e343dc85af0e361a6c0f182b497f314240ea4be39cb6086470d4bdb8be640f25ecc27505612f1e037807118c52d5e2fe8af18a06329a577c46d20612ab601f84830a4a3502116cdbb028715d4668409198ba02447798143045913d627784f503b242fa07cc15318c601c407c463f8c7e0aba3edc04718a5026e2b18565013510d621a87db13ed29fe134825a94cf3b542a08eac94b3162452c4a2da0764292060c0c1185128a61d58ad0940b16fc5024a278be64392502c57b14070eec1dc802293fb142469a49fb85be0f8a2d8c5f30b6127e65fc849c93e716bc38886eb1ece06e427149b18b0e143471b8f6711bf1c5c30e88c580f2150a453c5871ed522866268389192121561fb8cd883330414059416d82da06623eec11d0776026a12bc14504ae2f1a08ac061074d037606e811511991f6e502843b13e51f5e7ac8c87086d1df61f989708e4b0ecc1f14723900a29041fb8a4e8dcf23145de46cb853e07f473446c785de42ba357d021203119de0d3910885af0b5c62a467386f608bc1bb46438a1636120b9c1a5091605ca319c5a1180914d61b08c2a89433b4425c44238a1636ea1abc42f13f10d1621889fe86332744448810f13710b6e18c83e885b309d434191188337071c77f836d1801034e2928c76818b050489740c381860d1467e40c3868a0efc137826904da110c06183eb05b2034c16d819b018a09d41ab84230c6619dc342824d0a6a23bc13a83eb0cee1a1412684a108362362250c3eb0b9a1282319c5cd07d618e421188fd0b9a0fac31c858b04ea18cc7d34535821e04a466188d9145a3712211c5cd07d618e42118b7709420c0c46c8535083624321abc19b05b2031413a81ef0b9a09b413480c307d6034c31c82db068a09bc3218423041219cc33a83570d2a093482086c70d5301d4621464383360b6406285cd01860fac32146778b9a196e34a84a10561190e13a84a122910a8e250867683370b6413780d304d209b41a280c3054617341f58639033617341f58465029618c44558a43021e0c0a31cc59f0bd21f1431bc1410e2918ce342824d021e2d3216dc0c307d609b42e885c70b9a0b6a318c9b1085e22322f0c2752291176e2e684608bb301140e5454d8b9a0e0c2304535821e2d2a276c277088f0ac46198b8a81a708c40694441907e23f405389ee81a7169c06183eb04da17342328aed01a6050488b8226884727ec21788a08223044445142db85b6118217dc14d01e2336a16dc59b05be0f9c88b82da85bf119407e813f15d90b6e16d8343098e309a16cc26d068a2b441368e64818b0d1413484008187031420385cd01861182151ca13085e22920cdca63085e22ea06ec1150c85030e062840704d20d1406e81230186394c0388d0e81bb101c64c40c3818a101c2e6846501fa030c06285cd080e45347b080df08860d141df83e71e1e0b6475b8eb3084638c2061c0c50b9a101c8a68f6108ca042c06f8443068a0efc134826d0ba2171c16f80dd222e0f9c78782fb07060b6476d8e3d1f8e030c74b86370c72185c365871d042a40ec22382a303b63a3c0cd8edd0a9a144c22044478cb20d0c1ba40dd819a03743548659053d0bee17d843f80e2341217dc3bf01be030c31c86cb05f601c46ba42df818a))) (q (q (ReplayFast.packedGroup 6 0xf8620a80d507ce0f841898e4e994704b48a44c9f8326338a586cb0d162d32760c88552961b2c341598a87163228d447189db04f61bbc0988d4298e7143c8354b0d962e1d141598b190b0a2a1c51a8b1511c609ec6398b0d0d161cb42ef8c551cf6142c588853516252c3647189a12252042c0c88431161a3d043008b131952064c4b54c73946a09ec5609149025a31cc4d04c99890620a2643c2b3163132067778ded0e361a6c3544c738d0e1c4c637c5af1716162c51f4c5d96322c54560896b18b3077c83345278a4e14a4032476b8ed631da0d9cf8d0365314e69e8226987b064c8254c338842139a614c7a70aa1309e7b285e68d9f1b5c367904a981f17cc77c8aec8b6316c42f24bff829a153a5fdc50b1e292e46454842f146d2ca62f5814106e52ab62e685e6827f04fc06d4a6b80c20572533c7ab0f5928b629b85ea944f33ec73347838532289a398c1df1ecd12862ba857909410ace159873122760acc39890290e6208f45848cb910562c5c2c48731162e08dc7cb89db11c632b451a47579d46084a398c73109aa1e0a31dc14d0c751cc62f082b30f061e5447187570be23be43c88e5f0fa21cc23edc5f11b15001600287da940b00145024a03800a280a2d8c0050b61204e0028a2c8d97001436547dd800a42a23e9c00521551f46002909e848f001412347cf800a361a3e6c0051b450fc600283f0890b0014242451b800a146a3e1c00510251ef60028a6a868f00141a347b9800a42723d9c0051a211ec60028dc8835300140d447ad800a436a3d4c0051ef51e9e0028c9e8f4b001485d4283800a0a0a3d1c00521451e8600290588f3f001485041fd800a07f23cec005202d1e6e0028fc68f33001478c4797800a3db23c6c005190101960028064804700140114789852630523c2c2670b0235323c1c5e1162a2c3c56082b30f061e14121882a8f0b15f447185f3162a053411d89db014e1d3c4b581791d5e153a3c1c00511c617cc5608795162e1e0c4ed913312d609a42178b0b1df21d3c78085650abe0d0480580648f072c5c2f9858104ce0f9427d874f1626397c4b58a3503be162c3c98f6716221e062858d9c8eff14241f2477582a2153a39fc0050b32101439f4439a266224a159c2b309aa1d1415988e308721dce2188b0c8edf44cc4ed4439800a14042f88f9d074a1e444118eab0872426420941718a0214641b08bfb1b7605c42b481d700a91dae5f384b88873167c7e7443399463c52159c745086610e42f08b15158210cc2f78a870e8a166461b872f180a142c20682731056238c0a6876913b632a4159896a8ed305340538e2288733e7421c475986c210a2219c433162d19062848f2088672c5421985e1961a10c44714433800a2c3c3a285f31f3a10cc3ad8641073217846e490db0df61bf42b585830b3e17ac375871319a2109428585ad069e41ac83a46419f2e17cc874875908c1178600285f3071e0e642a190db1f6910ce2f98745150e2b04320843307d61cbc23285a10296178451a46418b06161c2c48f15180a2c44584850b04e614941d98fe3162510ce0028f9d0886105c2d687110e361a1434d8113146a168478a8c0504e6076c14d90591b0643a2089c1ef223209d479b82b1010604b4089864108650aee28582ba8eb700142ce852f1b9110e600285991bc20a346e4843901330264214475982b603e23abc42f16151d5628c85f10abe17923a9c1b51c92075c2f347518be216ec5784749869e36223a3c5091be11d16585842f11c51cfe2d8865883ff069c7c48c4c819307fc06487dc8e7b4174795473b99a215d412c47398df640d212cc361105209642144363800a280c1b1802289d315d42b4842509d23c52398c5f301f22bb2397c0051f3a16c478a46218a9e40fc81a4409832231ba17dcbd50abe15ac132842517220f9207cc4130b3e03ae05c80d51f9102be2928fd0807f14141bf403d827a0572013cc0f01ad001661e84d90009004e2398b2880130fdc6c040058e721024004834b07d61cc401380051bb61cbc3b487470b6608ac38887730cea3e8a004c73108120e3c013803f007a004c00486210eb21dbc39c80af0e7a029c11580051bb603e43c182fb09ae3e8c3e887d30cf218742a184a319d2381c0758dbe8c431cc401387391fb230f411586210ed6009c11585af0e2219d479e87748e7308f4013426b89f609aa204c4090e6308dc01346218b16161c3bf44098ed61024013822b0ee9102661e87bd0b1616bc38886750812134c31083eb0b1616bc3888675004e1d4426b8d250eae1cfc136850909921d4c0e6823d03223f643eb8f550eaa0a9c3a24621807e0d3417184d309921d4402d875288133e8c013823d0e610556053895681f31e6c6f140b78a1a40d202cc5370bc9009e61e802700b2100c87f40598e9202dc3988c3d004e016405b815d21fa1eb4204878d02aa0fac01e814d0f661ef43d4858701f22f1c67b40f98f1a3bd438c861f02aa1ecc2c380b7004e0fac05f877504523f6407c430b86d210920aac00502aa0bea0b1c1e90b2209e46cf87270e52416c33a867f17fe087a0aac49f004e0fac002878d061613140b1873b0c4216cc38b861d02aa2ab439c850b206a13240028dbd0f3a1d6c061850921d51ce6002830b0c42055487a86590f5a13243cc4155800a0c2c310849f098a) (ReplayFast.packedGroup 6 0x167416e880703e21fda16ec68504ce0b743f9480787c21a1460a85f3088616742dd858104263a7479087f78e2a051405c87f391ba3cc4200842f02262b6a3e5c3ff10750f8611483e08e9b1d3458c44b9862612e23bec3ff107d0f8611c83e08e9b0fcc59f43e18efa13242d58c6f07c21f2c3f98807046e29642d68e570e361a6c3a68a2f10162524873854e8e9b1c5c30e850f0e9a28ac81a8946850b09e41428eeb110a2e1c3fb48078b5631bc3f982371b9d1fce52c83f307fe212c42288470e9a2e2a3e5c5ab18de201c11b8a590fe616b438d869b0f9628643f987cb1db9201e59887f387e60ffc4258817100e1fcc422884703de09ec0c9850f08de18b2598c23716611df611c877c8f97332483281e112b51df626485ab18de0f843be82370f96373c6198e579e96161472b874d1e961c6c34d87170c3a2b644bd82851dd5395e7a5871b0d363c644c88c5915e5373e528858b0b5a1c6c34d883f1b862b7a3e5c3ff210241fc41f881f100a077c2c28e568efb1df411b87ca9433286477e8948966329442c585ad0e221c6c6e7869b13463bd458047cb8b661c443e580b902162cc476d8c33949630cc4a14edb8d0a268454c8dcf8d0a3b6a598cb3114a11f2e2d987110d0a3cc42008b3119021f2c4d08eaf08362ba2598c6851d0d1df61ff90811c2641fc4028815107e064c2c5827b209d0f8611483e08c8723b42178b3087c308dc11c84c907c2190c3be852f03e2167413385f320161a9c51485bb0b023b4415985ab0f42104c78d832e928b104c540477d84721df42c4858b1b9e40223bec77d056616b438b861d0c4a251421883911dd621ea4a2c5ad0e361a6c419897517fe23c23bec5ab07d9190e1f0859d099225142f9877d0c86292c7988f150c6e301438a850b071e05142a184290df60d3c34286eb20d639f2798ca43085e22aa321c58b0b5a1c5c30e8f150c8618da43ec5ad0e2211bc43e87068efb17cc15983f31482162c83991370ef9373e21888ac931b2634218888492ab21d4217895490831c6c34d87170c3a44d23f0c7e1085e21021f0c239046e167426485bb1b9e0f8478d8f218a5e099c0f885f314521a9c2ce900b0cb216ec2c087a10f1a0de469183b309553c6e0f885811d3a30fa1f0c5ab07c233f26e7c4c9128a17cc60a871d018a051405c86590a1617cc1598f1b08ce16cc1c78dce9e370ffc24d4945893e184a234c87308622512060c3eb08d2030278cce8f15a93bf65178ef983be310a77ac1df055e419c8564edd96e22a646408ad89db73a1c74787569d8f09dc6644c33944640cc528424f83de1e2c0c9824f18662b4275bc5f3080618e2759c62919f93abe2c585ad0e2e187474cc50f118a419274bcad51d2b2b643a68ade9b8723f45ff8980850b419c2a082848b2f02fc6e185968f2f0a5c14a879694530a5c670487d94522b3a31bc5f321d218dc60246139c6633f4312862f0b16105c13a81ef0b5e4524388870f0d0a19f477491190c2643b2404c7d908622022096ce21223209d46f6812d10fa44043ea4e9183223fca050c0a108f319f405f822102d2062c32b860908f20eb43614d79880635e272dcf631bae09cc72d8b629d1f143c1424e8796e22a7c56f878b13013a0e2e585cd03993a0628982849c8b100c2d848578862215a46ec8b71246221c46e878b11911d5e3ab8ade9af30ecc73746638c02056c3314c97a1122cea540c59d0e5d291652283fd1009285e60a8c970cb1184e309821f025a020c7ba86568f3b046c214411784d2007c00681a90f3a067c08b806487af0f5c50b412f9af22a040978e449cfb2a54738ca4716ba25dc3c58ad494af161c52b431986321302733c3890ce539960f88eb087bf15e41ef4d87828e0f9a3abc95f14fa314456c41f383e61d5a52bc5890b16295a5a8cd8716a11b4e342869b0da5396e2f98ce09837306c837425784ae301272cc57f0a0a0f9272bc27920ce3fdc73d4e5584f239ea729c0b3177938f63d68c149c67291421888aa9c4f09e46604e2387e62cd2710c193130d1e162e087850bc1386e777871b0d36375c03a90669c270ffc41a468191a61a041134e0d94d6118a6fdc08d016137c62d08c269bd30a6429190ee940310c45004de3940610926edc31f06ed372e0fb8eb0922b245460342258732119a067c50703a9009e11280cf004d372653584669b8b0e6c0324dc19e6602326dfc5a11b4535066a08b349b7b2cdc1fb88369b470a6c2f44d87886223d25a7d057169d3616147829100c9360e3ff83f713bd360659f83f7107d35ae1c18ed09a872d5421888f885df0bbc1bb4d4187ee20d22d8c5f30b6134f64698226888b11145a74ba5974a367a697c5c10f09338e3e68f72890b0ed42424c6f9a5e321c6378b0f12d638e44ed474d8e1e3bdc38886eb19c61d3473d4d35811602c2637cb150566321c6378717161e2c346888265054e14248878b129a5f08dc688ca35190e2b0467bcb8b0e361a6c674c27919bf111c66dc075055d2c8e7bf8878961b1dcc58b45db874a176a3b9cb0d1646238c3b98cd587d6208a591cc87146a2c345438f4b0e221a1489481911342042c387858b04f63bdc5878745017210a42138be7075215ac2ba8f531dfa11b42378b2309ee154a661c685025a09321f0c0b907660f8462b4caf869e315a653c14b1d55)) (q (ReplayFast.packedGroup 6 0x1bac34286750db20efc7e58d910b2e1ffc44a814d170e10c46eb841c8b2f34941e8455b95aa257c69289ce82eb162c2d687110cea00240ba83cb036e162c2d6871b0d361c4437586850cea1b641df8fcb1b220f443ff8895029a2e1c7e08431083b09cc4f78c1513c50f46019846f1e7a05dc68082c9010218543088c670c32107420f84e72232065a1e5c9e51fbe3cf20bac58b0b5a1c4433a89cf103e3e8c46840098012292c0ba808f14ae00242d6870f0cfa20e456c8b3922162a6461f88f7013a0f2a0bdc3a108c505d60048a4b001216cc049c7110cea27a4028cc0d1e7900260498a5f011e014400484cf087d02f60c8830c8127297c0478a570b5a1c5c0288009087e024c51a8a570b5a1c3c36287170dba1c4436c88051482291c524894320a211bc23882ff02f605d425481890cae18241d780bd07a1024e13785810b56104c5ee8503148e2924875850b0a26287c0498a50887f28d45208a491a262932096c9af148e036e8998942812717c42a840518b2e3bbc38d869b0e1e19f438b861d0b1616ac004841314be023c096822102ce02fc885805109b6024c06d843f16ce25e454b854f03be30fc88f8cfa887f11cc0508d631a86345472c8b7481b72c445398b148127141c186843f01b2036c7798f130126007402f8c2e887f10fc718412d899e165c2ad8a5f011e3bbc387867d0e221a142c58009025a187c3298e7d1a5e1112329c5ab0826115417188230a0216043178cfd0b82099c50f832f215e0c6a30fc7850ee5156e52f85971dde1c4434285ab0012104c13785031f8a07545ee804f015b16041378d4d0c5e33f41e78c3e814311cc05b850d12d61b7c4b840098b2e297c0478a570b5a1c5c30e80091492135c52680b7114e02b44a14009801220bc00485971dde1c5c30e80a1011e135c11044798a1a43aa0bfc17f0ca61aaa110cb3b166e02dc45380ad12e102860048eef0e2219d44ef8fa311d900262cb8eef0e2e1874050808f0012135c0b3c837107602dc45387f1015b06445e240098b2e028404784d709a63bbc38b861d0e1e19f48858051015a0022028c26f04ce254c54d80b7152d0026777870f0cfa442c0288a9703e20022028c05103ce0026109809d001102b61018eef0e1e162c2ad83af015a2d6c828847908a902b62c580bf1dde1c3c33e855b04421c6430f80ad178e28a2056ca7316be162c05f8eef0e1e19f42ad8221030e0eb41d7905108aa00cc004861102ce02b2050c4c90b2e135c050883714e620ea050ceef0e2219d42c58a2514e602844f34a7383c61e4a512c9eb1ae23cf22cbca230b56165c04782448b2f2b3c40f8a250b5a29cc38b86dd0b2e2c0656b8adb00262b022cbc4cf0b5a1c3c362867d15aa2b5c560846f05fe1b7c2cb850b0a2609cc6698ade94e713245394ae980f23222539c4d7144a2b5c56d85ad0e2e187464480790f25297e2d5824494b311cc272400982a60022050c7110cea1c3c67680a11e7928be09a854e85770aec2a84a2b829a077415a4a29829a2e1c10c80f694330a7c1b249498a1a41f464449478be62b8208bc59f1c89006600c8116921316ac63747738b561dca480c59f0b6123762df86f6879b163c1e642578ada095a135c5bd04d522d61d2905283ff09a40ff487d8b3e3d6a427c5f31b7d021604291208f6717043d9484b8b1632b21a3cdbd16d1097e12f8346835340540d440138b26004a050c02f03d20282238c2e508e2124a3fec9ab136a24bc3fe8bff11191ba67eb88848c2717f47e944a1903e0ffc56042dd902a0fdc547427f8ad61282047c239098a0b74047827f097309bc284858107ca30fc67e84b9079d09fe16e826f03e6023c61f8237045212fc2d5861304fd0c461888f0e8c27168c28481f10d4e1704137858115c2180c30986e90022205e02780391c211ba62d185c10162338c00f808b011239a40308d231e1e100c1e281bb06ed184e28485c1076602e41e7857b01aa013c01c8f0f07c30f141bf427f94b216bc3878ef7102e1b1461f809d04de0f8474b84b901620f3c0458f3104fe1ae47478273107e2e1c47e44b98a120c5a1e7d125016109fe1e7827f124d0f3e217884f16f2297c004814d15d109fe3f288b512020f3c48441cf829a3f02047c2370992131416e822904de12fc2c0849f0a1224ec5e281d503e606d4724804f00be018c0eb808f0b4612e410981cf01621f3400f827f0dd20fa225cc5a30aee12e43d1408f8a1208a41378581011e0f943094317809e0752047c5ab0452142449d8c6f04de2f140ea81f3032206d402f8063186a036c02785ab197229642d687110d0a104c284826f1096084c058801f011e0be418b832f06d610942008f311f8a44a40f78af510fa2c02425c1e7041e1e8c85b86290ce2211e1258400908b21a44938a731602366c55c42578af2095c213481794b216ac64b8d810e4641e472a908690172e2c887871685bb12fc262823904520b723e5c4c908250f8664b880715b50b7611b82dd07c216ac56d84c918de1f2c403c8f9149a1fce3fb827916e911e6019847885bb08dc1f082dd1a861fcc13386a70a5e07c42ce85f3201628a403247f7970e20ea3f9cc970fe518de540905f0c6d1fce56d8a4d16da25f47108a9a85bb0f842d584c918de1f2c6a183e1183616b438d869b0e221a1460a85f30886) (ReplayFast.packedGroup 6 0x1c4456a86eb1202236c25e8adf069e301c56b40ef92be411c4e7878f0b1616bc38880ef120234bc20140ad815a0554137858100120fac16182210b1616bc3878ef71046183a110c81f015b055405684b900120ffc1fb858b0b5e1c5c387861d1dee0f3c04784cf0442134c5888b1509be093c58c43cf8012134c25040ad80120ffc2c585af0e361a6c25a80ad11c6073c64340ad801212d4074858b0b5e1c6c34d84b907ee0554056814d22923f0413983cf1a8230545b143cf8b16182c171842f0c22305454f8b4d13fa30fc02783ce8c230fac16e9085181e3602056c5af0e2e187436e8203036e23cc237860b1e0a023c26b88f5015a23e225ac4b9001205541f585ab0942421c3c78ad5022e12d225cc00907fa055456983fd11e205348a4827916b2366c25c8a9282ab00240aa86b9103e1ffc2c585af0e1e3bdc38886850cea0fac2d58f3d1e760f2c7ef857f0a0e134c65c80c312023f142a5861310290f2e2c585af0e2219d479e8031005e07a4237860b02ee0f2c3838307085e0b2430880070c321a941f982e88d730554161c2c30fbd055600486b90dbe03961fb81550b1616bc38d869b07d6039444a876d029a24047e089ee81cb0fdc0aa858b0b5e1c3c33e87110cea0fac0f489571f46039479d8d39120223f20aac58b13be055447646df8b16273c0aa88d08d7300241fe858b11e2278c0aac1e902a9183e3bf854b907e395441d44b792021a9c75b44b58b1616bc3888adf08de12dc53e8f531f420ea473784b4896f160430984039d2a2b6a1e5c02f0b5e1c44237860b02ee1c1c04082c90c1e3c9a074c58b0b5e1c3c33e81ef04ea087c0749148850b16fc5ab41b98a0a0bc48574165832244a2062c277141d02f62a781351e79024e25b83e880af3bb440f40518ad63012004c0511496015c25f8051001202f202bc0510012024c02b808f018a16cc38b861d1492250c05b8a4c818b014451140578b661c4438d869b0ffa291c01489428013133c028809300ae17f400480c50b661c4436c8a471e6234bc1d28fcb1d9e0b8c006898511690316028812d012701440498a5f011e02f60048a49149a1c64798409394be015c02885fd19523cc202bce3300a300242c580570b5a1c4433a80c5017a024c02889e9011e06e43ab81648373162c2d6871b0d361c5c30e81b9050a268c4938bff10d106e643289231bfa2ec20b2c58b0b5a1c6c34d814f0372153c4c64093817a015c06280090186024c04781650795093e0618e5882cb1604061858b0b5a1c3c77b87110d0a2db412785091f8a0f940b2424f8b1616b43878ef716da1c6c34d84b916e2137c12743cb829e37b4284862f0b1616b438d869b187e0ac413981d50d7200d469a424f9236217c0e78ba883732e64218892282cb2abc26f8ab8818b015c0048093017a05942c585ad0e1e3bdc69785fd0a020e945d28845182a43a4062871c82cb015c05e80930b1616b438d869b0b56053c0b28ded056209cc0dc86b901aa135c20a8be28373231c2188aaa8127162c02b80930b5905d66e080b0817b2b6402bc58b0012015c52f808f02ea16b438b861d017a06e436f83cb1d1e194a0dcc0bd0b1605d42d6870f1dee1c44375868514be023c02b80090dbe100c133854a817b05d452f808f00ae00242d585070372093c1e58e8f16d602f43eb43cb8fe60f2a0dcc58b02ea16b438b861d14be023c02b80090b56093c0dc46df8dbe1d443abc659142e0e1453590e88ea32d4467e8719995e1cd236fcd430cb2285c28283851ccd093e06184bf0a0e15fc1f284d3049d1aae6b8883a8ca7260405b8b6a8c3f2dd47408b668a972b7c3ab8e6515ad100e4af8adb15ae377c53e41b995be2b6c56b8ae920c906562b683de82ff12fc56b4175899e015a0b3c5ab09b502b6019850d114e3224252816b02fe308202bc00902ea160404780ad032a3bbc38887170d0a187402b89771ce22d6c54a8e81016e17041338b63179a2d7a02bc00902ea023c05681951dde1c6c34d87170c3a1c44375858b0b56414422a803300ae06e420181671dde1c6c34d87110d0a1074740897911ea28ac41b441d9a5e3a1a201cb511d023b5a0dcc24f182a1964139850b055e0ac482581b910f605343f8424f882a33f42a58e4f18ad015e777871b0d361c5c30e808f0012015c26b816782ce201c7478dc280af0c8426b805716a2093c6a140578806015a127c0b70e6a25d421686a2832b2b5456b858b0b5a1c442c080ef0b82099c4d88adb1a9a1892077c6eb0d0a257c53e819309ce32bc12740ad82ea023c2c58009077e107477787110e2e1b6436e861d0d5611bc82884550ca600cc0ca847101de187c05688071d1e25245b540ad84de140c0ea8e1b153e013c2e080ac8c3f09bc2c087510efe187a355c83511e6366c0a68a951bae12e45b146539dde1c5c137808f0012135c30f840300ae201c2848e8f199643aa30fcd4316a2142423c441d82ea023c2c58ad515ae23442d687110e2e1b6436e861d1f961074560861f12922b6a30fc50904de1604875850b096a2b7c2dd85f1143e154220ec7110db236447e5803315ae0c8426b8adb0e6a10bc351419596223a0464340579202015c50b40ef9dde1c44342858b2232261c0ca80ef1ea50f2e4958e81123905d62c580090b5a1c4433a81750ab60f2c2c585ad0e22))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27ba19dc59f120217cc420875e811f2d7c4f5913312f9014e0048239001200ec02980c303060aec0478e590b1616bc3878ef70e221bac05082f3206e10bc5a68c57069e3f0c25f8b6a85e7162c2d7871b0d3633a45ba408f8a12030c047857f0b1616bc38886eb0cea16ac6a18ed919fa1b043a78f3d0766180c04e859f18ae0324802834f06ba3f0c01182f316a1014e00482390a1200ec06181830b160aec2d7871700120ba420380530676065c4f289eb221e27ba0cbc58b0b5e1c6c34d87110cea037c79e8197026a0f2c7e08b6280a7142406183e5182a014c480415190f625d44a9815117b10d5e2c585af0e221a143c5862e86a73cfc21888fc868f04d47e04183899e060a19dc58b0b5e1c6c34d8ce911f9060e004803b0306002411c800905760ba606f8ed9088a0f2c17442bb8076002415d8625080e1e3c480858b0b5e1c5c30e8adb15be143c4628f6685e711ec69f42bb807600243128183880e208a050c8f9206e23f201dc009047200ea047c58b0b5e1c443428fc50c5d020e81684e6807700ec041808f099e0284056c9db07e6277a050c4bd0141023e041803b0b16023c2d7871b0d361c3c77b87110d0a19d40048f3d015a060c26980ab206e1d3472c82bb026204d488c82c30a9e09a483b42c3950e0fcc54742bb91da0fcc471418387d614142fe8fdd1f3e0e942668157174a30a43a640ad8b56134c1f640ab96760fcc58a40838076020c26784bf0143162c2d787170dba277c4f589e70026134c4ed40838076060c04780090156020c05684bf0b1616bc38886751e7a1c6c34d87170c3a0aec05088f5145e25e215dc58b0b5e1c4433a8f3d11f225f409a81dd18c502b620584bd05e6236c1d080ac8107037c26984bf091e162c2d787170dba020c1348e590c3e3a3c5b58b1900262cfa041c58b0b5e1c4433a8f3d0e2e1b74342808321862a6c54b8a8700262a3a041c0831181060e055803b0b1616bc38b861d0dba350c25f84d316a21784644801307222cca089c431166502ae267803a810700c42c585af0e2219d479e802f03d21c3c33e86851c4209d488c8987043e020c0b581830ca202aa01dc08f0012044c01d858b0b5e0aec1f5870f1dee277c1f989db07420b0c4f5903720c227ba161ccd50577277c1f789e280770fac06f83cb169e0aec2c585af0e2219d479e809d0e361a6c34288f307420b0c5af8353085e04d409885091686452488c86c704e62a5412f804f05ea00ea161c3a10bfa118215dce23161d044e04780090676065c4f2858b0b5e1c4422a82e30576110c2c585af0e361a6c38b861d0e221a1444a89eb085e3a3c08989ef137a17cc1618935016e21042ce89e6858714241348ca121d6157c81742bb8dd617f41d28501057636220cbc0df0886065c2c585af0e2219d479e871b0d360d1c1618b5f06a723cc51789768587162c2d7870f1dee1ebc2fe83a50a020b0a1a3c58b01be110c0cb85af0e2219d479e834716be3a3c221858b0b5e1c6c34d87110d0a23cc5b1842f026a2d0c0898fe904ae396c54a827314fe2d6c0c887d6868f14242c585af0e1e3bdc3d785fd074a0b0e5d287d116c5065e2c585af0e2219d479e8031005e1c6c34d86eb0d0a11bc22a82c3208e05dc6808307085e0f441d681130c1a199435b819706a6139a19dced9011e002406f844505d300c42c585af0e2219d479e802f0e361a6c38b86b10dd61a1423784550586411c0bb8d0108620c1c217813507a20eb40898c630c0a183434f86650d6e01c4174819700f20cec7d784e68587162c8288455006616bc38886eb08de1a1433a8f3d02ee34042cb83ad075e1c32110c357113d05ee447842f138103be13a911902524522047c0ef011e134c25f858b0b5e1c5c36e8b01159d03be267808f811e039611c8008815b0c7c1a6408f8c4a162c2d7871115aa023c07780e5159e273c839858b0c1616bc38886d91b2200cc17186eb08de1c5c36e8177015a340423880810756183435b815515b62c04757838b0f022b7a0aac5090bfa36241d282ba81df162c2d787110cea156a072c3210b1616bc388808f139e02b62c5860b0b5e1c4436c8d91006611bc0f481770e0e2b3c04083ad1e59023e67889ce8013023c525808f107202b400483fd07fe023c1f58ad916261edc5a9811716e209e48a4814b02f502b600483f71672023e0478805011e00241f585ab07fe1c8c5118a45146a1ddc7988901076629447378a4917161c3c77b87110dd6144c60385dd05420d3c20c8c571c69023e00483eb0b1602b407280ef0b5e1c443878ef7011e0554342878b0fbe205424d84311066303c411854a82ab134c840408f8b1616bc3878ef70e221a1433a83eb0586023c3f8878b106a34943ff8733102a2404697854a811f0b0c2c585af0e1e3bdc38886eb0d0a19d42d591150fbe35043c58d2505ba360c217826703e2023c3088eb1068d03be40f80e5815a162c00483eb07fe03bc07485af0e361a6c0aa822101ca0f3c3ca8a87120234bc62e43cf8b1616bc38d869b0e1e3bdc38884b7079e09e47e08e7b029a208c47c43cf8d0a1074127cdc316e908862c585af0e361a6c1fe897507f223c40a6854f09ae2d520aac58b0b5e1c6c34d80e907fa0fdc59988ed029a3f04217861081df00241fe80ad0b160fac2d584a1210e2b4c3c785af01de) (ReplayFast.packedGroup 6 0xdd42bc820d05e60024586868d053e0f3c25a87090c5210943e08be685e715dc2b68579161a1a3414f858109f63eb417981d5009e1e8c1bf833d096212d21bfc56d06e238741ef86f685e713ec14f868d06ca0bcc27a4375987e0a7c586868d0b02084c137837500120dfc1e7ce2d0c520be401b87c119723a7c0358db486ff0d9425a84ad0966153476883d10af50dd614f8b0d0d1a0d94241845d05e630ac0d684af06ea003c40c84b485e72c34346829f06c20dfc1798e2c86ff3a7c0358db506d60db421d403d8ab608e411d823700790cbe433886b0a1e21ba01ec211041e16040f9834d007a0a7c586868d06ca12d425684b31bf615ec0058035065e0a7c586868d06ca0d3425a84ad096637ec01a808d0af600441bf83cf0de60f461d98e2c879f2c34346829f069a1c646d08541017232e21bfcfbf1c590cbe004829f161a0d3434684b506ca00447df84fb1e220dfc78583dd083100f610881f3041e160410186a7099a2c5c25b85c1069a004424f832f0c1e20f401e81b70e9e142422f81d5006a0dac20e8d3519722ad467c83d102d2062c32b82cf0c9e1f1c1e78d5a807b12dc7c88d35007a00d41fe8cb90b461c9471643fd99f20ff451381bf12fd183e1a68e2d1cc23ec41b1432f8b820cbc256860f06fd133600482a7090634442e0834d09f613341bf845f1ef2002425b834d18621066179849b07fa01ac513437f86fe0cbc1bb803508322f9a3a8c581042213322adc23b046e08e430185810786099c2ad43c387f6105414f868d07863a7a38cc29f0d1a10ea365c009134e00245d98abf160e1e2c53c44b58e321b2c25a47339f96342442f47199d7635241968ebe8e1b0cc447d8de7027236aa384c0091c591bde65c84b88deb0fa47668e2c8dbf3ad4798898708011b2e19983251a951b1e34288468d73135c209404d9466209c4b3804d15c51ade0318e0886a72acc55f433196de0d4c54e41858d6e345468b41819bf233941988df680030604000818488bb36e422e46b796ea332c5b846a59aaa3b041988eca8d3f2dcc2878b768d1b2efc328d09704ee09e4507461f80121abc5d68af91b3e29b20d6c4fb180206b427744638c0a0d2423146198fda1fec3f78c810fd518465018cd08c1f172c2304605874213ec1bf45dd8c0613322adc55b0eb9165e004875c8ab71334004454b8bf211922a0c3791e4a0fe2266c5bd0ded12e67648d5106563b1221dc43b1aa10b6e734806105b50f6e36583db1b0d04860908e68896f0354384825c896b35441938ec48943397473685411cd512262cf852b0bc91216244845d86be300222acfbf19f910fe1af86f488773b241988ebe87a712b41e9441d8b4602c43e68dfb011212b41f443f9883a0fe419383311d85107675e8d4906563aea208c5bd09061062095c6b3198e0c9c6c98bbd082204ac6e34419876e121401144119ba60c9c6ea44039c7e3d2468243fd9b1a3bc46d3404d817e01321fccd4b0646353a1abc84910a210ec437433b86ae0cea1f8c4fd1c2d06b60ec81ac87df00e46fd43d187a234ca008c01f002202c21e8ce8b064e3a320afc05f02bd0d5e22e8356879f0f3c19282c51a1e35b47a88d74879f35846b38d0b058e3d421e5c5eb0b510e462878f8e87173c4c602435d89a20aca1abcb2516590d4e0c9897e869b00e40dd801f01610cee2088b2a819b169c20380cd0e490bce24d83ff0e890ba623985130bba0f04252408f8742023a15dcefb1129065e2d08f1483071b643758fcb207241aa0aac99517422ffc42e41518b0a143c4f9412d909e14bc3c1806481cb18a43cf40bd9e120fc43dc40538566277201dce8520e22ff2004c03b149600ec0048053017a03942038f3118ae3d0c1a7890114a212fc2c28fa70dd6301c52440e5807602f407284d3097e10fa072c03b017a014c00480c5099a12ec5208a51149228d423985131ac503167cf87d0817b002411c80bd0076291a05ec0090076014c05e84071e62208c7a18901018a04b2064d13310e5031628480c314a2202c52640bd807604b401d80bd0b12290205ec03b00a6288c2d7860b0e221c5c38782e30dd63bdc05e850914a20554526910f1cf609a406240bd801200ec0298f31017a142430582e321b217cc3e88a8108c20e8421f40bd8b5e1c4437586750db211bc782860b00660b8c20b840b146a11c44d788ab02ee0c1c0aa8007149a10fc346838b0a16143c6ce8a50811f0d3428484c91bb5014e719803b801208e4029803b0b1627a42d781e912ae1c6c34d808f017a25ec47b8a2f16d902f626780e500a600ec4f48b5d226625ea050c27b18a9014e0728052811f00ec56c4053807627a40f4858b15b216bc4ab87110d0a3f6c47b8053153204c488c405393d207a42c589570a1209a42c585af0e361a6c09a8fc122922dc413983e50abe301201dc00900760aec0c18053011e101c11c858b0b5e1c6c34d870f1dee1c4433a80c9206e0cec0508981017a27ba064c7bb12020bca047c0090472002401d808f00a6060c2c582bb0b5e1c6c34d80c906ae0542064c58b0b5e1c3c77b87110dd619d46a190371db233f43608f3d013a03240cb835316b1065e67e83b30a0a167c62b9005069e0d747e1802316a20bdc720408f801200ec15d818300a608e4174858b0b5e1c3c77b808f206e101c19d80a1032e)) (q (ReplayFast.packedGroup 6 0x16bc387867d0e2e1ac45648af714622a0c4128fa104f607bc1ff821d09460cdc03c8e9a811308dc045829f047608e40448a1d04262afc4378b0714f207bc0ca89a7024a064412586850d2a0f441584213846e08ec0458089007a12fc61c823915ba287414f847d09f2084c13780cf06da3e4c03080991c59084e0a9819583be410c0398d3a82a7266c4448511076d02260448213046e00f425f89f10b5e1c6c34d87110d0a022c11c8153024a064484a41538d1a054a044c213046e08ec01e84bf0116134c61c823913e216bc38d869b08fa13e40a4808904b60fac65c82d3032a1dea169d08103be1a34157425b93e216bc38d869b0e1e3bdc38b861d062a11f417b82f10f9e0b4c81a842304b50b4e4ad861918aa2e1c441425b83be310c200408988fa13e40a485bd0b0200e405883ef0d1a02242d48fbf0542142c88483e703220fac36f4213842608dc56f4213846e022c1bf8eb4811708ec1098b73042600f461f823704ce07c42698c3904722b6c0458b2d10da0ffc43680391256096c5c3408b846e08e401e8c3909a611f40f88f83042608ec25f8c3f007207c4133808b04b60a82045cc3f15b600e40f88267062a11f42de85810a161efc3d282d30116023412e85a904e60f6c1f587f711f1084e01e8c39187e08dc23e81f11f060a9c25f823b0472084c5bb8237047608e401e84bf18720a9c61f847d03e23e0c10983cf07ba0f7c81a86f91dee367c53683b711710f7e11b823b007a12fc61c82a7187e11f40f88f830472084c4bf43dd8a222da21e7c237047608e401e84bf18720a9c61f847d03e23e0c1098adc84b709cc69a825c842700e418a89f10b5e1c6c34d821315be096c0f88267011609741398152842700e40f88267062a0f3c4f882130b5e1c6c34d803903e2099c28585110f7e1e94045825d04e60abc0ef8978842700e40f88267062a084c1e7c2a104e60974045825b85e2008a109c51115ad00f612d8237007a002411d86af04260a7c50e82b71d4201c46aa421384b608dc01e800904761abc11c83cf178a06441098baf17562e7c5818a75176a16347134213846e08ec11c825b007a0f3c5e2819100121abc1098bb317462c1c82586eb0df60f5e0f18544842708dc11d823904b600f41e78bc5032207c413380090d5e0f5c1ee83df04260bce13c8a4e8427163466082f304260b5a1efca6d174e164471343dd973a2e6c5348473206e3da489343d780122bfc57c83dd0e5618741eb43dd9d621bac37d83d7a21a32221e7c0090d5e0f3c4358b0314ea2ed41ead05b07a7053449443cf80121abc1e7886f134e2c1c31083d1829a24b21e7c0090d5e0f3c19e43b787a2203c1db894a87a309e426f82d70e56053430e90350ff10f3e0048b69079e249445c8889206e3ca405b43cf92fe20f41dbc14d0c410cf60048adc854b206c0a688c882a70abc15881df0ff60534445403d854a096c11b823b047200f40a98b6916ee287427e826f16e63154393868515ba2a7416b8fc5101e053445c4153807a13f413782a504b608dc4f881530b5e1c443428adf153e3f14528415384b627c401e82a5046e054c19e85110d1a0a8219ec23704b60a944f883d70b5e1c6c34d8cdf15ad054e11b8adb0b5e1c4438d86850d36054a0aac27704f2286a0a9c4fd04de08e454d8fc52162054c406403d84760a9412d803d046e08e40aa8e2d0eba13ec1b083a10ce505564f8833d06fe16bc38d869b02aa1a345288adf16d6452402d885905c634c21bfc68d06eb0a841a6c50b04590cf63468eb51e62126c197c15322910a9615382a4828f0354734814704b90a9601e8239047608dc61f81f104ce16042ee83a1054a34d4734825d1e46018437f879b08c50a9601c80350c09055648c815515e9096e264803c84270534492420d80122bfc519896718a22a120fac009134e2afc5da8b0714f2429c4cc41b384b60a940c0c25b028a3c8a01ec23b007a136a0a4ce4f0e4213ba092c4fd0619048603186b719fd00f611b823b024230fc14f803d0ab608e42c0868d06ca04940a48579041a06041e284fb0b02083c3844181846e08ec11c855b007a048409281490aee104c0c08e191c5a36bc05c853918b5060611b823b0472156c01e8121024a052410681f50af230fc14f868d06ca104c2d185810962084c0c08701006e2fe414f81b30e190606586868d053e1a940c08b73053e1c2405c8c4709420cbc09a892c865f128428781351249084e2098daf1c59052661f829f0d1a0d94209858107a605241e884aa8293168c70c85750de9049620985a3187e1a3400481250af2079c0a483eb1b5e0fa405d8f371e61052661f84130d1a04942588c3f03ce0024241868d082636bc78b819107d616cc3638710824b0fac0048483187e0a7c1b285a30b02084c2bd83d307aa0edc2e985cd0766386450881250a520524233814b06173fa475a414988b605243d04121807a156c11b823b04720482179c867065e330442d420f86160f12090c211041e16041a6841302420a7c586868d06ca0f4c1fc8459078a1d44004836918ae38b2090c4131d46084410785810b821a9c25b83d305e60484006841c8243168c090857507d104862e085a30af638641d9853902410bce108820f0d4e17042098ea3069a1604208803509f60f8201ec55b046e08ec11c803d187e) (ReplayFast.packedGroup 6 0x8dc01e8309043207c4133830d096e3a8c10e8f91181e34d42098039006a0e841bc90e9069e0d640a58c350a6e06bc2f5804d04e62da415886950dd62dbc7e18b72861b30fc10c4309807a160410c826700020bce046875c854b086413380011cb20a9216eca9d149e2b744bf8b730662266210cc2190452000216dc5010be214645fa8dc50aa10b56117837a85a7102c26d42ab807a38b2152c03d0eb90a161d9848d1c51086611b803d04520864142875d0cb23054291829d02823aaa10cc03d0eba0a14114803d046e08640288e2c850b08dc11c8229007a1d7414286b910450a162f98e2d050a014407c83a121d229ac61a853716510a162f9872f0f8a15ac5588aec84b70c1429b4259967a2da417f8b16849b102c2d84223807a244a10cc5f30431087675180888433285c60a80610e39084e09181450bd100f611c8581007a08dc114800909fa000413783e51276075402782131d661f3a109c455001108463738ddc841b0b5411141f588d632ca0eec3890131073e28d84f081d303a402541958b4217c428c85e482e30e8426d41558b12161c59b415399123d7439a414985c60e3c79541478a2240d2092c54302430e3c0c1410d90f610bc4b940e98aea435a070d11901623ba201ec0e9046e08a4004800101c200f40b88cfc81d308dc114800900020384073c4f70be214645ca40e1845208dc004803d000208e408685810be600242d5808d0422014407083eb0c72421c39182dd01d2126a070c00900a210047988eb50936261c6f6827503de06440a68f3701c2039c66e887a80a313a4668825900a1043611b82290012000411c803d19fa002427d8daf06c2034c52b862f0c4a38cc6a182750242043201ec5810002099c01e808d89f60f9201ec267000216043ed81f104ce00f4139825d187e08e469a8fb719f900f611c803d011a350c090c99f024222c4234842f204e296c6d790088243267c2c59149204e0534440410da04e1fd43f589110fa90236404858b011a409c42b87e6811b1fd421887d4807b08dc31240018002133c11b808d007a1a32046c08d000208ec0a3810d050a38b2086c147024a08ec0868ba3047608e4437803d046e24b40a681210d061b2a090c239047621bc4968a79007a2afc00084c5175a1654236814d05620b6434a810b021e3d4c5cb83a91a51043611d8147149e0524092823b007a051c000808d021a054c0aa8925024222220aac14d05621a5434283312251054e465814d20b613141a9410d847613dc0a9810d194e164416c88d90612106c285822d121904362c88443029a0ac416c88d90d2a1a5c349810b021a043c36c86850cfe3bdc8949101032210f42a986cd02aa124c7a982c9076105565c680b916f5054e465814d20b6142c217822d1549052611c823b107a051e000808d0bfa08dc00485bd15e20004092803d047213140a38149102229bc45d874b1c6d05260a9814916c6366c44589211c6e1ed438886d30e3505263f4814910c5054e40e8d951199051e000808d028e04920a4ce370e22330c8a44147994e111a092c147046e04920a3c23715be08dc5118237007a002453e8147049a042c89481911e823ad20a3c585133904860c981dd177103d634d80cf99b60ac2058c19102163d02046c00109ae00f411c823b046e0f0a01ec001099e000469780cf187e099c000850303aa00d40ca82a7007a07c435385c1047208ec11b8581002234d4058848d04ba02342d484d7082a0f6a067c03d047208dc06780f503e2099c29e81f3024103d60678267000216042a48d8a819f0004697823b046e0004067859681133e440448800819f099c2c08dcd045a33f2045cf2303022002044c05f035e060201ec4c50003022c11d8237011200240008b03176a29d411c886b0d5e0f52000c237047602240048b77040600f42478237019e0a7c11d80890012287404582b70d5e39fc11c80f5036e000432686550a0e0cf40aa8c550e4e1a14375830d1d12064421b87c91dd22ada07ac009143a07d40a380f518aa1cb434d82af03be054a0a3c00915fe28cc106850f0b22113207ac00914da187c4cd82791ff1033e0a38149047208ec11b80890012033c437892d029a2ecc53c8c3f013a022c59786af175a11cc2ca8621134e2f140c884e30dda1bc4375863d0daa1a6c37d84a7094a0ac46448219065203d2067c0cf028f134c01e40cf829230fc0f88267046e022411c823b0116033c01c814682ab002430f8ff702a906560d18bc482ab218453681cf123d051e0048d3504ba3c8c139819102aa3154393872d0dd61a6c21b8a7110ce073c49240cf811208dc004823b02920bcc01e8c3f0472004413381f3011208dc004823b01161abc15b81f1028e065463880cf0aea15a401a8d351cd2097416d80610282104c65c82ab1dc610ac73c8d771c86039c1ab419580121abc7c88d35006a05542c68f8f071e00fa0aac00916d1052611b80890012049611d8adc811712fc01e4089807a08dc11d8239097e022c0448125175621ac5818a75176a2aec2c683d321620c2434a850b0d0a30748844125811208dc0458239024a21b455e8b0514ee09d41974125846e00f425f89f10b5e1c44342808901160a7c2698c3908fa13e40a482e3047204940aa82a10a1644240c88155088e0a947748a3b101a22dc1ff8b86824b))) (q (q (ReplayFast.packedGroup 6 0x162c22a8d46813709b414d85f508c6026c14d8cfd0bea0276136844c81370a6c7d681ef0bea014455382130b7a14247e6826d08023cc42c58d470b5e02741f8823d0e220734027849b07161a140c881a5014e026c64588ef11da008c21080bf06be30b2234c23d0d550a6e136850901b6392c7ce83f1039a013c14d445988b227a2231c287076d116622c8ed888bf036c4f7445981b611620f7c601091238f201ec88f111a226444e889703de00f222ec45f08ba44cc044445f9db2117606d845d22662604086805112f50f461f5890107a2198c83b445d81b627a422cc9ef00a20aea056c3eb12020f4433180ac883b44cc4c0430fa266253210dc2f321d1036e00080db061e09b45c587170a12443c20e871104361174526867513d63e8c1bfc23d1075086e20e80db061e09b45c587170a12443c38886850cea086c54d89eb149a26840988bfc84372e2c38880db061e09b428486eb0e2e2f241bf90eb0322142c273821b069e33f413685bf0cce287a20ecb8b01b60c3c13687170a12443c22c845d083a350a22ec5c104da14247d28bc921d6067c285821b0736287c14185651e8e001412e4459861e09b45c587170a12036c88787110d0a22ac47c8bc9032244a4460441d81b60c3c1368b8b0e2e142488787110cea0dfc11e841c86ff09b428483a506fd036e00080db13d22e2c388867514963cf422ac23d18190c3e000830f08aa11645c587170c3a0e4c4be445988aa036c4bd445581b60c3c5c587110db238e44f4846f1b2205444f543938a1e23147fe430f80020e4c187844b8862112c76c430f87260c3c76c43938a020e9422a850b072511561d2850101b62e2c3888675030627a4755913302b61ba21cec3a51dbd09ae2858c2a83ff0d8439d81fe82cb323c450828281b7000406d84fb17161c44342826b08aa3e2c8998d0304da0a9c0e681650739115613580db17161c44342867508aa09b47c58c4f0322069c1ce8bfd191604c4478842d115d11562348e391f1509ae135826d01b613ec5c587110d0a38cc15381cd02ca18ba135c0db1f3a0d841358c2b0a1638cc7d0862f0f3a149a135c26b09f6175c0a1828a84d7000426285ff01b609ac1368cfd089b23742b18cd084d7036c76c913304d610ee218897484d7036c5c5870f1102220c439887108da139421683a919a221fa06dc0db0c0209b47808cd104d62e2c388843b0cea08f479882bb1f46126a21dc5bd09f6036c7e685610c0209b47808cd11e62111c15388c0883b227c45b86ab1e79036e20e826b0876120c22680db088e26f48998952889b09ac27d8e1f0ac6334421e444797161c443428fa12252142c0c88f1688772e2c388826b0d0a19d4223843b01b6113479e9133026226844a9444d93d6279c5e089bc81b7036c4d7444784d613ec2eb8e1f0ac20a2c21ec3d3057510ee135843d091e111c0189133122e10ec5e08874888f22744478bc1113d10f64398e391119107627d8f9f083910ee27d88870e8210761d28393083a3aaa211c1a7220e14a40d9441d82b2146a20cc7110e3619d4342869b00750fbe0c883ee87fb17cc1fe4411818609c21fec84f0b4205d42f242198b421494264821887f3029c42a43ef8a1644f21f4c4830f710f9e6a9827719390f8644e8a0712721dd44ff43df939e44cc4af43dd8322426a1edc1911aa50f56236870a87a744cc08643d1a0f635048998d82873f3e94300821b073e1eb42f543cf93ca3cf452343c3890e42ca063c4831bfd009e0638026833711f40cd43639f3a0d8a1dbc1a70ef10ec62928bda86ff086c28590ea86f31a8c83543578c02101c6e84353886a3d5a1a4c7a51bc50cf60fb8d3d04b90cde567871b0d361c443428675167e277c476803b151d0cc62d38fce865f41b41c64091812244fa068c0d11f910c4615e85d4861b064445343099396271426f89b885e705643d342dd8bea0a1c1608f1d0dca1e32155c361189a3e4c030809883a709a40d381d2854b20a414dc1a50c210a360ab851a85170d846dd8f93070a19ca142c349081d099e5b38b3b05fe2c5211dcc531fdd08e62fe912a84531df458c42238b420a6c613421d8f420a64602421989061daa0f9c17509e507c63678d9082eb14b4295806481ab17d414590e4812736bc2cf83b30c9217a40ed853710fa0e2489c40899ede25d201ec3ab209900d62f990e9020e1182008c5f500be01841468a2c800308a401a84c7055608e400880b9000208e4008858102ea07c41d98e29006a16742e080d5062216740498658802300f400080110eba00d42648944802300f4489817503e2099c0f98ea3006a16042e080010b3a0044788857b0906251c04441f3987e05d601a84c7045200f4000817503e608dc3ae8c150be602e40a2871c83e7088c00081750be608dc01a86590a4a1e4401e85bb15c20b720bac035098e05d20d7cf9d025905d601e875d006a08a4000859d047208dc31b82aa81172d442868fda806b08ec01a404d85f2436201ac2290432099c2e0858100022f3400080350b3e0a9410c81f104ce17042c0804d0472142461f808b03e600440ba848d1c520ecc40b408b9b5e069c045404d847200f4152803500020864133858105e607c41338581187e07cc0088285043900d6000821904ce00f42c080350a120f943ae4035807a1d7411c80010be6) (ReplayFast.packedGroup 6 0x15400480ad0b1616bc3888685019210bc4e089d104ea328c88c40c98b1616bc388868500a210c44e180e113a502b6040858b00220024448888f0b5e1c4434280e10575011627d8269034e36940278485008a07f40d481810f2e05d4042c35b09e5020602a8f31002200240288e3280ab00f4008800900aa02040429133015a0a9c4c040ad8022002401e8055010202142c580110b5e44cc38d869b0012357415380ad026a3f044af40ada266162c2d7871b0d36046443b40858b1616bc38d869b0e1e3bdc04280c914162764056893d03fe0442056c5af0e2e187438886d909f640d40568eeb0a160d841c78dbb03ea0dda064c2a70b1616bc38d869b0e1e3bdc064842f139e419c6cf81df0a1608b449b40c993ae367c285822d0441021644888a3113e419c6cf84df03be142c44e910710e102060088055135e44cc00482a71285015601e8011001201540db80810192162c6ae85af0e221c6c342869b01ba02140778347153d02162c585af0e221c3c33e8d5d006205dc0be8a7d15be1a1433a8fa303d2162c26e827b088e44a480d821f08d605b438380850cc90376008858b0b5e1c6c34d870f0cfa1c443428d5d036e002426e80dd2036039c08780e11dd2446458f846d09ca107c143410f99d22332073c58b0b5e1c3c77b88e1117a039c31340c9810203245c58a508193032438d869b021e283c20c8a50821f032400880dd019d03260088a228103004401e8009138e16bc388870f0e361a1477b869b01020324087817b04ea033a087c36101c227244e5908304d60c22064c00913b226e426081b3088e042c7234081802200244d589b7135209dc150850b045a18c202ac011007a002406485af0e221c3c38d86750d0a3bdc34d80552266256c0408d5d021e0ac409a811999d2222a087c969129e2584073c483088d02064a68873128200ec49f4055807a004406485af0e361a6c38886850012015407381b3021e020488c8275070d043e00880dd113e409c43840e78d0a273c0708081939224c462c89ca80ab26ac4db89b513523be4497403d8022002404081190be200f413483b7052e0a5416d403d8022002408c805501021d540db84dd01ce086c3c88a57007a091c2d787110cea092c0878f3d086216bc387867d0e221a14216828791863ba488c90ed02da01fc323410f8022002402a879114ae091c2d7870f0862229445688af11660eac087424b8022002402a80e7072d091e52b801121260e5c2d789570e221c3c3428247049603bc5518aa107aa2aa2125c903121e0f5447f4247942a299452a810f88da43c201ec0110012046402a808101ce1d5410d879114ae043c2d78711086200f210dc0c30fb5043e4fb89b31136274c4e1858b021e16bc79c91188307043c3774119823233f4008811900120d8457d89f10b5e1c3c77b87110d0a02040ff818300122b7c71980e1153d060e0088009030638cc1a68d9e83070044312415f85fe0fcc1e64119802200240c189f10022002404081830bfa057c08c41b3863227620c1c3a50bfa13ec28b855082bf09a40d38fd3219215940d941198306004400484fb0bfa0e9404080db0b5e046438d869b0e1e057c346833707563f9456b8b811445057e2d7871b0d361c3c77b87110d0a19d4008800909f62b440af8ba51c95060e00880090bfa0e9404085bd018635342b28d570306084e0d381b28307004400483a5010216f40618d4d053e1a3464d807918f5057e5318a13007622ba08cc70f1dee27bc4e78ba5135d036e7cf83a50bfa13ec1b0844d1e560dec01b81c70aa23d0412381190a35020604080110012036c67e80558a3236ec2b4873b00a9036e0f7808101b600443128e3308963cfc44040db9c723b62064c5850b160c3c4e340ada266044204dc4fb06c23cac888905c81030044004843d074a13ec1b082d51e55004600080110102036c04d8509050e17d4132823d1c2e0b040af82dc8137020404d80ad0191036e04080db1dad032676c80818022020406480110306020604080db053629420c1c2fb07a6020600880db010227ba064caa717a9028e285818281030bec15d40118136036c008850904da020405180c9042610c454981cd0322162c6ae85af026243dc388421383d2162c136850911fa23042fa85af039a1c4438b81910c821a14875824b0abe3eea064c0811c65028e76c80818022142404d8aa70102032410d82f3042607a47de817702fa162c300826d08de35742d7860b01461c4438b870f0e0e1b7430e867d05923cb430a861708d243ac4a4850b183e26942f342f381020324008821b01b60a6e11e84411ab9086e28480db14a23e64507823d100a029c1fc8cd905362902064c011154e09b4284809b01b622ac2c588fd0b5e1c5c5fd90ea8103004413686011e022a9c284845f1f320aec1a087b08023026c0088081015b02b4899843a815b03240f4904510f5020676c80118f56026c237848f0c020bcc008821b22660f442d98f03021a1c4438b817d02ee1b6436e875b128633146808fcb12fa024c164808112e23cb4009897880230bcc30087ab013611bc26e848f043602b42d982bb0e221bac3ad801101320d3c1ac84e10f5a3ed210dc7ab05e60e9410d839c85e7036c0f7c41d13dd026e22e8459013607bc525429b87d62402109c5091f323aac179839e83df)) (q (ReplayFast.packedGroup 6 0xe241c28c7c80b315fc3204027803a15a428585e5097e007423e84cf0309007626884d3099e12fc00185070afe34fc63882f101921754061826d04d2009c00e819b038e0dc402c80090f3e404c0118063012a0614036409584461684032857b05320254673406d856e14cc2d7870f1dee01b43a6907319d60b0a036cee100f23ae2031c5d504da0024061814a80b331c400e83710afe141c00185d509a612fc061906d09a2016403181070825018e061806308c20fb2031cb6901862c5c59e82ff1d5a01e476a405998e2134400e837108ce1d7200ec02718e212fc2bf850700061754134826d0192134426780010396018c036824501fa041c00e824708ce0d9c212856b00b1007663884bf09a615fc28380030baa030c836800100da13441368245004e018c07e810703320fac13484cf08ce0e3c1b3810300be00743df850b1c5a16cc38b861d0a863f9a00ec1cb04d209b4061800900b206d429b8b6911f616a400e85eb217a331c359812f00ce128c5de8d99025236a2081c1cb01921e6403281a103b20f2c02c40fd800215fc283800318e217541368245097e072c13480c905e234fc267846502ae040c07e879b00ca06840ce8023029e048c8698126829f055c04c836708c1016609381d700b20a7a093c0090bd20adc50e86af1d4201ac6db406d89a615fc28380030baa030c268814b0afe141c00185d501861344269806d01e308c465c406d80da063c6d8406d80d6019c6a24063804e15fc28380030baa133c03184d118e2030c14284d304623e141d384d307da072c0c880c9097e0004184806d0181018e268857f0a0e000c2ea80c900c601b61238cfc80c709b42cb40278afe141c0018c710baa09a413680c301920bc469f84d109a6133c25f800100c6018401381cb032201b40da801d023e27e40788127001223ec0a7816107da0a141b7414f8baa09a4030806304da0a740e581b5003a030c06487a1039e294c1e5820c81e303c40a5c231082503c600080f107da08c40608bbd00d637ca078c06100c61e8423040c18d56450472888a7184501b61ad81e50f7d009e0308c71097e134c2bf850700061754061906d04da03241788d3f09a2133c000819b038e0dc40a5828704623e143cf901300da03042308023004e03c417783090d56394441582cb029e344c14d43099c1e01cc67742ef905a45041778cee850f09a4136800900c2073c716414b98e20dc41b6857f0a0e000c2ea84d30336018425f80c320da09a426884cf07d60a140e7838d08ce052c136828704e60c2c7164287856e09b47b285a10e11049e0fe8c108007141c2b885bd0b76159c2b785730b8e12fc26782b7050e049c001836d03a90a1e2bf849d0b8a15ea109cfdf0022450209fc5950b1a29e207dc4b904260a1a076c5f30ac6157c2138f150bd205140ed80dc81b300044f4401f842a037c05f85b9003e0c2409f80fb1aca39d40768e06803f0c84836831b1bb2007c06c8402861316e471d42118b0e2bbc71b41bf837e0842165c2cb0612347c1948d2086130cac1968e76859739cc68d83351ce9084e19a832d1d8506f66b98bfc82cb11f469f857f04d207fc0d38c91189a10fc0d481fd059634340b281bd08462fac07341d38a0e11f40e98c388243048410942f580521ce2179cfeb05262ab2177d01f1c0d00ee34d867b0d1600ea155c5af1716161c593428b89f60aac14542dd8ab20f742a9421384d217042bf81ff08fa19dc0d38d3f090a06a40fe81db1a1a06f41098beb0c45028e1d285fd0a02028c2a842db8c0232ea0c0c5430302138216ac74d16ed0a960a08de08537208442142979ad6119a143cd4b0652353a13ec31d1bb23832078d0b7211603c45e1814d08ad09ae209846484b71aac22085111ca1092e12d8c36848f11f469f82a4845b0c7c6ec906d06ed038607090e88443363c21b82210d1e3d7a0a9c5ad0e2e18740a942219bbe09f210cc2190a4a172c7e8421d8a16086e23e8dba83f30bc417b879e83eb09a47f641f385662b320dfcbbd0dce06fc6f2417383f205ca0e7c359013106ce27d835b073219ca0c0c38f069e1af20bac50918620d840ba8f2a82f70d847958115013105d60e3811503e505b65f383bd06f904962c78cc0824307dc1498c8e8033361400c411986c230c40d6800f1309044620d8f56821f07dc7c140ef89ee073a073c5bd07d1038642785a10439013602782f513f9006e28781248017002c00d804c81bb435c1a08064819301242ec40ad86be0bba04ec36109f61cf2040c50f1cf60e44090872680ab159c67a40458c5235f43e0403d8bfe0272008c0010022002401e8055010202b406e80e10b1616bc899804501ce10f438b861d0e221b6427d805106c2032406982e31a1210c44c540e78022002402a80dd015a0114899803d12f903862c585af22661c4438b86d90c3a0114443843d09f60d8406480d305c6342444140dd80aa0044004808101ba0384200858b04ea452403a861a81c3004475a40dd8b1616bc388868500a21894070862e815b02042c58011007a16bc02a8009015a0aec38b861d0e221b6427d805106c2034c50080c905c634241a240c99e560e3c1a68542815b02b4040858b002200f42d7871b0d361c5c30e80550012224415d889f09f601441b081ff01a621c41f08eeb0292016a056c0110102) (ReplayFast.packedGroup 6 0x33f4288850f16a214d47ed403d807a022c22280110eba016c11f862480b7022c22280951fb611bc0098ed7007a38cc6cf87270e52016c3428089016209bc13480c31db218bc07e81e920aa4304085806c8163004c76b803d1c66367c02d80890b22022c22280951fb609e4660819115f9025601e808b088a00443ae80131dae33f471985bf09f6024c31781ff0112335c3128d9f00b71c9c33a808b088a00f47198d2500b5024e2c8827b0bbe1c9c342912901622682045c03d1c66004c76b859119fa16fc2bf85050116024c3ae87470bf602247ea862f04f602542ef87270d0a44a44d08c510322042c7a08fda812b33f40098ed70a16086c7ed850f016d024e28280131dae00f4719809304f618bc67e80951fb6034c5c58711093a1bac2ba847b122a2d42069ccfd00263b5c01e8e33012609ec317857f0a0a022c6f58d43012a3f6c132827305e20bdc0d48191114e12fc5a840959cc230e423e882903560bdc1b14093816e00f471980131dae164467e80931cf6177c1a68fda8127004c63c8ed68117004c76b803d1c6633f4312827909a21d74004821b0a160a82031c1df0601004e02c8d43007a38cc67e85bf0026018c222857f0a0a1b042ea85f50bde18943ae858b0012091c10d80890a161cc2031c0011db200f4008875d0afa33f42df80130bde1754284808902f223747ed90491c65004e031801280db33f41d48557075a0ebc694842b1fb60d3c27086ed0de23cd434d868b00d9004e01e844500221d742cc85d300023b6467e84d9098e002c00980fd048603aa009cb5108da00f4719859503d2004c33c86890d3215741d683af00da3494044406d807a38cc67e841704da09a4312862f04ea33b488c8f3d056205f40bb8f770361004e23685e100b2350c67e86d10dba1254249801302f20b8c7ed81750111018e2e680591a8600f47198cfd004e022425f84d309a22d442f0875d0b2a16bc38b861d012a1894132862901260c6c07e840f07da0bfc15e8e7500de359202cc06d007a004426a875c807b33f42df805900c6398c3ae803d0112022c76b84ff088a44cc02d408b99fa16fc02c80631cc61d7401e808900023b6471c806d899e111201eccfd0b7e01640318e630eba022c76b806d03fe00f45fb83748117018c3d785f10b4237a46d187bc80db3f6c02c80630a0201b418b808a80db01b42228cfd0b7e01640318e630eba161430582e317161c44375846f01a62d4428989151d22138a069c46f0a0216fc1e1819109ce138c1a7850b06ee10941d1839b0ac60ecc13f408b99fa018c3d785bf00b2398c3ae8b8b0e221bac501891516a21314031406d99fa018c3d782471fb601b425d8b5080db33f42df805900c6398c3ae84ff1dae2e2c38886eb1f6617fc23985130542138c1398ea517ed018e11582330eba350c02c8cfd0c4a022c0ef806d01121114284823103a22bf40ea8191009e018c5a888a71fb605cc30840638a1208cc3ae8d4300b233f426483fb0b661c4438b86d90dd6018c7ed84491f9643ac2738ed705c6142c1a786bd022a17b404c40638a1233f40ff8062811708cc3ae8d4300b233f42df800104623b64045844501a644cc5a880890b4a132428481d5019217841fd8415009e1c146a28c8d01ca2064753408b84661d746a184d30bc20fec1ca870480db1b04119875d1a86016467e81df0112091c25f8afd1fb60c345a8405980b2016e0008ed880b301b4044805916a2173404580f3004e1354222805b0eb903ce03680890b9a03cc013844481e7022c02c8b5100da022406180fd0b2609a431781eb042a11b426b85e105fe0b9c17284d50eba16bc3da80f30e2205dc0c48707223a195a045c05916a201b404480c301fa164c134862f03d61734013844508da34ac0be817701160c8426c875d0b5e016c3888707075a0ebc796408b80da02242e68d43004e1114134862f03d601645a88d2b02ee05f423680c301fa085467e85e105fe040c171817b1fb6022c00986e30daa1bac37e8180820711b42c98d0900fa1b5c1d683af0d7e182415f84a881fb044c47640d399fa161c3c9854700b605247ed406d80da08cc3ae406d80da01645a885870b5e44cc38b84450c3a025405bc4cf1a85025667e80b7206a08747ed405980b201b6115862480b3016404482690c5e17342e980c3055212fc26384450eba13142648d4307da16cc38887170db21bac30e80631fb611bc7638fcb1dae0b8c0c0850b1fa1018e67e836118ee034c2858ed717ee0a8202cc001098e3b643ae9133097e1112013c0030a0e15fc78f806d003a11f42408569004e1d4c26784bf00b2309c24c847d097e076c0314059803a15a42f2802780da016401384d1097e2da400e847d08d6134c26780030a0e15fc35785d501862ddc5be80950bbe1ca436a8259094902561188a1c80db141c2bf8ca080b3134425f8027003a126423f84d30006141c2bf866921aa030c00080b322822c5c2098cb91c02381c1938cee804f141c01380c3000615fc2ea402789a6007423e84d1004e104c11e82310011009e25f84d3003a11f426884cf0006141c2bf802700b23c7c29982b7001216bc3878ef700da177c1398231197232f40388eb880db000416a82311f0a110470a4059897e007424c848108fa133c02c80091be2088c1498299216a0dcc031cafd0a6e)))) (q (q (q (ReplayFast.packedGroup 6 0x3624261834f180e2cda08fcd91000205e43ff40fb800a004a02fc7f100be08fc2fc857d0e9e053c119829e80fb02bc62a405f8fe213542be85f90e9e08cc11f8121029e19c4415814b091e080c2dc84c70b6a09f407d84b5071e0b8c100836706e2072c03e80b305f21cdc0078425075215d414581b50e66017c61a86d7023e35fc09f87e480fb19c40ab87e1085e0eac3f187e90fb211b403e4157909a4334429414f800a126a0a5c5bb0ce20d92090c57d0bf21d3c28480c307ca36b4119823f0ce2286203ec1e90b2201f2062c165018a04820a2cdad0025050626a8b14827b2e2c28788df1ff9043e13d9022818b17d406240ef8916043a025c04b01dd00de2c380368273170466b41378b420bca07cc58d05d1023e205808e81db09dc16e40d581da2c3c06a84d1026e04f407c84bf04d214140e882f705e2004c3a284cf04be0adc14782911b0a1e841ac8c57065d03e63ca8b1705ee0bc40fb84cf162a050425f80232026064409c80f882831d140fb85c107763c1c09c8b1881f303e4595413d961e133c58780ed026e04f423d84d1162a0cec15b8141161e11ec0388d2d1abe34dc3e480330cae1a8417582c5058e35a47278d6e82832c3c23d822b0462151437e87030e261a6c1558acb1e5e20b209eceff161d04de26880d5162e0c5423e81f70b8215fc09b8b090b4e40ec7c18c3905ee1eca09bc22b062a133c0b28b150b1212fc2d787170e36187434d8137027325ac58881e11ee103562688b19162e035401388d7097e133c5c587170c3a2c543a28247067604ae462900081ab08ac25f84cf162a0aac38b871b0c3a1a6c09580d5026f2b344b7812f9dd601de03b854e81ab2c5409780b101aa2b12097cb150a16144419d910907b62b12095ca8d14f625440ef8f71097e2a22083c1df00b103e64538b2681db2c3c51f84cf09a212fc58a8a3d147203965c580e18e2e187406acf7100f23ffa062c26d08c502be23685110e4e1ca439586d90daa187468487870646150a04cc5950a2209e480140939dce102481a4055993e27a2028c05102f2077c0e280550272082a02ac6750d2a04dc2a7405182f219b43378f350d3228bc105403582f2064c5c786790cde070c03581c0803b342436c86fb0a2244346584005803a01542f98005015e06bc004401d803a17cc0028d9d0a623e746708427028a039200ec3b3003a001454087cb0766158c12b8051003a00146ce85310be63384540859d1f3a16fc083840b006a0a5c3d0814508520dac1b38b17025623ea028c001016600140828a80803b131c002c0051d56007400290e90132092c7ce83051bc21e840a28758803b007400290e90132014402f814a80a300747ce87a7000a43a43e280c508160144049856b084a136c1b383690939024e7ce800521d2024c3d04051800a43a404c856909d20142062c0051f3a0384062401d986e065c00e80c5800a43a43e2834b01f1007600287c5081630dc00e8eab09b5007602a80c5000a1f1478a856b0ad2157c00090e90be616fc00e820e818b00142f985eb1e2a15ac213814521d23e7414a87a081330e041c2843280a3024c01fc5371e2900160028633032e17cc72f884f1f3a07743e1400580aa00fc0028141018a0572002c03f0be630142f5856b0a42148c0028426807f00fc02880991bc205c204ccde109b617cc2308c050ad60154213813d08160572030c001048901460a0803f00aa3e742f980510fa6178c230815d049a103426d4051828201540ae8c37007e05c42f982d308c100fe02a85f30b7e00fc2148425027a15ac2f4871504a632ea01fc0550be600fc78a85eb0ad6109c02880610f5200d2030c0010be60a540978e58803b0074138405180aa17cc01f85eb0282014422d8aec80a300fc61b85f308c2134c07c403f899e0e2401f80510a6d00fe2f98027012615a42b684cf0c56000402a8e590a0a09c47308061007e0d9c24e4061845e127201fcf9d007e0bdc809834880ab3e742f982fb1f2e03b4030814f02b605643d680d50fba02640328de1180a17ac1a7852d03b200042b584271892311c006898502ae11846358cbf07d60af41098055037e25fc008899113261cd44c7415780c2053c17d815901323e743d68c050abe16fc22d83691c09053e87487c500c23e5c7ce875b14ce37841d0823d01f1052e0288eab0a6d018603082fb039d03b60768640829330f45c9413f8fc629643ec412f804e09c2094c47d0515049e2fc8012824708ac008411584d2372a089c2831b0a0022081cd7b0a2a346a00fc2ff003d03a60fb823a806f16342c98b82804311fc24e401781e6133c08180170a020d840748f4109e6046c28d40178a02005c07e837b06ee00dc1a884d705f21cdc0108348802f16fc2808123002d040e08183610a02045408941238b023fd208ac5bf04aa17542c08016822716fc21380170ac63fd2081c5010cce16fc2ea8255085103f61d2801281e717f400940eb84d20754741804f0346008a06ac15901aa0396297806481a7450472940b785260cf2058c2770541025638a82990bd1024e78a81db1809022e2c3813e81130e84009406d869a024a02dc4c71491016602c8453089e0ab202cc70508a2085a01ec1eb04ee163428984731f0e18b439386850e0e3a141d482488027004c02c8d42802700f428580131dae) (ReplayFast.packedGroup 6 0x179c0b28f6480cb3e7c03b8de900e61b24427806480ef004400280771a0d024e07d800880e716640398107002501ce00980f5099e03ec2c1859d0b5e1c5c35881370b42060400480050b3e134c61c82e300e6024c3a240ab885e23d2049c5af0e2e187408683951dd501ce59d8b670156099c58a8ee500e60ce2018c5af0e221c5c335861d012600c47984093926a024c4f54137802601dc07a4107800a38b207ac013000a16647168013000a168407a40fb820e03ec3d580130bea16ec65d8e3d182a0ae4112410781f6134c11e80130f56041c2d584130b61041e07d85f50b7632ec15e8013020e08f40a740c183220302083c5f508cd03ee7cb80fb01eb0044683407d82620b62025c27901e9007e000801f026e2b5200fc9cf0242142400f807d15ba055438b861d0e22012c0838ad715b61e3c009815b14fa04b456f801b1d6a07fc56c415b803e01f456e81550e2219d45fe823100ad04860838ad7098e04dc56a895f15ba44cc090413782fe041e083817b15bd03862eb80e0820f012c56d85d7003e01f456e80e181c2056a03ec233003f288c0838ad703022b742be818915aa004c2fc801f0e9e257c0008c93139d007e0c08add0026062456a810715ae04dc560804b15b601f456f8243003d01f6328807c831306042688adc830300240088ad508fa012c083817b05163ad20bdc013000a3ad2083c4c715ba12fc083413789a6136456e810780222b52025c013098a2b5c2678ad502f6135456e8001139e041c4cb81e903d6288c53e81370b8209a438886d91b222b646a681a70ac238bc025410789aa2b742678ad50022133c56a8001139e05dc0be817b09ae2b042628ad709aa2b742c3850308da085409b87110e2e19d436e8d970a16234410884a5060e0bf4083417b899e05ec26a8adc82f700041ef8ad4803f207c3c7873f159e08cc51184d91582422c263801f15ad05d608682bb005212fc68340918992024439d836102ca10a2048c0910b56005c2d28175046244fc209833d0b9a0b7c0094175897e00940aa87110e361a6c139829302ea00940bd9011030200a44e7418195ea3324579417b93d644cc5af417582aa1c6c34d87170c3a05d415780751fd105d64b289691d32258a0b2c23111a644fa048c5a517e20a040484159968e143c5a441558b6605640ad8025043216bc0ac815482b716cc5c581590e9a16bc2c4858709922dfa0acc013046205642f9884f045616cc1f58aec82b316bc2c38b8b16d62e2c0ac85b3171608c480e41599c9616cc5c580cd1af208a20a4c5af0b0e2e2c5b54137802633542d9411792a2000454582b3161e2a3471c89ba820f182415f40a58ac215fc05240d78bae135403440b782f231d2034cfe71c9600044f080b700d217bc2be824310621d3c4778a910ed209d41198a4280d3392c00089e100d225ca05bc23f1d6901a60ef802905ea1a5431f40599c96016403482b309ae2d22034c4cf09a62c5202cce4b00b201a42698ae500ef17cc01340699c960164034815b0566004c5a180770be6397c00840779c96000428f8b430b5e1c4433a8509074200441a885a115222ff412680e280d3392c0ac8b4a80b3392c0ac814900b22c84269815913122bac0ef816502b62e340bc807714c2349433c86750cde1a540e280690a9d01de4c4817903be0a4c03b81370d7606442f98ee7171219bc34c902b046220f203bc9890a160bd202cce4b029205940ad80b72266016403b850b09a6035c573407780ee0a4c35d84d30be644cc5738107170901de89984d315ce29742c581df0b5e151c38d869b00ed016656181df0566056c06b850b022e16bc30d871b04e61a6c02c854f146e357409a88e4822f161c0ba40d783be05ec7b340598b42179c2f98059163502de4b680b709a6260a05bce4b02ca00444b687630b7616840fb8293002617cc08b884f0d76089c11880b70d02035c2e8826309d607ea0b2c15902b62c2c0c084d313122e34552817903d605920c0c15b1616134c4b99133168505ee02c8b4082eb12fc58e41499c96056c0ac8b0b09a6392c5a18149002229840f4898902f2059669584c916d10526144850b0b422f540b28989154a05e40f58b8f1a5619e45b486e1226205220b2d13312e5058600089e082b7000415d415989b20d720abc59117dd000e136800305b501860308e250621053e2f9859f0b320e8413540c5818a0ada0a5c005051504fe11a87fe827b036c00941218002273a07cc501172903c600089de811f00044f5402580260094078864307ee16241f9849b0e8a3c3430582e300020aec899808f021903c60128643004a0fcc3a284d31a0d009607c801307d616ac65c80f1004a0022078c5ab01e103e60908589002600141f580f91b022dc43318adf0b5e1c4438b861d027a2d8c30582e3099200145b8846f0dd6208c5b88b75030a0604329413d8dd6133c46d84bd16ea0d3c7e18b6a81f3048407c813f0296053c5ad813d09862d7a0a7c4cf097a04f45b3414b8a2611cc2c48b8b201e1c5c1e08c94827f2d7426784bd16da03945b240f98242004c1f580f909922d94072882316d903e65c5870f1dee1c5c36e87110dd61b6400985890642105c1f5860b1b2203e40198823027e143c1bc413f89922d9a090c013000a134c59a8b3f0b0a2e2c38886eb1672182c09e82e31676)) (q (ReplayFast.packedGroup 6 0x3e40094015802a03f404f8be9013e01e45eb401580560054016807917d100b600a809e8057005404f8bd6802b004c1d0802b0afe17242be801d0066136c24f801517ae2fb45e5802d17be0c945f0838309622fcc5e78c1f002601ac32b8bb7059e0dac5f28c4b17a61e6c232402d80aa2f5a00ac033005e0e0c0298043187600b440183bf007200540438c1880870074019813300a500be00e802f00f500ce021803300e201bc62240438b6e00ce2be8042805715f4015834b0066010e22d807301fe1052019c5b700560d2c0158033093e019c03985d10b920b042af8565044e1c7c021807118f63114634818d184901ce2be845b074e103c1c181c880cf00ac2be806708260f6420a845b003a01cc193810280e700ac2be806708260f6420a845b0abe0294065850b0ba21724160857f0b9e16041b3837118ae07540394067820200ae01984c9005600740338bed00f7323465a832719560dc40358c1280cf00740178bd717c20c945ef805586e20b82017c01d06660cb4652837100ce302a015c57f07060d0c00e802b179631941998c5f18760b440dd83bf005d00ae01983430962015400e802b17ae0ccc63f837100ce300a015c033003a15fc2e7802b02da0efc1898015010e06ec03d833305c1021e0358bbc80f701ac604402b803a0dac401802b00f631b41998bce80f7157c2e485e7093e16040b4818b0cae0b3c350807117be2fcc5f282c70c120d5403d808707e60bb400a8011177608c405a40878afa1a7a02acbed00a701c464640338afe15f404484da805700ac5ef80331795010e0828bbb00e23062016c57f067e1982015c02d0056317a017c015182d00760ad8b11022e00741ae8b18803b00740178117000208cc4d6401d803a00bc0218001126604244dd401d82962c3c0a7846d04f6163458a85110142181c12081570e4e061c7a9801d0592021c0198f2c805f045c26a805500a609ec0f480430b1a2c5428880a102ae1c9c39486750d0a1bac33f8ced17fa18d410f802f026201fc0b58745082e448c630864508e63f0c30682cd1ea5014e02a81e90086014c08b812712a204e406a895d162a09e426f82d70e4e19d4104813510f1049e543810980a6045c13485c10289015609b804312d6015402981170afa004c0a08a0d11522e440bf85bf1f9a288202ac04300a6045c2be813901aa2c5402a895d024e328206ac1170afa17dc7e98017164501562eb851101aa015409f8e930db21bec084413f88da14442c6817d02ee1f2432b865f0d5a078c2a286fb0dfa1be436c86d51dee34243c38d19058a256430483c703da1b6a083c51105ae01d4620405588da14442c684a70daa1bf41eb40438bae01540a78b150a22041c09f8053022e010c09c80551442050611981168087041c02a85d7022e035402181eb0466283209fc2f501a9041e00089da80ab01540a58b0f0002045c649823f1399015608b80990281014e08b8053162a17142e98e6280a70004029805502e2041c4e6811709f614244f489331126143c310814d027d015602a810703122772029c10702f6059c08389ad02e2041c4e6848f00a63b4c0ef850912650156284805482f713ec4f4405582962c3c1598171020e00044e689bb1266277413b817b162a077c157869509f61bac02a4107820e059a0c4c5cb1cbd05ee2e985c51cc6045a083c1170282142424782b3020e25bc0b881f300521a5437d812e820f14240b885d302f625740bc84fb0a022b1c58a850f208a36440f3855503d61a740838a7a82f7171408b85d302f6398c58a417b8a1205ec4b5417fa12200ec396417b85ea014428784fb11d105c611f811682cf1414587415b898e045a0a7c4d5022d052e2688116826f050408bc00113b62c5c08b8013026e2c3c64380112266055438b861d0e2225ac58985090036028c58a4137962e045c09b8b13099e2e2c38b861d07262c5209bcb1700622c62096c50f020d045e58b812d026e2424115814f162e04b409b890900020acc58a8117029623ac44988cf117e03846a980b107de239a0a5c00113b60acc58c801f02aa10645434117829e2c5c09681371212055438d8b0f00020acc08b814b0ede24cc4b7803b12b9053e0968b0f162e00043a281ff0ede25aa0a5c43910f104de0968b0f162e00440968b17026e004c4b580db0e8904de0aa871100022c3c01489da825b133c009847d097e052c3a2410d897e14ea083c6ed0e523aa207ac50b01f100c60188012818f000404ac10d057644cc683403f90f640d447c4031812a00c42f980fb007e00042dd8cbb1cbe09c204ac0051a0e00fc01881550e2200040028077857600a40864073821a0aec75a8d0705ea3f9a018c011000a341c26780051fce024c2f985bb197603ec01f800104e200c40638251076100c607d803f000217cc2dd8cbb04e2024c23e857f09f63eb403990251872320c17881fd0af60ea42d787110cea133c0088093000203ec01f85f3000a01cc0c082bb1e6200c44208f3d03d200bc43d89790e0e0c1c032c47708ea333430a403f807e01dc7d683fc807f17cc0138107026e17cc03b8509001604b403980fb109e019401f80f5012900fe2f9803f049a372209bc06500ee1424005812d02cd041e03b8509001604b403285ab02e1002e32e800a81eb019403b85f300e61e2414981f703ea) (ReplayFast.packedGroup 6 0x35c1d480571b6608140b982a70d86280c1f3840080470e84056400d8062000400881550e2200344f4800f0e2e1874284802313d6006c4f74023800200344f4801102aa1c440518012801b003c006813d0022003400780010246008c0ca85090052069c1348f4f1c5e2f4400c851b010900a60068011032a003400785bd0052030c05080128053003407981230002004400684c502aa1c3c3628ef709ae00740148a0913ea11b46b180f5002500a60198047005227140af89be808f27540af8ace80533d5c2768ca70869008e0aa870f1dee003c02380490d6a3e545fa8f9f0ee21d943b38f4108220d4a006c001001a011c02487431e8201ba006c00113d6004400781730046003430882ba8047055401487170c3a1424011804f05760d84668837b0aea0e3c8718dba805318a415d400f8246004c014800104e200440aa870f1dee1c4436c848f00ee02240bc8031011a16fc050809106c2023c171849308d6003a048c029000209c400881550e221c3c77b808900ee05e4018808d0b7e028404889531302106400f409190ee222c43a8885110e143c058408d8d0a00cc4aa842f03d621dc445811121810226014800104e200440aa87110db2123c0448fcb092627a423585bd011a025c048809506c2003e414828b035a1694007816f0992024a044c07700520004138801102aa1c44375848f05c6124404889e9057616fc00280a10111024604a808f8286046203bc029000209c400881550e1e3bdc38886850cea1b646c88495092e11ac2ac82e3040e27a427d8119011a00cc217888f112203b44514029802600c4014848f018d00a603b801102aa1c4437586d903ee315c043834f08d6005c6d78495012200a4445888518e6221a014c01102aa1c44014808f01b2054406fc00113dd024606f801102aa1c4436c80910fe2047c41c409180220554388801f0e361a6c375814d056a0244071897d0052023a071c1df18e625ea048c01102aa1c6c34d824e80ef01dc000809080ef00440aa87111a5e005c03b40df891e000400980e30122005c04a4091802207dc24780df01ca44cc4f5809501c202444f340e58022037c0fb848f12fa038404a809112f1038e008848f019a025206fc03103dd035e28480448007055400140d58b72090c2a5823f054a0572065c4d30005005600a80e6817b005411c408d802a023205ac015017902be00a8612814b005440940a1802a353204fc0151c3d025e00a8dcc8127005440c4087802a3562030c0151c99014e00a8ca0809700541e24045802a3f32012c11b185d000e00a807b010e009423e803118720bc42828c83062a000c0fe804500a6004c5c58e1f0e3606040258f30808b00542de828b193236ec0d58a030955000e03d8001010e009402280310006024c2d987110e1e3bdc03080331e6210bc725840102ea028447a406188fa00c4030409380f6009423e8031010e018400e801307e60ffc0298b8b0e363cc4025801f09360d5c321400380f60004043802508fa00c461c82f10a0a320c18a80930066004c001868d012e27bc47e8a5103062a7a04bc0311716025c38d405d93de23f402e8a9e812f00cc0098f31085e392c001804b11a1024e00a828b193236ec0d284af0046280c50280971a510116043807b004a011447c4061897e0a2a022c4bf08fa00c4145806e804b0054049800900f6141404384bf030a05243878ef700c20fac00980251c3e011479880a51c950186000800900c227a452588f7109608f441c4061802a0004043807b097e027c04981490e1e3bdc38b861d0e221bac0c280090a0a150c009838f0006387c0308b6b1302377c54f406180c23cc4052c10f0801027e00489eb11f22934425837e80c300542df80130c0201ec28280010b5608f40308466811327ac4f78935137a064c8934087899e01ee008807380e601e60168a4680e7007411b823d0022384c07d80730e2219d47ef83ce80e73d2c130406f885e00ca034cb8b0e361a6c35484ec80cf134c00e40538062392a019c03300a638b202cc2790cea196a029c24300a5015600a85db1a99014e029849a8067014c019849a8073354c2004033846200cc75a8039099e00c47258f311fce09e487084bf1689014e02a806700a6016400e8b43099e12f45a480e51689015600082bb11de019c008805300b238e40aa871b00aa007401d89731522142426b8269054e2d244058b4680cf2d2c02984d90039014e00082bb01be23bc00080e30026110c019806705c6014c5a083ff0062392c8038f4b109643742ac87110e361b64325869b003e290c548814d056a0ac41398493168601ac267813b1692042c2a78ff112e5014e0298e2c80cf014c716801511de004c2218b4107fe00c47258f4b21ba1c4438b806700522a444b982a70a1209a43098b4702b243aa033c3ff0026110c5a08b43099e12fc2828c39168e2d240a98b4480a700cc03388d5098e241c268890501ae392c26a82331216014c457406782c200cc00f823309aa13445218b431f5601a202ac0331d69014e05784de808700543a74033845600cc11f8e2c8067005401c80fb1c961614019853f00263cc428287611c3e1a1c39484012252043c0c8850b22120562019c23f1c5a00cc01cc011168500ce2678b48805f169c074402d842a004456a8cf7042a00440188b628057))) (q (q (ReplayFast.packedGroup 6 0x6a003c4cf001a12fc00340058026009c0028014800f004c01380050a0a14fc016800709a6008c0948009056e11cc014802f045a00dc25286d50dfa15140388d68805f11cc0028c57019a0d3c04584cb1f8500a60168473003a009c009802918ae101c1a78d1d06520cac6bb40238a16086c011400789a614fc0098027000a00040598025000e12641458023056e37d4035802f06da315c2098cb91c29001e00e85051872008c15b8e0319e6001c19390d51c1500fe0bc8fa9199d00e628480ea8007000c5b04031800625fa017c00301a500b60018b688053000c12c4027800638b2012c0032281008e00186ae8043000c59e401b800627b200cc003149d00560018b768023000c54e400f800623ea006c00316e500260018b6e800f141417880208007001c065822b000e134c00e800d07fe000c38d869b099e004400f801519b200247978a9a80130044004800709a6000c3888675003e00541048555001e007400683ff0e1e3bdc01388d70002006405984cf019612fc01885ab03a603140c28e4b0bbe3854139802f082500560068009000e133c06584bf0032004401880010b56110412d80a7054202c4460827303a607dc0608a7e801f007c0048007004e00c42d584cf0c06003426980030e1e3bdc38886eb11ae032c25f8019002200041238185001e110461180a71ca202c408a88c0801f002400384cf006212fc01388d7048e061415b84d3003a00341ff85cd0b86000400c80b30196141c2d58e150826012c19885a701a206e4075400d8012001c26980030e1e3bdc38886eb004e235c2e180cb097e141c00c80110062003424d8247107e20dc41c801f007a045440a40078032001c41a801b0b0a00540038001003e006400480311fbe00b44798a47029a055486f87110e36003c139864b0d363fc415a810b00d604ea00dc031000e2d8a00cc0190462032a00cc019000e08c40394019847a001c269823100f1002600c84cf006200244c08b750036055438b871b0c3a1a6c115812f0241002600c80cb001208ac00f400980620064267802317161c4438b86eb0c3a00242ba847b030a00a40128b6716da24540194009803212fc5c587170c3a1b7401882a90012161400c818501620094019802915362d9c5b681f708e6021c25284d304cd00a65c587170c3a04aa012c42f007d008e2de8019062a133c012801b187207e427c847d1906008c05284bf005200747a5870f0d8a1c5c30e8031051600cc01c80ab0a223d3481a897080732d9c7a68b3a804b0064267802500cd00a62698018804b006427c847d19060c542de83f30036055438b861d097e30e40fc8023014a25c459b81471675008e00c84bf02aa1c5c30e8011219e03bc0c88d53152e254c0a38a9a8037032c00cc007002a01e40aa87170c3a001c00a8ad500622d8c4bb8001001e025400b8b5f03be40d40a38ffd0a162d6c29a8b5c802b004c003822b00f6291c00380110002198c7ef8d5c8023000400389e50062000425f84cf002211f414582ba8023000400884cf13d6009c2e684bf0a0e27a40e68191114e279a008c001002a27a406581550e1e3bdc38b861d0dba1c4437582150022161449a84cf13d6143c73d90350442000425f822b13a90056018800108fa0aec009821b1052133c0d9810c802300c406f400f800e2d8c00f89e511e6106454a400d808a004a003c00f000e003400881f704d21ad40118509002a068c0cf81d5009e3c34501834101ba044c01240158a1238aa006c011000e003c134802302aa1c4437586d90a123f2c1718031039a004c057850900a607dc35a85c10322068c0cf84e720960d3c0c286bd06fa0e640278d85003230bc05a80eb076a0592003c007007200440aa87110dd6003c0068db30db23f2c1718015003a05f423887170c3a19d428481b70062004c4608a9f060e006c04187491535001e00881550e22003c0068db30db2005400e817702fa11c401485bf082e1a1433a80310026035c00f800717fa0c1c03f8e8511f9001e00984430e2219d45fe80070d22029c20c8231107d00e6006801102aa1c4401182030cea00e45fe8231184500e60118a98805300440aa8711001e00cc01187170c3a142421788f70062392c693801b11ea131447c4023802208c40078123002a123c01182a7013600341018031002205543888675003e10045fe80690881008e00780230062048c1538015001a080c00881550e221a142d580290322011c1b08033003e00e402e40478b56003c00880150046003410182a7071e055438b861d0e2219d424784db1856142c2a186ab17fa2a6a014c1cb06d632dc6004023801e142406480230026365c1468eaa8047048c0068203001e0a9c2de80150b56004c1d285fd014210442098460802b00541188010802b005426b80130742003c026801102aa1c4433a800d041215645fe800f0a12123c009800b0db2124c17186bd004600c4725836100522a7a011c00f0026142400881550e221b6433a800d0412156424982e30d7a2ff4247800b0e2e187401182a7005200cc7f3842f003623da014c509215e097c1ac8112804700440aa87170c3a1c44007850908020d8454c801b153500560078509091e135c009800b009a00c40068203002205543878ef70e2e187438886ab0882038400d85851ca2308c2de8023002a) (ReplayFast.packedGroup 5 0x283c0218942800b00640018009003a000400384d109aa136420684c7001617e400f82a30032000c00284d509a22d7c00f8009003a000426c84c700162d9c23680b712fa17e409a813100860c0c54d40058032000c004801d0002001c26884d509b21034263800b003e17e40068b5b00a225e402c80431e7a001409a807c801b003426f851101321c9c394851d0cea1b5479e83070f0e02a423680648017006400f89af13d6279c4f2800d09be11b47cd40078006136400184d500320004004801f003a001c4d787ff017e05340078fc10d2e18f400880f6800f00740008021000e0064001801f09a2002c41a40078006006400e8001016600241df801f1f56003c0538007098e16e4006827d1c0d008600c801f004227aa005c05100bd002600d80190006004c217800b01aa2cfc2fc801f166a008c5208009167600044ef805112e2010c2638a8f02fe2cda004c0190006004c06a8b3f085e002400f8055081a20bc7d580f08047006400180d5167e17e400f8001046a277c41780a7190a2a3c021897100a2135459d400b80060064202859b0bf2002c4fd402190763eac526401d8466000a00dc4d10005006611f8002802f131c001401589aa000a008c0410039003e1fa801c801b0bfc00e400b876600ca004c5bf0065001e02d8018800b3d1400840038026009c00285bf0036035c00b800d003e000c00481ff002209dc00381070059001e01380030012001400d801303fe004403680190b7e035c00f8277002a000464c8191037a08c401240038026009c2df801b01ae001c00f85090016000c00b800d000a143c011801100a6003c01080190b2209e4040402184d207dc017802901720974791802104e60644092402f87720182014c11d0071003e0028013004e16fc00d80d7000e007c2848003002e0034016858d010209e41398023002209a423c872b0cf211bc2878015001e006418381f7022a29fc09686eb03221b5437d81f11bde1e1c0be817712920b147964023800a005c006850f0026009c2df801b01ae0054001801f04ee003c01d86f10e5a41ac2ef834f0b1e315c01040178026009c2df801b01ae0054002801701b6007c00484c5002200f4016401b802a00040098027000e000c018801b0c52008c0068501074a02f413884d7013a08f40048025007d008e0118009003600c40038003002a0014013800f002201b400c822b00a2007a011c01b0062001c0018015006a004200dc015000e000c00d8031004e005c006822b003e0144007401b804e005c0068015000e000c0188179000a004c00d84fb0032027c031801e803700240038003002a412400c40158002)) (q (ReplayFast.packedGroup 3 0x8c012801f04f200b469c80bb0062033c34a870707520f241f1802e8057006c285851116be03cc015403191b201d47fd402f8a22005459d402d8cfe1a5c067402983d21c9c394872d0cea19fc34d820921e634e2002c00511f9009e0138012800f001c47a400381aa000a00cc0190d19009e2fc8002804b16d4001401f8032007a011c5b90005008600388f88023090c001400f800e23ca006c0071155002e00387de80132254003c013000b000c00e8009000a136400180d5000227bc528824300320efc00f883f211a18ea002c0190006002400f85f9003a000426884d509b2131c0058005149a2924523817f00a2) (ReplayFast.packedGroup 2 0x40018017000d000e00180150041000e00180110015000e0018027003a00240028023003e0bd400681631285003600f85d70086003400c80291b3d001600d800e8007004c0018004804700740118511002a2932011c0230002144400a89ea804716340f4802b08da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29281 : (runProg 6 (evenMask 217) (s29281,get4 s29281 0) p29281).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z451 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h42 h46 h64 h78 h84 h92 h102 h106 h111 h116
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s29281 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z4799,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1282,Z5400,Z1282,Z1282⟩,⟨(R Z2264 u42 42),Z6056,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u126 Z3306 126),Z7148,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4930 u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1580,Z5516,Z1580,Z1580⟩,⟨(R u121 Z2542 121),(R Z6504 u88 88),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3579,(R Z7553 u82 82),Z3579,Z3579⟩⟩,⟨⟨(R u92 Z582 92),(R Z5025 u78 78),(R u92 Z582 92),(R u92 Z582 92)⟩,⟨Z1779,Z5649,Z1779,Z1779⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z6758 u68 68),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3830⟩,⟨⟨(R Z886 u20 20),(R (R Z5276 u42 42) u106 106),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u71 Z2007 71),Z5814,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6894,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4829,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1365 u28 28),Z5431,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u46 Z2304 46),(R Z6178 u82 82),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3339,(R Z7211 u82 82),Z3339,Z3339⟩⟩,⟨⟨Z443,(R Z4950 u78 78),Z443,Z443⟩,⟨Z1602,Z5552,Z1602,Z1602⟩,⟨Z2626,(R Z6592 u111 111),Z2626,Z2626⟩,⟨Z3633,(R Z7704 u88 88),Z3633,Z3633⟩⟩,⟨⟨(R Z647 u78 78),(R Z5050 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1818,Z5685,Z1818,Z1818⟩,⟨Z2859,(R Z6789 u68 68),Z2859,Z2859⟩,Z3875⟩,⟨⟨Z1053,Z5308,Z1053,Z1053⟩,⟨(R u102 Z2067 102),Z5861,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u121 Z3057 121),Z6938,(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4498⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4868,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u92 Z1439 92),(R (R Z5464 u42 42) u106 106),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6300 u83 83),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3441,(R Z7284 u111 111),Z3441,Z3441⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R (R (R Z4969 u42 42) u78 78) u106 106),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R Z1656 u88 88),(R (R Z5588 u42 42) u106 106),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u116 Z2697 116),(R Z6690 u111 111),(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3703,Z7775,Z3703,Z3703⟩⟩,⟨⟨(R u71 Z739 71),Z5209,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u116 Z1847 116),(R (R Z5761 u42 42) u106 106),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2888,(R (R Z6833 u68 68) u88 88),Z2888,Z2888⟩,(R Z4056 u78 78)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5332,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2194,(R Z5964 u68 68),Z2194,Z2194⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7049,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4594⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4896,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1498,Z5486,Z1498,Z1498⟩,⟨(R (R Z2501 u110 110) u111 111),(R Z6374 u82 82),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3517,(R Z7437 u88 88),Z3517,Z3517⟩⟩,⟨⟨Z547,(R Z4990 u78 78),Z547,Z547⟩,⟨Z1706,Z5617,Z1706,Z1706⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6736 u68 68),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3784,Z7845,Z3784,Z3784⟩⟩,⟨⟨(R (R Z808 u72 72) u78 78),Z5242,(R (R Z808 u72 72) u78 78),(R (R Z808 u72 72) u78 78)⟩,⟨(R u102 Z1905 102),(R (R Z5777 u42 42) u106 106),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2951 121),(R Z6863 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4218⟩,⟨⟨(R u8 Z1198 8),(R (R Z5374 u42 42) u106 106),(R u8 Z1198 8),(R u8 Z1198 8)⟩,⟨(R Z2237 u111 111),(R Z6002 u68 68),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7096 u83 83) u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4742 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4806,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5411,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2285,Z6070,Z2285,Z2285⟩,⟨Z3319,(R Z7155 u111 111),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),(R Z4935 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1586,Z5527,Z1586,Z1586⟩,⟨(R u121 Z2550 121),(R Z6514 u88 88),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3594,(R Z7604 u83 83),Z3594,Z3594⟩⟩,⟨⟨(R Z594 u68 68),(R Z5032 u78 78),(R Z594 u68 68),(R Z594 u68 68)⟩,⟨(R (R Z1790 u3 3) u39 39),(R (R Z5663 u42 42) u106 106),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u126 (R u102 Z2818 102) 126),(R Z6764 u68 68),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3837⟩,⟨⟨(R (R (R Z938 u3 3) u20 20) u23 23),Z5290,(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2019 71),Z5821,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),Z6905,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4410⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4837,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5436,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R (R Z2345 u110 110) u111 111),Z6202,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3355,(R Z7240 u88 88),Z3355,Z3355⟩⟩,⟨⟨Z457,(R Z4954 u78 78),Z457,Z457⟩,⟨Z1606,Z5567,Z1606,Z1606⟩,⟨(R Z2637 u52 52),Z6610,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3644,(R Z7712 u88 88),Z3644,Z3644⟩⟩,⟨⟨Z653,(R Z5054 u78 78),Z653,Z653⟩,⟨Z1823,Z5702,Z1823,Z1823⟩,⟨Z2864,(R (R Z6800 u68 68) u82 82),Z2864,Z2864⟩,Z3883⟩,⟨⟨Z1060,Z5313,Z1060,Z1060⟩,⟨Z2083,Z5865,Z2083,Z2083⟩,⟨Z3069,Z6945,Z3069,Z3069⟩,(R (R Z4554 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4874,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1461,(R (R Z5468 u42 42) u106 106),Z1461,Z1461⟩,⟨Z2459,Z6316,Z2459,Z2459⟩,⟨Z3447,Z7299,Z3447,Z3447⟩⟩,⟨⟨Z523,(R Z4976 u78 78),Z523,Z523⟩,⟨(R u1 Z1668 1),Z5595,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u116 (R u84 Z2702 84) 116),(R Z6716 u68 68),(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3742,Z7787,Z3742,Z3742⟩⟩,⟨⟨(R Z754 u111 111),Z5218,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u116 Z1858 116),(R (R Z5765 u42 42) u106 106),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u116 Z2909 116),(R Z6848 u68 68),(R u116 Z2909 116),(R u116 Z2909 116)⟩,(R (R (R Z4082 u42 42) u78 78) u106 106)⟩,⟨⟨Z1112,Z5337,Z1112,Z1112⟩,⟨Z2202,(R Z5972 u68 68),Z2202,Z2202⟩,⟨(R u126 Z3200 126),Z7061,(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4618⟩⟩,⟨⟨⟨(R u8 (R u7 Z336 7) 8),Z4900,(R u8 (R u7 Z336 7) 8),(R u8 (R u7 Z336 7) 8)⟩,⟨(R u126 Z1535 126),Z5497,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2506 u110 110),(R (R Z6406 u83 83) u88 88),(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3524,Z7455,Z3524,Z3524⟩⟩,⟨⟨Z553,(R Z4998 u78 78),Z553,Z553⟩,⟨(R (R Z1734 u38 38) u42 42),Z5628,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2757,(R Z6741 u68 68),Z2757,Z2757⟩,Z3801⟩,⟨⟨(R u1 Z814 1),Z5246,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1953 102),(R (R Z5781 u42 42) u106 106),(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u121 Z2955 121),(R Z6868 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4266⟩,⟨⟨(R u57 Z1239 57),(R (R Z5378 u42 42) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2241 u111 111),(R Z6010 u68 68),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R Z3260 u111 111),Z7114,(R Z3260 u111 111),(R Z3260 u111 111)⟩,(R Z4750 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4812,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1326 92),Z5422,(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R Z2290 u106 106),Z6082,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3323,(R Z7164 u111 111),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z424 65),(R Z4939 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1591,(R (R Z5543 u42 42) u106 106),Z1591,Z1591⟩,⟨Z2570,(R (R Z6524 u88 88) u111 111),Z2570,Z2570⟩,⟨Z3613,(R Z7623 u83 83),Z3613,Z3613⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R Z5038 u78 78),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1799,(R (R Z5667 u42 42) u106 106),Z1799,Z1799⟩,⟨Z2830,(R (R Z6779 u68 68) u82 82),Z2830,Z2830⟩,Z3859⟩,⟨⟨Z1023,Z5299,Z1023,Z1023⟩,⟨Z2047,Z5832,Z2047,Z2047⟩,⟨(R u57 Z3031 57),Z6923,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4434⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4860 u42 42) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R u84 Z1428 84) 92),Z5440,(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6236,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3424,(R Z7244 u88 88),Z3424,Z3424⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4959 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5578,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2645 116),Z6634,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3656,(R Z7718 u88 88),Z3656,Z3656⟩⟩,⟨⟨(R u46 Z659 46),Z5194,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1831,(R (R Z5753 u42 42) u106 106),Z1831,Z1831⟩,⟨Z2869,(R (R Z6812 u68 68) u83 83),Z2869,Z2869⟩,(R (R Z4010 u42 42) u106 106)⟩,⟨⟨Z1073,Z5319,Z1073,Z1073⟩,⟨(R Z2105 u42 42),Z5870,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6988 u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R (R Z4566 u42 42) u106 106)⟩⟩,⟨⟨⟨(R (R Z294 u72 72) u78 78),Z4881,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1475,(R (R Z5472 u42 42) u106 106),Z1475,Z1475⟩,⟨(R u46 Z2467 46),Z6330,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3493,(R Z7347 u88 88),Z3493,Z3493⟩⟩,⟨⟨Z535,(R (R (R Z4981 u42 42) u78 78) u106 106),Z535,Z535⟩,⟨(R u65 Z1689 65),(R (R Z5609 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),(R Z6725 u68 68),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3757,Z7808,Z3757,Z3757⟩⟩,⟨⟨Z774,Z5223,Z774,Z774⟩,⟨Z1888,(R (R Z5769 u42 42) u106 106),Z1888,Z1888⟩,⟨(R Z2928 u88 88),(R Z6852 u68 68),(R Z2928 u88 88),(R Z2928 u88 88)⟩,(R Z4098 u78 78)⟩,⟨⟨(R Z1126 u88 88),Z5344,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2213,(R (R Z5980 u68 68) u83 83),Z2213,Z2213⟩,⟨(R u126 Z3206 126),Z7073,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4702⟩⟩,⟨⟨⟨(R u8 (R u7 Z340 7) 8),(R Z4921 u78 78),(R u8 (R u7 Z340 7) 8),(R u8 (R u7 Z340 7) 8)⟩,⟨(R Z1547 u78 78),Z5504,(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨(R u57 Z2515 57),(R Z6428 u83 83),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3545,Z7464,Z3545,Z3545⟩⟩,⟨⟨Z561,(R (R (R Z5014 u42 42) u78 78) u106 106),Z561,Z561⟩,⟨(R u102 Z1744 102),Z5637,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2767,(R (R Z6745 u68 68) u111 111),Z2767,Z2767⟩,Z3809⟩,⟨⟨(R u65 Z856 65),(R (R Z5268 u42 42) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1963 102),(R (R Z5785 u42 42) u106 106),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u121 Z2959 121),(R Z6874 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4312⟩,⟨⟨(R u121 Z1268 121),Z5382,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2249,(R (R Z6020 u68 68) u111 111),Z2249,Z2249⟩,⟨(R u126 Z3292 126),(R Z7123 u88 88),(R u126 Z3292 126),(R u126 Z3292 126)⟩,(R (R Z4774 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4818,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1358,Z5427,Z1358,Z1358⟩,⟨(R u46 Z2297 46),(R Z6126 u88 88),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3327,Z7197,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z431 65),(R Z4944 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1597,(R (R Z5547 u42 42) u106 106),Z1597,Z1597⟩,⟨(R u116 Z2589 116),Z6580,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3617,(R Z7682 u111 111),Z3617,Z3617⟩⟩,⟨⟨Z638,(R Z5046 u78 78),Z638,Z638⟩,⟨Z1814,(R (R Z5671 u42 42) u106 106),Z1814,Z1814⟩,⟨Z2853,(R Z6785 u68 68),Z2853,Z2853⟩,Z3863⟩,⟨⟨(R (R Z1046 u5 5) u23 23),Z5304,(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u102 Z2058 102),Z5847,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z3045 121),Z6931,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4482⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4864 u42 42) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5449,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨Z2407,Z6262,Z2407,Z2407⟩,⟨Z3430,Z7273,Z3430,Z3430⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4964 u78 78),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1635,Z5583,Z1635,Z1635⟩,⟨(R Z2665 u83 83),Z6654,(R Z2665 u83 83),(R Z2665 u83 83)⟩,⟨Z3666,(R Z7729 u88 88),Z3666,Z3666⟩⟩,⟨⟨(R u46 Z670 46),Z5203,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨(R Z1842 u52 52),(R (R Z5757 u42 42) u106 106),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2875,(R Z6823 u68 68),Z2875,Z2875⟩,Z4030⟩,⟨⟨Z1077,Z5327,Z1077,Z1077⟩,⟨(R u121 Z2126 121),(R Z5956 u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 (R u92 Z3117 92) 116),Z7038,(R u116 (R u92 Z3117 92) 116),(R u116 (R u92 Z3117 92) 116)⟩,(R (R Z4578 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z4888,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1487,Z5480,Z1487,Z1487⟩,⟨Z2497,(R (R Z6352 u82 82) u83 83),Z2497,Z2497⟩,⟨Z3501,(R Z7407 u82 82),Z3501,Z3501⟩⟩,⟨⟨Z543,(R Z4986 u78 78),Z543,Z543⟩,⟨(R u65 Z1698 65),(R (R Z5613 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6732 u68 68),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3776,(R Z7827 u111 111),Z3776,Z3776⟩⟩,⟨⟨Z794,Z5231,Z794,Z794⟩,⟨(R u102 Z1899 102),(R (R Z5773 u42 42) u106 106),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2946 57),(R Z6858 u68 68),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4114 u78 78)⟩,⟨⟨(R u71 Z1171 71),Z5351,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2224,(R (R Z5988 u68 68) u88 88),Z2224,Z2224⟩,⟨Z3230,Z7078,Z3230,Z3230⟩,(R Z4736 u78 78)⟩⟩,⟨⟨⟨(R u8 (R u7 Z344 7) 8),(R Z4925 u78 78),(R u8 (R u7 Z344 7) 8),(R u8 (R u7 Z344 7) 8)⟩,⟨Z1560,Z5508,Z1560,Z1560⟩,⟨(R u57 Z2524 57),Z6460,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3568,Z7485,Z3568,Z3568⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z5018 u42 42) u78 78) u106 106),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1762 u106 106),Z5645,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u126 Z2803 126),(R (R Z6751 u68 68) u83 83),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3826⟩,⟨⟨Z882,(R (R Z5272 u42 42) u106 106),Z882,Z882⟩,⟨(R (R u102 Z1972 102) u110 110),Z5792,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u121 Z2963 121),(R Z6888 u83 83),(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4334⟩,⟨⟨(R u121 Z1276 121),Z5394,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,Z6042,Z2259,Z2259⟩,⟨(R u126 Z3302 126),Z7140,(R u126 Z3302 126),(R u126 Z3302 126)⟩,Z4782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4800,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1288,Z5401,Z1288,Z1288⟩,⟨Z2273,(R Z6058 u88 88),Z2273,Z2273⟩,⟨Z3315,Z7151,Z3315,Z3315⟩⟩,⟨⟨(R u1 Z398 1),(R Z4932 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1581,Z5518,Z1581,Z1581⟩,⟨(R u121 Z2544 121),(R Z6506 u88 88),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3589,(R (R Z7561 u82 82) u111 111),Z3589,Z3589⟩⟩,⟨⟨(R u92 Z584 92),(R Z5029 u78 78),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R (R Z1787 u3 3) u39 39),Z5650,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u126 Z2813 126),(R Z6759 u68 68),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3832⟩,⟨⟨(R Z887 u20 20),Z5286,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u71 Z2010 71),Z5816,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,Z6897,Z3018,Z3018⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4834,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1373 92),(R (R Z5433 u42 42) u106 106),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2310,(R Z6184 u83 83),Z2310,Z2310⟩,⟨Z3341,(R Z7223 u83 83),Z3341,Z3341⟩⟩,⟨⟨Z446,(R Z4951 u78 78),Z446,Z446⟩,⟨Z1603,Z5559,Z1603,Z1603⟩,⟨Z2632,Z6600,Z2632,Z2632⟩,⟨Z3635,(R Z7705 u88 88),Z3635,Z3635⟩⟩,⟨⟨(R Z649 u78 78),(R Z5051 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1819,Z5698,Z1819,Z1819⟩,⟨Z2860,(R (R Z6790 u68 68) u111 111),Z2860,Z2860⟩,Z3880⟩,⟨⟨Z1054,Z5309,Z1054,Z1054⟩,⟨(R u102 Z2068 102),Z5862,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z3058 121),Z6939,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4502⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),Z4869,(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5465 u42 42) u106 106),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2454,Z6304,Z2454,Z2454⟩,⟨Z3443,Z7289,Z3443,Z3443⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z4971 u78 78),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1659,Z5590,Z1659,Z1659⟩,⟨(R u116 Z2698 116),(R Z6713 u68 68),(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3706,Z7777,Z3706,Z3706⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5212 u42 42) u106 106),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u116 Z1850 116),(R (R Z5762 u42 42) u106 106),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z6834 u68 68) u88 88),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4060 u78 78)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5333,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2196,(R Z5966 u68 68),Z2196,Z2196⟩,⟨(R u126 Z3195 126),(R Z7055 u83 83),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4602⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4897,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1499,Z5487,Z1499,Z1499⟩,⟨(R (R Z2502 u110 110) u111 111),(R Z6380 u82 82),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3519,(R Z7438 u88 88),Z3519,Z3519⟩⟩,⟨⟨Z548,(R (R (R Z4992 u42 42) u78 78) u106 106),Z548,Z548⟩,⟨Z1712,Z5623,Z1712,Z1712⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6737 u68 68) u88 88),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3786,(R Z7850 u111 111),Z3786,Z3786⟩⟩,⟨⟨(R Z809 u72 72),Z5243,(R Z809 u72 72),(R Z809 u72 72)⟩,⟨Z1914,(R (R Z5778 u42 42) u106 106),Z1914,Z1914⟩,⟨(R u121 Z2952 121),(R Z6864 u68 68),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4224⟩,⟨⟨(R u8 Z1202 8),(R (R Z5375 u42 42) u106 106),(R u8 Z1202 8),(R u8 Z1202 8)⟩,⟨(R Z2238 u111 111),(R Z6004 u68 68),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3255,(R Z7103 u83 83),Z3255,Z3255⟩,(R Z4746 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4809,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5416,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2286,Z6074,Z2286,Z2286⟩,⟨Z3320,Z7157,Z3320,Z3320⟩⟩,⟨⟨(R u65 Z418 65),(R Z4936 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1588,Z5530,Z1588,Z1588⟩,⟨(R u121 Z2551 121),(R Z6516 u88 88),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3596,(R Z7608 u83 83),Z3596,Z3596⟩⟩,⟨⟨Z599,(R Z5033 u78 78),Z599,Z599⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R Z5664 u42 42) u106 106),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨Z2825,(R Z6772 u68 68),Z2825,Z2825⟩,Z3839⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),Z5293,(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2022 71),Z5824,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R Z6906 u88 88),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4839 u42 42) u106 106),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 (R u84 Z1425 84) 92),Z5437,(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R Z2347 u111 111),Z6206,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3413,(R Z7241 u88 88),Z3413,Z3413⟩⟩,⟨⟨(R Z462 u42 42),(R (R (R Z4956 u42 42) u78 78) u106 106),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1614,Z5568,Z1614,Z1614⟩,⟨(R u116 Z2640 116),Z6614,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3649,(R Z7713 u88 88),Z3649,Z3649⟩⟩,⟨⟨Z654,(R Z5055 u78 78),Z654,Z654⟩,⟨Z1825,Z5704,Z1825,Z1825⟩,⟨Z2865,(R (R Z6802 u68 68) u82 82),Z2865,Z2865⟩,Z3884⟩,⟨⟨Z1067,Z5314,Z1067,Z1067⟩,⟨(R u57 Z2095 57),Z5866,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3071,Z6973,Z3071,Z3071⟩,(R (R Z4560 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4875,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5469 u42 42) u106 106),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2461,Z6318,Z2461,Z2461⟩,⟨Z3452,Z7300,Z3452,Z3452⟩⟩,⟨⟨Z526,(R Z4977 u78 78),Z526,Z526⟩,⟨(R u1 Z1672 1),Z5596,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2703 116),(R (R Z6720 u68 68) u88 88),(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3749,Z7790,Z3749,Z3749⟩⟩,⟨⟨Z758,Z5220,Z758,Z758⟩,⟨(R u116 Z1861 116),(R (R Z5766 u42 42) u106 106),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u116 Z2910 116),(R Z6849 u68 68),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R (R (R Z4084 u42 42) u78 78) u106 106)⟩,⟨⟨(R (R Z1123 u82 82) u88 88),Z5339,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2207,(R (R Z5974 u68 68) u82 82),Z2207,Z2207⟩,⟨(R u126 Z3201 126),Z7064,(R u126 Z3201 126),(R u126 Z3201 126)⟩,Z4666⟩⟩,⟨⟨⟨(R u8 (R u7 Z337 7) 8),Z4901,(R u8 (R u7 Z337 7) 8),(R u8 (R u7 Z337 7) 8)⟩,⟨(R u126 Z1539 126),Z5498,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2507,(R (R Z6408 u83 83) u88 88),Z2507,Z2507⟩,⟨Z3528,Z7456,Z3528,Z3528⟩⟩,⟨⟨Z555,(R Z5001 u78 78),Z555,Z555⟩,⟨(R Z1735 u38 38),Z5630,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2758,(R Z6742 u68 68),Z2758,Z2758⟩,Z3803⟩,⟨⟨(R u1 Z817 1),(R (R Z5248 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1954 102),(R (R Z5782 u42 42) u106 106),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u121 Z2956 121),(R Z6869 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4274 u42 42) u106 106)⟩,⟨⟨(R u57 Z1242 57),(R (R Z5379 u42 42) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2242,(R Z6012 u68 68),Z2242,Z2242⟩,⟨(R Z3261 u111 111),(R Z7120 u88 88),(R Z3261 u111 111),(R Z3261 u111 111)⟩,Z4769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4813,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1339 u82 82),Z5423,(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2292 u106 106),Z6086,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3324,(R Z7167 u111 111),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z427 65),(R Z4940 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1592,(R (R Z5544 u42 42) u106 106),Z1592,Z1592⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6532 u88 88),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3614,(R Z7637 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5040 u78 78),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨Z1805,(R (R Z5668 u42 42) u106 106),Z1805,Z1805⟩,⟨Z2836,(R (R Z6780 u68 68) u83 83),Z2836,Z2836⟩,Z3860⟩,⟨⟨Z1032,Z5300,Z1032,Z1032⟩,⟨(R u8 Z2048 8),Z5833,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u57 Z3032 57),Z6924,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4474 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4861 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5441,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),(R Z6244 u83 83),(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3425,Z7261,Z3425,Z3425⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R Z4961 u78 78),(R (R Z489 u78 78) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5579,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2647 116),Z6636,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3658,(R Z7719 u88 88),Z3658,Z3658⟩⟩,⟨⟨Z663,Z5196,Z663,Z663⟩,⟨Z1833,(R (R Z5754 u42 42) u106 106),Z1833,Z1833⟩,⟨Z2872,(R (R Z6814 u68 68) u83 83),Z2872,Z2872⟩,(R (R Z4012 u42 42) u106 106)⟩,⟨⟨Z1074,Z5320,Z1074,Z1074⟩,⟨(R u121 Z2121 121),Z5871,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7003,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4570 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z4882,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1476,Z5473,Z1476,Z1476⟩,⟨(R u46 Z2469 46),Z6334,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3495,(R Z7349 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z538,(R Z4982 u78 78),Z538,Z538⟩,⟨(R u65 Z1692 65),(R (R Z5610 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z6726 u68 68),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3762,Z7814,Z3762,Z3762⟩⟩,⟨⟨(R u8 Z775 8),(R (R Z5225 u42 42) u106 106),(R u8 Z775 8),(R u8 Z775 8)⟩,⟨(R (R (R Z1893 u5 5) u38 38) u39 39),(R (R Z5770 u42 42) u106 106),(R (R (R Z1893 u5 5) u38 38) u39 39),(R (R (R Z1893 u5 5) u38 38) u39 39)⟩,⟨(R u57 Z2939 57),(R (R Z6853 u68 68) u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4102 u78 78)⟩,⟨⟨(R Z1127 u82 82),Z5345,(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2217,(R Z5982 u68 68),Z2217,Z2217⟩,⟨(R u126 Z3208 126),Z7074,(R u126 Z3208 126),(R u126 Z3208 126)⟩,Z4722⟩⟩,⟨⟨⟨(R u8 (R u7 Z341 7) 8),(R Z4922 u78 78),(R u8 (R u7 Z341 7) 8),(R u8 (R u7 Z341 7) 8)⟩,⟨Z1553,Z5505,Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R Z6432 u83 83),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3563,Z7469,Z3563,Z3563⟩⟩,⟨⟨Z564,(R (R (R Z5015 u42 42) u78 78) u106 106),Z564,Z564⟩,⟨(R u102 Z1750 102),Z5639,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2769,(R Z6747 u68 68),Z2769,Z2769⟩,Z3821⟩,⟨⟨(R (R Z859 u82 82) u83 83),(R (R Z5269 u42 42) u106 106),(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,⟨(R u102 Z1966 102),(R (R Z5786 u42 42) u106 106),(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u121 Z2960 121),(R (R Z6875 u68 68) u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4322⟩,⟨⟨(R u121 Z1270 121),Z5383,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2250,(R Z6026 u68 68),Z2250,Z2250⟩,⟨(R u126 Z3293 126),(R Z7124 u88 88),(R u126 Z3293 126),(R u126 Z3293 126)⟩,Z4775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1361,Z5428,Z1361,Z1361⟩,⟨(R u46 Z2299 46),(R Z6128 u88 88),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3333,Z7198,Z3333,Z3333⟩⟩,⟨⟨Z436,(R Z4945 u78 78),Z436,Z436⟩,⟨Z1598,(R (R Z5548 u42 42) u106 106),Z1598,Z1598⟩,⟨(R u116 Z2598 116),Z6582,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3619,(R Z7698 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z641,(R Z5047 u78 78),Z641,Z641⟩,⟨Z1815,Z5680,Z1815,Z1815⟩,⟨Z2854,(R Z6786 u68 68),Z2854,Z2854⟩,Z3864⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5305,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u102 Z2059 102),Z5855,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u121 Z3047 121),(R Z6933 u83 83),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4486⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R (R Z4865 u42 42) u106 106),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5451,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2413,Z6266,Z2413,Z2413⟩,⟨Z3433,Z7274,Z3433,Z3433⟩⟩,⟨⟨Z493,(R Z4965 u78 78),Z493,Z493⟩,⟨(R u92 Z1638 92),Z5584,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u116 Z2693 116),(R Z6664 u111 111),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3668,Z7769,Z3668,Z3668⟩⟩,⟨⟨(R Z673 u30 30),Z5204,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1843 u52 52),(R (R Z5758 u42 42) u106 106),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2876,(R (R Z6830 u68 68) u88 88),Z2876,Z2876⟩,Z4038⟩,⟨⟨Z1079,Z5328,Z1079,Z1079⟩,⟨(R u121 Z2128 121),(R Z5958 u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7040 u83 83),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4580 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z328 71),Z4892,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1495,Z5481,Z1495,Z1495⟩,⟨Z2498,(R Z6356 u82 82),Z2498,Z2498⟩,⟨Z3503,(R Z7419 u83 83),Z3503,Z3503⟩⟩,⟨⟨Z544,(R Z4987 u78 78),Z544,Z544⟩,⟨(R u65 Z1700 65),(R (R Z5614 u42 42) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2713 116),(R Z6733 u68 68),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3778,(R Z7837 u111 111),Z3778,Z3778⟩⟩,⟨⟨Z803,Z5234,Z803,Z803⟩,⟨(R u102 Z1900 102),(R (R Z5774 u42 42) u106 106),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u57 Z2947 57),(R Z6859 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4206⟩,⟨⟨(R u71 Z1175 71),(R (R Z5353 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2225,(R Z5994 u68 68),Z2225,Z2225⟩,⟨Z3231,(R Z7079 u111 111),Z3231,Z3231⟩,(R Z4737 u78 78)⟩⟩,⟨⟨⟨Z387,(R (R (R Z4927 u42 42) u78 78) u106 106),Z387,Z387⟩,⟨Z1566,Z5509,Z1566,Z1566⟩,⟨(R u121 Z2535 121),(R Z6498 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3570,(R Z7533 u82 82),Z3570,Z3570⟩⟩,⟨⟨(R u92 Z575 92),(R (R (R Z5019 u42 42) u78 78) u106 106),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1765,Z5646,Z1765,Z1765⟩,⟨(R u126 (R u102 Z2806 102) 126),(R (R Z6753 u68 68) u88 88),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3827⟩,⟨⟨Z883,(R (R Z5273 u42 42) u106 106),Z883,Z883⟩,⟨(R (R u102 Z1974 102) u110 110),Z5805,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨(R u121 Z2964 121),Z6889,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4338⟩,⟨⟨(R u121 Z1277 121),Z5395,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2260,Z6044,Z2260,Z2260⟩,⟨(R u126 Z3303 126),Z7141,(R u126 Z3303 126),(R u126 Z3303 126)⟩,Z4783⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4803 u42 42) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1296,Z5402,Z1296,Z1296⟩,⟨Z2274,(R Z6060 u88 88),Z2274,Z2274⟩,⟨Z3317,Z7153,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z402 1),(R Z4933 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1582,Z5519,Z1582,Z1582⟩,⟨(R u121 Z2547 121),(R Z6508 u88 88),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3591,(R (R Z7582 u83 83) u88 88),Z3591,Z3591⟩⟩,⟨⟨(R u92 Z588 92),(R Z5030 u78 78),(R u92 Z588 92),(R u92 Z588 92)⟩,⟨(R (R Z1788 u3 3) u39 39),Z5651,(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u126 (R u102 Z2815 102) 126),(R Z6760 u68 68),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3833⟩,⟨⟨(R Z890 u20 20),Z5287,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u71 Z2013 71),Z5817,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),Z6902,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4374⟩⟩,⟨⟨⟨Z35,Z4835,Z35,Z35⟩,⟨(R u92 Z1377 92),Z5434,(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z6190 u88 88),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3351,(R Z7227 u88 88),Z3351,Z3351⟩⟩,⟨⟨Z451,(R Z4952 u78 78),Z451,Z451⟩,⟨Z1604,Z5564,Z1604,Z1604⟩,⟨(R Z2634 u52 52),Z6602,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3641,(R Z7706 u88 88),Z3641,Z3641⟩⟩,⟨⟨(R Z650 u78 78),(R Z5052 u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1820,Z5699,Z1820,Z1820⟩,⟨Z2862,(R (R Z6794 u68 68) u82 82),Z2862,Z2862⟩,Z3881⟩,⟨⟨Z1056,Z5311,Z1056,Z1056⟩,⟨(R u102 Z2070 102),Z5863,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z3059 121),Z6940,(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4506⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4870,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u92 Z1443 92),(R (R Z5466 u42 42) u106 106),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u46 Z2455 46),(R Z6306 u88 88),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3445,(R Z7294 u83 83),Z3445,Z3445⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4972 u78 78),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u1 Z1663 1),Z5593,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6714 u68 68),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3716,Z7778,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z745 71),Z5215,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 Z1852 116),(R (R Z5763 u42 42) u106 106),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6835 u68 68) u88 88),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4066 u78 78)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5335,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2198,(R Z5968 u68 68),Z2198,Z2198⟩,⟨(R u126 Z3197 126),Z7059,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4610⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),Z4898,(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u126 Z1530 126),Z5489,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2503 u110 110) u111 111),(R Z6386 u82 82),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3521,(R Z7439 u88 88),Z3521,Z3521⟩⟩,⟨⟨Z550,(R Z4994 u78 78),Z550,Z550⟩,⟨Z1715,Z5625,Z1715,Z1715⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6739 u68 68),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3787⟩,⟨⟨(R (R Z810 u72 72) u78 78),Z5244,(R (R Z810 u72 72) u78 78),(R (R Z810 u72 72) u78 78)⟩,⟨Z1923,(R (R Z5779 u42 42) u106 106),Z1923,Z1923⟩,⟨(R u121 Z2953 121),(R Z6865 u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4260⟩,⟨⟨(R (R Z1204 u20 20) u23 23),(R (R Z5376 u42 42) u106 106),(R (R Z1204 u20 20) u23 23),(R (R Z1204 u20 20) u23 23)⟩,⟨Z2239,(R Z6006 u68 68),Z2239,Z2239⟩,⟨(R Z3258 u111 111),(R Z7107 u88 88),(R Z3258 u111 111),(R Z3258 u111 111)⟩,(R Z4747 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4810,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u92 Z1315 92),Z5419,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨Z2287,Z6076,Z2287,Z2287⟩,⟨Z3321,Z7159,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z421 65),(R Z4937 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1589,Z5531,Z1589,Z1589⟩,⟨Z2556,(R Z6518 u88 88),Z2556,Z2556⟩,⟨Z3608,(R Z7614 u83 83),Z3608,Z3608⟩⟩,⟨⟨Z605,(R Z5034 u78 78),Z605,Z605⟩,⟨Z1793,(R (R Z5665 u42 42) u106 106),Z1793,Z1793⟩,⟨Z2826,(R Z6773 u68 68),Z2826,Z2826⟩,Z3854⟩,⟨⟨(R (R (R Z942 u3 3) u20 20) u23 23),Z5294,(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R Z2024 u111 111),Z5826,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z3029 57),Z6913,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4430 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4847,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1426 92),Z5438,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6210,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3417,(R Z7242 u88 88),Z3417,Z3417⟩⟩,⟨⟨(R Z465 u42 42),(R Z4957 u78 78),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R (R Z1627 u28 28) u30 30),Z5571,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u116 Z2642 116),Z6630,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3651,(R Z7714 u88 88),Z3651,Z3651⟩⟩,⟨⟨(R u46 Z656 46),(R Z5056 u78 78),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1827,Z5706,Z1827,Z1827⟩,⟨Z2866,(R (R Z6805 u68 68) u82 82),Z2866,Z2866⟩,Z3886⟩,⟨⟨Z1070,Z5315,Z1070,Z1070⟩,⟨(R u57 Z2097 57),Z5868,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6985 u88 88),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R (R Z4562 u42 42) u106 106)⟩⟩,⟨⟨⟨Z247,Z4878,Z247,Z247⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5470 u42 42) u106 106),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2463,Z6322,Z2463,Z2463⟩,⟨Z3488,Z7303,Z3488,Z3488⟩⟩,⟨⟨Z529,(R Z4978 u78 78),Z529,Z529⟩,⟨(R u1 Z1677 1),Z5597,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2704 116),(R Z6723 u68 68),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3753,Z7798,Z3753,Z3753⟩⟩,⟨⟨Z770,Z5221,Z770,Z770⟩,⟨(R Z1866 u68 68),(R (R Z5767 u42 42) u106 106),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u116 Z2916 116),(R Z6850 u68 68),(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4086 u78 78)⟩,⟨⟨(R (R Z1124 u82 82) u88 88),Z5340,(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2210,(R (R Z5976 u68 68) u82 82),Z2210,Z2210⟩,⟨(R u126 Z3203 126),(R Z7069 u83 83),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4674⟩⟩,⟨⟨⟨(R u8 (R u7 Z338 7) 8),Z4902,(R u8 (R u7 Z338 7) 8),(R u8 (R u7 Z338 7) 8)⟩,⟨(R u126 Z1541 126),Z5501,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2509 57),(R Z6418 u83 83),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3530,Z7460,Z3530,Z3530⟩⟩,⟨⟨Z557,(R (R (R Z5012 u42 42) u78 78) u106 106),Z557,Z557⟩,⟨(R (R Z1737 u38 38) u42 42),Z5631,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨Z2761,(R Z6743 u68 68),Z2761,Z2761⟩,Z3805⟩,⟨⟨(R u1 Z823 1),Z5250,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1957 102),(R (R Z5783 u42 42) u106 106),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2957 121),(R Z6870 u68 68),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4276 u42 42) u106 106)⟩,⟨⟨(R u57 Z1245 57),(R (R Z5380 u42 42) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2247,(R Z6014 u68 68),Z2247,Z2247⟩,⟨(R Z3263 u111 111),(R Z7121 u88 88),(R Z3263 u111 111),(R Z3263 u111 111)⟩,Z4770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4816 u42 42) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1341,Z5424,Z1341,Z1341⟩,⟨(R Z2294 u106 106),(R Z6092 u111 111),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3325,Z7169,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4942 u42 42) u78 78) u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1594,(R (R Z5545 u42 42) u106 106),Z1594,Z1594⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6572,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3615,Z7656,Z3615,Z3615⟩⟩,⟨⟨(R (R Z625 u5 5) u15 15),(R Z5041 u78 78),(R (R Z625 u5 5) u15 15),(R (R Z625 u5 5) u15 15)⟩,⟨Z1808,(R (R Z5669 u42 42) u106 106),Z1808,Z1808⟩,⟨(R (R Z2848 u23 23) u39 39),(R (R Z6782 u68 68) u88 88),(R (R Z2848 u23 23) u39 39),(R (R Z2848 u23 23) u39 39)⟩,Z3861⟩,⟨⟨Z1041,Z5302,Z1041,Z1041⟩,⟨(R u8 Z2049 8),Z5834,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u57 Z3033 57),Z6925,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4476 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4862 u42 42) u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 Z1430 92),(R (R Z5444 u42 42) u106 106),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2402,(R Z6252 u88 88),Z2402,Z2402⟩,⟨Z3427,Z7265,Z3427,Z3427⟩⟩,⟨⟨(R Z490 u106 106),(R Z4962 u78 78),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5580,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2651,Z6638,Z2651,Z2651⟩,⟨Z3663,(R Z7723 u88 88),Z3663,Z3663⟩⟩,⟨⟨(R u46 Z665 46),(R (R Z5198 u42 42) u106 106),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1836,(R (R Z5755 u42 42) u106 106),Z1836,Z1836⟩,⟨Z2873,(R (R (R Z6815 u68 68) u83 83) u111 111),Z2873,Z2873⟩,Z4014⟩,⟨⟨Z1075,Z5324,Z1075,Z1075⟩,⟨(R u121 Z2123 121),Z5872,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u116 (R u92 Z3106 92) 116),Z7005,(R u116 (R u92 Z3106 92) 116),(R u116 (R u92 Z3106 92) 116)⟩,(R (R Z4574 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z4885,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1481,Z5474,Z1481,Z1481⟩,⟨Z2472,(R Z6338 u111 111),Z2472,Z2472⟩,⟨Z3498,Z7366,Z3498,Z3498⟩⟩,⟨⟨Z540,(R Z4983 u78 78),Z540,Z540⟩,⟨(R u65 Z1694 65),(R (R Z5611 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z6727 u68 68),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3763,Z7823,Z3763,Z3763⟩⟩,⟨⟨Z777,Z5227,Z777,Z777⟩,⟨(R (R (R Z1894 u5 5) u38 38) u39 39),(R (R Z5771 u42 42) u106 106),(R (R (R Z1894 u5 5) u38 38) u39 39),(R (R (R Z1894 u5 5) u38 38) u39 39)⟩,⟨(R u57 Z2941 57),(R Z6855 u68 68),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4106 u78 78)⟩,⟨⟨(R (R Z1128 u82 82) u88 88),Z5347,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2219,(R Z5984 u68 68),Z2219,Z2219⟩,⟨(R u126 (R Z3210 u110 110) 126),Z7075,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩,(R Z4734 u78 78)⟩⟩,⟨⟨⟨(R u8 (R u7 Z342 7) 8),(R Z4923 u78 78),(R u8 (R u7 Z342 7) 8),(R u8 (R u7 Z342 7) 8)⟩,⟨Z1554,Z5506,Z1554,Z1554⟩,⟨(R u57 Z2521 57),(R (R Z6440 u83 83) u111 111),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3564,Z7470,Z3564,Z3564⟩⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5016 u42 42) u78 78) u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u102 Z1751 102),Z5642,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2770,(R Z6748 u68 68),Z2770,Z2770⟩,Z3823⟩,⟨⟨Z871,(R (R Z5270 u42 42) u106 106),Z871,Z871⟩,⟨(R u102 Z1969 102),(R (R Z5787 u42 42) u106 106),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u121 Z2961 121),(R (R Z6878 u68 68) u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4330 u42 42) u106 106)⟩,⟨⟨(R u121 Z1271 121),Z5389,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2251,(R Z6028 u68 68),Z2251,Z2251⟩,⟨(R u126 Z3294 126),(R Z7127 u88 88),(R u126 Z3294 126),(R u126 Z3294 126)⟩,Z4777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4825,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1363 u28 28),Z5429,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u46 Z2300 46),Z6138,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3335,(R Z7203 u82 82),Z3335,Z3335⟩⟩,⟨⟨Z440,(R Z4947 u78 78),Z440,Z440⟩,⟨Z1600,(R (R Z5549 u42 42) u106 106),Z1600,Z1600⟩,⟨(R Z2611 u82 82),Z6584,(R Z2611 u82 82),(R Z2611 u82 82)⟩,⟨Z3620,(R Z7699 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z644,(R Z5048 u78 78),Z644,Z644⟩,⟨Z1816,Z5682,Z1816,Z1816⟩,⟨Z2855,(R Z6787 u68 68),Z2855,Z2855⟩,Z3866⟩,⟨⟨Z1050,Z5306,Z1050,Z1050⟩,⟨Z2061,Z5858,Z2061,Z2061⟩,⟨(R u121 Z3055 121),(R Z6935 u88 88),(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4490⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4866 u42 42) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1437 84) 92),Z5452,(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R (R Z2423 u15 15) u39 39),Z6272,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3434,Z7279,Z3434,Z3434⟩⟩,⟨⟨Z497,(R Z4966 u78 78),Z497,Z497⟩,⟨(R u92 Z1644 92),Z5585,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u116 Z2695 116),(R Z6678 u111 111),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3670,Z7771,Z3670,Z3670⟩⟩,⟨⟨(R u71 Z733 71),Z5207,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1844 u52 52),(R (R Z5759 u42 42) u106 106),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2877,(R (R Z6831 u68 68) u88 88),Z2877,Z2877⟩,Z4042⟩,⟨⟨Z1082,(R (R Z5330 u42 42) u106 106),Z1082,Z1082⟩,⟨(R Z2131 u106 106),(R Z5960 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7045,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,(R (R Z4582 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z4893,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1496,Z5482,Z1496,Z1496⟩,⟨Z2499,(R (R Z6360 u82 82) u88 88),Z2499,Z2499⟩,⟨Z3505,(R Z7435 u88 88),Z3505,Z3505⟩⟩,⟨⟨Z545,(R Z4988 u78 78),Z545,Z545⟩,⟨(R u65 Z1701 65),(R (R Z5615 u42 42) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,(R (R Z6734 u68 68) u82 82),Z2719,Z2719⟩,⟨Z3780,Z7839,Z3780,Z3780⟩⟩,⟨⟨(R (R Z805 u72 72) u78 78),Z5235,(R (R Z805 u72 72) u78 78),(R (R Z805 u72 72) u78 78)⟩,⟨(R u102 Z1902 102),(R (R Z5775 u42 42) u106 106),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6860 u68 68) u111 111),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4214 u42 42) u106 106)⟩,⟨⟨(R u8 Z1196 8),Z5362,(R u8 Z1196 8),(R u8 Z1196 8)⟩,⟨Z2230,(R Z5996 u68 68),Z2230,Z2230⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7083 u82 82),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4738 u78 78)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R Z4928 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1574 u15 15) u23 23),(R (R Z5511 u42 42) u106 106),(R (R Z1574 u15 15) u23 23),(R (R Z1574 u15 15) u23 23)⟩,⟨(R u121 Z2538 121),(R Z6500 u88 88),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3572,(R Z7535 u82 82),Z3572,Z3572⟩⟩,⟨⟨(R u92 Z578 92),(R (R (R Z5020 u42 42) u78 78) u106 106),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1768,Z5647,Z1768,Z1768⟩,⟨(R u126 Z2807 126),(R Z6756 u68 68),(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3828⟩,⟨⟨Z884,(R (R Z5274 u42 42) u106 106),Z884,Z884⟩,⟨(R (R u102 Z1975 102) u110 110),Z5809,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6890 u88 88),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4340⟩,⟨⟨(R u121 Z1279 121),Z5396,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2261,(R Z6048 u82 82),Z2261,Z2261⟩,⟨(R u126 Z3304 126),Z7145,(R u126 Z3304 126),(R u126 Z3304 126)⟩,Z4784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4804,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5409,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2275,Z6068,Z2275,Z2275⟩,⟨Z3318,Z7154,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z405 1),(R Z4934 u78 78),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1583,(R (R Z5522 u42 42) u106 106),Z1583,Z1583⟩,⟨(R u121 Z2548 121),(R Z6512 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3593,(R (R Z7584 u83 83) u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u92 Z591 92),(R Z5031 u78 78),(R u92 Z591 92),(R u92 Z591 92)⟩,⟨(R Z1789 u3 3),Z5652,(R Z1789 u3 3),(R Z1789 u3 3)⟩,⟨(R u126 Z2816 126),(R (R Z6761 u68 68) u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3835⟩,⟨⟨Z932,Z5288,Z932,Z932⟩,⟨(R u71 Z2016 71),Z5820,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z6903 u82 82),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4390⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4836,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1393 u83 83),Z5435,(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R (R Z2344 u110 110) u111 111),(R Z6192 u88 88),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3352,Z7234,Z3352,Z3352⟩⟩,⟨⟨Z452,(R Z4953 u78 78),Z452,Z452⟩,⟨Z1605,Z5565,Z1605,Z1605⟩,⟨(R Z2635 u52 52),Z6606,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3642,(R Z7708 u88 88),Z3642,Z3642⟩⟩,⟨⟨Z651,(R Z5053 u78 78),Z651,Z651⟩,⟨Z1822,Z5701,Z1822,Z1822⟩,⟨Z2863,(R (R (R Z6795 u68 68) u82 82) u88 88),Z2863,Z2863⟩,Z3882⟩,⟨⟨Z1058,Z5312,Z1058,Z1058⟩,⟨(R Z2081 u72 72),Z5864,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u121 Z3060 121),Z6942,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4510⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4872,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1447,(R (R Z5467 u42 42) u106 106),Z1447,Z1447⟩,⟨(R u46 Z2458 46),(R Z6308 u88 88),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3446,Z7298,Z3446,Z3446⟩⟩,⟨⟨Z522,(R Z4975 u78 78),Z522,Z522⟩,⟨(R u1 Z1666 1),Z5594,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R Z6715 u68 68),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3729,Z7783,Z3729,Z3729⟩⟩,⟨⟨(R u71 Z748 71),Z5216,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 Z1856 116),(R (R Z5764 u42 42) u106 106),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z6836 u68 68) u88 88) u111 111),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4074 u78 78)⟩,⟨⟨Z1110,Z5336,Z1110,Z1110⟩,⟨Z2200,(R Z5970 u68 68),Z2200,Z2200⟩,⟨(R u126 Z3199 126),Z7060,(R u126 Z3199 126),(R u126 Z3199 126)⟩,Z4614⟩⟩,⟨⟨⟨(R u8 (R u7 Z335 7) 8),Z4899,(R u8 (R u7 Z335 7) 8),(R u8 (R u7 Z335 7) 8)⟩,⟨(R u126 Z1533 126),Z5493,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R Z2504 u110 110) u111 111),(R Z6404 u83 83),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3522,(R Z7440 u88 88),Z3522,Z3522⟩⟩,⟨⟨Z551,(R Z4997 u78 78),Z551,Z551⟩,⟨Z1728,Z5626,Z1728,Z1728⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6740 u68 68),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3789⟩,⟨⟨Z811,Z5245,Z811,Z811⟩,⟨(R u102 Z1951 102),(R (R Z5780 u42 42) u106 106),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u121 Z2954 121),(R (R Z6866 u68 68) u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4264⟩,⟨⟨Z1235,(R (R Z5377 u42 42) u106 106),Z1235,Z1235⟩,⟨(R Z2240 u111 111),(R Z6008 u68 68),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3259,Z7109,Z3259,Z3259⟩,(R Z4748 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4811,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1317 92),(R (R Z5421 u42 42) u106 106),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2289 u106 106),Z6078,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3322,Z7163,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z422 65),(R Z4938 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1590,(R (R Z5542 u42 42) u106 106),Z1590,Z1590⟩,⟨Z2560,(R Z6520 u88 88),Z2560,Z2560⟩,⟨Z3609,(R Z7619 u83 83),Z3609,Z3609⟩⟩,⟨⟨Z609,(R Z5037 u78 78),Z609,Z609⟩,⟨Z1796,(R (R Z5666 u42 42) u106 106),Z1796,Z1796⟩,⟨Z2827,(R Z6775 u68 68),Z2827,Z2827⟩,Z3858⟩,⟨⟨(R (R Z943 u3 3) u23 23),Z5298,(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2030,Z5828,Z2030,Z2030⟩,⟨(R u57 Z3030 57),(R Z6919 u83 83),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4432 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4859 u42 42) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1427 92),Z5439,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6234,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3422,(R Z7243 u88 88),Z3422,Z3422⟩⟩,⟨⟨(R Z487 u78 78),(R Z4958 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5577,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2644 116),Z6632,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3654,(R (R Z7715 u88 88) u111 111),Z3654,Z3654⟩⟩,⟨⟨Z657,Z5193,Z657,Z657⟩,⟨Z1829,Z5707,Z1829,Z1829⟩,⟨Z2868,(R (R (R Z6807 u68 68) u83 83) u88 88),Z2868,Z2868⟩,Z4002⟩,⟨⟨Z1072,(R (R Z5317 u42 42) u106 106),Z1072,Z1072⟩,⟨(R u57 Z2099 57),Z5869,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6986 u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R (R Z4564 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u102 Z292 102),Z4879,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5471 u42 42) u106 106),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2465 46),Z6326,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3489,(R Z7314 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z531,(R Z4979 u78 78),Z531,Z531⟩,⟨(R u1 Z1678 1),(R (R Z5608 u42 42) u106 106),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 (R u84 Z2705 84) 116),(R Z6724 u68 68),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3756,Z7799,Z3756,Z3756⟩⟩,⟨⟨Z771,Z5222,Z771,Z771⟩,⟨Z1871,(R (R Z5768 u42 42) u106 106),Z1871,Z1871⟩,⟨(R u116 Z2921 116),(R Z6851 u68 68),(R u116 Z2921 116),(R u116 Z2921 116)⟩,(R Z4094 u78 78)⟩,⟨⟨(R (R Z1125 u82 82) u88 88),(R (R Z5342 u42 42) u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2212,(R (R Z5978 u68 68) u83 83),Z2212,Z2212⟩,⟨(R u126 Z3204 126),(R Z7071 u88 88),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4698⟩⟩,⟨⟨⟨(R u8 (R u7 Z339 7) 8),Z4903,(R u8 (R u7 Z339 7) 8),(R u8 (R u7 Z339 7) 8)⟩,⟨(R u126 Z1544 126),Z5502,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2512 57),(R Z6422 u83 83),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,Z7461,Z3531,Z3531⟩⟩,⟨⟨Z559,(R (R (R Z5013 u42 42) u78 78) u106 106),Z559,Z559⟩,⟨(R u102 Z1739 102),Z5634,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2766,(R Z6744 u68 68),Z2766,Z2766⟩,Z3806⟩,⟨⟨(R u65 Z854 65),Z5257,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1962 102),(R (R Z5784 u42 42) u106 106),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u121 Z2958 121),(R Z6873 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4306⟩,⟨⟨(R u57 Z1248 57),(R (R Z5381 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2248,(R Z6016 u68 68),Z2248,Z2248⟩,⟨(R u126 Z3291 126),(R Z7122 u88 88),(R u126 Z3291 126),(R u126 Z3291 126)⟩,Z4771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4817,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1355,Z5426,Z1355,Z1355⟩,⟨Z2295,(R Z6114 u82 82),Z2295,Z2295⟩,⟨Z3326,Z7194,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),(R Z4943 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1595,(R (R Z5546 u42 42) u106 106),Z1595,Z1595⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6576,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3616,Z7674,Z3616,Z3616⟩⟩,⟨⟨Z637,(R Z5042 u78 78),Z637,Z637⟩,⟨Z1813,(R (R Z5670 u42 42) u106 106),Z1813,Z1813⟩,⟨Z2852,(R Z6784 u68 68),Z2852,Z2852⟩,Z3862⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5303,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u102 Z2057 102),Z5837,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u57 Z3034 57),Z6928,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4478⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4863 u42 42) u106 106),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5446,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2404,Z6260,Z2404,Z2404⟩,⟨Z3428,Z7268,Z3428,Z3428⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4963 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u92 Z1633 92),Z5582,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2656,(R Z6642 u111 111),Z2656,Z2656⟩,⟨Z3665,(R (R Z7727 u88 88) u111 111),Z3665,Z3665⟩⟩,⟨⟨(R u46 Z667 46),Z5200,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R Z1839 u52 52),(R (R Z5756 u42 42) u106 106),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2874,(R (R Z6817 u68 68) u83 83),Z2874,Z2874⟩,Z4022⟩,⟨⟨Z1076,Z5326,Z1076,Z1076⟩,⟨(R u121 Z2125 121),(R Z5954 u68 68),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u116 (R u92 Z3115 92) 116),Z7008,(R u116 (R u92 Z3115 92) 116),(R u116 (R u92 Z3115 92) 116)⟩,(R (R Z4576 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z4886,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1485,Z5476,Z1485,Z1485⟩,⟨(R Z2479 u64 64),(R Z6340 u111 111),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3500,(R Z7392 u111 111),Z3500,Z3500⟩⟩,⟨⟨Z541,(R Z4984 u78 78),Z541,Z541⟩,⟨(R u65 Z1695 65),(R (R Z5612 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z6731 u68 68),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3775,(R Z7824 u111 111),Z3775,Z3775⟩⟩,⟨⟨Z791,Z5230,Z791,Z791⟩,⟨(R (R (R Z1895 u5 5) u38 38) u39 39),(R (R Z5772 u42 42) u106 106),(R (R (R Z1895 u5 5) u38 38) u39 39),(R (R (R Z1895 u5 5) u38 38) u39 39)⟩,⟨(R u57 Z2945 57),(R Z6856 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4110 u78 78)⟩,⟨⟨(R u71 Z1169 71),Z5349,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2223,(R (R Z5986 u68 68) u88 88),Z2223,Z2223⟩,⟨Z3211,Z7077,Z3211,Z3211⟩,(R Z4735 u78 78)⟩⟩,⟨⟨⟨(R u8 (R u7 Z343 7) 8),(R Z4924 u78 78),(R u8 (R u7 Z343 7) 8),(R u8 (R u7 Z343 7) 8)⟩,⟨Z1557,Z5507,Z1557,Z1557⟩,⟨(R u57 Z2522 57),(R Z6452 u88 88),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3566,Z7479,Z3566,Z3566⟩⟩,⟨⟨(R Z571 u28 28),(R (R (R Z5017 u42 42) u78 78) u106 106),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u102 Z1757 102),Z5644,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u126 Z2800 126),(R Z6749 u68 68),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3824⟩,⟨⟨Z873,(R (R Z5271 u42 42) u106 106),Z873,Z873⟩,⟨(R (R u102 Z1971 102) u110 110),(R (R Z5788 u42 42) u106 106),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u121 Z2962 121),(R Z6880 u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4332 u42 42) u106 106)⟩,⟨⟨(R u121 Z1274 121),Z5390,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2252,Z6038,Z2252,Z2252⟩,⟨(R u126 Z3301 126),Z7137,(R u126 Z3301 126),(R u126 Z3301 126)⟩,Z4780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4828 u42 42) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1364 u28 28),Z5430,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u46 Z2302 46),Z6146,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3337,(R (R Z7204 u82 82) u88 88),Z3337,Z3337⟩⟩,⟨⟨Z441,(R Z4949 u78 78),Z441,Z441⟩,⟨Z1601,(R (R Z5550 u42 42) u106 106),Z1601,Z1601⟩,⟨Z2613,Z6588,Z2613,Z2613⟩,⟨Z3632,(R Z7701 u88 88),Z3632,Z3632⟩⟩,⟨⟨(R Z646 u78 78),(R Z5049 u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1817,Z5683,Z1817,Z1817⟩,⟨Z2856,(R Z6788 u68 68),Z2856,Z2856⟩,Z3868⟩,⟨⟨Z1051,Z5307,Z1051,Z1051⟩,⟨Z2064,Z5860,Z2064,Z2064⟩,⟨(R u121 Z3056 121),Z6937,(R u121 Z3056 121),(R u121 Z3056 121)⟩,Z4494⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4867 u42 42) u106 106),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5453,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R Z2424 u15 15),Z6274,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3437,Z7283,Z3437,Z3437⟩⟩,⟨⟨Z503,(R Z4967 u78 78),Z503,Z503⟩,⟨(R u92 Z1651 92),Z5586,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z6680 u111 111),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3701,Z7772,Z3701,Z3701⟩⟩,⟨⟨(R u71 Z736 71),Z5208,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1845,(R (R Z5760 u42 42) u106 106),Z1845,Z1845⟩,⟨Z2878,(R (R Z6832 u68 68) u88 88),Z2878,Z2878⟩,(R Z4054 u78 78)⟩,⟨⟨Z1088,Z5331,Z1088,Z1088⟩,⟨Z2189,(R Z5962 u68 68),Z2189,Z2189⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7046,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4590⟩⟩,⟨⟨⟨(R u71 Z330 71),Z4894,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1497,Z5484,Z1497,Z1497⟩,⟨Z2500,(R Z6370 u82 82),Z2500,Z2500⟩,⟨Z3506,(R Z7436 u88 88),Z3506,Z3506⟩⟩,⟨⟨Z546,(R Z4989 u78 78),Z546,Z546⟩,⟨(R u65 Z1704 65),(R (R Z5616 u42 42) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2735,(R (R Z6735 u68 68) u83 83),Z2735,Z2735⟩,⟨Z3783,(R Z7843 u111 111),Z3783,Z3783⟩⟩,⟨⟨(R (R Z806 u72 72) u78 78),(R (R Z5237 u42 42) u106 106),(R (R Z806 u72 72) u78 78),(R (R Z806 u72 72) u78 78)⟩,⟨(R u102 Z1903 102),(R (R Z5776 u42 42) u106 106),(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2949 121),(R Z6862 u68 68),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4216 u42 42) u106 106)⟩,⟨⟨Z1197,(R (R Z5373 u42 42) u106 106),Z1197,Z1197⟩,⟨(R Z2236 u111 111),(R Z5998 u68 68),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7084 u82 82) u88 88),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R (R Z4741 u42 42) u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z392 1),(R Z4929 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1578 u15 15) u23 23),Z5513,(R (R Z1578 u15 15) u23 23),(R (R Z1578 u15 15) u23 23)⟩,⟨(R u121 Z2541 121),(R Z6502 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3575,(R Z7538 u82 82),Z3575,Z3575⟩⟩,⟨⟨Z579,(R Z5022 u78 78),Z579,Z579⟩,⟨Z1773,Z5648,Z1773,Z1773⟩,⟨(R u126 Z2809 126),(R Z6757 u68 68),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3829⟩,⟨⟨(R Z885 u20 20),(R (R Z5275 u42 42) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R u102 Z1976 102) u110 110),Z5810,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6892,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4350⟩,⟨⟨(R u121 Z1280 121),Z5398,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2262,(R Z6052 u83 83),Z2262,Z2262⟩,⟨(R u126 Z3305 126),Z7147,(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R (R Z4789 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29281 ok29281)
