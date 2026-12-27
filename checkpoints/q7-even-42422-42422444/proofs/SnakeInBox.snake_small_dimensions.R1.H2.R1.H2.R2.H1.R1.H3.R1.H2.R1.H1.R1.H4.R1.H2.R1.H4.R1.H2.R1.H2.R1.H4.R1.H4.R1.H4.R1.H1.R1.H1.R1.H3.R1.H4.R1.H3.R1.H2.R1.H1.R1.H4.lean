import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s34886 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 101165807894560) (lf 90117)) (node (lf 87046201075363972919787536) (lf 1035911484024389656) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 110514274869385) (lf 8265042165009354391606) (lf 110514274869385) (lf 110514274869385)) (node (lf 130857656139978) (lf 1044943974328483848) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 110511187370117) (lf 119852807454731) (lf 855775194571587622) (lf 110511187370117)) (node (lf 15637717129) (lf 8855473066865280729112) (lf 15637717129) (lf 15637717129)) (node (lf 15101206735) (lf 1026930672914841672) (lf 15101206735) (lf 15101206735)) (node (lf 7986798679) (lf 999900281742016524) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027202705) (lf 100064618348598) (lf 909835988728627270) (lf 14027202705)) (node (lf 3557187603) (lf 1035951066443415580) (lf 3557187603) (lf 3557187603)) (node (lf 122060489244826) (lf 8855491123045232099428) (lf 122060489244826) (lf 122060489244826)) (node (lf 3293463) (lf 1044943975133790228) (lf 3293463) (lf 3293463))) (node (node (lf 101715631349911) (lf 131950455947350) (lf 101715631349911) (lf 101715631349911)) (node (lf 5570617411) (lf 1080992560946429996) (lf 5570617411) (lf 5570617411)) (node (lf 195719848296484) (lf 7453205256490795139080) (lf 195719848296484) (lf 195719848296484)) (node (lf 3227975) (lf 999881586957287446) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597573) (lf 3408255) (lf 999887084515426336) (lf 1597573)) (node (lf 11476967587) (lf 7379517368183718068248) (lf 11476967587) (lf 11476967587)) (node (lf 12175328513094792527882) (lf 8855419040162426601526) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449927759) (lf 6051198665889813790732) (lf 7449927759) (lf 7449927759))) (node (node (lf 80999653353768227677749252) (lf 3490021387) (lf 999890383050309670) (lf 80999653353768227677749252)) (node (lf 1053937981793255562) (lf 109955995041820) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12470404365078690807826) (lf 8634103157169387765832) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 136905708339384) (lf 6272568606372032331796) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14161240211) (lf 1116992772206690358) (lf 127558248497246) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 119852807651372) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195727) (lf 7453115184498247565320) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227941) (lf 6493974572352735019030) (lf 3227941) (lf 3227941))) (node (node (lf 14698143899) (lf 1026943869403299936) (lf 14698143899) (lf 14698143899)) (node (lf 1459221259681833026) (lf 125351036977204) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 135805726957799) (lf 8781388844198808289288) (lf 135805726957799) (lf 135805726957799)) (node (lf 3244369) (lf 7674593216869081333786) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483134469) (lf 83572212269080) (lf 101166076330020) (lf 2483134469)) (node (lf 125355399856260) (lf 1116976278525181976) (lf 125355399856260) (lf 125355399856260)) (node (lf 13557596300) (lf 1026930672914726976) (lf 13557596300) (lf 13557596300)) (node (lf 62129856716849) (lf 6272568601973985820684) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433745) (lf 123151745122315) (lf 936849889374634032) (lf 1433745)) (node (lf 7449468971) (lf 1053942375476805660) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 1053965465221333078) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 1044923084412551188) (lf 3350935) (lf 3350935))) (node (node (lf 47832447049751) (lf 128651921014848) (lf 891820484265033796) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 109955995140140) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510288929) (lf 5903633718300100444168) (lf 6510288929) (lf 6510288929)) (node (lf 3522861) (lf 8191102048734865047574) (lf 3522861) (lf 3522861))) (node (node (lf 6375612447) (lf 1117018061242564708) (lf 6375612447) (lf 6375612447)) (node (lf 56629748359235) (lf 131948912230452) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870068535266164902) (lf 7231916385199915925512) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178845) (lf 891797394520850458) (lf 3178845) (lf 3178845)))) (node (node (node (lf 73735) (lf 1080947480969019403) (lf 127554355396644) (lf 73735)) (node (lf 127005875364007) (lf 8265123213309972791320) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040730831) (lf 1117012562409111616) (lf 16040730831) (lf 16040730831)) (node (lf 1666396739890462770) (lf 1044923083875680268) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 5435957261) (lf 109955995041803) (lf 999895880608448560) (lf 5435957261)) (node (lf 35737416622125) (lf 1053952271081603100) (lf 35737416622125) (lf 35737416622125)) (node (lf 53332287234073) (lf 8634103167064992415834) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293453) (lf 7453250299084138692628) (lf 3293453) (lf 3293453))) (node (node (lf 48929945346069) (lf 1035937872303685643) (lf 1071965570348023878) (lf 48929945346069)) (node (lf 4362592311) (lf 136347495612460) (lf 4362592311) (lf 4362592311)) (node (lf 7181459523) (lf 6125012661583527231496) (lf 7181459523) (lf 7181459523)) (node (lf 3244351) (lf 855766398478565398) (lf 3244351) (lf 3244351))) (node (node (lf 14966841503) (lf 83568655302680) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 1053968763756265524) (lf 1646665) (lf 1646665)) (node (lf 15638241481) (lf 7231979435594699227144) (lf 15638241481) (lf 15638241481)) (node (lf 3457383) (lf 7305658338692754096160) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155655) (lf 3375481) (lf 7305766425083811184672) (lf 155655)) (node (lf 1008894837821472912) (lf 819738698689445912) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107132035269) (lf 8855337975369133785142) (lf 128107132035269) (lf 128107132035269)) (node (lf 1957999) (lf 8781559980984648679432) (lf 1957999) (lf 1957999))) (node (node (lf 13490135177) (lf 123154631229468) (lf 7674728331454972461094) (lf 13490135177)) (node (lf 15637880969) (lf 4295327772) (lf 15637880969) (lf 15637880969)) (node (lf 14027399313) (lf 1117002666804428872) (lf 14027399313) (lf 14027399313)) (node (lf 16712130743) (lf 855760900920426508) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 100064618528822) (lf 127556637884486) (lf 1812111379)) (node (lf 1466531) (lf 1035953265466703900) (lf 1466531) (lf 1466531)) (node (lf 794715) (lf 9150666050922397696102) (lf 794715) (lf 794715)) (node (lf 3162395) (lf 999880487445659668) (lf 3162395) (lf 3162395))) (node (node (lf 101715094446217) (lf 1008926172358901850) (lf 101715094446217) (lf 101715094446217)) (node (lf 13624713411) (lf 900819985864507444) (lf 13624713411) (lf 13624713411)) (node (lf 127558718603428) (lf 1044923083607244808) (lf 127558718603428) (lf 127558718603428)) (node (lf 3408201) (lf 6051252716781923729434) (lf 3408201) (lf 3408201)))) (node (node (node (lf 1204363) (lf 3539327) (lf 828753601907441700) (lf 1204363)) (node (lf 12013887651) (lf 8412535036313332006936) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 8634085132875273601078) (lf 14698504387) (lf 14698504387)) (node (lf 132507192090831) (lf 828743704692031500) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 79174300680324) (lf 9060220972) (lf 1071984265803972646) (lf 79174300680324)) (node (lf 26941055082509) (lf 125351036878876) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 8855473093253559795784) (lf 14698569923) (lf 14698569923)) (node (lf 210014640652350) (lf 675621313871790100) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 29139004465171) (lf 5771886603) (lf 882809986475393086) (lf 29139004465171)) (node (lf 105015777091735) (lf 128649974415404) (lf 105015777091735) (lf 105015777091735)) (node (lf 123160269373598) (lf 5903624711100845686792) (lf 123160269373598) (lf 123160269373598)) (node (lf 3260711) (lf 720658409657204758) (lf 3260711) (lf 3260711))) (node (node (lf 18143888236557) (lf 1053965467167572064) (lf 18143888236557) (lf 18143888236557)) (node (lf 1614019) (lf 109956934729780) (lf 1614019) (lf 1614019)) (node (lf 128108608413863) (lf 7305658325498614562824) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359063) (lf 828755800259641370) (lf 3359063) (lf 3359063)))) (node (node (node (lf 4630814725) (lf 83567178874891) (lf 7305793448880598712356) (lf 4630814725)) (node (lf 56628540203047) (lf 8412616101106624823320) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465223) (lf 119852807929920) (lf 5436465223) (lf 5436465223)) (node (lf 132507192074449) (lf 6125012663782550487052) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1695883) (lf 126452897726508) (lf 1071957878195994672) (lf 1695883)) (node (lf 11879702699) (lf 119852807749660) (lf 11879702699) (lf 11879702699)) (node (lf 52232641372183) (lf 1053967664244621398) (lf 52232641372183) (lf 52232641372183)) (node (lf 3514795) (lf 7231862348601457147924) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546408279848181766) (lf 136348502523968) (lf 999906875724726340) (lf 84023517546408279848181766)) (node (lf 16711622839) (lf 125351036977196) (lf 16711622839) (lf 16711622839)) (node (lf 123710025113761) (lf 828744803935240200) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260721) (lf 7305703369191469744150) (lf 3260721) (lf 3260721))) (node (node (lf 4228112407) (lf 1117019159478976523) (lf 4228112407) (lf 4228112407)) (node (lf 56630687883331) (lf 1035947767908483124) (lf 56630687883331) (lf 56630687883331)) (node (lf 128108608659657) (lf 792708307113869320) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342687) (lf 8781587012478017601562) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122439) (lf 3489890311) (lf 828759099599880230) (lf 1122439)) (node (lf 15637733541) (lf 8855419023669752184856) (lf 15637733541) (lf 15637733541)) (node (lf 14966972615) (lf 1080987063388209216) (lf 14966972615) (lf 14966972615)) (node (lf 1859795) (lf 7305658327697637818380) (lf 1859795) (lf 1859795))) (node (node (lf 3288604689) (lf 119852807651339) (lf 882809992917844030) (lf 3288604689)) (node (lf 62126769446957) (lf 123151745466396) (lf 62126769446957) (lf 62126769446957)) (node (lf 12691900403601495359512) (lf 9150666044325327929434) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3244303) (lf 792714904183635988) (lf 3244303) (lf 3244303))) (node (node (lf 18143619751945) (lf 1080973870792310856) (lf 999910174259609674) (lf 18143619751945)) (node (lf 12819292335) (lf 1080983764853276716) (lf 12819292335) (lf 12819292335)) (node (lf 15369789603) (lf 7305604282303086018568) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 882787996242837526) (lf 3408193) (lf 3408193))) (node (node (lf 35736342749209) (lf 1035911484024258584) (lf 35736342749209) (lf 35736342749209)) (node (lf 48933703852103) (lf 1117021358502264884) (lf 48933703852103) (lf 48933703852103)) (node (lf 16712016073) (lf 8191210127429340741640) (lf 16712016073) (lf 16712016073)) (node (lf 3457387) (lf 7305676353091263610912) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 1044942876427452448) (lf 286739)) (node (lf 123156108083344) (lf 981868287690702872) (lf 123156108083344) (lf 123156108083344)) (node (lf 1044949476249747652) (lf 1026920777310191670) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 62129856929839) (lf 999873890375893000) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 221195) (lf 126450682527755) (lf 7674737338654227218470) (lf 221195)) (node (lf 1044936279761125512) (lf 123151745122332) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 132506252353737) (lf 8634058121173113978952) (lf 132506252353737) (lf 132506252353737)) (node (lf 206716307161176) (lf 891789697939456012) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10134659219) (lf 1026920779659116598) (lf 1071967774337515594) (lf 10134659219)) (node (lf 169328347856916) (lf 1053968763756265500) (lf 169328347856916) (lf 169328347856916)) (node (lf 1826911) (lf 5682227753418909384712) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 7010456384819777716246) (lf 3391773) (lf 3391773))) (node (node (lf 828746454143238280) (lf 1026940571136852058) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14161600707) (lf 1026920777309929524) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365607) (lf 6493992579054663139336) (lf 61029808365607) (lf 61029808365607)) (node (lf 3162443) (lf 7305631313796454940698) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597587) (lf 109960223064075) (lf 8781397866791225835556) (lf 1597587)) (node (lf 55528894275619) (lf 900803493190172696) (lf 55528894275619) (lf 55528894275619)) (node (lf 8634058124478159274122) (lf 8855464076158700388406) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411994799) (lf 7453151215494289850380) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 385035) (lf 109955994976267) (lf 101166478983210) (lf 385035)) (node (lf 1351106279510409228) (lf 136347495333916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1720468) (lf 1008926169741606998) (lf 1720468) (lf 1720468)) (node (lf 3195139) (lf 6125012668180596998164) (lf 3195139) (lf 3195139))) (node (node (lf 10268876947) (lf 123154362794048) (lf 8191246185913173721150) (lf 10268876947)) (node (lf 135802102669463) (lf 100061329932332) (lf 135802102669463) (lf 135802102669463)) (node (lf 1843297) (lf 828743704423596040) (lf 1843297) (lf 1843297)) (node (lf 3195179) (lf 6272631657866327261206) (lf 3195179) (lf 3195179))) (node (node (lf 2214830101) (lf 1117015861950873696) (lf 2214830101) (lf 2214830101)) (node (lf 15369576645) (lf 1053952271081603124) (lf 15369576645) (lf 15369576645)) (node (lf 135805726941383) (lf 8191102041038283653128) (lf 135805726941383) (lf 135805726941383)) (node (lf 3178841) (lf 7453277323980437848090) (lf 3178841) (lf 3178841)))) (node (node (node (lf 13221568645) (lf 83571944112152) (lf 7453376408669798318116) (lf 13221568645)) (node (lf 10847144912193109417990) (lf 9150485864056349065240) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6375989323) (lf 128649974693952) (lf 6375989323) (lf 6375989323)) (node (lf 132507124957360) (lf 7453178237092054122508) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1433759) (lf 136348502523948) (lf 882802289893998640) (lf 1433759)) (node (lf 11745452199) (lf 128649974513692) (lf 11745452199) (lf 11745452199)) (node (lf 103367511432038939215052822) (lf 1117021358502264918) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211529) (lf 828753600833699860) (lf 3211529) (lf 3211529))) (node (node (lf 6715326495144419672198) (lf 1008916274136809479) (lf 8191264204709729747014) (lf 6715326495144419672198)) (node (lf 1564843) (lf 1008916274136809516) (lf 1564843) (lf 1564843)) (node (lf 123709957996704) (lf 7453160220494521352200) (lf 123709957996704) (lf 123709957996704)) (node (lf 3424565) (lf 855785094336987158) (lf 3424565) (lf 3424565))) (node (node (lf 10805829783) (lf 1117021358502264843) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821732469624815622) (lf 1035951066443415604) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145191) (lf 882806691161735176) (lf 16175145191) (lf 16175145191)) (node (lf 3375461) (lf 8781650062872800903194) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1122313) (lf 100059182235659) (lf 882806693175001126) (lf 1122313)) (node (lf 12416508041) (lf 8634085116382599184408) (lf 12416508041) (lf 12416508041)) (node (lf 62127843434569) (lf 1080989262411497536) (lf 62127843434569) (lf 62127843434569)) (node (lf 2023543) (lf 7305676342096147333132) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 126452897726516) (lf 999903583229689918) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 136347495612444) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6376087579) (lf 9150612004428334268512) (lf 6376087579) (lf 6376087579)) (node (lf 3178773) (lf 101165002588180) (lf 3178773) (lf 3178773))) (node (node (lf 10330573015638421454868) (lf 1117002666804314123) (lf 1071971067906162768) (lf 10330573015638421454868)) (node (lf 175926223028272) (lf 1117015860944044076) (lf 175926223028272) (lf 175926223028272)) (node (lf 15772442819) (lf 8781343808202534502408) (lf 15772442819) (lf 15772442819)) (node (lf 3547567) (lf 891795195497594902) (lf 3547567) (lf 3547567))) (node (node (lf 53328528777241) (lf 83566373732376) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120437257) (lf 981884780365217846) (lf 44535120437257) (lf 44535120437257)) (node (lf 1630363545429098570) (lf 882780299661443080) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3342703) (lf 7305703374689027883040) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 1044943975939096608) (lf 1106053)) (node (lf 3422855203) (lf 1053925882802372632) (lf 3422855203) (lf 3422855203)) (node (lf 1044949476249747592) (lf 8265123229802647207990) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7449960551) (lf 1071984263790706696) (lf 7449960551) (lf 7449960551))) (node (node (lf 1269899) (lf 136348502523932) (lf 8781541983078813581350) (lf 1269899)) (node (lf 90068884478223274941366282) (lf 131948911886364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 8486511190180933402696) (lf 1728595) (lf 1728595)) (node (lf 136905775456441) (lf 999876089399148556) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10403111059) (lf 1035927976698888203) (lf 1071971072872398928) (lf 10403111059)) (node (lf 30239992635415) (lf 100059182432300) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087639) (lf 6493884492663606050824) (lf 6376087639) (lf 6376087639)) (node (lf 3244321) (lf 8191048005539336503318) (lf 3244321) (lf 3244321))) (node (node (lf 10404098780955983101962) (lf 1080983766665396314) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 8338874188302428700867) (lf 109955995140148) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400238163494748198) (lf 7674584199774221926408) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293515) (lf 738675007189975066) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 83571943637016) (lf 7305703376888051138596) (lf 1409359877)) (node (lf 10773348923200854310916) (lf 1026904284635594776) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14027366541) (lf 8855491097756464660534) (lf 14027366541) (lf 14027366541)) (node (lf 1080995317913600174) (lf 1044916486805815308) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 81605370723245044590002182) (lf 119852807585803) (lf 7674737340853250474026) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 981884780365135900) (lf 4228259887) (lf 4228259887)) (node (lf 52232775721043) (lf 1080983764853276758) (lf 52232775721043) (lf 52232775721043)) (node (lf 3260675) (lf 6272613642368306118676) (lf 3260675) (lf 3260675))) (node (node (lf 47830433718291) (lf 125353654517824) (lf 999903577189843006) (lf 47830433718291)) (node (lf 135802505322647) (lf 1035927976698888236) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690018385) (lf 666607517547266056) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375405) (lf 1044925283570057238) (lf 3375405) (lf 3375405))) (node (node (lf 1302559) (lf 1053967664244621323) (lf 1302559) (lf 1302559)) (node (lf 1613957) (lf 123151745466420) (lf 1613957) (lf 1613957)) (node (lf 9076870068535266394310) (lf 828755799051681800) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3391835) (lf 936849887898239002) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074183301) (lf 1026904284635267083) (lf 1044943976207532068) (lf 11074183301)) (node (lf 15503515811) (lf 1035911484024733720) (lf 15503515811) (lf 15503515811)) (node (lf 7449862223) (lf 1026940568519524416) (lf 7449862223) (lf 7449862223)) (node (lf 974947) (lf 7305631306099873546252) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 9060220980) (lf 8191246178216592326704) (lf 1187857)) (node (lf 16040452263) (lf 981894675969933340) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882121) (lf 8634085152666482901082) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326217) (lf 747678907909849108) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 1026930675263766600) (lf 8191291226307494019142) (lf 819742003734659206)) (node (lf 12819194011) (lf 119852807929900) (lf 12819194011) (lf 12819194011)) (node (lf 7181475939) (lf 1044917586049024008) (lf 7181475939) (lf 7181475939)) (node (lf 3359031) (lf 999900282413105174) (lf 3359031) (lf 3359031))) (node (node (lf 12819095707) (lf 83566373601304) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 1035953265466703924) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789388489) (lf 101164197281800) (lf 132506789388489) (lf 132506789388489)) (node (lf 3539301) (lf 738678305724858400) (lf 3539301) (lf 3539301)))) (node (node (node (lf 79791760533807327459983364) (lf 109960223064092) (lf 101166210547750) (lf 79791760533807327459983364)) (node (lf 11879620745) (lf 8634103130781108699160) (lf 11879620745) (lf 11879620745)) (node (lf 12396716465226540187664) (lf 1117019159478976576) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147447) (lf 7305703363693911605260) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456905) (lf 131950455947316) (lf 107764488273988) (lf 11879456905)) (node (lf 131953275027600) (lf 1053962166686400540) (lf 131953275027600) (lf 131953275027600)) (node (lf 122610245066955) (lf 9150639026026098540640) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162391) (lf 7453376399873705295892) (lf 3162391) (lf 3162391))) (node (node (lf 88520954929301) (lf 125351037157387) (lf 88520954929301) (lf 88520954929301)) (node (lf 4765294659) (lf 1117018059967332396) (lf 4765294659) (lf 4765294659)) (node (lf 55531981545509) (lf 828750301493461000) (lf 55531981545509) (lf 55531981545509)) (node (lf 3260741) (lf 909809594007109654) (lf 3260741) (lf 3260741))) (node (node (lf 53330676293657) (lf 83568655433752) (lf 53330676293657) (lf 53330676293657)) (node (lf 12101424440460528091144) (lf 1053942375476887606) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 131407411962059) (lf 7453376393276635529224) (lf 131407411962059) (lf 131407411962059)) (node (lf 3457393) (lf 855785095008075808) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 999900283084193824) (lf 155653)) (node (lf 123705863954585) (lf 1053925882802307096) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107132035271) (lf 8412616117599299239990) (lf 128107132035271) (lf 128107132035271)) (node (lf 130857656139946) (lf 8781541966586139164680) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 10268844169) (lf 119856096296988) (lf 8191210143922015158310) (lf 10268844169)) (node (lf 12416589961) (lf 9150666008041444212760) (lf 12416589961) (lf 12416589961)) (node (lf 16174948559) (lf 1035937872303800392) (lf 16174948559) (lf 16174948559)) (node (lf 7986798647) (lf 127555697999884) (lf 7986798647) (lf 7986798647))) (node (node (lf 7674638256168252833928) (lf 900819985864507399) (lf 936857586492899398) (lf 7674638256168252833928)) (node (lf 1499315) (lf 1053965465221333020) (lf 1499315) (lf 1499315)) (node (lf 122060489179290) (lf 9150639028225121796196) (lf 122060489179290) (lf 122060489179290)) (node (lf 3326231) (lf 8781541973183208931348) (lf 3326231) (lf 3326231))) (node (node (lf 101715094462601) (lf 131948912230411) (lf 101715094462601) (lf 101715094462601)) (node (lf 6644359235) (lf 1117021358502264876) (lf 6644359235) (lf 6644359235)) (node (lf 128108474425509) (lf 7674566185375712411656) (lf 128108474425509) (lf 128108474425509)) (node (lf 3260743) (lf 127553415872534) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204359) (lf 3441023) (lf 127554086961184) (lf 1204359)) (node (lf 12013838499) (lf 819738700836945944) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 9150566945342316298294) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927727) (lf 6124985642184786214924) (lf 7449927727) (lf 7449927727))) (node (node (lf 9887580933094851559428) (lf 100059182366727) (lf 127554489614374) (lf 9887580933094851559428)) (node (lf 26941055131685) (lf 5771788316) (lf 26941055131685) (lf 26941055131685)) (node (lf 1794259) (lf 8855464086054305038408) (lf 1794259) (lf 1794259)) (node (lf 16712007864) (lf 828744804740546580) (lf 16712007864) (lf 16712007864))) (node (node (lf 7748434236364146507923) (lf 109960223064128) (lf 1071978769453793374) (lf 7748434236364146507923)) (node (lf 11437512780695877238806) (lf 123151745187884) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195679) (lf 630578720528236552) (lf 123710025195679) (lf 123710025195679)) (node (lf 3162407) (lf 828750302432985110) (lf 3162407) (lf 3162407))) (node (node (lf 14698111123) (lf 1026943867054456843) (lf 14698111123) (lf 14698111123)) (node (lf 1459205866317692932) (lf 126450682822708) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 131407277777095) (lf 6494001586253917896712) (lf 131407277777095) (lf 131407277777095)) (node (lf 3293521) (lf 747682206444732442) (lf 3293521) (lf 3293521)))) (node (node (node (lf 4630618117) (lf 819738704125280280) (lf 127555698196516) (lf 4630618117)) (node (lf 1368103) (lf 900803494129762328) (lf 1368103) (lf 1368103)) (node (lf 13960249484) (lf 1035937872303685696) (lf 13960249484) (lf 13960249484)) (node (lf 202317723713616) (lf 6493929530858903093260) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695889) (lf 123154631229484) (lf 101166881636400) (lf 1695889)) (node (lf 4228243495) (lf 1080963973643681820) (lf 4228243495) (lf 4228243495)) (node (lf 52232641470535) (lf 1080987063388209238) (lf 52232641470535) (lf 52232641470535)) (node (lf 3416479) (lf 8781370836397368541204) (lf 3416479) (lf 3416479))) (node (node (lf 84022336846697872777953286) (lf 128649974513675) (lf 1044943978355015748) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 5771886636) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510223393) (lf 6051207670890045292552) (lf 6510223393) (lf 6510223393)) (node (lf 3178801) (lf 1044926383081701398) (lf 3178801) (lf 3178801))) (node (node (lf 2080595991) (lf 1053968763756265483) (lf 2080595991) (lf 2080595991)) (node (lf 47834058006599) (lf 136347495612468) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 7305703361494888349704) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3195229) (lf 8191246166121964421146) (lf 3195229) (lf 3195229)))) (node (node (node (lf 188423) (lf 1116976279532273688) (lf 1071946878650351652) (lf 188423)) (node (lf 8486322024707295297670) (lf 8412697165899917639704) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893198023) (lf 1026943867054456896) (lf 13893198023) (lf 13893198023)) (node (lf 2023651) (lf 6272631652368769122316) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 9060401204) (lf 127555160703024) (lf 2214731785)) (node (lf 62125695688749) (lf 1080973869248479260) (lf 62125695688749) (lf 62125695688749)) (node (lf 66526963769369) (lf 8855464095949909688410) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326221) (lf 7231916391796985692180) (lf 3326221) (lf 3326221))) (node (node (lf 18143619768329) (lf 1035937874786959432) (lf 1044957172628963398) (lf 18143619768329)) (node (lf 4362592303) (lf 1008926169741606956) (lf 4362592303) (lf 4362592303)) (node (lf 15504023779) (lf 6272586614173472079880) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 8191210135125922136086) (lf 3277119) (lf 3277119))) (node (node (lf 1318945) (lf 981868287690506264) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 1080990361923141684) (lf 44535120453701) (lf 44535120453701)) (node (lf 136905372803273) (lf 7305766411889671651336) (lf 136905372803273) (lf 136905372803273)) (node (lf 3359083) (lf 747685504979615776) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 155659) (lf 3408249) (lf 855771896036704288) (lf 155659)) (node (lf 123156108132504) (lf 83567179104280) (lf 123156108132504) (lf 123156108132504)) (node (lf 114912455598217) (lf 9150485880549023481910) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129856929895) (lf 936823495189987336) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7379382255801213173892) (lf 125351036682251) (lf 882796792335859750) (lf 7379382255801213173892)) (node (lf 828759099600830600) (lf 109955994976284) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 16175079633) (lf 8265123239698251857992) (lf 16175079633) (lf 16175079633)) (node (lf 16577781943) (lf 7305793435686459179020) (lf 16577781943) (lf 16577781943))) (node (node (lf 5570207763) (lf 100061329932299) (lf 1071965575314260038) (lf 5570207763)) (node (lf 1466515) (lf 1053967664244621340) (lf 1466515) (lf 1466515)) (node (lf 745501) (lf 9150666053121420951658) (lf 745501) (lf 745501)) (node (lf 3195163) (lf 127553281654804) (lf 3195163) (lf 3195163))) (node (node (lf 6789122479188201341064) (lf 1008926169741606923) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 14161584323) (lf 100061329932340) (lf 14161584323) (lf 14161584323)) (node (lf 125909249589412) (lf 8781370829800298774536) (lf 125909249589412) (lf 125909249589412)) (node (lf 3424585) (lf 6125039693076896153626) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1335435) (lf 83571943604235) (lf 7305658340891777351716) (lf 1335435)) (node (lf 15235113123) (lf 8486322012608304431128) (lf 15235113123) (lf 15235113123)) (node (lf 15772246211) (lf 8855446061760190873654) (lf 15772246211) (lf 15772246211)) (node (lf 132507192090799) (lf 7010429357724455305228) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 253969) (lf 4295327755) (lf 7305703380186586021930) (lf 253969)) (node (lf 1351106279510458404) (lf 126450682724380) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698569875) (lf 8855491107652069310536) (lf 14698569875) (lf 14698569875)) (node (lf 210014640521278) (lf 8191029990041315360788) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 29139004497941) (lf 9328836672) (lf 7453376422963449479230) (lf 29139004497941)) (node (lf 135802505339063) (lf 131948911951916) (lf 135802505339063) (lf 135802505339063)) (node (lf 1008928926708908190) (lf 6051198663690790535176) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309863) (lf 8191075027137100775446) (lf 3309863) (lf 3309863))) (node (node (lf 2214830107) (lf 1053965465221333003) (lf 2214830107) (lf 2214830107)) (node (lf 15369543875) (lf 981894675969933364) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526599) (lf 7453232278088559411208) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408215) (lf 7453250302382673575962) (lf 3408215) (lf 3408215)))) (node (node (node (lf 9463472261) (lf 900803493189844999) (lf 7674728330355460833316) (lf 9463472261)) (node (lf 10846928735012479320070) (lf 8486403077401597247512) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6376005711) (lf 123151745466432) (lf 6376005711) (lf 6376005711)) (node (lf 132507191877809) (lf 6272586616372495335436) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1302663) (lf 126450682658827) (lf 7305766433879904206896) (lf 1302663)) (node (lf 11879702695) (lf 123151745286172) (lf 11879702695) (lf 11879702695)) (node (lf 103367511432038939215151174) (lf 1080989262411497558) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 7305649324896429572116) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279781031942) (lf 136347495432203) (lf 127556502880324) (lf 84023517546408279781031942)) (node (lf 136901614297241) (lf 126450682822700) (lf 136901614297241) (lf 136901614297241)) (node (lf 15101313232) (lf 7010438362724686807048) (lf 15101313232) (lf 15101313232)) (node (lf 3309873) (lf 792716003695263766) (lf 3309873) (lf 3309873))) (node (node (lf 6375596055) (lf 1117019160754192486) (lf 6375596055) (lf 6375596055)) (node (lf 56630687948871) (lf 1080983764853276724) (lf 56630687948871) (lf 56630687948871)) (node (lf 15638257893) (lf 1044931879700398088) (lf 15638257893) (lf 15638257893)) (node (lf 3440993) (lf 999883785980543002) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1237127) (lf 9060122652) (lf 7305703377987562766374) (lf 1237127)) (node (lf 12416589991) (lf 9150566928849641881624) (lf 12416589991) (lf 12416589991)) (node (lf 16040714439) (lf 1117015860944044096) (lf 16040714439) (lf 16040714439)) (node (lf 1859763) (lf 7453232280287582666764) (lf 1859763) (lf 1859763))) (node (node (lf 5436088337) (lf 119856096297012) (lf 891817192172601406) (lf 5436088337)) (node (lf 62125695672337) (lf 125351037157404) (lf 62125695672337) (lf 62125695672337)) (node (lf 1794139) (lf 8486529217773582450784) (lf 1794139) (lf 1794139)) (node (lf 3260687) (lf 8781442893991406600212) (lf 3260687) (lf 3260687))) (node (node (lf 48930482233365) (lf 1080973869248479243) (lf 127556905533514) (lf 48930482233365)) (node (lf 12819292319) (lf 1117012562409111596) (lf 12819292319) (lf 12819292319)) (node (lf 15772475619) (lf 7453178234893030866952) (lf 15772475619) (lf 15772475619)) (node (lf 3440961) (lf 1044942875756363798) (lf 3440961) (lf 3440961))) (node (node (lf 53330676293663) (lf 1053925882802176024) (lf 53330676293663) (lf 53330676293663)) (node (lf 44535120453641) (lf 1117024657037197364) (lf 44535120453641) (lf 44535120453641)) (node (lf 9150666052579048063176) (lf 1044939576281907208) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3539307) (lf 765699903489130528) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 7674737335355692335136) (lf 548883)) (node (lf 1335331) (lf 1008889885857579032) (lf 1335331) (lf 1335331)) (node (lf 936859236700815496) (lf 1035927976699150390) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 7584211047) (lf 127552476348424) (lf 7584211047) (lf 7584211047))) (node (node (lf 352267) (lf 128649974218763) (lf 891803991590617126) (lf 352267)) (node (lf 1044936280432230536) (lf 125351036813340) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 123709085524113) (lf 8855419050058031251528) (lf 123709085524113) (lf 123709085524113)) (node (lf 25233924214) (lf 8191246158425383026700) (lf 25233924214) (lf 25233924214))) (node (node (lf 10403094675) (lf 1026920777309929483) (lf 114361558040656) (lf 10403094675)) (node (lf 1387137825643986964) (lf 1117019159478976540) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 53332690034775) (lf 5903588682303826657288) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 7305604289999667413014) (lf 3440925) (lf 3440925))) (node (node (lf 828750302635278472) (lf 1035947767908483083) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15235342531) (lf 1035927976698888244) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 7231862342004387381256) (lf 61029808136231) (lf 61029808136231)) (node (lf 3195211) (lf 7453205266386399789082) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597603) (lf 9060401163) (lf 7305676355290286866468) (lf 1597603)) (node (lf 29140078338053) (lf 83568655597592) (lf 29140078338053) (lf 29140078338053)) (node (lf 14027415749) (lf 9150611981338590085174) (lf 14027415749) (lf 14027415749)) (node (lf 1080995317913796814) (lf 7674512144379207122956) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 385055) (lf 109960491499564) (lf 127555698245674) (lf 385055)) (node (lf 1433647) (lf 100059853537308) (lf 1433647) (lf 1433647)) (node (lf 14094467220) (lf 1026940568519524438) (lf 14094467220) (lf 14094467220)) (node (lf 3219847) (lf 7305604288900155785236) (lf 3219847) (lf 3219847))) (node (node (lf 10268876933) (lf 123154631229504) (lf 1044943977952362558) (lf 10268876933)) (node (lf 105015642841239) (lf 981884780365135916) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338137) (lf 7231790284410349322248) (lf 6510338137) (lf 6510338137)) (node (lf 3244331) (lf 6493992586751244533782) (lf 3244331) (lf 3244331))) (node (node (lf 2214830093) (lf 1035953267681312868) (lf 2214830093) (lf 2214830093)) (node (lf 15369576645) (lf 1080973869248479284) (lf 15369576645) (lf 15369576645)) (node (lf 135805726941351) (lf 1044926382142177288) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277145) (lf 792718202718519322) (lf 3277145) (lf 3277145)))) (node (node (node (lf 10000375941) (lf 1008889888475185176) (lf 7674737337554715590692) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 981868287690981400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731147) (lf 131948912230464) (lf 7449731147) (lf 7449731147)) (node (lf 1085498367650955440) (lf 693631314334793740) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1695903) (lf 136347495268363) (lf 8781532981377116962864) (lf 1695903)) (node (lf 12819226795) (lf 131948912050204) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348809) (lf 1117024657037197398) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227913) (lf 7231871355800711905300) (lf 3227913) (lf 3227913))) (node (node (lf 711652314142883974) (lf 1008916276754251848) (lf 1044946177512521798) (lf 711652314142883974)) (node (lf 1564827) (lf 1026930672914726956) (lf 1564827) (lf 1564827)) (node (lf 15101198496) (lf 7674521149379438624776) (lf 15101198496) (lf 15101198496)) (node (lf 3473717) (lf 891813891356016662) (lf 3473717) (lf 3473717))) (node (node (lf 12819112095) (lf 1117024658043895920) (lf 12819112095) (lf 12819112095)) (node (lf 98531217821735768226848774) (lf 1053965465221333044) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835915977) (lf 891813890416492552) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391845) (lf 828752502127362080) (lf 3391845) (lf 3391845)))) (node (node (node (lf 40133852209157) (lf 9060220956) (lf 891813892429758502) (lf 40133852209157)) (node (lf 15637880999) (lf 8855446045267516456984) (lf 15637880999) (lf 15637880999)) (node (lf 62128917192777) (lf 1117018059967332416) (lf 62128917192777) (lf 62128917192777)) (node (lf 991351) (lf 765688908372852748) (lf 991351) (lf 991351))) (node (node (lf 11879456909) (lf 126450682724363) (lf 127556101013566) (lf 11879456909)) (node (lf 11216124835161333678096) (lf 1008926169741606940) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107521051) (lf 8634112177562782056544) (lf 6107521051) (lf 6107521051)) (node (lf 3195157) (lf 7305793440084505690132) (lf 3195157) (lf 3195157))) (node (node (lf 10330573011789929414664) (lf 119855827861590) (lf 127558247759960) (lf 10330573011789929414664)) (node (lf 175926223028256) (lf 1035953265466703916) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772442787) (lf 6051252706886319079432) (lf 15772442787) (lf 15772442787)) (node (lf 3178821) (lf 8191246163922941165590) (lf 3178821) (lf 3178821))) (node (node (lf 35736342732817) (lf 819738698689380376) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933166948361) (lf 1008906378532094006) (lf 48933166948361) (lf 48933166948361)) (node (lf 1630363545429098538) (lf 8191237149027105013768) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3375473) (lf 792721501253402656) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 936836689329520672) (lf 1138821)) (node (lf 2886000675) (lf 1080947480969248792) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249731208) (lf 8412697182392592056374) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 61030076833871) (lf 5534689831825006821388) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1400971) (lf 136347495137291) (lf 909818390100131878) (lf 1400971)) (node (lf 10994736874783047434250) (lf 136347495268380) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107619411) (lf 8634085142770878251080) (lf 6107619411) (lf 6107619411)) (node (lf 16712122600) (lf 127552744783884) (lf 16712122600) (lf 16712122600))) (node (node (lf 12013723795) (lf 1053942375476805639) (lf 122058139484248) (lf 12013723795)) (node (lf 34638307581975) (lf 4295393324) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087631) (lf 828739306377019400) (lf 6376087631) (lf 6376087631)) (node (lf 3277089) (lf 8781343815899115896854) (lf 3277089) (lf 3277089))) (node (node (lf 85232590831888008332066826) (lf 1117012563415990362) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 5771886644) (lf 1613893) (lf 1613893)) (node (lf 13208400242012120989734) (lf 738665111585325064) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3342667) (lf 6272640667264605274138) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 83572212072472) (lf 792723700276658212) (lf 2483101701)) (node (lf 10773348927598900822020) (lf 1035911484024553496) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13960298692) (lf 109956934729792) (lf 13960298692) (lf 13960298692)) (node (lf 1080995317645164718) (lf 8781316788803793485836) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187979) (lf 119856096297004) (lf 891806190613872682) (lf 1187979)) (node (lf 7449485359) (lf 1008906378532012060) (lf 7449485359) (lf 7449485359)) (node (lf 48934106587207) (lf 1117012562409111638) (lf 48934106587207) (lf 48934106587207)) (node (lf 3293443) (lf 7305631310497920057364) (lf 3293443) (lf 3293443))) (node (node (lf 30238650343447) (lf 126450682822663) (lf 127556100227134) (lf 30238650343447)) (node (lf 7010591510958326464662) (lf 1053942375476805676) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690018337) (lf 8191020976244990836744) (lf 53332690018337) (lf 53332690018337)) (node (lf 3391789) (lf 828753600967917590) (lf 3391789) (lf 3391789))) (node (node (lf 2214846491) (lf 1080989263955099748) (lf 2214846491) (lf 2214846491)) (node (lf 15369543813) (lf 125351037157428) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266394278) (lf 7674611221371986198536) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3440987) (lf 101165405241370) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221666949) (lf 1035911486239457304) (lf 8781541981979301953572) (lf 13221666949)) (node (lf 12282355879) (lf 1053925882802651160) (lf 12282355879) (lf 12282355879)) (node (lf 14027448523) (lf 1035947767908483136) (lf 14027448523) (lf 14027448523)) (node (lf 974899) (lf 7453205258689818394636) (lf 974899) (lf 974899))) (node (node (lf 1140957193) (lf 4295393291) (lf 1044943977012838448) (lf 1140957193)) (node (lf 16040583343) (lf 1008916274136809500) (lf 16040583343) (lf 16040583343)) (node (lf 48934106505241) (lf 8855446081551400173658) (lf 48934106505241) (lf 48934106505241)) (node (lf 3178765) (lf 8781397857995132813332) (lf 3178765) (lf 3178765))) (node (node (lf 1253401) (lf 1026930672914726923) (lf 1044949476047454278) (lf 1253401)) (node (lf 104465551409306) (lf 123151745466412) (lf 104465551409306) (lf 104465551409306)) (node (lf 6778806339) (lf 8781325793804024987656) (lf 6778806339) (lf 6778806339)) (node (lf 3408183) (lf 127555698081814) (lf 3408183) (lf 3408183))) (node (node (lf 14966579355) (lf 819738698689249304) (lf 14966579355) (lf 14966579355)) (node (lf 1035937878814244998) (lf 1053967664244621364) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175145189) (lf 999900281473581064) (lf 16175145189) (lf 16175145189)) (node (lf 3359079) (lf 8191093047033168429088) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9740205138888510980100) (lf 109955994845195) (lf 999900283486847014) (lf 9740205138888510980100)) (node (lf 15637815461) (lf 8855464059666025971736) (lf 15637815461) (lf 15637815461)) (node (lf 12396716473473078771728) (lf 1117021358502264896) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 974951) (lf 792710506137124876) (lf 974951) (lf 974951))) (node (node (lf 14026940553) (lf 131948911951883) (lf 999906881764573252) (lf 14026940553)) (node (lf 1466419) (lf 1080983764853276700) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 8634112179761805312100) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211543) (lf 7674737328758622568468) (lf 3211543) (lf 3211543))) (node (node (lf 84122774184073) (lf 125353654517846) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033730115) (lf 1053968763756265516) (lf 5033730115) (lf 5033730115)) (node (lf 195719848542276) (lf 7010483398720960593928) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342661) (lf 936831191771381782) (lf 3342661) (lf 3342661))) (node (node (lf 53330676293649) (lf 981868287690637336) (lf 53330676293649) (lf 53330676293649)) (node (lf 12101460473106039078920) (lf 1080963973643763766) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 131407411962027) (lf 7674737322161552801800) (lf 131407411962027) (lf 131407411962027)) (node (lf 3482023) (lf 882806692772347936) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3539315) (lf 127555698163744) (lf 286725)) (node (lf 123705863905425) (lf 1080947480969183256) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912455614601) (lf 8486403093894271664182) (lf 114912455614601) (lf 114912455614601)) (node (lf 130857655943338) (lf 909801897425715208) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 110511187435657) (lf 123154362794012) (lf 1044939578295173158) (lf 110511187435657)) (node (lf 15637881009) (lf 3490021404) (lf 15637881009) (lf 15637881009)) (node (lf 15101206729) (lf 1053952271081717832) (lf 15101206729) (lf 15101206729)) (node (lf 7986667575) (lf 1071957875780075532) (lf 7986667575) (lf 7986667575))) (node (node (lf 1204243) (lf 900819990092513334) (lf 108863999901766) (lf 1204243)) (node (lf 12282388643) (lf 1080987063388209180) (lf 12282388643) (lf 12282388643)) (node (lf 120410617757850) (lf 9150666049822886068324) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408153) (lf 8781559987581718446100) (lf 3408153) (lf 3408153))) (node (node (lf 88520954912905) (lf 136348502523990) (lf 88520954912905) (lf 88520954912905)) (node (lf 5570650179) (lf 1117024657037197356) (lf 5570650179) (lf 5570650179)) (node (lf 128108474179749) (lf 720650713075810312) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293511) (lf 1071939182068957206) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335431) (lf 3473791) (lf 1071944679627096096) (lf 1335431)) (node (lf 15235063971) (lf 8043600154838469885976) (lf 15235063971) (lf 15235063971)) (node (lf 14698537163) (lf 8412724203990356328502) (lf 14698537163) (lf 14698537163)) (node (lf 110620845065368920025317422) (lf 6272559594774731063308) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9887652990688889487364) (lf 100064618266668) (lf 1071947978161979430) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 119852807651356) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728707) (lf 9150611991234194735176) (lf 1728707) (lf 1728707)) (node (lf 7449862207) (lf 7305586274501646270484) (lf 7449862207) (lf 7449862207))) (node (node (lf 1220629) (lf 109955995140107) (lf 130857454469230) (lf 1220629)) (node (lf 101717107957911) (lf 125351036878892) (lf 101717107957911) (lf 101717107957911)) (node (lf 123160269373646) (lf 5534689829625983565832) (lf 123160269373646) (lf 123160269373646)) (node (lf 3211559) (lf 7010483406417541988374) (lf 3211559) (lf 3211559))) (node (node (lf 981871590588432522) (lf 1026943869671735392) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 11953940559313576148996) (lf 128649974513716) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407277777063) (lf 828753600028393480) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342673) (lf 8191102050933888303130) (lf 3342673) (lf 3342673)))) (node (node (node (lf 2483200005) (lf 819738698689216523) (lf 1071957877390688292) (lf 2483200005)) (node (lf 30239724199971) (lf 8043681219631762702360) (lf 30239724199971) (lf 30239724199971)) (node (lf 1695823) (lf 1080973869248479296) (lf 1695823) (lf 1695823)) (node (lf 202317723713584) (lf 7305586270103599759372) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1302667) (lf 125351036813319) (lf 999900284157935664) (lf 1302667)) (node (lf 7449468967) (lf 109955995140124) (lf 7449468967) (lf 7449468967)) (node (lf 52232641470487) (lf 1117015860944044118) (lf 52232641470487) (lf 52232641470487)) (node (lf 3449251) (lf 6272631656766815633428) (lf 3449251) (lf 3449251))) (node (node (lf 84023517438318590189256710) (lf 131950455947328) (lf 936856480538820676) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 119852807749676) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332287299617) (lf 6124994647185017716744) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211569) (lf 6494019608349008805910) (lf 3211569) (lf 3211569))) (node (node (lf 4228112411) (lf 1080990363466727526) (lf 4228112411) (lf 4228112411)) (node (lf 56630151028807) (lf 1008926169741606964) (lf 56630151028807) (lf 56630151028807)) (node (lf 132506789404901) (lf 7453277314084833198088) (lf 132506789404901) (lf 132506789404901)) (node (lf 3277151) (lf 1044943975536443418) (lf 3277151) (lf 3277151)))) (node (node (node (lf 319495) (lf 2953019399) (lf 828755801064947750) (lf 319495)) (node (lf 11879637157) (lf 8486484142194890063896) (lf 11879637157) (lf 11879637157)) (node (lf 14966972619) (lf 1035951066443415616) (lf 14966972619) (lf 14966972619)) (node (lf 2023635) (lf 738667310608580620) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 5771788299) (lf 1071953475720118320) (lf 3288473609)) (node (lf 62126769446959) (lf 1117002666804314140) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526426767385) (lf 9150612001129799385178) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 7305703368091958116372) (lf 3162383) (lf 3162383))) (node (node (lf 48930482233367) (lf 1053952273028038728) (lf 8781650087062056714310) (lf 48930482233367)) (node (lf 4362592287) (lf 1026940568519524396) (lf 4362592287) (lf 4362592287)) (node (lf 15772459235) (lf 6493947543058389352456) (lf 15772459235) (lf 15772459235)) (node (lf 3350935) (lf 1044939577221431318) (lf 3350935) (lf 3350935))) (node (node (lf 18144022470681) (lf 1008889885857382424) (lf 18144022470681) (lf 18144022470681)) (node (lf 48933166964805) (lf 1117019159478976564) (lf 48933166964805) (lf 48933166964805)) (node (lf 16712081641) (lf 7453340364479616499720) (lf 16712081641) (lf 16712081641)) (node (lf 3391851) (lf 8191102054232423186464) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 7305793446681575456800) (lf 286731)) (node (lf 123156108132496) (lf 900803493190074392) (lf 123156108132496) (lf 123156108132496)) (node (lf 128106595131529) (lf 981884780365398070) (lf 128106595131529) (lf 128106595131529)) (node (lf 7584211051) (lf 8191291192222633558024) (lf 7584211051) (lf 7584211051))) (node (node (lf 1138699) (lf 125353654517788) (lf 8781532975879558823974) (lf 1138699)) (node (lf 1044936280432230564) (lf 5771722780) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15101206673) (lf 8412697192288196706376) (lf 15101206673) (lf 15101206673)) (node (lf 136356019617974) (lf 7453376395475658784780) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1812127763) (lf 1008906381149601846) (lf 936859785516154954) (lf 1812127763)) (node (lf 29140480991253) (lf 1080989262411497500) (lf 29140480991253) (lf 29140480991253)) (node (lf 794653) (lf 5460866824533992112136) (lf 794653) (lf 794653)) (node (lf 3244315) (lf 6125012669280108625942) (lf 3244315) (lf 3244315))) (node (node (lf 720660063086346376) (lf 1026940568519524359) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 15235326147) (lf 981884780365135924) (lf 15235326147) (lf 15235326147)) (node (lf 127558718357668) (lf 6125057697579801018376) (lf 127558718357668) (lf 127558718357668)) (node (lf 3457353) (lf 6272613645666841002010) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1597579) (lf 9059926027) (lf 747687704002871332) (lf 1597579)) (node (lf 8338730055520019054755) (lf 8633895965198249279512) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15772377291) (lf 8486529194683838267446) (lf 15772377291) (lf 15772377291)) (node (lf 132507192058031) (lf 7231790286609372577804) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647185) (lf 109955994976263) (lf 792726998811541546) (lf 647185)) (node (lf 1351106279510458380) (lf 128649974415388) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14161584277) (lf 9150639012831959007304) (lf 14161584277) (lf 14161584277)) (node (lf 3162371) (lf 1044917586854330388) (lf 3162371) (lf 3162371))) (node (node (lf 29138736029701) (lf 119855827861568) (lf 7674737351848366751806) (lf 29138736029701)) (node (lf 101717107859607) (lf 100059853537324) (lf 101717107859607) (lf 101717107859607)) (node (lf 123160269275294) (lf 6124985639985762959368) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326247) (lf 1044923084546768918) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 1080987064931844192) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543875) (lf 1008916274136809524) (lf 15369543875) (lf 15369543875)) (node (lf 131407143526567) (lf 7674593206973476683784) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424599) (lf 828759098794573850) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000343173) (lf 900803497418096664) (lf 8191237164420267802660) (lf 10000343173)) (node (lf 10847144907794593103878) (lf 8633977029991542095896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7449747535) (lf 125351037157440) (lf 7449747535) (lf 7449747535)) (node (lf 132506789224625) (lf 828747003226963980) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1433735) (lf 128649974349835) (lf 7305793455477668479024) (lf 1433735)) (node (lf 12819243183) (lf 125351036977180) (lf 12819243183) (lf 12819243183)) (node (lf 103367511432038939215151126) (lf 1117018059967332438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 6272640663966070390804) (lf 3383707) (lf 3383707))) (node (node (lf 100615582834835) (lf 109960223178824) (lf 1071984267817238596) (lf 100615582834835)) (node (lf 16711622809) (lf 109956934729772) (lf 16711622809) (lf 16711622809)) (node (lf 123709957996704) (lf 7231799291609604079624) (lf 123709957996704) (lf 123709957996704)) (node (lf 3375413) (lf 8191147084731138834454) (lf 3375413) (lf 3375413))) (node (node (lf 6375858207) (lf 1080992560946429963) (lf 6375858207) (lf 6375858207)) (node (lf 98530627489893313900199942) (lf 1117012562409111604) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 136905372803303) (lf 8781442887394336833544) (lf 136905372803303) (lf 136905372803303)) (node (lf 3490145) (lf 127553684307994) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1368199) (lf 3489890315) (lf 792724799788285990) (lf 1368199)) (node (lf 11879637129) (lf 8412724187497681911832) (lf 11879637129) (lf 11879637129)) (node (lf 16040845519) (lf 1035953265466703936) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 747674509863337996) (lf 1728691) (lf 1728691))) (node (node (lf 5436219409) (lf 123154362794036) (lf 936853188446388286) (lf 5436219409)) (node (lf 62126769446929) (lf 126450683002908) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376087635) (lf 8634103170363527299168) (lf 6376087635) (lf 6376087635)) (node (lf 3293455) (lf 891813891221798932) (lf 3293455) (lf 3293455))) (node (node (lf 48929945329673) (lf 1080973871060746312) (lf 999913472794493008) (lf 48929945329673)) (node (lf 105015575691422) (lf 1026943867054456876) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007363) (lf 693629115311538184) (lf 15504007363) (lf 15504007363)) (node (lf 3473729) (lf 7453376400973216923670) (lf 3473729) (lf 3473729))) (node (node (lf 18143888220177) (lf 1080947480969052184) (lf 18143888220177) (lf 18143888220177)) (node (lf 48933166964745) (lf 900819985864589366) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925227) (lf 7305793433487435923464) (lf 1925227) (lf 1925227)) (node (lf 3285391) (lf 8191120068630932701216) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 891800693055733792) (lf 548899)) (node (lf 2617548835) (lf 1026904284635496472) (lf 2617548835) (lf 2617548835)) (node (lf 8560226109437932765320) (lf 1053942375477067830) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129856897071) (lf 1071931485487562760) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 614411) (lf 131948911755275) (lf 8191246172719034187814) (lf 614411)) (node (lf 1400875) (lf 126450682658844) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 9150566955237920948296) (lf 132506252353681) (lf 132506252353681)) (node (lf 206716307161176) (lf 1044943974596919308) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 12013707411) (lf 1026920779927552054) (lf 999913478834339920) (lf 12013707411)) (node (lf 169328347742228) (lf 1117021358502264860) (lf 169328347742228) (lf 169328347742228)) (node (lf 6510338139) (lf 6051162634893771505672) (lf 6510338139) (lf 6510338139)) (node (lf 3178785) (lf 7453178242589612261398) (lf 3178785) (lf 3178785))) (node (node (lf 828750302635262088) (lf 1053962166686400523) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 14161633475) (lf 1053942375476805684) (lf 14161633475) (lf 14161633475)) (node (lf 13208400242012121219142) (lf 7305649318299359805448) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3244363) (lf 720660608680460314) (lf 3244363) (lf 3244363)))) (node (node (node (lf 7158066364012550996100) (lf 123154362793995) (lf 7453250307880231714852) (lf 7158066364012550996100)) (node (lf 55528894341157) (lf 981868287690801176) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027415693) (lf 8634112154473037873206) (lf 14027415693) (lf 14027415693)) (node (lf 1080995317913796782) (lf 666609716570521612) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 647199) (lf 9060401196) (lf 7305793452179133595690) (lf 647199)) (node (lf 3288719403) (lf 900819985864507420) (lf 3288719403) (lf 3288719403)) (node (lf 14094467220) (lf 1035947767908483158) (lf 14094467220) (lf 14094467220)) (node (lf 3227907) (lf 693635712381304852) (lf 3227907) (lf 3227907))) (node (node (lf 83572884127876) (lf 125353386082368) (lf 909831584239665214) (lf 83572884127876)) (node (lf 105015642742935) (lf 1008906378532012076) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510338129) (lf 7305577260705321746440) (lf 6510338129) (lf 6510338129)) (node (lf 3260715) (lf 7305649325995941199894) (lf 3260715) (lf 3260715))) (node (node (lf 1946329101) (lf 1035953265466703883) (lf 1946329101) (lf 1946329101)) (node (lf 125907571875973) (lf 1117002666804314164) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143297191) (lf 8781397851398063046664) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342681) (lf 855785094605422618) (lf 3342681) (lf 3342681)))) (node (node (node (lf 11074117765) (lf 1008889885857349643) (lf 891802892078989348) (lf 11074117765)) (node (lf 11745419427) (lf 1008889885857857560) (lf 11745419427) (lf 11745419427)) (node (lf 6375989319) (lf 136347495612480) (lf 6375989319) (lf 6375989319)) (node (lf 132507124760752) (lf 8781343810401557757964) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695919) (lf 100064618266676) (lf 7674737344151785357360) (lf 1695919)) (node (lf 16040452267) (lf 136347495432220) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769431) (lf 8412724223781565628506) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260681) (lf 7305658332095684329492) (lf 3260681) (lf 3260681))) (node (node (lf 819738705199775878) (lf 1008916274136809483) (lf 8781560015069509140550) (lf 819738705199775878)) (node (lf 1466523) (lf 1080973869248479276) (lf 1466523) (lf 1466523)) (node (lf 1859683) (lf 675614716802023432) (lf 1859683) (lf 1859683)) (node (lf 3506485) (lf 936849887629803542) (lf 3506485) (lf 3506485))) (node (node (lf 14966595743) (lf 1117024657037197323) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 1080987063388209204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16712016103) (lf 909828288926007304) (lf 16712016103) (lf 16712016103)) (node (lf 3424613) (lf 7231862355198526914592) (lf 3424613) (lf 3424613)))) (node (node (node (lf 40133852274697) (lf 4295196683) (lf 909828290939273254) (lf 40133852274697)) (node (lf 15637733513) (lf 9150593950447406153752) (lf 15637733513) (lf 15637733513)) (node (lf 62127843385361) (lf 1053968763756265536) (lf 62127843385361) (lf 62127843385361)) (node (lf 8121147495) (lf 1044928581433901068) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940557) (lf 128651921014836) (lf 891820490707484740) (lf 14026940557)) (node (lf 16174686383) (lf 1026940568519524380) (lf 16174686383) (lf 16174686383)) (node (lf 52232909840411) (lf 9150621011627589025888) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 7453367392674450538516) (lf 3227925) (lf 3227925))) (node (node (lf 10330573015638421454856) (lf 123154362794070) (lf 130857453863000) (lf 10330573015638421454856)) (node (lf 175926222913568) (lf 1053967664244621356) (lf 175926222913568) (lf 175926222913568)) (node (lf 8634112179769926238370) (lf 6125039683181291503624) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195205) (lf 1044943975268007958) (lf 3195205) (lf 3195205))) (node (node (lf 53330676293661) (lf 83567179038744) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852041) (lf 1026920777310011446) (lf 48933703852041) (lf 48933703852041)) (node (lf 1630363545428901930) (lf 1044942874816839688) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3408241) (lf 8191147090228696973344) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 8191291205416773091360) (lf 1204357)) (node (lf 3422871587) (lf 1116976278525083672) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 8486484158687564480566) (lf 1663051) (lf 1663051)) (node (lf 61030076833839) (lf 5682263784414951669772) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1663115) (lf 136348770959388) (lf 8781559997477323096102) (lf 1663115)) (node (lf 15772016811) (lf 100059182432284) (lf 15772016811) (lf 15772016811)) (node (lf 5839151171) (lf 9150593976835685220424) (lf 5839151171) (lf 5839151171)) (node (lf 136905708339384) (lf 5903633724897170210836) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 14161207443) (lf 1053942375476805643) (lf 15570763864) (lf 14161207443)) (node (lf 65424633159703) (lf 109955995041836) (lf 65424633159703) (lf 65424633159703)) (node (lf 6376054863) (lf 7231754255613330292744) (lf 6376054863) (lf 6376054863)) (node (lf 3178789) (lf 6051252714582900473878) (lf 3178789) (lf 3178789))) (node (node (lf 10404368998033136959498) (lf 1117012562409111563) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 55530236715075) (lf 119852807749684) (lf 55530236715075) (lf 55530236715075)) (node (lf 131407277777123) (lf 8191093033839028895752) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178833) (lf 828753601236353050) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630585349) (lf 83571943768088) (lf 8781442902787499622436) (lf 4630585349)) (node (lf 15369281699) (lf 1053925882802470936) (lf 15369281699) (lf 15369281699)) (node (lf 114362766885004) (lf 981894675969933376) (lf 114362766885004) (lf 114362766885004)) (node (lf 1076488969238724782) (lf 5903633720499123699724) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187975) (lf 123151745122311) (lf 1044943976610185258) (lf 1187975)) (node (lf 3154468903) (lf 1026920777309929500) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 1026943867054456918) (lf 52232775721031) (lf 52232775721031)) (node (lf 3318163) (lf 7453205263087864905748) (lf 3318163) (lf 3318163))) (node (node (lf 47830836387863) (lf 126452897726528) (lf 1071984267414585406) (lf 47830836387863)) (node (lf 9076653869361651925158) (lf 1080963973643681836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332689952801) (lf 1044916486537379848) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440941) (lf 7305658333195195957270) (lf 3440941) (lf 3440941))) (node (node (lf 2214846487) (lf 1080989262411497483) (lf 2214846487) (lf 2214846487)) (node (lf 1630279) (lf 126450683002932) (lf 1630279) (lf 1630279)) (node (lf 8781695141208057757862) (lf 828759097586614280) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3473755) (lf 8191210137324945391642) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221798021) (lf 1035911484024225803) (lf 936838888352776228) (lf 13221798021)) (node (lf 15503646887) (lf 1080947480969527320) (lf 15503646887) (lf 15503646887)) (node (lf 14027448519) (lf 1053962166686400576) (lf 14027448519) (lf 14027448519)) (node (lf 811059) (lf 720652912099065868) (lf 811059) (lf 811059))) (node (node (lf 2214731789) (lf 109955995041799) (lf 909823887658270768) (lf 2214731789)) (node (lf 8781505959783715651750) (lf 1026930672914726940) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882073) (lf 9150593986731289870426) (lf 66526426882073) (lf 66526426882073)) (node (lf 3195149) (lf 6494019607249497178132) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768341) (lf 1026930675532202056) (lf 999907975236354118) (lf 18143619768341)) (node (lf 1564735) (lf 125351037157420) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 5903651732698609958920) (lf 6778806307) (lf 6778806307)) (node (lf 3424567) (lf 1071957876451164182) (lf 3424567) (lf 3424567))) (node (node (lf 12819095703) (lf 83567178907672) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177416278150) (lf 1080989262411497524) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136904835899593) (lf 127555697967112) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408231) (lf 1044925284241145888) (lf 3408231) (lf 3408231)))) (node (node (node (lf 9740205143287027277830) (lf 9060401180) (lf 127555698212902) (lf 9740205143287027277830)) (node (lf 12416491657) (lf 9150611964845915668504) (lf 12416491657) (lf 12416491657)) (node (lf 101553901350691461298454544) (lf 981894675970048072) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 974935) (lf 936849886958714892) (lf 974935) (lf 974935))) (node (node (lf 11879587985) (lf 131950724382772) (lf 127556503666756) (lf 11879587985)) (node (lf 3691421747) (lf 1117012562409111580) (lf 3691421747) (lf 3691421747)) (node (lf 122610245001371) (lf 8855473108646722584676) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227927) (lf 891794095985967124) (lf 3227927) (lf 3227927))) (node (node (lf 101715094462613) (lf 126452897726550) (lf 101715094462613) (lf 101715094462613)) (node (lf 5570601027) (lf 1080990361923141676) (lf 5570601027) (lf 5570601027)) (node (lf 195719848542244) (lf 7231844327605877866504) (lf 195719848542244) (lf 195719848542244)) (node (lf 3162439) (lf 8191291199919214952470) (lf 3162439) (lf 3162439))) (node (node (lf 87045020344130017658339344) (lf 1008889885857513496) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 114912455614661) (lf 900819986804178998) (lf 114912455614661) (lf 114912455614661)) (node (lf 131407411765419) (lf 891787498916200456) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539313) (lf 891813892027105312) (lf 3539313) (lf 3539313)))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 1071957877122252832) (lf 548869)) (node (lf 88521290481808) (lf 1116976278525018136) (lf 88521290481808) (lf 88521290481808)) (node (lf 128106595147913) (lf 8633977046484216512566) (lf 128106595147913) (lf 128106595147913)) (node (lf 129207784521898) (lf 1044946173351772168) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 13490069641) (lf 123151744991243) (lf 7305793449980110340134) (lf 13490069641)) (node (lf 15637815433) (lf 100059182366748) (lf 15637815433) (lf 15637815433)) (node (lf 16174948553) (lf 1080973869248593992) (lf 16174948553) (lf 16174948553)) (node (lf 16712130791) (lf 7305766414088694906892) (lf 16712130791) (lf 16712130791))) (node (node (lf 1543675923) (lf 900819985864507403) (lf 999907981276201030) (lf 1543675923)) (node (lf 12282388627) (lf 1117015860944044060) (lf 12282388627) (lf 12282388627)) (node (lf 999919527894007962) (lf 9150639029324633423974) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490073) (lf 936830092259754004) (lf 3490073) (lf 3490073))) (node (node (lf 101715631349909) (lf 1008926169741606919) (lf 101715631349909) (lf 101715631349909)) (node (lf 13356277955) (lf 100059853537332) (lf 13356277955) (lf 13356277955)) (node (lf 127558718603460) (lf 8191075019440519381000) (lf 127558718603460) (lf 127558718603460)) (node (lf 3342663) (lf 1071984264730230806) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597575) (lf 3506559) (lf 1071984265401319456) (lf 1597575)) (node (lf 11476983971) (lf 8264961083723387158552) (lf 11476983971) (lf 11476983971)) (node (lf 15772278987) (lf 8486511180285328752694) (lf 15772278987) (lf 15772278987)) (node (lf 132507192090855) (lf 6493920523659648335884) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 9731940485) (lf 100059182366731) (lf 1044957170481479718) (lf 9731940485)) (node (lf 24741897609229) (lf 123151745187868) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728659) (lf 8634112164368642523208) (lf 1728659) (lf 1728659)) (node (lf 210014640652382) (lf 7453160227091591118868) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 29138736029715) (lf 9060401216) (lf 7305793463174249873470) (lf 29138736029715)) (node (lf 105015777091751) (lf 126450682724396) (lf 105015777091751) (lf 105015777091751)) (node (lf 1008928926708908190) (lf 5682263782215928414216) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227943) (lf 7305631311597431685142) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 1035951068658057312) (lf 18143888236565) (lf 18143888236565)) (node (lf 125907571876035) (lf 131948912050228) (lf 125907571876035) (lf 125907571876035)) (node (lf 135805324288199) (lf 7231871349203642138632) (lf 135805324288199) (lf 135805324288199)) (node (lf 3277139) (lf 6494019610548032061466) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630683653) (lf 83571943931928) (lf 7305766427282834440228) (lf 4630683653)) (node (lf 56628540137507) (lf 8265042148516679974936) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465227) (lf 1117002666804314176) (lf 5436465227) (lf 5436465227)) (node (lf 202317723467824) (lf 675616915825278988) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1433739) (lf 125351036813323) (lf 127555698294832) (lf 1433739)) (node (lf 7449600047) (lf 5771886620) (lf 7449600047) (lf 7449600047)) (node (lf 47834326425623) (lf 1035953265466703958) (lf 47834326425623) (lf 47834326425623)) (node (lf 3482023) (lf 6493992585651732906004) (lf 3482023) (lf 3482023))) (node (node (lf 84023517546404981246148614) (lf 131948912050187) (lf 1044949475913236548) (lf 84023517546404981246148614)) (node (lf 12416639129) (lf 123151745286188) (lf 12416639129) (lf 12416639129)) (node (lf 12986944728738332016672) (lf 6493929528659879837704) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244337) (lf 828759098526138390) (lf 3244337) (lf 3244337))) (node (node (lf 6375596059) (lf 1117019160485757030) (lf 6375596059) (lf 6375596059)) (node (lf 56630687899719) (lf 1026940568519524404) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835916005) (lf 7674638242969750470664) (lf 136904835916005) (lf 136904835916005)) (node (lf 3318163) (lf 8781541976481743814682) (lf 3318163) (lf 3318163)))) (node (node (node (lf 581639) (lf 2953019403) (lf 1044928583178731558) (lf 581639)) (node (lf 12416508069) (lf 8634058094784834912280) (lf 12416508069) (lf 12416508069)) (node (lf 16040714443) (lf 1053965465221333056) (lf 16040714443) (lf 16040714443)) (node (lf 2023603) (lf 828753600296828940) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 119855827861556) (lf 1071984266475061296) (lf 5435957257)) (node (lf 35737416605713) (lf 119852807929884) (lf 35737416605713) (lf 35737416605713)) (node (lf 12691792317210438467608) (lf 9150621008329054142554) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211535) (lf 7453277320681902964756) (lf 3211535) (lf 3211535))) (node (node (lf 48929945346057) (lf 1080973869248479239) (lf 1071984267951456326) (lf 48929945346057)) (node (lf 11732417495893667069982) (lf 1053962166686400556) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789635) (lf 828747002958528520) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 7305793441184017317910) (lf 3375425) (lf 3375425))) (node (node (lf 35736342749213) (lf 1026904284635299864) (lf 35736342749213) (lf 35736342749213)) (node (lf 40136939708425) (lf 1080992560946430004) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175145161) (lf 855758701897170952) (lf 16175145161) (lf 16175145161)) (node (lf 3441003) (lf 1044926383752790048) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 882793493800976416) (lf 548875)) (node (lf 1008894837821472912) (lf 83568655499288) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107132035209) (lf 1008906378532274230) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856929871) (lf 1044949471886704648) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 106507) (lf 126452897726492) (lf 7453376409769309945894) (lf 106507)) (node (lf 1044931881714614408) (lf 119852807585820) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 16174948497) (lf 8486484168583169130568) (lf 16174948497) (lf 16174948497)) (node (lf 2039929) (lf 7674737324360576057356) (lf 2039929) (lf 2039929))) (node (node (lf 5570224147) (lf 1008906378532012043) (lf 111063023157322) (lf 5570224147)) (node (lf 169328347856932) (lf 1117018059967332380) (lf 169328347856932) (lf 169328347856932)) (node (lf 191321466421276) (lf 5534653800828964536328) (lf 191321466421276) (lf 191321466421276)) (node (lf 3277083) (lf 6272586621870053474326) (lf 3277083) (lf 3277083))) (node (node (lf 828750302635278484) (lf 1026940568519524363) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 13624729795) (lf 1008906378532012084) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 6272631650169745866760) (lf 1892455) (lf 1892455)) (node (lf 3490121) (lf 828750302701420570) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1335443) (lf 9060057099) (lf 1044926384021225508) (lf 1335443)) (node (lf 1351717) (lf 8855256894083166552088) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 8634103147273783115830) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411994831) (lf 7305577262904345001996) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 253963) (lf 109960223064108) (lf 936849888971980842) (lf 253963)) (node (lf 1351104630041640972) (lf 131948911951900) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 1720516) (lf 9150666034429723279432) (lf 1720516) (lf 1720516)) (node (lf 3187075) (lf 8781325800401094754324) (lf 3187075) (lf 3187075))) (node (node (lf 10182728842672787832836) (lf 119852807749643) (lf 891817185730150462) (lf 10182728842672787832836)) (node (lf 135802102669479) (lf 900819985864507436) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610177917086) (lf 6493920521460625080328) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162411) (lf 8781370837496880168982) (lf 3162411) (lf 3162411))) (node (node (lf 18143888187405) (lf 1080987063388209163) (lf 18143888187405) (lf 18143888187405)) (node (lf 1646789) (lf 1035937872303685684) (lf 1646789) (lf 1646789)) (node (lf 127008828350631) (lf 747672310840082440) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490135) (lf 7305703371390492999706) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074084997) (lf 900803493189845003) (lf 8781532974780047196196) (lf 11074084997)) (node (lf 10847144912192639614982) (lf 8855337958876459368472) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5302214727) (lf 126450683002944) (lf 5302214727) (lf 5302214727)) (node (lf 132507124957392) (lf 7305604284502109274124) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1695879) (lf 131948911886347) (lf 7674728336952530599984) (lf 1695879)) (node (lf 16040468655) (lf 126450682822684) (lf 16040468655) (lf 16040468655)) (node (lf 103367511405016791359471638) (lf 1080990361923141718) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 6494001592850987663380) (lf 3178761) (lf 3178761))) (node (node (lf 100615985504407) (lf 981894678989979720) (lf 909835982286176326) (lf 100615985504407)) (node (lf 136351858475160) (lf 981894675969933356) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101313184) (lf 7305586267904576503816) (lf 15101313184) (lf 15101313184)) (node (lf 3391797) (lf 1044931880639922198) (lf 3391797) (lf 3391797))) (node (node (lf 10805829787) (lf 1117021359509012586) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 1026943867054456884) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404873) (lf 855785093397463048) (lf 132506789404873) (lf 132506789404873)) (node (lf 3514795) (lf 1071941381092212762) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 100064618266652) (lf 855785095410728998) (lf 1630343)) (node (lf 15637815463) (lf 8486511163792654336024) (lf 15637815463) (lf 15637815463)) (node (lf 1712209) (lf 1053967664244621376) (lf 1712209) (lf 1712209)) (node (lf 135255098540210) (lf 828755799320117260) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 9731940489) (lf 125353654517812) (lf 104465953390654) (lf 9731940489)) (node (lf 11215908654132681342992) (lf 128649974693916) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376087627) (lf 8855464099248444571744) (lf 6376087627) (lf 6376087627)) (node (lf 3326223) (lf 936849887495585812) (lf 3326223) (lf 3326223))) (node (node (lf 48930482233353) (lf 1117002667811340360) (lf 127557308186704) (lf 48930482233353)) (node (lf 35738356162593) (lf 1053965465221333036) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 1044919785072312328) (lf 15504007331) (lf 15504007331)) (node (lf 3522881) (lf 7674737329858134196246) (lf 3522881) (lf 3522881))) (node (node (lf 35736342732825) (lf 1116976278524887064) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933703852101) (lf 100061330014262) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 7674728314962298044424) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309935) (lf 828759099197227040) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 8191246169420499304480) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1035911484024455192) (lf 2885984291) (lf 2885984291)) (node (lf 1044945627757707400) (lf 1080963973643943990) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7584211023) (lf 1044957168468213768) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155211) (lf 136347495137287) (lf 1044943976341749798) (lf 1155211)) (node (lf 10994466657705893576714) (lf 128649974349852) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8855446076609906933904) (lf 8412724213885960978504) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 25233924184) (lf 909804096448970764) (lf 25233924184) (lf 25233924184))) (node (node (lf 14161191059) (lf 1035927978913873974) (lf 127557308973136) (lf 14161191059)) (node (lf 1499191) (lf 1117024657037197340) (lf 1499191) (lf 1499191)) (node (lf 6510338135) (lf 6272523563778688778248) (lf 6510338135) (lf 6510338135)) (node (lf 3211553) (lf 693636811892932630) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 1080983764853276683) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 1080963973643681844) (lf 15235375299) (lf 15235375299)) (node (lf 13208400242012121219110) (lf 7453223270889304653832) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3260747) (lf 7305649328194964455450) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 136348502523915) (lf 765702102512386084) (lf 872488965)) (node (lf 55528894275589) (lf 1008889885857677336) (lf 55528894275589) (lf 55528894275589)) (node (lf 13624713357) (lf 8855473083357955145782) (lf 13624713357) (lf 13624713357)) (node (lf 8855513644349823500462) (lf 8191020978444014092300) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 647215) (lf 119852807585799) (lf 7674728333653995716650) (lf 647215)) (node (lf 3288719399) (lf 100061329932316) (lf 3288719399) (lf 3288719399)) (node (lf 1605780) (lf 1053962166686400598) (lf 1605780) (lf 1605780)) (node (lf 3252619) (lf 6125039689778361270292) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 125351036977163) (lf 936853182003937342) (lf 1237015)) (node (lf 135802505322663) (lf 1026920777309929516) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510338081) (lf 7674512142180183867400) (lf 6510338081) (lf 6510338081)) (node (lf 3309867) (lf 738672808166719510) (lf 3309867) (lf 3309867))) (node (node (lf 10477894764999764770828) (lf 1035953267949748324) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1876165) (lf 119852807929908) (lf 1876165) (lf 1876165)) (node (lf 135805189808295) (lf 6494019600652427411464) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 891813891624452122) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221601413) (lf 1026904286984699928) (lf 8191246171619522560036) (lf 13221601413)) (node (lf 12282290339) (lf 1026904284635775000) (lf 12282290339) (lf 12282290339)) (node (lf 7449731143) (lf 1008926169741606976) (lf 7449731143) (lf 7449731143)) (node (lf 132506722107568) (lf 828750301761896460) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 7600842271574581133446) (lf 100059182432267) (lf 891809489148756016) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 109956934729756) (lf 12819226791) (lf 12819226791)) (node (lf 53332287348761) (lf 8486511200076538052698) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293449) (lf 7453232284685629177876) (lf 3293449) (lf 3293449))) (node (node (lf 819742003801809030) (lf 1026930672914726919) (lf 936857580050448454) (lf 819742003801809030)) (node (lf 1400987) (lf 1117002666804314156) (lf 1400987) (lf 1400987)) (node (lf 6913040483) (lf 8191029983444245594120) (lf 6913040483) (lf 6913040483)) (node (lf 3522869) (lf 101165136805910) (lf 3522869) (lf 3522869))) (node (node (lf 10671579287) (lf 83565836730392) (lf 10671579287) (lf 10671579287)) (node (lf 927851487757353094) (lf 1117015860944044084) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15638257865) (lf 936849886690279432) (lf 15638257865) (lf 15638257865)) (node (lf 3457381) (lf 7453223284083444187168) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9739988966106397196292) (lf 9328656412) (lf 936849888703545382) (lf 9739988966106397196292)) (node (lf 12416589989) (lf 8486529178191163850776) (lf 12416589989) (lf 12416589989)) (node (lf 12396644407632502259728) (lf 1080990361923141696) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147479) (lf 828759097855049740) (lf 8121147479) (lf 8121147479))) (node (node (lf 10805715081) (lf 128652189450292) (lf 936856486981271620) (lf 10805715081)) (node (lf 16174686353) (lf 1035947767908483100) (lf 16174686353) (lf 16174686353)) (node (lf 12765570287405265141786) (lf 8855491120846208843872) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3277077) (lf 8781532965983954173972) (lf 3277077) (lf 3277077))) (node (node (lf 10330573015638421438472) (lf 125353386082390) (lf 1071984269562069086) (lf 10330573015638421438472)) (node (lf 1597507) (lf 1080989262411497516) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 6493974564656153624584) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 8781541974282720559126) (lf 3227973) (lf 3227973))) (node (node (lf 35736342700049) (lf 900803493190008856) (lf 35736342700049) (lf 35736342700049)) (node (lf 12101460473106039095364) (lf 1035927976698970166) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1630361895557480490) (lf 8781532959386884407304) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3441009) (lf 1044931881311010848) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1044949473497317408) (lf 1335429)) (node (lf 6644097059) (lf 819738699360550936) (lf 6644097059) (lf 6644097059)) (node (lf 12175256455500754599946) (lf 8634058111277509328950) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960527) (lf 5903624713299868942348) (lf 7449960527) (lf 7449960527))) (node (node (lf 1155085) (lf 9060122668) (lf 936839987864404006) (lf 1155085)) (node (lf 15771984035) (lf 4295393308) (lf 15771984035) (lf 15771984035)) (node (lf 6107586627) (lf 8486529204579442917448) (lf 6107586627) (lf 6107586627)) (node (lf 16712122552) (lf 6124994653782087483412) (lf 16712122552) (lf 16712122552))) (node (node (lf 12013756563) (lf 1080963973643681803) (lf 130854232637528) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 5771788332) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105784551419033653416149022) (lf 7305541231908302716936) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195173) (lf 6272613643467817746454) (lf 3195173) (lf 3195173))) (node (node (lf 10671579283) (lf 1117012563684425818) (lf 10671579283) (lf 10671579283)) (node (lf 55530236715013) (lf 123151745286196) (lf 55530236715013) (lf 55530236715013)) (node (lf 128108608643271) (lf 1044925282630533128) (lf 128108608643271) (lf 128108608643271)) (node (lf 3211601) (lf 7231871359099246788634) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1409392645) (lf 83565836697611) (lf 936849888569327652) (lf 1409392645)) (node (lf 15369281669) (lf 1080947480969347096) (lf 15369281669) (lf 15369281669)) (node (lf 13960298636) (lf 1008916274136809536) (lf 13960298636) (lf 13960298636)) (node (lf 1974385) (lf 6051207673089068548108) (lf 1974385) (lf 1974385))) (node (node (lf 1302673) (lf 123154362794028) (lf 891813893100847152) (lf 1302673)) (node (lf 4228243499) (lf 1035927976698888220) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 1035951066443415638) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326211) (lf 720657310145576980) (lf 3326211) (lf 3326211))) (node (node (lf 47832447000599) (lf 126450682822667) (lf 7674737355146901635140) (lf 47832447000599)) (node (lf 9076653869361651925142) (lf 1116992771199516716) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510288977) (lf 5682272789415183171592) (lf 6510288977) (lf 6510288977)) (node (lf 3457325) (lf 747680007421476886) (lf 3457325) (lf 3457325))) (node (node (lf 4228128799) (lf 1117018060974129252) (lf 4228128799) (lf 4228128799)) (node (lf 47833655337027) (lf 128649974693940) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076843046387410583718) (lf 7010555456314998652936) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490139) (lf 7674737332057157451802) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1105927) (lf 1080947482513244184) (lf 999889283538681892) (lf 1105927)) (node (lf 127005875298467) (lf 1116976278525362200) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966989007) (lf 1080983764853276736) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 8191075021639542636556) (lf 679987) (lf 679987))) (node (node (lf 3288473613) (lf 109960223064116) (lf 936845485422542896) (lf 3288473613)) (node (lf 1450033) (lf 1035937872303685660) (lf 1450033) (lf 1450033)) (node (lf 66526963769417) (lf 8486529214475047567450) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244301) (lf 7231889370199221420052) (lf 3244301) (lf 3244301))) (node (node (lf 13745439023113) (lf 1035937874518523976) (lf 127556637098054) (lf 13745439023113)) (node (lf 35738356211743) (lf 126450683002924) (lf 35738356211743) (lf 35738356211743)) (node (lf 7181492323) (lf 6051225685288554807304) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 7305766419586253045782) (lf 3522871) (lf 3522871))) (node (node (lf 14966579351) (lf 900803493189877784) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 1117018059967332404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16712016101) (lf 1071957875511640072) (lf 16712016101) (lf 16712016101)) (node (lf 3424615) (lf 828753601639006240) (lf 3424615) (lf 3424615)))) (node (node (node (lf 10268778629) (lf 5771591691) (lf 1071957877524906022) (lf 10268778629)) (node (lf 15637880997) (lf 8634112137980363456536) (lf 15637880997) (lf 15637880997)) (node (lf 14027448521) (lf 1008916274136924232) (lf 14027448521) (lf 14027448521)) (node (lf 974903) (lf 101164465717260) (lf 974903) (lf 974903))) (node (node (lf 14027071633) (lf 136348502523956) (lf 1071964475802632260) (lf 14027071633)) (node (lf 3557187619) (lf 1026943867054456860) (lf 3557187619) (lf 3557187619)) (node (lf 122060489244874) (lf 9150621013826612281444) (lf 122060489244874) (lf 122060489244874)) (node (lf 3277079) (lf 8191246162823429537812) (lf 3277079) (lf 3277079))) (node (node (lf 88520954929289) (lf 126450683002891) (lf 88520954929289) (lf 88520954929289)) (node (lf 5033746499) (lf 1117019159478976556) (lf 5033746499) (lf 5033746499)) (node (lf 1603336999258325028) (lf 7305631303900850290696) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211591) (lf 1044949472826228758) (lf 3211591) (lf 3211591))) (node (node (lf 87046200935750735069642768) (lf 1026904284635430936) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128106595147973) (lf 8043681236124437119030) (lf 128106595147973) (lf 128106595147973)) (node (lf 129207851638955) (lf 8191246156226359771144) (lf 129207851638955) (lf 129207851638955)) (node (lf 3359091) (lf 936849888300892192) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p34886 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9605c92c50dc94bbe91f86ce8d83018404a86c125954bb63fe87710ede0dd2385c70b0efd4bae1a3833ca5d301b420185a907b91f762ca88010fb94b9e04b809d087d4a9e9538200a4a3494405c5229857a48a2972c77f0f2720643c952e380c202e437288170d9e01ec002922aa4a714c423b47818172494c0a246e981721b943748817100e1b3c3c08079000e0f3296cc0b90dca1ba440b88070d9e1e0496c83cc8863027421852e18f3a11da96fc06d0596035a96ec3f108ed4b460e2809125a14b6e3208478a5b3001c03d52d78a6211f296ac45f0a5d4b4e18d923aa5a3043418d928aa59f00dc05252cb888e01841bf92caa59b0184965c3eb079d1ade35b80b88ddf1bbc05c52c981721b9440b86cf00f54b1e030816302894ac629e92b0a58b205c3ce8478a5871b4c3d052c18dca02e2915d22b04991df63be88170ee60e8a400c81b10021982952d2a50e554aee03092baa57f1b4c3a352bd81c601f6030807ca57700ec03b52b982c6038c15b923aa56f0dbc17952618a7a11f291dc06124c21f1c395824b0022001491d526180c21b5c3809260a4a3494412847638fda1d8a95ac6fd0e1948f600b80b9247a1ac2959c2cf0c791dde40387768f0f1d943c35271a4e202e2373c6e70171468e05c91a308ed4ac605c847d2347468c37252af859e193a956d2a306e94aae94681fca5531b4c36f429781260a5a953c6fd0e311cde39b92a58f8e1b8293cc09701e649e2951c80d0ed51af635e87a48d771f1c35d52a18ce61a4a3dcc81b0f712036407880c8ddb1bb405c47af8f5e1f3c41351c782ba0c42397c72f238e0bba94fd207061d4a762458654a53719f428b86aaa53303c4925481d903e2074906529788c2035a94ac0ef2499487e05f80c5243d4a4e14c9291817248f4398528f902e1cba393c8070e4d4a3638c86d3900e1b4a93fc06524fd4a2e03180b924a6052a944c38908854a1e04782a901494a161879283a40e1a4a940c73124b60bc28dec04d237949fe01c8076a413482434946dd90321b72911d22305e149f68c887d0a467198491987d0a4f70e6c257527980aa02a2932c09300ca086c93282990e4a49de40c8730a4a34944393527580ca4992939c1bb035202e405192718dca205c36d524d812e012c0544b7d952a2aac11a8b088e4718345be46c18f0e1af605c86c10ddd1abe391872b0d5e1af43678785249949be37480b8a49b493403d526d81720f3c374926b900e1e02934c72b0f8e1e12933c4650a5d499610d824ca4c70dfc26483d4a4c301dc0018142a4bf0284177925d8dba496e40c8744a4b3027492bc45b01ad495692980b8a49f493c05c46fd900e1bf2929c6fd24a3201c374524f8dd646e40a1474b8d7a1d2a926c007079d0eae1d58586a497025c90f5249902e1be2359c0630d65491e031803b01c6058c922c077244302e491086ce8e1f1fb43875237a46e1c8a921c1c30285490640b87228e172064385523f902e1df291ec8190dcd48c638a81fe8d6f48c437646b3821a02e437286e70dd21abc35986b70e2a1c2c37e81ff0336144c0a246ff8dfe1fb4394523b828601dc91cc6f9246f205c367523590321bca919c81f0ffd46ce04e91b2a463092c917c6bd0e5548b641087e590361f92915c72b01721af437652298436092a913c5e10b0d4896177922381721d0c910c8170dc9487e02980a88ff30d2434e46c78d8e1fe290ec6730d9a1aa290dc3b70b0d4866237843aa42f11a429751958ce6465290ac4690a951d7e242864e8d971b2c3af52138ba61a6a366c6cd1039484633a8690a41f04940c6520d8ce61aaa905c69524130c44903c80b0e9f206c3a75205894647fa362c80d0d8a1dac1b846cd8d9a202434a52038d020f1c2655201894612c28ffc3af095d47f609283108d871b0c3a7831123f7049425851f98bca1a728fbc6730d2947d62f486a0a3e7088c01a51f18cfe1aaa8f7c7670eb3207c3ac45e38bc6193a3a8c75106e61b143b551ed903a207c3a651eb85fa0c428f4c0890831200e09f83208e0f200c33046c98d921c1a3dbc81f0f6d479e2e6869aa3cb178c34d51e38d8a1d7419047a9903e1ea28f0c71323bf203c3a851dd805e00c42ba51db84560b5415051d985da07dc1ba51d785a20a828eac3b70875474e216843aa3a31a9c321881d103e1fca8e7c67f06c20c7a8e6c09d08c60e3c21851cb85e2472639191c7902e1d0a8e2c0bf018614aa8e1c46903be149a8e0c0c301a608228dfc3e91c010f5e03783d6a37b01a407b8185011546ee3c191b98fda1bfa2d3c3d90b3f167c2d3866ea36f032406780348447088c112866ea36b01bc23183d6a367119421851b188da035a755cf091d56130477f51af83aa149a8d6c6870d4146ae07b81d102fe0822108c0bd01960832105c211017e082a8d4c54908be125a8d3c0fd05f1469623b877d2347205c3ce452988ba01bc1fe838707b1149629480d30a4946860ea8549233f117c295519d80d203ec205808aa337117420283d6a3331a4c2be919790161f4e40d87d2a32b1a4c35491939012464640f881ca31f19dc26e8694a31b19948c5c34b0d3d462609081a4a30f19e434a5185894a129c01a51838d2a196c187518185d2191a8bfc22705a2098a8bed17d17fa137c607517d89aa1364600517b85d20aaa8bcc3c707ed) (ReplayFast.packedGroup 6 0x48bc937800d04994a2604a84530f213ef604b80f101ad3c6694484309e233c440e193b09e233c6478881cb1f793c660e481c5039a3c629afc0ff26bd4ec60e381c51ec54ebe1e792ef00f54eb60e784faa757075407f92f0a75306bc05053a785720dbc1b353a58ad618029d1d2ef00f14c1e72d90d707e6433272dc3e707da43426c0d3071b02036c72d530781c60374690518982324c1a27dc4fb23114e862b58638a69302849a481fea73f0dbc0df92aaa73b0d1c0ac539b83920c6c0a15399870e4cfa940c2a3042e4a0235bc09100ca0b0c0e286b6a72f0784296530f807601ea2d8c573261d16ae2d585b10cdd4e56275852ea727128c282538f84360af414d87330e4e4e3a9c8c5750cdd4e3e18d9228a4bf497c93a538d890e0be29c5c1d3040d4e261c983910cdd4a4604982bf25214e1e91b824ca70b0c6c08392290dfe050a9c1c45d07b14e061d7808aa6ff144c0ff537d842a4aec91b824aa6f711a41ef537987fe0f629bbc44b0f214dd603581dd01ad4dce2a4820ea63f0af498f53718302081a9b7c1a901454db68f78370a6d715942c35369857a086c049806525214bee03592faa6cf00dc93453658aae15fa9b1c0db006e01da9b0c4eb03394d7e2a4820ca6bb04340cc535b859a0784979535983c246c29abc63b0c724d562b58606a6a7151423b535186f20f329a7c62901ad4d360888158a62b07740359314a697163c1ec53498dba1c5a9a3c46d263946c616d91b0a68b159430353438ad616fa9a0d2c308ed4a3694681fea67f11a41eb473781d206bc01f8736a4d349a403b4737854a1cda99ec45d07ad4cee187874f0ed20dc299cc6ff04a54cde0a291b90d714cd6282852ea66713240a552318f2248c2998c1e125714cbe37b86b8a65b181c2b2857304814cae1c383dea63f086c98f53298b1e0f7a993c22304814c96369807aa6470e1c1ec52c181ca0fd496053218b0a0a4a98fd28f05354c7616d863aa6370de41e7531988ba0f7a98bc4850cad4bfe2438656a5030ad49408298a5eb03c40545251a4a21e7a96ec6d300f94b463698076a59f06ec0d3803925551cde050873705314b3637a812e8e5f024c15182170e5d0e363b7837287170e341c5866ea58f071c3c852c18c82113423c52b985b60db295bc31f24e31d643a6524781be01041549246a4d31b4436e80a2a4cb058c92143438e4e092a19dc33b0cce0d0a931d269079d498618b821b2452497e3929251a4ee0a6a28dc1cd0a351ace0e386b28e5f0ad43975247811e497a375c08f0dd548ae0479270a37f0194915481f80ca49422d3c06f0b4d1b0622786c08d5f019c357481b837a491a40cc0e725b9205e2259260901f0ae495b480785864b42402c45124c51ffe0de92fe8ff701bc97a47f1837a4b1a3f7c1bd25711fb622492cc8fd3023c96747e3857a49923efc3f5237d01ee030807a80ef018403b407980c201e20ccc0910331092e032824a814b023c052429981260a620cdc09103350676048819c87a3019c1e843cf80ce0f3a050c08f0141108604a8420879b019c1e643d580ce0f521e9c06707a5093e032824e84a70194129425180ca09420a5c063029505160318144828f018c0a3414980c605220a1c0630285107e04a841e8147023c051429b81260a6a211c09508451c1e40787068fab203c3ef47ad901e1eb23c5c80f0f151d76407875c8f9f203c3ea473b90361cea388c81b0e211ad640386b48e43201c39046f5900e1bd23c8c81725811ab640b86ac8ee3205c3c8476f8ee21dba3abc7710ead1d063b887408f9b1f3c3e647bf8f9e1efa3c7c7cf0f1d1f863fd87e88fb71fec3f0478d8ff61e323ebc7fb0fad1e9e40f87a68f93207c3f147c7903e1f6a3b2c7650fe11f163b287c88f6b1d943da47a58eca1e923bdc7650ef51f0e3e387ee89431fb425047c18fda1f123d9c7ed0f651c6e3f6871a8d7f206435f46b190321ac23bac8190ee91c7e40c871e8cc3201433047a78ffe1982287c7c10a1d1afe3e1850e89431e9c25040178d7e005a35cc6b9002d1ad635a80168d631ac400b46ad8d5a005a955c0e300c24aaa914c0652451490e086806324854c460dd9310a5d3117497451db8136476a8ebc09b23ad466e037919aa35303fc8d4426380da098a150c09b05410f6603783d882a301ac0a8415780d6055a0acc06b02b1022e034808a8153025c054415580d605520a9c06b02a5462604c9188834b02640d243db80de0f6a1eec06f07b9479e34391e6a36b0e3c8da517f80da45fa98ac2db252d4c4e03581d103020542955d2ab00ed4c460488109034e0662987c571006949fe01c80e524fe1bce36888190de604ba986c2af26171d4c39fc7fb0e7d4c26072927ea60f01ac0e8817f02a14c1608e84b0a6070ae4074836f05dd496e08d835a8e5f1cbc14d4731a4b61cc228dc5190a364a2a1efc06f07bd1e6e3b2879aa603121c21d4709902e1c22395c08f01be0aa402080a08d77005c35d872aa5ff041c0ae8142a5fb02640ed92f2a5f7074406b4123829a048a948d29105354676028919ca5f30b5431e46eb8552037c912424d80ca093205cc6eb017149ce06e9272a5ef019418d9250a5eb040422e80d6a5e70404978c45f01ad49c693880a48df30bd406b46f78fda1bda0fec36f03f91bc637c88170de204ba962c0932515)) (q (ReplayFast.packedGroup 6 0x210c18d836d2261535e1a694d0a98b01bc03580691c22355c2608dfe9b63534406680cb12ea36c4a6b892729b221441a5836d298a2422a6cc0cb017a01a40ad81f9041e361a9d0c5bf27421702a6bc06b12ea534406680cb124e535ca6c885106960db448483611ec5536606580bd00d6056c0fc820f1e55535e49394d112ea032c05e834d041e21440fc8167204136c603580cd019601b403490a11b623d040b388510696249c1b6890906c2420aa68c069299e376ca6794d0a9ab19eca694f7d80d601bc06780bd092e45b47be915907da13044a654d38c264742a68c06b00de446c8838f5907da13044a685e92241533e06794cd819614b2a65cdd902ca3522a64c2530dfe052aa63c0cb017a083aa62c06b00d2355c18d8de8a2ef429c8b1859322ed448e88385932245530e036806b0d120c0c1a054c186c247c4a5fc371297b1dbc41454bb8e9e0c42a5cc2df051d52de4a9884d03f2248aa5ac06f00d601a47a98dd302c63ff2a2ec0cf017a5172a59c6d50f060fac1e6800700f14e9e0df93a6a9630adc9d854af856e46fa357c6af049952b61bc83e5079952ae10a94a9858a0932a53c477264b4c943d054a5809603bc04540278042009c01680332947461425954a1888e107c1d187770f2946de8db83d8a93f11ac1ec549d8c5e15ac2dc549b8186030431e54998576037c9374799884218943e18798a92f13d40ce5495838604340a5549382f2054aa48c2bd04a5523e0e4814a8ecb02542f7821b237e09343f1872d05d61d94312548da78a1a5aa45c41d0be152262458552a90f01ac0a9802901ad521640594838fa615ea98cc4172632106aa40c68906921a7aa3fc5590af551f6a3e87d70afa196432e8693240e0c4aa3ec75310220c4ca3dc65b0d2551e60e9940aa8ef10b422045c98ac61722a3ad1df0f9e4fcc18849198c1a156448c85f0a8e715643e887c90be10ed6305855f0be10e9e1d383b5006951c61b08372a8df027404d9354a8db419483a85ef20fd51ae3e787f6a8d315642be8827904e1f62a33c3b3082d4e1e9c3807aa8cb1ea42665463813a026c33186068b9317242c35461813a0264281545f86fe48f2a2ec649092d516e8c886a8a8b315f4a2bc7d70ea5515617e812b0621514e04e8097091610faa28c5590af9200e3428802a89f027404c93928b3b1674337544d8cf251328f1d1e31045513619086950d9620529fec03727fa01e2a25c1ad1cb9512691c8142a88f08a4115866e8d5b019410a86aca6f30e1c9bc544588a60dfc2c983d4a887164c1e95441821a1e02a1fc09508a21e42a1ec2c3039a49baa1dc67b0d5150e607e81d501ad50de23583dca3070dcc3b4876b0e9e20348c15435809e022a40ec81d101150ce8ba90a30b26457aa18c581285f465c349542d8ab215faa15d3b90be550a632294278d8e2042a12d3c5230d508e2ab855f185d4e8e9d183cca84338d40b38e1aa83f057c0b68f4aa83b03fc0788e329db70adc15d8edaa50317bc940541783a6505aa0dc4f5083d50661fa83f11ed1505e060836ca82b074ca09c2cd06d950461c3843ca6bb070c9ae525d80824972966d2cd0dbd503e95480a0a81b011c097540b81360b4c06b54098c064732a03c0e500ed1bce1f986f300f15016083810d1c39500e33684b0a8031ac436853ff80ee4ff636886dd0fd11e060318780a56b06b40e18199256a05129fdc2a504360a5a9fcc05d00694fc610b82a7052d4f6e2b693d78d1619ba398c2b505de1cc414b4299856a085c1518298a4bb0aa4052925d05e14ece32082f2a4ab075c08c8158a31b11a41ee47bb88c61eea4e4c1bd24aa05224dad1df0ed5264e2ab857c92ff165c4b0c7c70fa1224630686a8855b224428582ad132524fe25786690b0d0ab690282ac9197128c25747bd88da18ea3ddc38f07b10ab646587bb055a26d40478093095e4f6c3de873f27660aba156c2ad139224fc2ef869a927f1eec33284ae8f771eec46549198af623ce3e787e68f771eec1cd8125076e26d4479808f012608d4157873d23be1f3c189865d0afd1eee3dd896090bb1a6c3318588904f1d5c18747bf83c6153a3ddd201132612c424c93db12fe1eec3df867d0a321eb4413893f099a1aac33282ad13921a7c15689c9231a217409f83491231463615689c9231a4f5c48c493f8cfa0ab44e484db10ba463448c893f06c21aaa156d3f1055a258426c897e855b0ab49fbc3af096d4fc69f893f5901647da9f9c65d0af54fc63dc82ad09624f6e04880950932128c9ed899289ef146427b53ef894612d29f6c5d90b0d4fae25183b709694fa62488552a7cf144435353e585fa0d8419053e3876e12da9efc3b1096d4f763e48738938710b428242ad8ce61a4c44893dd1326128c0928091012a023c049880b10121c4439d87e5232206dc46582af055a08bc9ef842d13864eec2fb89b50aaa4f861db858aa7bf4f744c9867309fe1444355836f127d4f762858890a7b713dc28c897ea7b318342fa53d786c224fa9eac42d09fd4f4e044841aa7a31dd43cf53cba7960c429e7c39b0af54f362b4856700694f2e32d8694a79310b49e3c4a309fd4f169518372a7870ba415653c18e820aba9dfc3b7095d4ef611082a0a777025404993b4a77320343f353b788be125406b53b58ab217da9d9c23511e54ec6032878524d6) (ReplayFast.packedGroup 6 0xfac783438387060fb47848ebd819e032c6c0d2010a5d34ee06580230349273e0d48838870701a469d83e1139e0e0c7958d38870701a40358d251b0234a46f98d38843f087c10e87a68703164c162926f24d60f54009838307024a2c18e83191d6f1a44753c7a7101137ce0b284c110a136062a48d379a720fa469b49cf80d234ec0358d2507f6273c6948d3907d2130469b854912e9273e034806b0f17078c0c643fb80d214c43c589cf1a72273c298878b00de01a41fd8dfc939f14c46d8950c87f71e2c6d883fb2a1a01a46ec8d85298e061c6c248998ac616221fdc78b2a0636c44e7839b1132137c34b83fb0f1e204a44ccd811131273e06780cb00d212bc25185271c220f946f9478b8f1652c4a8183e1139e0f9c1f68ea70d2e202c40988150fa61d3c3e6876f0a8e1424286827f1d7a3adca2e864d1d963b3c18a886a9d9f038c0f1806d00d6017c01d8ecf2116429479f94d108660aec0de807721364a243674ecf8e3e3da47c2843308ae164c7bc94ab06fe3b3620f87930e491c7e10a82b70076038c0b187ef00ee0c6436786d10622490438f823b1a4e0932765c06d00d641b486890e51e9640ec2198457058a4374764c09510353ade071806d00d63dec84f905d02c606f401d821500ee4aac36792411d6e0dc4761c2c325a53af607180cf017a01b403584971ef6427c82e81630076085403b86cf24823adc75cc28521bd3ade036909f00d63dec15b87ef1d63093418b91369d4f273c1f6878b2962540c1f08db1019e02f40368ea7092e427c13f905d0076085414290df01ca0adc757886300ee4df41a386cf226e49041264eaf80d63dec06580bd02b6058c104901a9d4f273c3c58db10ba2271c1e38984939f36c4a8689ce9d43143444c49cfa9621e2ca8183e11b62033c05e806f22ae125c4e7827f0bb653d482a4e9f830e531a4e7c06f00da424c8ab864d21ae01ac7b886971016204c3a787cd0a8e1fbc2868319062221aa3c5c78b29621e646d8806f139e137c2708863030e226480c8d8183ea25224e7c06f22bd1e661f680cf299a45ca3c5c78b0f3220de1f68f0a8f971d3c18a47998f1617060378f008b7b170433185bc8f1752c4a8183e11b62033c05e806f0f323bec24b945d1e0654346c0806f1df6193477280e51d3e17444e388370f961e2c1fb839b096a1424251899a906f20dc036806f1daa0b140358ea50a8e206c28484530c36266c77c842d139d3a7e01d806d00de3b54162806b1d4a3bec02f869710261f342a38163037a143495d86cf0da24a2436e8ef9014610d47174d8180de3b2a3ccd4b12a060f841f383ed1e0e1d1606780bd092e193431f945d00da36047698ef71dc6115c3cc8ef5086a38b404782110e8a0aa413f8ec88f3301b47698593058a115c06780bd092e18fc066802506fe1e642f685ef05423b7a6c0c64d0c7e10cc21c8d808e8b01ac02f80e5056e488c17887450dba1fa470f81bd1c35360606580bd00da01ac02f820d1b023adc7678e9f1dae388c07181bd1db602542278037245649cc1528eb106ae3b326c0c06b00be36047578eeb1d863c1471d80e5056e058c0de8095089e00dc9224d8180d601a402f84571d42360475e8ea71dce38c40b181bd011e00dca4c4ea18b260b1422b80cd00d6017c012809506fe1e642f685ef05423a847128edd1d7200dc06d8163037a526603b86d3293152c6a5895030196549c88d935f2225549e037950301960fb4881935f220d549688e952387da4422a58c06b29621384a90cf5702c64002a58d50307c236c406780bd00de01b403580690326218c26f91051eae41e4889900107ce06f424b80e321f21a5c88e86490c9a10cc404911f2186443c8c88457058a164c1bf92d329624a6c1ea551f87ce43da765c27f1d955476a8e8f91035a3962a8ec1af034e393aa8dd2010a4d546632f865b0995540ea8183f5019e032c29694e2aa2f058c754551580de01ac793815f1d75544e33986a6aa2310b430049c986360b0c4e4550f86da44baa81cdb12a06543626f84d31309540ea81806900de37f2a85c4fd0a5554262518526aa0f0854a57550580d2384aa81c3eb07d2033c06580692a0314b470854ff86da379aa7ec37f083d53ee0e19440a9f30334065836ca9ef0a1432a54f591a223fc11a89be9abb1d3c1874d278aae15ea689cd131a5234340d48d269a2753d468981ad1ab953d60d781a71a2153ce11a8580a59b4b3405154f1a9d2374aa77c7d30f5553b61a494c2a75f005400293aea9d717944c054e987d60fc487a54e78d9e48fc1e654e587d6441aa71c06f00d238441f5915ca9c301bc03583eb1ee2058c80a54dfa5761b3c1248790a6770bf499d54dd80de01b403483e907ea36a2a67c827132545c603780691c2a164c6fe5137819601bc0358f7b22ae0c6c2c99137257245c26d8d4cf1b6153661ae8344a9af3cdc6cd81631fb15346036806b00d236bc79f81631fc53cae79594d112ea13844a654d189ae136c4a94f2b90a6213426988508ba7033c05e91e70ba6125a6d8c06d1e5642840358f811b625314a6880cd019602f4a6b820f2042058c1a4884306360db489c4f2b9b625344a6c834d298a01ac0378f7307da032c05e820f1e5652dc03780690bd2536e1d78416a9b336c426094c502ce5344a6b834900de032c0369095019a))) (q (q (ReplayFast.packedGroup 6 0x3bec1f68eff87d6444a77dd1051df30fd48814eeb80d20fdca8283e91c1d3b9e95480a491f3450c1f9915e907b0f9c1f6914a87ef0fb41fb479980d601a46c28e0b1aaa14f4264897487f70b7c0378069050a0fec3ef87991df237ea3ccc3ed1c1d0feea828ef907ef0fac8b7438387061e6441e83f707d60fb41fd88f922de0a1488948f987da033405e806f11f23b9ca92864d05f13b9e06680bd00da01ac13b828520c2408c8518f830076038c0b180770d9e490417c864b22ea164ca55489fa1f20a148a543fb907a0fdc1f683eb07061e641fd8ee722250fee1c18799107a0fdc1f683e700da01ac47c83fb201e3da48458e5b01c6058c0de87ef056e4b4c18b94f922511e2610d91be87f70e0c3cc883d07ee0fb447c806d00d60fec81190a31f06438c0718163037a1fbc15b92d3062e53e489d43fb870620f41fb83ed00d6008c00c83fb1eae3d2c13f8f371152391c154889f02690fee1c18799107a0fdc1f688f907f61e248618ff304fe038c0b181bd20764aec36786d5251e1c6c0ff806d20da22a473d81a91f660d5c85682bd27e11e261c18799107a0fdc1f688f907f601b4072878920f23f8ca68827f037a40b401d80770daa1c6c0ff820106de42041a988a91f4606a473648f98a9237cc88d4789907a0fdc3cc848b11521e241db88f89d170064012824091f320f41fb83e71dd60f1c47c82e911b224f449a85d5046a51f478248f991f226ec417c235062a515c2c04789905e0adc1f684330f1239fc72e8e9704fe113c40d8e648f130adc07283ed00d6017c01b80a50dbe1b4c39380772a42058c13f8fd9042a229409d824a87ef0e0c3cc883d00de0fdc3c483f51dce440a3c4c06f1dce44121fbc06f1d160fdc8af471f857a49d21fbc83d00d601bc7458f710f320e0c77d8549202a058c071910507f60fdc8a0803d00ee01ac0378f710a9240540de816301c601b484980cd01961b5438d8201050a435c3f7836f062e543a1fbc06b00de3a2c7b88799070620f477d8549202a01b4849910508de0e6c13f83f720aa1e243e9874f050a1c7c86b4e8b8f320e0c77d8549019e0334037806b00d23a2c0c994b50916217c42884d910c61a7c343863b10b6184c8854e8b907a0fcc3cc83831df61524037806b1d1640647ba914301c606f477f8f0922663c1c21991529e1301ac0378f75037a058c071806d1d86425a783c06d00de425c06592b906a2459c85e84530bde4da277fc02300320d1c09a4e8b8f320e0c77d8549291220f41f9879907063bec2a4806f1dfe40347458285260d3a2e037806b1ece01b484387ef0636449c037802300320d4409a88a9113e42d41528e8a9dff1e641c1883d1df6152413f84391dfe0e0c0118019026a0d3444f8eeb09b23c164e982e912913c0e072806f00da40ac734803b05524ffa77fc06f00d60a147a48ff11cf240e40b380e3006e4aec36886dd0fd2028c15381a921560d5c7d74efb80de3b8c8834ef980de170414290d507ea435a77bd11b22e60a14870483d8f320e0c41e8ee71b7d3bd640e92a09dcf154c6f9c1870046006409a4dbf80de01a46e98dd907d2375a41ec3830f323b9c037806b00d2152441e8dd31a9237646becd79032637ca68ec2a92445272670083e51be920f63cc83831dce1524037806d00d601a402f89c91b7e20f46fe8d551b5e36146cd8df1037a012470982851b9203a445288a91a45229615b821505522292454c0bd003202a2452d22b014a0f1436f8727049920f61c187991dce27246df883d00d201bc6ca806900de38041428dc3017a008c00c81350152347c154889e907b1524035806907ca35346be8d931bea05941428dc1017a01a400c883d055202a468e483d80d220f41a394f9115222941b08de09de70d2c09a4dbf84fe006401284af0cd2161c12049c9803200944e483b7048127261c187991dce10cc21c848b0a9236fc06680bd0046006409a82f902b627226dfcdbf00da01a4a5c4dbf870609fc21c84330f32122c773854900de01ac034802300320a1409a815b1392227c7758ef3055236546a184c11b35227e44f834d068e23444528da38cf24a0c8f549c980de01b4035806900be370c6d18dc91aee351c6e28d19037a130404a844f01ba27246df835306a235946db82bd28813bce037806b00d2348c68f84c11a1d3bae4c0892705d222d2773c0691bb63b8e06580bd0a9e061c1034ed79ffe0fac7fe47999dc60fec1f080cf01963b5c1f58ee7134e1e6429685d11ef93b9e1e389749daf033c06580691dae5402771cee3019e032c0378ed722ba54242574ee387f620d41c180cb00de01ac0348ee308de3b6c76b915f1bfa44147b8827f01ce3b4c14290d7056e3a7c80a94e1037a1fbc40d92d3062e113489792b922c108260c382089dc70fec6d889b107363b5c1fb87890f1a1d3c408869111da196c1884ed787f636c476b89b09dbf202c3a791ea9db701bc036909329ba4242769d05507ea414a2e0d15b07ea457a1c1c38300de01a469a85c1139f3bec1fa8efc8b8301a403783831a6a3bfc0358ea50b82152477e818d02ce0fcc77992011a7610e40378eb31d76273c71745c187f60e0c2e0846f07c2033c05e8db11362125c2e889a71da63b5e26c89749da736c44d886750d222044404878d0f520fdc1cd84b50932480c4ba4ecf87da) (ReplayFast.packedGroup 6 0x3a1e104806f00d61c24793810700da3f840928d1f2a2a4c2415b86cf251e49249cd90091d0e22a472c951d06b24fec7f44e8780de01ac7938107024a5454036927f1fc139c60f382ee9cd301bc15b82c3057a432c1ac90aa910b4c2415b92208e1339c42a98e711a3e08240b480e3007201bc7648e691d0e027c0d78885139e3a947df80770d9e1c249ae4e879a3e08240b480e3007201dc36a871b115239c47648e691a3e08240b480e300de2214a8e8e8f037a3a940ff4e699a3e08240b480e300de01b44548885037a3abc7348e95050a39e41a982b725a63a1a764ce711a3e08240b4812500de01ac034910303163a944294eaf841206bc4548885037a347c0b480e3007201bc03689cf1d4a42441ab8353217244b415e92d2939f06f407189ce910b0824037806b1ede391475281af110939c6037806b1ce206f40dd81bf1e260d4c7af4e7187c2033c05e8e71092e347c10488a91d5e193431f816901c600e403780770d9e1b4436b87090dba1d2c7458e79101e3a1c1a98ec89d5f22a468f8eaf04113b269888e4e9d5f05a4071803900de01dc36886dd1d163a52738cd1f041205a407180391ce24b4438c4e718a62347c104816901c601bc036806b03fe06bc7578e692a3a39141a983571d0e4e147384ebd897e2142757c4391be7049425b4d1f80de01a41048df31a3e37f2752c53d2a053a2e0d78e8a9d3f024c10d86b09d1703740514d1f80d201bc0358d4f02c204949008e8b1152347a745c06900de01ac6a781071a764ad46b44df3841201a4037806b1a9e37f425f8dff024a3af26bec665096134ce33484b49a5f134c26c8db1136134b6a1386429a570c6c3f749cf82c64a3403b48a58d9e01da3ccc51f0f8a1c0a3a2c317103d1ace35e847a8ba7085412543fb8c2616521c1c61306c250ea1c0c31d1ba60fcc87a431d87da0f946e843198cee1a52104c3830a220fec18c8dbf139e0c741c085d30a96032c05e82090f31174e1c0851107c201a41f484bd0a963cac4ba81871e0d0e0603780690a2201ac6fd8dfd1a9e14e425f854b12e90c766df851100de01ac18e838107ea3dbc0b384bf10a20d340c389850a9a137c4ba438180de170476d851100d6455c86b8f7108960adc13f8ed30a963a7c80a853d106a206a18ec51100da01ac1f683eb213e3dec86f8dbd0a963aba18cc3fb0706144403583810ba61acc18c83ed063a3b8c754431d87060c641fd83810ba61acc1f6831d019602f46968ee91b7a056c0b182071d7d0c76288806d1dc63b6218cc38307f60e042e986b30a2201bc03683191dc63b5218cc38307f60e042e986b30a2201bc03583191dc63a9218cc38307f60e042e986b30a2201bc18c8ee31dc90c661c183fb0702174c359851100de0c640b3874486330adc1c080e50706072c1fd85d30d66144491d831d0632229425f8851069a261490488e2914b01bc3a2cee31df91ace1f0806f00da01ac6958d3328ba1d1477e90d71ee2424c8b080e5056e072c22c8df3202a058c969912f06a20d4c45490bb1f823a4404981a90d651d161f08d3328ba34ac011801907ce1d146f98d7d1d1634bc4524e8b88aa01b40358f3f214a3f8c264827f057620cc40d902c914b03941f3806b00be36f47948f69038209fc21c8f371c8e00ec4524dbd88aa017c0e584c9106634d26bec3e71fe609fc7654d3581ca0adc3c887810d9e000c03b4d339a5601b4035805f0046006469a883d1e16438c8518f83086610e407282b7039645ac6998e9a9a6b34ac037806d00d6017c01180191dfa435c7b8909311f203940e582b7086610e48a78e911a6750fc01b86cf00ee34be0ad81349a570f8403783ed1e5634ac4ba8d370a763c040c390189a57134c26c834d1361174e1c0806f2a4a0fec03680691a5644141f385d321f134ae037952500da01a41f983ed21ea174e14585851d150e061fd838300de01b40358069070236f46e98da51a92376422a84bd07ca0adc0e58ddd1ba234dc24589810872346c6be80cb017a081c419805f02b6249c17482ed2456000c3c043819a560fec1c183e11a5e0e0479581870ba612f469b8f668ba701bc035806920190e061f0806f00d601a46e48dfd1aaa11540e584c91c2620cc034806d1b5e01ac6aa806f1bfa017ca2e8df31c2a45c46c2897d01d2174c1c089849a5f34ac1c18d2d8a223b8a695c3fb070601bc036806b00d2017c6978d351a6234946968d3908aa072c26482b707ca34f469989271a6e122c4c0843905da0ba4686922b04fe01046954d3787c2033c05e849712ea18fc26f94eb13090fee03483fb1a6e34c41428d3c9a6f0fec69b83ed1e160a147784d3780de3bb41428f00939f01bc69b8ecf139d34de03780691a6e34d21fdc3831d920fec6df4f078a76360a764c51107c2033c06680bd00de3c247648f072a493b2628883e1019e02f4037806d00d609dc6f9854f050a125c32585bd1d920fb48518f8322ea13242c9897c9d9301bc47c843300de01b4035916720b2425c7ba901922a611641628ec89e1314441f080cf017a01bc03580691e1237cc2a78285092e192c7be8dfd201b353c6bf84bf0a7625d27bec06d00de16f403580691ece35546d79171099225f27b3c069097a25d429d8d889e1314441f080cf019a02f40348ddd1e0f193424b91a70a9d36fe0378dbf1df7)) (q (ReplayFast.packedGroup 6 0xf9c1f58f3f1ed23dec7c18439050a391c7a580db0a3651747c2859304fe3cdc94392a52955146e03581410e120824012872107da0fac7bd83e71ed23e0c1428f4b0872391c01c87ff1f02152479481af02d24e7c28d83531ec11ffe288854f019602f4103806b00da1c841f68f3f1f060f9c7b483eb1ef60a147a582b70872391c06d812508663de4227809500be056c98486cf0f22071c9008d3b1e2d1c8603580691aaa0fa41f28d531a9a356421c82851a1e351c39087ff1aae12f413f8d43055222d23ffc06b00d235540928549031a35040b581af10711c8669b84bd1a5d08e636f872104711f1628084308d9b1b3435346f189d6149a356c4fd034909160de80e90f0106b604780951cd5050638481ad07d60fb40a08eeb0412009475c806d213e057c0729309056e1b3c920827f20ba4df410a8eb0828308240d6815f024a01ac0348245031a214410481ad02be1c24034812500d609140c6882b07ce0fb4036805f07860504845889f201e396c07181bd1109050638483c3078e08240d6815f00d204940358245031a20ac1f6802500da017c21c86ad1cba408c7f180db050a3fcc98482b70d9e49043c8814104a11ab6092815f0a36480469d451b80d20494035818d10720c760d781a71ca509161228709035a08240af81070a92146c2198439063a214426486ac8a3709142a48209035a057c38483e707da01b48459149113e36f472d431d841209142a481e30a621c240d683ed02be041c012843308721ab40e58455099239a418e8833124e1c0c3e286970a3e20543b7837306ea0d841b180e50a351ab6384820900720fb4012806d22e6428474c91691dee023c1bf93090d9e1ab413f905e863b132418e4245841206b40af8709004a091437884c9063a2142378c245035a08240af812500d601a46d8886304220632122c1ad0412057c09280cb017a01ac034824510a608340c642458ffe1c240d683ed0412057c122883d08723a6c06d850d26cd091606780bd07c21ffc24b8209035a057c38483e707da041c036864d048a396c84593090d9e4924734939b1de9091638481ad07da1a5c40987cd019e1ffc104815f07d60494065806d00be10e490085270de20efc26483c321423a6412285468fff1c240d683eb07da082409280cf01961bc4264951b22d91bc610481ad02be1c241f5803907da041c092806b00d225d44288697031a204c0f187cd0a8e39a428686f0835b08240d687090982049443e92010a1625ca18ec34d130906b610481070e1201a418e81ad1b0a06f43ff84490786113c70581451c0a1bec21986dd1be2011c74584351a451ffe18e80690412049403581ad031a36140368daf004a347c41581bd00d2041c02f8d1b249e03a43ff4d1b80da01a46d782b70fff37241428e12835b0c740128709041201a40d68eeb1c160f8c2248df10ffe36e468d8d81020e01a402f924f011e025469184371c09360603481ad1c16082409280cf0196072c6c094e29b7301a40368daf1a3f03340658317063653fa3ffc06d00d236bc15b87fe9a3701a407687ff850a37220d6c709019602f4104831d041a041c0658069004614c42a48e11039611542648e690e061f1443e851f09d606946b681ad09ea348c21a8e04863b01a4104815b02ba361406580bd040d00961048069004a0c740af81611bb10c76384806b00d235241f68f56804b36fc03487ff0e12009418e8dd8804b0824034806b0ffe3524083806d1b4a1c2421c8d1b007e10cc6ea844f06fe009437d939b1a3e373c0e183531acd009603680691b4a033402f80250f263a7c2108db90bda0a8268fc7ff00d208240358d490e12041c0a284c11bb1091601f808f020e06f474580dd0dbe1b6c37e86b50f2209140a148a988723a0a3ffc7ff01b61c241f383ed1b7e39fc21c90f88fff082401c80771b7e22a43ff870907da01ac7ab870907da01a43848209024a01ac0c894c70a92446c26488508fff1b3c92486d1041200e438483ed024a01b4035806900be062c4158e7920023d5c83c84330ffe06f4083910f089e0dfc68f4e7980d20824092806b031620ac36792490da21c241f5803900da017c7ff8f5520ee1ffc0de8107028a0efc1e18d1f9a3e1ac2734c1cb1c8b13240a24d1f848a1e42454c70907ce0fb487c47099a3e0824035806f11523d4c0af870900d2049477d91050322531c2a48ebd220d22a63848d1f041201bc0358e871d9622a4a0f90d707ea435486d806f087239e406d80391c8a1b4403b4e4581b601bc0358f4900da41ac01c86dd0146029413f81ad20723ebc1538e6921564df41ac831b219522a676587090412347c4548e4502be0394065806f00da017c74785c10866425c8a982b726121b3c9af8ed322c53a3e722815f01ca00e40378ed51db64c2436786d124921b7413f8ecf1d1e0fd47484ed58866057c0728039019601dc36786d124921b7413f8f03056e3b3c9af8ed49d9f01bc05180a5035a4a1c1528ecf1f2e0d648194ed580de017c7498e8d1da7072ca1f4e4581ca00e4037806b1ee20fd40b68f6f00ee3dd436886dd0872391405282a904fe3cd2767c06f00d63cd4823810727353b2e6f982089d930ba41ba4eafa2860fc48ad4e87850a01bc06680cb017a1704106848b234d1c2603787091ffa3a1c7f8806f050a4062752c1c91d85) (q (ReplayFast.packedGroup 6 0x107485b869705fa202c40a8c250e9e1f94a4c83150be217dc1528125036204ac25a918314da10dc1a386a51d0154b6a49942caa4f1f4c3a7942d2a4e0c52a94c68b04ba0d12804c4a30a020684967842923fe54a45548a9f154254b426f8aa90ab221ac04e841d23ee4024a86880b15562a743e987e506061a2c2be857b0be219bc117839b0c1215bc2e8825d096a00d42de804d00a60a3c22182f50ff554a628695292a5b128c8ff92ab0a96128c257839b175a51fc3eb881123ee13645dc552b84b215bc1165529a94e2f3aa93c39b024a12d2a92d459062954865eb850d156121e601291ff10f1545654f850d173d543e0749506aa1b0d848c39149101214dc8c891f0aa1704949005509894647ec98855058d1634eaa81c1f528e15406251805d00b212d2916c619270a48b4a1d54ff86061a2433746c58d8a1a4aa7cc60905be1952a75c30306b5538e1b0933aa9c350bca3f5009a0124e12a6ed385245a4e7aa68c50915f153362188f1900424bd29cfc6190cf61a9a75bc2fd1d6d3ac612e8eb0a60f4c1c9cf8430a96b0f1c26c94b491e7156411a85f111e65142a5ad4b50d2952e63e38808a96b20443ed8594a967155c33a9198a9630bf434187a6a9530bdc32b54a78916152aa50c55f0c324182a4cc76f0e821d5c1ba82b1035e0c52a4bc2b103660dd2a49d45706294abe9578656a923176c32b5485a97e437a959d2b30cad5176181944b8d160d02a21c0d1040d51069c285f1155618242e6864ea87b08d4956d2ad230d509617e929fa53e1a52a0fc48b0aa1503e336835aa80f122c32746f985ee1be29ffc1f503de284a2f1c4870bc54fee34485e50ff14fc630c8bd0a7bb097497553d1846a2cc29e0c6750d254ee63048654a76708d49d7c2fd061d4ea611a8314a73f116c23385db0c9d4e162af86190be14da634e826b0ca13ac63458eb0a6cf116c23385e50c9d4d7e01289048627515c189535d88b6152a9a4c61917454c461b08750872f0e5c2ba530988de152a983c39707124c0e2ed8586a5ff158c2e28588a5a3116c2338654a59f12ac0d18500a5730c0c9ed52b588ce18f21c6c38d10514ab617e929ea55710cc22d84af094a128c21852a98d0e170a952c0c308614a460fa81ef14d94a362f48410a117422c34a5207a40e1a5a943c43108b6110a091c13102453f867f08acca4ff034c1b6527583ea27aa668c4d319a149ce28b8cb2a3c307bc8a451db8fce1f3ca3f51d7822604d2660c4df09b233028d8c02512dd45c60128922a2930d84a125137804a25924c0c9ad0a2e2602896c48901ad439616f8374a1c74ab434a50df8cfe0d8435450d18a9611bc32142098abe19d41044e91872e0e242c343b58cea3a441da50cba15640b681688228b930ec42e450bd83ae04640d250bb86c22e5285cc0ff092d42de94f86968ea31d448f550b58fea190a855c67b0c261a9a852c36b067d428e34385b8a13f477c18a4ca98c1a18646544f358c1a3cd2845c7cb101526d68f589b506e91b9607686e4a1030dd49518692a0db38140c9506b81a2083a40ec81d0d2941861e385948b831704655505d890a152a823d191205540e6306921ca0671d5c1884edf9dbe461a3f0c7e1104a1aa22ecc4870bb20ec420a502d901a4a82815c6132875403e2ed8588a01b208c35348df804a237a804d3b924213f8e33991989fc307c451c4fbfa3c20c527cad3b927b13df62eb85bc9edf07e44ec4f6985aa19427b3c5e725fd3cd630c8be29e57039ca534f2781ba4d22784c1c525210fee33d83fa9e0f039ca594f0386f6528277dc0ed27653bde032943c8e6f0ad439b46c181ce1b023efc46f0fbd360604b8d809d3f010494348f980ca3a7a41ec83d11f13bb60e394969dd7115ca214ee981c2028a772c03f275113de24d84f69dc705a4967481781d6205a407c0e9101d201603388049a3f111c68f48b583b622d276dc1db0d593a2e01f8e8a9db30744a494ed586c247c275cc1d526bd1fa606d87e889f7076c27d49a38bf6476a460ced5011e024c46089a31d7226aa3f5c08f0126224c43387eb111536ee85c90b707ce36ea76ac8c1046a268a769c5930d5d3b3e23682d501ad265628489949d9708d41574ebd901a1a4a3f5d3bb046a4f043f54eb9855e4f749dd4eb186060cf2757c34d0d453a9e3e7857c9d37199434d46e98dd2000400793a29d234ee434a4e8f8d160d0433585be9d0f15942c44e8382c63b0a73cc0e50d5d39ae33683409cb748e403c43d186f20f42702c157269a06526dfc2a3260536f623382d50bfa18da357d3af0d5d36e623681e10a55329e10d9490863b0c74a258f948fbf0fac75745c18c26183465343f787ee383c3ef8e1287ef0fdc2e0497f806e25fa6c0c06901de46c26abc6ff0291354e10a82c30495353625185009a7719bc1c58d378ade00d2366c6730d9934be1c3933c9a3f0dec20f4d1b8b46527a687c0fb081e022a113c22723ad25fe06d940f00ed22d6232950a913f15c42158600910b00e4a034833871212ba31ac1dd06d918ce31980d50c6920ae2ab89930c2625fa3ffc05701511df61f7804308920de43ff877d29591ffe1f7804301c2135c1d193d108ed1c86028840d01151c2633a8557290a1a4a28dc55704133a9c34941418b2652a2012c06d00d60f841048709004a050439083ed0072) (ReplayFast.packedGroup 6 0x49432e957109694c3617e930cab0b12942585583875212d2ac0c36d05b60b5c2de55678e761da28edd1db2acd465e8cb8696aaff03b4320957d8576488a75bc6791d6d55ee3489197a32e5142a2dd45b0fe552161b0860d29091eae18887ab099955e605c87c10a3d55de1b08c18aaeb146476a5573827e136c1e38f70aac308d4ab05571873615fa65cc5150a2e32e2ab7ced523da4eba986c235261955b61d484aeaad7145428b8a52aad317a434d47e18fc2559e2ac85f28e471864391509f846a427c1575565a8ae5142a34c23528d14bb69768646aac7556c1b847058e9e1c12896c47f2259558617e94ceaabf4e241ef555d818614b2aadc6c70ed9556608e8154a433107490c55578c1a51f2aaac60d21bd554e33d8c82aaa30ba4322554f8f8e1fca170c2e705c202e2aa6c1c12a1d4846a2094272421096612c85beaa97085c35a8733052d55263068642aa8f176caa2c23f0b19550e17486c4a85750ac349530da61a0c3aaa0c2fd0cf20c7aa9fc4650a592136012884caa7b15a411e858aaa7713545d455398a2e14545db468d86761a32521c4e309aa137c5215537aa6e13742728c7eaa6f291c26c8a54aa6b0c2418580349e0b3c14468553388e64602943d287088154c61748370aa5f0b24150552d8c1a544aa84c68b04ba158c2e585baa3fb126432f91fca7bb1a2c9ee54bfa97e1aa2a68c499095d51f6a1492a0a883184c32153f58b7e16ec9f8c46b07ad4d9e092920aa567146435351fda3fa12d284fd09f0e7949ce2ea91ac882b4a5420a5207878e0fea8ccc67319b134b634986131a591eae3a787aa9abb0ba411a933a99db481c18a4cd9a5424664405865d1ab9154611a947d024a1544413c39b096d154611a943129e6196c413453f8a7e154429f835519da14fc1aa8cd8a0133364676c50d29a1336666c850b160514fea53853e94072ceca2a8a0299d730bca2a8a788a7f14fc21291e725564aca668c6090ca114fe9558355094647fc89b842508524b3c04e8ceb19da232c1dc8035061220cc251853f19e633446564cf389aa137c642453f8a7e54146798d3b8a1a2c52679c50d15a254345604ced894647fc89b8c6719f22f4c6768b03095e19cc34988090eb246444d58429094602741cd83b9006a084c184870919e6541461482fd2a12437c76a91cf03ce07cc22c82c5237d33ae25183b70b8a12d4221805301520304079863d0bb6194a419c50d155914fe2868b1116162a5c58a8ae10aae19ec11a93f486ab0d54955854a86ab0d54419853e91e714549394833a6ce10c41ca883286ab14fc8f383550a7e22f420e88cb073610cc479855928fe1f443e485f127e21434a2048f3979e2f648048bba90f30d8494d43558a7e128c28088bd06aa47fc967809d083a232c21983b919d654b42e686870c9e34ec304887911e600945a8c50d16a154b629f88cb08661094959c5e5245b4acc3274ef3825607bc9884ceb89460274a978ceb0d0e34ea675c41d2a5a33ac344869f1de64802675cc6319d630941b0922caa5f36c44d0851712ed54b62868b0915d6402628b94dc8a7f14fc2a89008aa4f10dc25b55058d1615bc3375009a01214fc94f54cd80a603cc05454998a321454662529fa53e33742858b06a53f14242868afca013402429f85512307460c553850b1789460e284850d1549402694f853f2012460a9fac4df19e215f28c1c5510ab219cc9fa850923062a3a9fad18315214a7e29f8551201214fc94f53d79592142456553078a322ba294fd30715ea142457f50098a7e1544804853f0ab2142c2868673253d4d768c284aea53f2d8c8c1c2352331402629f9008a10307d4840501d99aa146465e4551891615449ae94cca013142c2869307294e3352740c7d50b2933c68cb8690918304948f5453f8a7e22f625193be90cb15a411e85888b8b158c2e285868a7f128c29f8865117a33c454d8235118133c629f8865117a1434a538b71046a128c460c4af24020e6c092952c917b2c3c28694a719e12196a5395208a7f402445e853f159a2a242ac82351fc514fe80488bd0fd6128c8ff841d1d02219440588c10d2e14fc2a0853309be138c9559201203a44540c389de90cb156425187d30e9e1f948c193b50be208c411a82370582219454582970e6651fc1cd839d096a1ad4092830106213a0674094a715fd3a0625191ff15ba137c8fb84a323fe2b7426f8a9310f210a4967809d083a202c40a874f0fca1dbc740929f0aaa19742af83111612049425a83b92a1a00d455e830927ad4a7e2f885f705820a8c1ba81fb0a6e07e40f5950d270a187c4f3881f157a2c241a3825d20f53a063f2874f259e128c04e841d062a4ebc1878125157a0bec25a83b9270a541458448bda94e143474088bd294e318a740c50d1d022306955854b117b4024251841d23fe12bc1cd9201024a54b411a88bd16a213645ad48bd918222f411a93f52307128ca9348bd8ab2128c45e8b510d2e202c3e9874f0fca15f42bd93b50be208c411b839b073a0b0425a8297024a1ccc18883010d693a06955854b2012128c8ff9201024a14345b68c971d0242de26c8cbc9d03143474090b70cb2197490550b7883a1a5c40588150fca1dbc2f885f705460dd41b881ef0d4a0d849c28a6d184a33ac1a385d122413a0674086590cba4a7a740c50d0946))))) (q (q (q (ReplayFast.packedGroup 6 0x25322dfc517121108261048974899b179c266451b80de01a4266c4870831082610488ec8977191410cd4270d25082610489a70a362434345821927ca26c433b806f00da00944a985d70b7a583c266860906ba214c26e89310d2a12ec40a920b0ede05741b9451b8412269c10c806f00da0bf401289530bae16f430485bf0636146a2dfc06d0412269c037802512a6175c2de8609062e08649f289b1019e032c296921d097e1304ac091308a3724c486f95cb239d08269f289b10b7e176448688ed05fa00944a9851b134220d410489a90aca0ec42c3451ba7ca26c433b85d9121a23b417e851b250920d624d960d131117664d6883527ca26c41a3885311da13740128953017a032c10785bf043201a47478ced117e176411a89a0935b20d49f289b1068e214c49888ed09ba02f4065820f0b7e163c10c8677019e03340368069135a3a3c676822f051e0b7c31d90e30c26058c70c4e8f82be05746c448358b7e4f944d8867700da01ac034829306760b7c1ae86c5126116fe9f289b10cee00944a985e1134223b49f289b10d26202c3e989930a3708d445f44cd80de01b403583471d1d12ee9f289b100da01ac17d834506ba487210cd3e5136201bc03582191ee2137442986771ea60d1c48688ed05fa12ec09292010a36126c4c444bb90a601ac0378f5311da0d1c48682fd27ca48244d84219a7ca26c433b961104320d1c48688ed05fa133425d851b024a482228dd3e5004a254c4d8806f00da12c49ef86650cd2268428d89a70bae16fa266d611043223b41a3890d05fa24c49f2815b004a254c7a089b10cee20d403580691aaa5094a26920b06be04940c68f8303c6175c87189a701ca0f2ca6f421980d601a49f289b110a613746aa8f41298e3ca407195e7004a19dc41a88ed231e482c84588090cbe086401d87a900f6133436786d308aa490477b81412439584603580cf01963d5c25e852d1eb13d06036806b1e765844035806f00da3cf49f289b10cee033c0658347121a23b417e83230eb61b2c3a7881506221a5409284bd2402149c7a0561180d601b49f289b110a6137479f5401a80201ea9f2d3e529da24329f2d3e51b6201bc4ba84c9097e04fc429834d22094f966d880cd019601aca76890d27ca25d4498836d097a0d847b053e5a7ca214c1a6806f00d63d4a9f2c8ed29da24c40ad80bd0196083c48682fd019a01ac034836d0cfe0d849f28d4b1e4a1d6c0b494ba8bb301bc03485d8ac1f01bc036806b0d1652643358344ac1b0ecc46546bb842a1aec6a9482b8cf620aa77dc2bb1df536060f08d809d3f037c74f4ee581ba3b9276cc1111db1462e344918aa9bf0194a6f524f80c6493a931c59324c605029d1c3f1007a01e2783c7290daa01dc002824c8fe3058c78383eb23721fc40098003274553ee04894faac17013404556098baa1a6ab03c58710ca0e9ab02c0ff252d4f169e28692ac0704ac9055601859e50e2affcef11bb2057c7ab52b5876e122c957864f0b8a161c21d8565256957f604b809d088157ee04c809d0a0957e641e8e12abef446c2649104abeb0cac33755f3818a14b4a3055f1829a0d02af7c68b04ba4fd21d5c5670755551e1dd9546867f19ac331833e8b6716cc33755178a22153aa4cc68b0b7d32eea4c8cbb19b945e6a4d8654a1f70cc433750ad88de45e281dc3ad004d40de87490fb0d4a43fa739c09d2a2d399673290ad1cf60a9c81d4e659cca0a8c1548e729ccb39941529036abdb117c29655eb83ae054a774c0431dd1545e1c480349a73579c75f95171a7157a60838144abcf57946aa81691e5157960ae815f1b09578e1a0833d03ba054aac7c0bf2b1d54fea9f8504abc30b6c31e50d58cfe4f92867c4c929f54086810913906de43826e3cdc7219e0f9c86a4ed79dae35e2aefd0ef22365776352911ea4e34ebc93893e4aa6f1a2c862866e9487290ca9b55db8682047433755d9867a431618290c4abaf077c0c950c5860e00d23b2c2c50ec934d60328d34a00741ec6ed90c51eb21fbc8014cbb8a2e32eaaeacbf90c322fda9a4d3491749574e24d851924055746288902cab9f19b419e55cda1de430c1b79000aad755ac530851914a91ba603386e8ab971d7441155c9822a045c337434b86960cf2784c21b1e1140b68169512ab8f18348e855c58a325622ae1cbc109b22ecaae0c46f03c6154aa92c2352a4956fe23484189e333c6421f55bd86c24652addc8210fa651faadcd5b9169a13944fc55b989b213744fb55b7893247eaadac5e708215636345825d2b1956ce11a8b3ca1e7009445750c7a00a431c1b790f2ab63030405f836cab5f2dfc11a8be4ab5b095c1a055ab870e0f6aad4c5590be1563633e958cab4f124420c55a5890a104aad1c13f1ead56862888ed4ab3f0d841b854298c1a50a48fb559d87361c22acdc46f0c8d41863059060ab33179434d50b58fa642d2330c2350cfe4eccab782fd0eae13b4330559785d252fa78cc4651e3156562f49174ab270d841c690dea4271a1c90955918902154aac7c0c30a5d50b6246848101ad0c4e11a8313285934de2b68d36a6030ebc98042598ade0962ac6c7a92322126c28c84cd0d56536609b94d8ab1719f409f8ed50f5f1ebc2665589a05a54b240ec67310395196a32880899b308d466c558785d246042a18374aae31f3c8ef8315061e) (ReplayFast.packedGroup 6 0x51fca7087d90cb640ca678ccf128fd4f5e9eb850d0a16315ab20c4250a4213fab1fc09b013a4d12b1ec30102520c42a1ac0f7286958ee4c98597045e58e6121828aac6f14449ea5635839646fa0a3c107028d087610a821d061d093e10a824eac6719e494193aeac631974187562fa47e1ec2b16d2ef120148ce919857aac570854b14c2b70499589e2248476a34b11248d28900ac4b155ca585623839257a29d1c0e7274558860f0854eac3f19e49e2561dac02193ab0dc62d0ca121f6023887cac331a2c1a2542b8ad6180a27cc55f0c1650aa1cac39509f210c2b0bc5cb0ac6486ab00c46d2c011fe634487f8ac2b11b423293a49a9f01846a7561385fe0c426a7c06300ce353a923c36f0572491a177c2ef2575048e25183030346048a3d7c67d0f5e1aaab08c05b095d583e30685f2ac1b11344cd55eb8e4a1b7474f55e78226045c28055cf891610eaac0c09b05aa5812a6fc2c304a1532e25794c78cca573a769c4571da5531606d807aa97b06fc07586eea95b11741ee53438bb63a1a3d6c75d0f5a0c8475fc65f099d3aeea5e94709d6b152c07f854e8c8f191c7174eb38c724d0c31d4dc99c6a3ad40d48ebe8c8f3aec0d48eb284330864323423980820aa411c8e9e9b3700ec03c4d47a99605bc0b18f569a87350c0b781631e95350e6cd8d46906b350c0b788349b3705946e44d439b3605946a1546b805e04d2a32c037014151360868144a84f572409a52bf8f4a11da78bc1df0962129c0a94d6d89d60692177d2bf05dd34fe69f8d6d02c63c5aa12c4c109cd0ff61fe8d2ea8130dfc22783cea7cb00dc03c4d3f82de059469f538f823a05629b3c41d09fd4d4e0ef81569c97024c0488e4a8e63085c1518730a67338ac70d8e23271e3892953c1bd254e050a999c15d1c51489604982b505464892978d073063643aa96dc77b0dc547d6344834923e94b2658089e903f22b3a942ca130a2e283a93ec1192bd549c607b820ea4c7055c0aa80bf003a022a92bc463071e0f7a908d3b1079e483e0078015237d478e28b913ba27607e40fa89e0a27728cc0f88ac6a1070fa49a9501780c6019419150038dfa1ad424e95e882fb05f47fac11102a93fc622384789fcb12442a54fcb8cea18643534f7d8c8651ac2bd4f4184ba1a2c79ec56b0b753cde1ae824306793aae3ed88249d4340ac93e89929d033a044114e79886612ba6c3c67f24e135d627a8f9c9a8b164c88449b1856e39e24d3c67f23c647c24d0c1cf013203fc92b499b81da4b6a4c4c061259126060e584bf2bd125d622a94ac92e703ec03481e125e125061c791cd281215ac1ef490d81360b4406b4901889e0dfc1e648ed87fa4e6246cc1191db51bce01c86f290fb0de41f283a290df3fd47f884c91e4120e62b28602906b058c79b482d81ca01ea263c12527dd0cae1ae960e843f01bc0368f7c842319f48f1929a8033006406780cb0a5a0824037806d00d60844339882d23ee20248c8832b0a2e4a6ca62915d21423e0475589a70586131c48681070392057c0a1821f267120b610882090032135490089728423006410889851b62480441a42118412145c6d892010a12266a00cc209042225cc10888351b62033c065852d0032266c2848208803320b433e8209024a032c037806d00d6008c00c84d522ba42847c084c711da04d40d2815b1f96490c380922f103a354c845482d841214244734211819e032c2968211065636c40968209099a19f4037806d00d613548ae90a11f02131c476850d00da01ac437830313420d12195c87d0411084610484a3004a47fc2ec412d825a36c441a9201042204b403580690046006409a834d032504b6104812d099a13544c4412d825a0cac6d884cd9d420822195c12d0656082406680cb12ea2614344836d0b7e0d84877869922750cae1048949099a36c2096c12d124e25d419544cd8a2e249a096c209065614dc1958209107220b40968209065600942ec806f00d213344c0412d841214d4338869510221b1c09684590c8504b61048695102a1dbc1ba82ed0a6a0dcc15c81cd10161d3c012806f00da01ac02f80b90dde1bb48dc8787245e04b4905908b05fa0c046a985172422523c1e98f3c825b017c0e687910d9e1bb491780b9237201b4035806911b2000c0028045007204b49d7924f0496351246cc1cd00de01b4035806900f608446a08d7f1aea0c6c0839332905b143441648398656082428b88e2865720e410486710cc6033c06586951012464446c868b0a5a0cac49e939f0d9a250430486010a1210b4496432b862e19c434a88150ede01b4035806912020dcc1b881e305be400c19590831bd21fbc7b1490180da01ac1ae83470675236633886951012464446c89011daa2352480c2090ce214344808838935b09242cb490180d601a4108886f031a0bf49b348d9907219c4035806911b2240417e8211241e482a439c92706c2242241cc0cb107202f410786710412143401280cf019614b4037806d00d221cc40e86cd058e07e47f290171b0e438c22b890d1cf120e6104850d107126a622b821524c5269e036806b21420c6c7c049a186ba20724c4c025129a19948ff49738a1225ca43ec50d10f925d628b820892a717b431b49318a1a21ba486c5930d9923b640e831b117f519418c485387ce451a41ac2090a2e14544b945d98a2e)) (q (ReplayFast.packedGroup 6 0x74470f80e303be38dc0dc836f1e0e080429d8e349e0f5a9c9218e1b03a2387c07181d71c3a02440ef8e372c9e388c161806503721c5438d87911e0e11542c796b31c5d490eb53964f1c460c6c1618e392d86490c70f80e31a564df4b6056c584f63882b61c701245e593c711831b1c7206e47618d5301ca5b06710827b1c4d5afe3258496ad7b48e403e56bb83a6077470f81631c355adeb53964f1c4601940dc9245012238740eb81d92d6d5ae62b585fd0b753a0eb278e230372077c0f081d51c363a0c71556b7a4a238aab5ac31b1c553a0e7418e1ead671144b58d2571c615abea108d0cad5b0394b544e45837207740ec81e11c3650147228e36a48707440e78e1b24863872932c1d303ba076470f92651c3559aeb358e2a87a30f4471656abad4e5aa68c48d0cad4f38d4a10816f03a2387ab52c2731c455a8e26483d2ad435254686569fad3a389ab27d64f1c7149969328e1cad3b09ac714569b897e38d2b4cc46b07bd5a5e0ee8158ad2b111c1bd8420a993101c71c549584e238a2129ce2700230a14714400d8392018c18d800d24de4a2c393801104a50036005800d2991472632080ed05660b5c1698e231c4a596c710871f239259c237fc2b305960b347118e2b04360c6c12986ff29291d962298764a46f48dc03d52d7a5ae14b2b49c1511c350a5e15a8296acf71324b3d567facfe3432b48c5a51c714ac622592b0ad1f0f8406c8e33283a03ec70f8d0d1c6a5a360b7807ca66b17f499a568b8c820bc2b2cce2904ce3882a22d6591c414516a2291452cc7598c71856858f061e148dc922f028a004412655d980d203e406b54df9c6e59b471b964b247e02040ad80d9079a003c0038e2900f20cb419486d31c463bdc7155325837e0ae43c8408181024c940c0c1811c5106362248447089a38bc7188e3b25a6495a040c17f010206347194085a712466a040c18300d61124223844d1c5e38c471d809d071e495c8da80850d1616d404095d8a64b06541968e231a1a056c18b80ad088a38d40ca8331064a0ca4715818d1c6611241fa8e2f00fa557c367858f29bd06360a6814f264a03ec0c65325829e01ac0ad83171c6a4c946868195065a0cc41928e232d0a38bc9c49689a67a5a1e2018e38a9bf4904a6f5685815a02dc22283ed089e115c7188e3b013a035c16a8e250436092c91b807c810b111404e8449089611347178e371c760e3c1eb808526b15a0e714832d1c454fe61c593f8ad03077c0a95189ac8a38e235bc215056e112403380ed08da119c71b8e31012a1adc70f81c10a7a1e443ce96732c4d1ade04a844900ce59cc35b878524d648bc937824b0396071c18b8e1b2312387235bc6b71c7159feb398e2701da00ec03d86cf247e594471d846d08ce38dc718966d120159f61518e24acf7056470d497388aa25cc71b54878022092a35bc37f089e24041e786b71c76164c13a8e228d6f59ec6878e1b03a21ada687c4c11c691ade07b817f02a649f40ab9487003a387418b82cf05b60b5416c8d0f1c4e38ac7128e231c6603b410d86b6acf711b4b368e36acf3039c03d56779c4e59d61418e28ace70fa471a567185460bc2b37c32d1c5159b625e8e34872b11941ca566b864e38a2211c0650dde46fc3cd801508451e260498788914b094440f924100022292b2dd6652cb559a62c9845724d61c9c1e79667802a0502b32c0ed058a0fac76947e385461f8a4b9c44f089238c4719809d12e5598e2198e2cacc313f48e6565f8126024471283591c39597615b91bf04360d44712565b9a1a596613e8e28acaf07340e28e3709fa38729c3c001001a4e1a969c5a31c71494670d942125a523669288e2b038a072470e88d91c35494623280ab01664d1caf0863f0bda17f423c92511c49595692a8e28aca3389c15d80ed07d63b4c71196512ca7099c71456519c4e0fac22480ed1c4200ec03d86d90f4a266ab27c2731c5159360ee964b02a2007471a83e907da38cc6868d0f1c71592e714964983063434b23c3ed1c6949560dc92551c3e06040ab52558376495470e5645851238a2992c1831c5145162c9837908ae0f5214bc2a3052d1686076844d0c8211ea2cec5a10b39382e1ff8d1a9be3382c6f883eb2289382e1f183e71c153a769e094b91d393cce8008d7902ce3c8a74ec5570b31390e0b3816d02de3a7271fce3f054e0a8c7214e3f9c7e0a947994ff181ce4c947f84149837a13040a453fd81b64ff29bfcff10bde1e7c3c984208337070c8dc870f0e3605149bf819aac871a1c79ec6271e7957ce00983cca8c7080c2a752a98ad64aa2957c52b26ae035a491c0fb2c1518a634d86290916199422f95f28c53248c3278629255e195c34d9463287219942a995f38a4a14b40ed89c2aaa719f4aa9539d87d60f8c6fa494f8bfa10fa491c025273a195c4a782df0d361a2448294c112454e76245939c929f1a6c288866527aa00944a68519129d4e766d88209004a17620c6c195273a06326e4c09d0136181a18ec31d1b9154761db95fca8bf03b43984ebb9d763b529abc0c92be53b1e15382a51d8d16e6333866b0b7136469ab86049a33113c4c44d17889e517a323d51d0c8d345668b8d911a2a0a8c68c4d91854a0a9c6c84db7818a02eca29820c9b1f06a40ff470b900a1c2c7764d179a2e363c1548db69a670edc69993e0a067) (q (ReplayFast.packedGroup 6 0x388c08c8e1d023a0f4c2048e331c76117422f845b1c5e38dc2838e310b2613d48c48d0d01ca389c71a84bd1cb632d2211c1831c56108c714832924a9108e22282631c46019408c8e1d0122532405c86ed24de1c3c917926b084638ec2d6846308b638bc71985932cce1114b3983ce8b5b046470e8091299211141318e2300ca02e438784231c7649bc93580c3030638ac082801d1c623bb471b846908be38bc719859306fe4b2c1e78d0d07c259340a6808a884704142d941838232387408281830b5a1c3c21185b388da119cb3b44238b5a1c3c0c18409023238740e282631c46024408e811b299200bc05885b30b1e16ac71787451c4a0a842db85ed0bfa38dc718845509ea108a3a2c1c529920414018821b0f121c7c0ce844f0e4a13ac7189277086217b414d45b7a66a0a822d9c029004602c406b85ad0e1e060c20481191c3a07141318e23020a00c42db85b30e9238c43a2936123651d2608c8e1d038a16b4387810509e606722d9c1830812046470e82631c4600c408e8029004602c406b85b70b5a1c3c0828e370b6638743e2874580ca17b42fe8f091c4916deb4c8e2f089238cc247863a8b5b060c20481191c3a07141318e2300ca024408e811b299202e42d68449088e38bc71885ab24ad16b6018811b023a060c36a81191c3a071404894c904c6388c0328409017200a401180b1088a035c2db8e370e921ca40178e33283a4bcc70f8e2706de0bcc31f85ad1c5e113c718863b0b1e1c7c71285fd054116de22584551c5e16b62d5968f293d10260118029016203641e980d708c238ca0c1c023005202c471d818301b20f4c06b8e3308be10220c1ce3b0b5a060c204c6a51c6d060e2db803126f638bc71482631c46164c03281191c3a0244a6481c524de1b4c935874526a6056c0c19649081234323a2c2631c46164c08c8e1d012253240e287448b6f115c22996b11c5d16b671d82631c46019408c8031004600a4058858f0b6e16b471d8e1d038a0244a6480b90e1e1a9471b9615038a041405893610a5d16de08c8e1d038a098c71194c9005e0a8471287890062008c01480b10b5b113422b8e331c5e44b499e4263acde047408d802f04c616b471785af8b5e16dc33745ad823a046c01782630b5a38ec08c8e1d29925a44a4a8d0d2d3e59ac0e38e3708be38ccb28d69d2ca15a7e072969eacd716b4a4a8d0d1c76115c03380912cd65a9ab48d6a10052008c05880d701b2047408d802f04c616b471d845700ce046470e8091299259acb4896a7a48a00ecb2c56918052008c05880d7038e06ec71b8e1f283a50e4b28566b8162056c0ab54c985665a9c71d802f299259acb488262acd75324b4e8e27057259aab55c0310b6a5a62b53d4c905765a7ab3bce370b673bb471845ad8b5a16cab22c22706b5532671182bd1c4a0b0c1a88e2aa823073492a83291c554ac60e092b0a80b00f479552f788064cf23fdc44d08ae114c7198e2f1c6202743fd5297889a0b1c93750838892420a87dc307023a43ea932c2891c713bae16792969d07038c0b780789cb718241de80110b79009e1c380268b53388c129c5a91c7109269178ca681635aa405882531c66075e1fa8e348163094c71983d30162112c71b81d71d0634320ebce352c9e388c1298e330162112c71b81e11c56077c70d831b03aa387c0ed940507a615140b29265254d02c61298e3303723bac70f80b11c5607740ec81e11c36501471b853d03ae38d425f814503371c0c3da84e68163094c71983d30492066c68680b11dd6387cb278e2300ca06e416180b90e36396c70d81df1c6e14f493296ab04014afe010808aa4cb0dbcb3b4e5bac9e388c1298e3307a602c40dc82c325ed075e0b28e348163094c71983d32c9e388c04880b11c3a075c0ec81db1c3638ac71b969b0019066e7758e1f04a638cc1e9964f1c46066c0488001001638740eb81d91c3638ac0b18e5b2735066e7758e1f04a638cc1e982492c9e388c0dc8e8325c638dc1618e2b03ba0764b5d8e1b1c3a501403e86d50356066a775c2531c660f4c124964f1c4606e48c481cf03a6343470e8e2b01220b0c97143d381ce5aa2124c58f07a638bc1248d0d29920f4c717825301a60f643dd941084933bacb278e230586092471596bb2d7a4992775c58f07a638bc0698eeb248738b4783d3791c713bae01e96b68c7b17f431e440980f2001c1e743d387a61022722c3e326a110261298e330812386c0e88e1f03be38dc29e8e350a9a0fa425e8c7e87a7094c71984490812386c0eb8e1d012206e4b278e2300ca074470f80eb03ba38ac161926f24d6077c71b80d301a20f84958863f1c6a12f41e98eeb0b1e18ec71d44099c6a094c71984492c9e388c26084091c3e46240e781d31a1a387471580e7100d10261298e3307d21124075854508124afc381440982ca593c71181491c8a5ad2129ce3904a659146864253ac9e388c03281b91c72094c71581d303ba07640f096bb1c3e386c70e94051c6e038c04884091e0e38bc9218e29050a34bc7138e2d056e00f4922524388b2114471d92431c613c1e1298e2b03b2387404881d31c3e038c0f08e3703ba386ca0296bb1c72593c71181b908aa13247348d352372389c36a92bb2d8910261f08409080638b4717803d1cb639a2129ce391e0e094a921c38f1a353c1eb5392431c36) (ReplayFast.packedGroup 6 0x387c71981630892433c9278e37062e0c6c129d3311c55071e0c68e3b023a386c0e18091023e38bc03194c9088a119c23684610dde38c471b8e330f0e0dfc26496730799048608e8e1b2c9e388c090831b1c560c5c71381c70925048671381c72c9e388c08f8e2f023a386c01180290162094c7158121088a11244b980d7283a34343f78e1e8243389cb56812084a7071cb56964f1c46048408f8e2f023a386c01180290162111422480d71c6603eca0e8d0d1a56387a0e3d6ad031a38ecb278e23023a386c0e1811f1c5e532408280b101aa0b6c16a8e2b1c4a0c6c2cf8121033a1154275852f1c6d0636b278e23023a386c0e1811f1c5e53242c98457038e116c71396ad031a0c6c1298e2a88b7071c08f8e2f2c9e388c2c9811d1c360b247128d0f0dfd071e08f8e2f2c9e388c2c9811d1c36041401180290162071c06c83d301ae38cc22f845b1c6e1c2c71841c7823e38bc22b964f1c46164c08e8e1b0386024403194c90dda1bbc9178787031a071c71385070282343400a800507aa04fc92241c7823a386cb278e231c52047c71784570386532404880630dda48bc2c98277295638820c6c11f1c5e115c08e8e1b03865324048964f1c46164c40f4121823e38bc08e8e1b0122070c08294c91a1e4a2a08fc5b30b52462468685b30b1e16ac08e8e1b00620c6c0c68e2b0156072c0e1813b1c6e3874234811f02420d64712871f24821b3c0e3807c831b047470d85ab063638aca6485b30b1e06341298317092702c41b64253859a0b4c7138e252d5a1e220c6d6a9023a50840c680ad088a00c403e83e107ad0636129818d1c65094e0188445020a02d408e8e1b0d9e49240a283d7016238d425f8e3704a6124ca8d42538d9e49040568445004600a405880d7194e388c16b890d1c56094c7124ca78b66163c2d5811d1c36008c058831b0e3e2506715940b1c491f1608e8e1b004600a4058935b020238ac96f831b1c451d8631f8641268e38ea23cc3d308f116ce01885b307bd187e1ac8e248b67047470d94c9020a1114234846308ba38dc7188e33039602541e985b30ec21e022d9c11d1c3611a4b4d8e368b57047470d94c9020a16ac222846908c6117471b8e311c66072c04a83d32d364a2a2d5c03107ae04741f085ab23721b548c48d0d0f8a388c2d98e2728425ab403e45b3816216cc16587fb0c3d1f168c48d0d0b5646e436a8701245e0f84a6487650f8a389c05685b28f8b0f84a6485af8b5e01ea3b2c82d0b5f001412545ab87c2047470d8765015602d40e581c31c6e387408f81210b5e388c2d596871c6516ae2d98e27299200c405883df0b1e16ac1288e3b0e5a19043d292d68ecb047470d810502861d868c496ae8bf74e1c40f45b3823a386c03194c9006217ec16582cd0592388c7158e250392024c2d9926f07a638ccb4383d68bf7047470d94c9020a00c401180290162035caec80d901fa343470f8163037a050c92791b90122000436a8e1d00f2047c09081c68b5f047470d8031039606f40e18e371c3e38749d6811f0b5e0f7a129c2531c4e17ecb4e8e228c3f5aac71d45fb8eca047470d831b0436094c71381c90126018ca648031004600a405885b30e6649bc14d861f1c760b3cb3a80d71a1a03f470f81632475094e08e8e1b0392024c03194c9006217ec71882531c460c6c3b285b30ec249bc9d3844708a2387c7198eb91c6d094e129876588d211ac71b86a51c75094e1298e1d023e04842d7803107bd17ee2fd8749ac9e388a2fdc46304a6387408e8e1b0392024c03194c9020a00c410d831b0b661ccc937829b0bda59849148e370e5214748dc948e8b671c9c9948ca684a7047470d81c906ba0a5408285b3033a13ac2fd82530e9238c48e685ed26711d26082811d1c3607242d9819d09d617ec1298e2300620f7c2c787650e8b4b4c71d45fb88d2118c71b84f51c61094e04982950bf6094c08e8e1b0392018ca64926f0da600c41ec83e11c5209c41338d0d261e38822fdc031088a17ec2da83de8bf7111471d8453128238c22d9c11d1c360724049806329921c3438786d30172167c71185b305b238ec2268e33088a0474018919b07ae34341f0942100f916ce2228031004600a405880d707be16d471d844d2d1e0f5a2cfc70d0e4e086c0c1c31b049504760c1811d1c760b5416d811924b504760c1811d1c4e046416682c924b5047608e8e2303060b5c71582d11c4a0304058859f06de387c9b88e288b3f5ab439896588a0f5ab42c995072889071e1f085a71c71071697189890b1e00f4921411d8062047422684571c665a24717411dad5a5aa408e80650232387404894c924de060c06a8031038a38bcb239668838b0f7c1eb858f07c24b8a08ec18301aa030408c8e1d023a046ca648031004600a405581c7038a38dc715935923120b5c71d8d0d1c46141c7178423ac8e3b4a0c1c11d023600c421181831c5e141e1ef859f1c71098e718858f24ad060e2838e3b0052008c058842301ae03640c18e2b04c6388c08c8e1d2992164c22b85fb1c3e06ec2d945fb81b24624a0e85b7ace63b4c68645078162060c71582631c46047408d94c90b6e17b4283866f0bf60db49308e248a0f02c40c185071c5516de21181831c56047408d95e10b3a38e22d9c091103e484418b964c8b5b0ca4714450786720db2211c42304c6)))) (q (q (ReplayFast.packedGroup 6 0xadc22496ad07d61abc2c796651c760ef4122821b07a238acaf082490bda1ccc14d43d383860d4c70e43d1ac9e388c10d80930892462468683eb00220adcb568061001a02c41e8879124de1b3c393807d0496056c18d81531c350f468c48d0d07d60044b278e23056e5ab400680b10392386c1e8824b24821b3c03e815b02a50f460e48e1b062e5952177ce292822072c70d40118022389a16bc3eb2cf10b461f88ff106f659e430586cf0ee21082127c24f007648da0a8c15b02a10b2e15d926e859311241f1931a848b38bc71182451c420b2471d96652d51091615b806707a6111400680b12cb638ec233846d1c6238dc04a837f2ce60914376879124de48bc367926b1c720f34b3d83170b5e0b2a122c00d0162072c70d91892cda343448087850f0e48bc36c807d0b5e056c12242c985be1adcb3f41c7ad3a11a471383df070e38b401e838f1c6238d41fa846907a601ec7f886411c7238ec16c81c684930adcb56800d01621b4c393807d0eca056ca108245862e0542100ce1b039249420e3c6d90f4a1b3c3b8844726f238b401e8ff106f6266c210863f12a638ea0c6c3ed07e638bc716845d26f104862b2858a823b38a471c96a51c7200447138e290242387cb56864900ca0adc144827f1a1a388410a8e3502de4aec36786d5251e490438d824d031a163c7159347052e38dc712811d1b7a38c20c6c16f037e0dbc2a08200816f06fc05b41219c6a03fcb56864908c206341228e250d9e4a3c0e38e2305b20482122d1891a1a118400680b1048a01f40ad8153284109161f983ed1c5a38bc2d19378838f0034920871f2452163c18b93131c360c6c71582db0c6e17b498f418da312343407f864908c202c404d82d52b024bec03780251c3638bc71a9421098201f497789011c6236f42c7843307a10486058806d0b4a243413486371c4a38842f68298823f0e1c7054011802238e208ec1c1287d02de1b78200805b040477540039c3e34340b180ad016a02dc001806d1c4600b47159331062e48ea016c0ad016a01b47618e228007008c0588003059e4bca011c00d0056006c016809d1c6238e42278e2f0b46100c8db40039c3e3434713802302c602b405a844501620474711811f1c560dbc0c68317024214c49db92a7040238d431d80030e3216d42d286d31c5e20dc741418d9c560dbc6868163015a02dcb298e391c421694177917f2cf9048622280b12a35047e70f8d0d0046047c9008db8823f02c4a16411d8fde34ac18b825280470b6416d8e231a5638aa006c0b10052008c08e8e1b023e38bc0908e1d001a115c22a844f089238ec71b8e311c6613f48d088b51c3e50b416c82cf05b6388c7138e2b231234ac686400d8242387408e8e1b29920414011802901620f5471b8507001a063471d845b08da035c0e38e33283a4bf407d8e1f1c4e34340b18244838f00341ea8e37031a38ec22d84090a0e047c717811d1c36532408281c71c3e06f43f887811a1a499499941c7801a063471d845b07aa38dc2048507038e388c08f8e2f023a386c03194c9004600a48c496012ce6343471392d904921e143c3922f0db21d9409d807c8493047c71781c71c4659cc0148023031a38ec1ea8e372c02389c8c48d0d1362163c08e8e1b2992018c283800d0812116c96c8901079a38c400a88d8831b00341ea8e370046048470e818d1c4e4bf4719811f1c5e071c7118409299246242db418d823e38bc0e38e230b260f5471b800d0812141c08e8e1b2992008c014818d037a387c8c493ab1a1a5994719400d8a0e071c711811f1c5e047470d94c904920b4471d8593001a38ac16682d31c4e38948e4871f1c661cb43c391448493035428381c71c460f5471b811f1c5e047470d810501560f4cb568e331c4e1f1416782c9029638ec71287010b260922168c507038e388c08e8e1b2992041416d82d51c5638940e4831b25890b2e1408d0c838f047470d811f1c5e343c8c48d0d09260b2c71396ad023a386c16b8e2b03920b4471280932992071a249c3d51c6e048470e8023005202c42498e3b08da035c0d1958e8927124ca4a8d0d023e59447174507823e38bc08e8d0f1c35124e1ea8e370812047c717811d1c36008c01480b11c664eac22f8e1f01ae06f407d8d0d02c6343c08f8e2f023a386ca6481050f021ba404a83e72cc510260118029016203641e980d708be38ca1eac7490a0e387c1ea8e27023e38bc2048e3b0b26047470d94c91c5216a407184928b53072c264818c8a0f102471d83d51c4e141c16686a51c55141e1ea8e2701fa047c71784091c76164c08e8e1b039613240908e1d2992008c058850707a638cc4d08e31100a081c0ad96848a0f047c71784091c76164c08e8e1b03961324a64818c88130f54713811d1c36072c08f8e2f0992532408280b1059e102422d87810a0e056c70f859f81fa081a22dc1211c3a00c422d450787aa389c1678409023a386c0e5811f1c5e1324a6481050f02058c9998493850634321ead6a92d5a047470d81cb023e38bc26481211c3a5324018818d0b2638ec1ea845b812602547128e3108ce17f40d1843087ab047470d94c90396047c71784c9038f0414a108780831b4ec490783d4824304840c68e3b2c9e388c08e8e1b0386024408f8e2f29920414011802901620b3c20481c701ae576407e81011a1a) (ReplayFast.packedGroup 6 0x491a011c10706361aea008c2cf0c960be2006c0eb26ed0016319863b08ce181a001c7491c52000c15b8e27050a38e2001c00d002203648c48d0d000a0544001941d089611340a18e371c76388c1008252800700148c480b10022040c0018e31004610247174003801a386c8c4845308a2000a058c151000a02d40068e1b0022036406091891a1a02c408080fd0ff638cc70f8e3b0896050c0b18e371c464cc47618e2a82a3001418b81511c4602d40068e1b002203648c48d0d284248ea0a8c0231c5e050c71992e91c71050e0118e2f23123434225844d1c6e38ec2da81c68047003470d80112312112422b84551c665074001ce3b000638da002c0051c46050c0068e1b00224624686802302c638a470f8327282d008e0a881810d9e4a3c0068e1b038638740a180051c46597c0118e2706b23894b2c8217052d05460a180051c46597c00880d92312343403096a6800b00348c48d0d284205447138143001a386c00891891a1a597c00281c3039606f470e8e371c3e50740c086cf0db249043d281d71c5e599471d9331062e48a430f41d78022003470d81bd1c3e50740e58e370286075c23c86410e8a1d820ebc011001a386c0de8e1f283a46240eb8d0c830300440068e1b037a387ca0e80d9231234340eb807c800b0544713800d1c36004406c80c323123434030879124de491469a86cf0e4e001403e824d07c20f1c2c783dd1c5d05460a1965f0047003470d801101fa387c0de81011c6603648c48d0d00c21e44367802282870034715801101b24624686964f0402388a08ec14324724aea040d2410495008e71a83f52d19003600680b102b25a0c08e80231c5e0034058815902a6056c00880d901864624686808107a238cc08183eb040a01f4367852d29bd020608e8e27056e462468680231c5e0034058815902a6020400880d92c961aba08ec00d0162056408e85ad1c550476008800d016205640a9815b062e03648c48d0d023a388c161937d1c4209ec71c411d801a02c4b37815880470034058815902a602040ad83170022036406191891a1a008c719941d0202387c0ca8e27065a0ca419883251c4638acaaf82b7037e163c45240239c6a0034058815902a6020418b801101b2030c8c48d0d07ea008c71380fd1c3e0654135832906620c947118e2b2abe0b0c0df858f0bf5008e8c4846f001a02c40a9801105be06040814011848a38bc0a8801108d20bbc71b4011a31234340119421048a38bc008964f1c4605440118e1b039238ac05881c31c3a026403781cb1c6e4d6471d8e39023a38cc320940b1c4a0adcb5682490dae1d2cb388e2904fe3882011c11d1c66008c1228e2f00de0044b278e23056e4624686800d016205640a9831702b6092436792412452092c1288e25000a163c04d92572656035c7188e2d05aa0b4471d4249823a38cc1228e2f2312343400896ad027601f471683e1038b0e1c1eb418d8f4211da0a8c11d1c66008c1228e2f0022593c71182b723123434b5681511c5a00f41f88989270e025413141518046091471780112c9e388c15b91891a1a5ab4030838702a249bc04a8e31031a163c9c383e1236906361228e2f012a38c42318f0682a30914717818d07ae063401182451c5e0044b278e232d5a118c718809507b6163c0a8965d1c5506368c48d0d0022593c71183e1049104ee01e83f12cf1047608e82451c5e117403791891a1a0044b278e232d5a02c40c68403281638940e2858f0a5238b401e83770f2a1b4c3938077027648a21bbc3d5048a38bc22e81c50b1e0f641bb83d31c6238ec058806f031a100ca058e250bde008c21041c587a638c471d82451c5e1174058806f031a100ca058e250bde593c711821b00220adc92f418d87a638c404a82451c5e1174011806f0022593c71182b72d5a02c40c6878902a225020c6c0112c9e388c15b96ad07a638c404a91891a1a008c1228e2f08ba071471c858f031a38d20a8c0230022593c71182b723123434b568061001a02c48df881f000a0c5c18d924502a2386a201ce2b08ba02c40e681bf1c6e387c2a4852c87ab0914b438e2e87a7091471783d52c9e02c41228e2f00de496400882df07a60b74715845d0046388c15b91891a1a5ab4006858f08460f842019387040205640e2868b2cae5ae48e64423848a46d471743d3848a38bc22e806f23123434008964f1c4602c4a058e251c72100c3dd858f08661c7c7169241007a1b3c41683f31c69008e1e980231c650f56b4387ba87a70f5471b80112c9e388c15b96ad231234341e982011c560914717806f089a111c71d8e31013a4d62011c2451c5e008c71d84531c621026b4391b480470f5471b80112c9e388c15b96ad231234341e982011c560914717806f00464d621eac0112c9e388c15b96ad231234341e982011c560914717806f0162112c22c84511c6638ec71882db24b10f4e00680b102a60034058808102b104ee18b800d0162056c09d969287a3164c1e94245848a38cc1e883d3823a38ea1e8d1891a1a0044b278e23056e5ab42114245877a0044b278e23056e462468696ad0162599412283eb089238ec357858f1c720f44712809b05aa035c0358e1b07a60f5404a88311c62179c6de43d580c21e44937898925b21b3c393800500fa04fc12543d383920f4c71543d1ac9e388c8c48d0d0022)) (q (ReplayFast.packedGroup 6 0xd2455c4fa78a162f2a7cdc50d14253a8e7518a9e9f1b17943144f7d8a1228427a2caff0a163352580cb010a16335a799cadb0a16322a798c37521c61da432d94ba9e0f152c2a985111e0d3c3e98891eb03c61d342a791912b413c265c6850b15393c1e0f18eba9a4b05946924efb88ba4852776c37325464a82535ca6b0a1627ba775c9d90a162842761c02902693b06037841922e13a8e2858b9c9d3b078ca8b4e6b86e61da43b5874f101a4f2a72dc6751d39392e7608e8f1e5939162868aaa9ac73e9c7c68f9b1e1e1fbc6b14e41979e2aa40fa8ba0972b0b0c15f906496070854af5818294e32e546338b0303de29c24f6ca73147e07d44f64e3f804a52da71dc9df158a07e456d411b82365a5a71cc131026600d26c7c1bb1b1d329e33d8ca683070b0c0c14e3788aa5a8a0a4c165029138d60ea93729c67113ca7e4cb5820232d2718c4491c8938be2f28eae9c5b0d349394e2b8b9a590a008c101002138a62b292269c4f036c9f24e25806e53124c0c161130125d625e89749c47023c7254e21860e576a70fc44d2afd387633b94b49c37037c92e4dfb82c257926f8c3052a090d562f683549bdf31f428b8c8a8f331e64af44d2fa36a34bc21f4ded80b247ca6c7c0dd1b1d347609a805b11952fa60e1944c97cf062449147478dfa1c9ca43939a8b430a94a3243cf80c6072437642c980b200d412083ad26b907ae10a81410e5a1e1c2c98457059243e43a38e7f03d60f841e7837f0b411d1e10a814124821b3c02082d71bb24474af58287218507ae10a81410e5a1e1c2c982c921f207ac2d0c437221d07ae10a81410e5a1e1c2c98d1d0e4e1d1c3d28725058a115c033837f25962f9c6ec90c3294a03b477d85a117d246fc0f590009a3b08540a0872d0f0e164c04780951cfe443c21a9113059210dc87c4be9a37a05fc7788f57008a041c3584be78b2652ac39687870fda3764143911c97c3037c68e4bdb89fa46ca5e9c2d50bfa4ef25dfc6651cd50c961928df107da0fa41f28dee864b0c945df83f307de37ea5dfd13f07ea37b2192c32522812ec6a789102974b12141d8843a972b2e540f881f915a12e5693a8a3c831714fc9e3414d829a062a556c13f0a5128662eb841a91eb106c995841887a307541e8483391ea20cc5e9497383ea3aea116c25f045923d65568be912e62ec447a956892e72ab45f48973069a28645568be912e60d245ca83e111ea1a6c2ea8e1a92e723d4556869f17d123d65df897311ea2f9c5568be90d0e2f843098633174a2efc3448b950bd23e1c351813f069a28624b9cbb1155a2fa44b9851111ea2f9c343863317c2463430983c716a2459c2ef8bda9c372ec45f08973177e2e948c695729c17054c8c58158974b2ab45f4897303be2ca48c5815302224c12594d38f269a12c21d3c5e1074d2ab695088f517ce25cc288902d1dea2ca43098be1102a1dbc556835d174a42ec1ba868b04ba0c0c0f792eb143136f62b193e096532e9447a8be705d22ca26dcc6132329351e93e961892e72e944b98be911ea2f9c3398693261220443639181165125ce4b98d2d8d0e58224b9d30917c234b44b98be89a5b23d45f3867b1a5925ce47a8be70c2619ec4b99481217534d6309867b12e534c609e81392479345e26e95a291eb23d4a534d0f894a116cac148f58916154c47a8be925422fa40f18511101220548c8876f2a26182432a82df06ea2e9247bc3b70b8923d647a88f70916154c2f28940864b0c948ab4d0d9a1a342430c8d0a9a1b18343098d06996b1184b5f4ca78abe18642cb481d838206fc40e4b518aae42ac75583fa9363183485a947e9343181c300899b85aa18ea4b9d45b0c85254e30983209283587432b490d81264a4a377c6ef1c7e390246cc24305be0a3245ac61320563aac2cb45b3827e16ca452c243239d20de14f822c903f524c4c946a186921a242ef86a0900b3f7c79d81631b491fee5a88a8a8fe3142c5a747c5a08e1f423c4d1ef063d1e16309947c8ecb155c41088230fa61f54b1d47618faa0fea3a4c04307464b6c0514745846a1f4c3a796310af91cce1248669138505d6031806102e91c2e20e93c68e0b16c4303470182c6059469146ff837a07fa2bac45b0aea477400f8134848b1594124812128ee088402a82448de70ec42c646ef813e38fc79882a91e891ba69c483d68d6f0304a2146af8baa1fe2325c4550a7612f41e68637ac5e139a056c77f0da20f3405680788c3f042437945fb88a2506a2dbc2d70892539a2dac0951a2d069608981cf034916ce09581710e0a47aa2d7c573049116b625295ee874f581c43293cd074e55122d5d3af23da437a2d4c14f060642922d2c62b269d166e1dc84b48a8307bca4645298d2e05c436488128a0f016402781908927122c32b4479aac6191222dc031004204d2211c485088510267aa8eef02be375a201ccb919b50f561d7844287a757fc1e98ea302da35221e9c16702c234c21e8d1c10a590dde1e3859a864b37c41f88dfc8643155c7be42ef9a8e3cca168c2fd2c050b3e985830e8597182c32142978c1220e2131c321097e47c2129d4770752094601a8573053e09262168606848b02a406080f523a60a82100c43b03af11040e3c0f50151060633586630679054619d927d29d5050e22581cd0f21040e08981a4816b03a416540b1835e) (q (ReplayFast.packedGroup 6 0x1a42f384168033567401280191212237a00cc01900de01a4ad242638ea20d1c131478b80de01ac8168927097a12fc7bb44cd8cea20c2131c751004a1334131834d12dd098e26688df0f16133401289051262176c17e88470cf201b40348945051e08bc9d792ad0e9a46443ac836104c625324a2c751099a0094482884705be09dc4a287692b3d25162668025120a24c43a788ff23d524c601289591213154445748318c1612ea3c5c4cd11be009426689050cf2211c4b4890912b21a4c404875923222044363868f106201b403482fd233208bc118878b05be0b94176828f0bd6163c49886431daa185c86a9635239d24c633c88470d2620248c8864121bd1e2e01284cd120a19e417e88472412049434988150ede01ac034878b06e92426266802512d2241442388df121208bc879891185d2538a484c025099a241446f82fd0cf2482447fc1251a65239e9238f6290d750c44d9476580de01a4a6d44cd8ea20d343b2806f00d24fdc0929205075e104c24284cd0cf21a4c405874f23d6239c43548e38736232a46ad26d083121462648f4a815702ac03c47658eca12140378069075e104a3b2c93104111d463a8806f00d20064ad2876512ca2354431875107360ecc42b870910b6259446a885100da01ac4a2945d108523563a8806d00d63d7446a88e300d201ac0c9925f03c6049442393111211239e28588e691ab2444034806b0326078c42388ff00da251446a833b06ba3bb2488c8ff0cee01a403587510326078c92f812500de01b48b8833b12223d4475295f69ea301bc0358f531eae12f47ac49118cee01bc0348eb908260e6c1d992090d26197417e880b29062442752c84703c63d44036896500de01a426084bf1ba641cc8838eb92206039c7524f5180de01ac73592391ea145c6423835d278923fe3b2806b00d2064c0f189850eca1d44423894511fe24827afc0e301ca438a7aecbbf23fd23fe47f806d00d60cec5df835d095e0dcc1d9876b137e53d4ab84945908e0334065831706c20db44a2496580d601a417780cb017a056c1034751908e1d948d8802500da01ac3a8833b06ba25944a6867703c64f124dac4dd129925960358069032601ac03482ef10991d46012894d120a211c035806912ca0d744da813f109a06440c988df024a078c3a849b5804a24144238765236201bc036806b00d23d4c6a48f3b1eae137426a84bd109a08247ac81910326152499888df024a078c7aa8f5d2cca26d24b2c025129a211c1b0894492c3130483c494580d625147a884c121dd1d96a6186a30bca3b044b0893d0d46211c034867f004a25a44ac896521be2094363864505be17543b2895e92cb01bc03686090c2618344af92a912c92516037806d00d62512760c5df0d45258649e935e9293155c1e3857b12c20fea4a2d2f11ebd24d606780cd00de01b434393a0908f45c44238935129224f62f486a2926b4a4c2f089351d822514951893d0aae52cc034884700da08bc14592a70af60e6c16f867500de104c2378218a54f19d4a1752939d82211c06680bd00da01a494952a39d82211c06680bd00da01a42eb929385f20a4a93ac06f00da50ca936c485041149861d98e28925b544433493d4924f01bc0359274908f0064493884724c218fc06780cd00de01ac496926d0b1e184c31d9275a2c213247c2526d80de01ac9368f830992457a936c93d0bae45c2932d2471ec124b64239261125a25243398695101246448b890ab24ea1a9a496c63f22e2033c0669213127a18ec3099594908f211c9328948908f249c26e884724da19f4349880923224a4c28c892d24024f1c465818708661532949d26122e240b485592758c12087c49e526da2e2033c06592050a5d499693089270c7e45c406780cd242624f431d861300de01ac2f4916709823e1a930c9451d8345c400c849122e201a42f38ec090a72ad4a1e8aa08fbf1f7c707885322b5497e034806b03211f7e3ef939d1c0149760fb90e301ca05da92dc483091e4aba268c51109a1495609f8d8688e3183c23886429bdb57242568deca3274c1c5794bc5aa72464c5e24e77a4aa39f40768e76a4ab037c07090c0a4a3452c8af83e322dd394604780951ca1493e57e851915e1436626084bf21b1491e92384c9097e44ba923d131098244e2791cf471e453d3e7968f6506de3d3a922c06708ae49b27a3cf5106de3d1a921c66f247712ac2548034a47313048755237889a190423e5229a04e40642c98fe6a44f154c0ea854aa4231244ada520fa3fe0ebc242905d094a4dec20951f38d26202c3f284bb054617ca398c6750c164f0427c94b30976204439886c701da190a27cc67509f1409624a86549aaf059c812418383920c6c6ab81829d9f026c76751ef81224b1a8f6c4bf17d1303e6008c27078e303a8eec0bf01a6125a8c9c519177115c62b885731c71461e8c3919321bd472603180651e8547062f5911ca37f2d344fb8b2f163a16cc5454ec79d8e000a8dbd0c52be946268dd8be880ef00e4071816900ed447e0808496993b290c64e84d714a107ae88f9041222644140f59078a2af38cc9728900a28b122c8a0c657087e03cc867438d871a40aa89fca4314be32242708cc4a25b12f425f8f5ea19f10fc3ff843aa17710b49d250b5894e04d2852d3bf0cd24f82823c0df0f011e263c483729fe3) (ReplayFast.packedGroup 6 0x2ab6b228344948b143456249d38a1a2eb24e3c50b1489271620e8504937f07c426b85b293771d9425849b5abce34724d9c1ef1d9126161748b5292fb2ad42868c0092ef2ad42858bfe92df07440ab49698186034c1034835906a25a47ec81671e3925a641a8d7292cb2ed450684dd1751257e6528a4909ba32024acc39b129b47f475b4945992a291426e8c7c9283350c7f940cb8d0a032a49ad197106524c6148828d01f2022a493c85b0aa516b633485ac803300646f649218032528a48bc0191d9d241600c924291e3006491d4571803215c246fc0191c71235600c91b691a300644a042c980320b2237cc0190df11c1600c87049193006469b45a580321692457c01924b1223e00c93f8805b00640164873803254da435c0192799218e00c960490bf0064b0043a780320e9a42ec0191ce5216e00c942c90af0064862484d803254d2423c01928f1210e00c943890630064a0547ed80323ef23e6c01927551eae00c93588f17006497940d78032035a01ac01900691d9600c91848ea34fec5fe46cda36a170a2ecc48b294e154c78c80f125ea433c01091b28b7f142c56e45bd8aa22d3a2d8c557246515fe21685650c0e0d5c4e1455d87520ee4128429d8032270c0d093d5085a573c8e9848f24b6169414e8604814f029c21f4547876e0912129c01904a60ee4a3b451b8fea5542271c349067d1336550823515b910665a089f7237e07bc54542518032270c0d18250882f00642d8432b9d92556caa842f9993a44fa14bc295052d0b960e7820684c7036c9be92bb01665122127c019012e00d48c2956c823b039408e421f8222054a10cc3e7211108262af906082730de41d1412d89ba2ab2067c517223503360b19228819704fc17e87aa817b35dc79081671fe501be68a8e6502ce1bba036cd7d0d3501ae305955080d34904367882c80bf00dc7954025812a024478a4019804a211c00c812d017a0334034895f0196017c237894d0cee086417488ae80d3211c3a88025003204b405e80cd04c617a413f85d710b6271c02f846f12fa19dc8c784dd0432204440982e505da1b1c3e6864300d2033c09c406980de01ac034806d1bfa13246aa406d80de01b4035820921263dc482a813f049d0826036806b1da6132479f413980de01b40348e1121423b4c8ae40cf88de098c42d88470a2249b40fc8546819b25a42eb89c4819717542eb896e80bf009400c80bd0196017c4be85d71299032e2e585e112bd017e42386770d26204436380250196554445780cb017a01bc03484130736175c33b869310221b1c40587d30032098c012806f00da01ac034885b055a26cc43584dd0af61914321855d0ab603b402f8dfd1b5e3554224813d2a0d017e037806b00be00ecb3c94010d9e04e491f87ed1ee1032e05e87510cee1a4c40a876f050a006413186090196087c42d88570c12006410f88c8819702f43a88677050a1a4c40a876f04c6251442640bd825a0824036806f0b7a098c0128847019e033406580bd00d601a475989350d160db417c896f10c624844c2841906c204fc7b08d4b225a05bc7b18e351e490be6066806f00da16f40678eb30d1601b403785bd0c120be4195887323290cae131806f00d21374a6d884c85f31a2c036806f0b7a182442380690d9a461c17c85bf11a9082600c802500de01a44af841904120064131885b108e53b447889171de6223a104c485138e098c42d8847019602f44b2412d803204b401285d10bce257a096c019025a00641318025041224c48d8884d12be26d417cc06d00de16f43048025108e461c90e832b1209082613180cb017a0824107851b2362213471f84e3204504b601291e70a36257a00cc0cd01961d9400c82f90d361a241b68263004a211c035812d12622134482894d06c204fc7b2412d804a08246d8812d0bb10be63b2801929da0be43b280cd0b1e033c31d806d00d649d420b84cd1e86164c7c344cd819a032c1b6806902ce13044398dea882f01bc03580691c02059c7ba42f9819a032c1b6858f019e18ec131884710be210c3098361227900663b284cd0032098c0128847019a02f4035806912de218c20b81f9041224c417c8f051a85105e4df855700d201bc012896f0832033405e806d082e4e341474417937e2344034806f004a25bc20c84170736211c117857f0fb21dbc764848713a51d96266801904c61d44423806f00d601a43b2883110c626fc2f382850aae274c4688f050f1520c62f487648f17215c6a192ed0ed211bc3e993cf08251d9626680190ea200948d889590692237c48282fd299e08d445744cd803213342f085df23611336037806928ce1332096c12d23c9133600c8263004a211c8d8884d29da237c482885d129a08bc92a401984c61d440128675003220c44938693102a1dbc3b2884d12b21e2c2668277128b215c87944cd80da01a4743828f099a44da3c5c75104fe009485289588ecb1d942f0801910621e2c4934857908e01ac03482e91a863b223c5c58f019e033431d86130f1625da266c2df099920c600c802510ae20c44ac89bb127d215e00c8263004a26ec4a2884d0766215a4ddc5e70bb625624a2c263108e032c05e894512622596104820f09c607e48114945804a0edc4ac493180de01a4ad34927804a01bc034896913761784a33490989ba07bc556483180de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ea440887db252232c424583c71c3a1664304865505be0bdc1b890cf063613441aa4d1795d625645514cb1961a2a643a28aae95a32b843d4875915a227ac5888aef078e0d8468b4909a8fe3904286839b024a142c4658cb11212298292cc15502fa4962963cb39145626cc61b52c595862adc1048abea57727fc0358a7aa5231b1c3ed860b0412554454644cf899e049424c84b4a46f2e445c98b8b0ab2478470e52079556256458451e189164ee2582cad303f22c124a6c3c7221115e6956839b0af22532872cc31185a30bc1048c109fc3155c903496b92d64a447f08c62a1070e44257500381da48da2d0c0db0b413dbe07590829ca3061c1054e3581fe38d2199c0911ca1046e199811a9a63043c801402380ca008a675c44726fd1aee03286ba8b6b019c2da47ad8d0a1eb22dbc3eb0b6d0b4633c82d08c3f05b430f4aa781d24c92006c1c10019094ea27825284131a041044127808a1d6417e9017024d156e1ce855b0af525ae56689e703f22bfa294c5290bae1a3c1a7911c914754543f5d3ff1ede2a9a294c68f069e163c294820b223a40042e885cb12ce1a5c40587d31a62280c95d8471184914a6b0b8ceb0b1e14a42e8896b0d2e202c3f287eb114628a46088abd0cee580c32e84ca8fd725649568edf0cf21a5c40a876f10121fac09581b114724394249496b8ce61a4440587e519d614a42e8896b11462e424b5cceb0ce61a4440587e50a5217444518a15155247845d048a38ab2132a294cceb12ce163c34b88150ede25ac95d847118622cdc5148bf513662af2238c697102a1dbc40886c710161f943e9855128a251fc9dd8231167a2cb44f98a8711462cc411b839d08e247642a081ef025614a295dc697102a1dbc405874f101219e476f93af12b21fac09581b114f628e476489fe8fd701143ac82fd202e279c57587eb024d256634b880b0e9e1f4c2ac895928fd25ae34b88150ede3cc44b58b25142a2aa45ee89b317413cc65c38b97163228244d98a9c92d73cc495d896b174d4aee8f0918714353cc654f9187155d280e34b880b0e9e280a675c8330d2e202c3a796171407280c2a88ceb1615280e5018a969c83209ca3f4d319c8220ca294cf310a520ae46984e419c8251fc957c8e323054aa65c88bdd230e2e82953d0fd22120f8c88b4f7790663b7c5fc8a2d1eee2b02951c4e509b2296a949d14d22ce0f9c70c4ecf8916514c7674be1811e2f8293ac5d121e5106e2eb841aa4db14242868af496df2dbc2868a96a4bf2af42858c1a9d7f2a1c2868b348977183425d496b8cf21a4440886c710161f94abd85590c1a50a44b5960e9a2f04fc75f88028ac31834aa8407d80fa111c9a0441b890a0ebc90284110836473494a843c8647496c68b424dab962242093c1270eb204fc4018323042a0b0c12687250d62158424e87a6a30f18348c3525b82aa3fd492cc4a7096149562868ac2a48f2aa42868bcea487044c68e523b960a142c66d501d94520d8451c463988c218e2479c8f3203948e60d08504882b121c1d793010886495c20a521d80b200d290acb2d046a2fd2879c487075e4c0490290f2a3d30edc2c651e5830a12c28dfcacd2a1a2bfa612cabd0a1a30928dbc6730d5145260d89148a3630444b40519792d215321ddc3ad0775463e1db936aa30b0ecc257858d094a44fe253913ea2e34c6425284ae8b5b16b4af783ad095d23c647884fea27f08fc11e8034a27b1d947825137a70a14449b350f3a39a10421ddc56307763cfa862c46d0a952ab60888113155942260a7836b067518b60a7833a84c31a2c31682610b75418696481ef03ea29ba49fc3b7127d402e2b488de9fe7123c24180d69f7b030c069820c8997501c26591449f0f12448f493d3242a4caa7bbc1ef21c5132e304948a879307bc8c788150ede0dcc1b2836310261b2440487a910161d3c26e86750256580cb1e817724ba422cb09865f007650044c483c90a3a132a7b2c3af27a53d8e2868aec99e715d4a134c9b99e6326a7b0c0bf2ab93d76313864e9eb3128c3374f519da600d279fc76510e512ce02684b29e430da41b580d69e3b3c5478cc4b1095e0ea446f4f15894a1d9446f83b9096d15b62b7856c9e0f14b40ed85048adb19a42b68f0591be12c2769d61109613b3ea5388d129111efe3df83729d674dd40c94ea58a1632c26f6c4a31bd939ce76c84b09c7f142c6714e3995d6142c6594e21a40237c495c88de9bdf2b342858c58860f0c1caf84dedaa024c9a1a0c111068136c6a4c93892bdd35f671095e299b3437ca7c959e987b2a842a88a8a958b06cc158496ba8be190a4b3cd7d0cf24a84404881523221d643b78ded158a25ac4b38c4517662b8c1b090df1daa336486a947106e211640e581f32af92b16950880b0e9e36c45628b9923d604942859201187936c695088150ede20243ac919110161d3c1b090df1daa0e0c776837108b236c40e0963323d655040d8887b2a1d37b66518ded18811fc63f88a8a9bdb4a8440a876f130a567a6d8c631163936be11785aa9afb300c5c48551165d35de2458f0694932b7462091e1149134de6f785150a3231fa64ec1e3283d084609f821098fb10b495546c58d8a185caa64bff8ad60922318c2e92b3d18be317863101ad273e01d89ce88c718bca4e846327492d4e7b08de702c6402a366c6cd2749) (ReplayFast.packedGroup 6 0x1d3c34786b915ae51544b246b980d6137435c87310cf21a4c40a876f10161d3c9ef83b3024a12bc8f5866927da214a484c50b1519214e5518bc113662c7a3bdcea515d11cc635c806b09ca137433c8c3b27be0494349880b0e9e47ac5cd46b980d613740f6461ba3d62e82250c68f29c20e6c28588cb128a1364529437d83de51c200bc6790d26202c3a791eb2c660114404875905fa405c3f2855927765384118861b100258f4285837d0d72005c250877b09b20e8a30eca0d09b2283a0f6c6790d26202c3a781ed29c20e6c25b88cb024a47ac429461b808a1a4c40587e50ab24eeca7082311002042c1be932f281918460f88b468c1f07bc582457986e203ac308860f06be48c2294d1b30a7d07de6128ebf0aa207da20ac5cb24350f2609291eb255107a649183e71bb9065e150835a827b3e0c0ab817d24c607447858e1302d2408a093c8cb144901ae0cb812700d6065c1f0852903d204f448e891b186a28b460a8ac1079220ca191c485095e10ec1ca854a827b07a4035819707c214a43398691102a1dbc40986c910221f6c405874f06462e4455e89131452304461681ef0a8204ac92e861b06ea05dc18a8171057200ec09e898886471a3c1a781e900d6065c1f086730d2220543b7880b0fa65144a3f8049073612bc25b911d094e04d42f3804d00a63cc46ec8e7f0aa23d7c773807a83ef2a742868b8e83d301ac3398bf90d22202c3e98bf528a248545c3412d937e2c6a035c19700d6049e2f08529076645c42c6827d223901ae0cb8673024e07dc03581e9025a48146f7412d8d22202c3e9947f0736514402487e5277620443ed861b0c3a0f8440986c9096e496c46581250e620c8c096850b14690c8e4ee8ad3027e10520f4cac70a164814624406b8a52065c09381f70ce601ac0f4869110221b1c347834f223a0c8c2f392ba882b179c7c141e98ce61a44405874f0fa651fc2bc839b28a201243f293bb10221f6c30d861d07c2204c36484b7119604940f48eea80d71a4440886c71212105403549098d22202c3a787d328fe15e448444158bce1052484c7d328fe0e6c46588539546142c5db41f7940620ca0f6cbbb15d6515452b41e593ba143451b412d827e04b40b981e503da26220f4c13f025a05cc0f481f71311186e2af861b0796165230ec55f0c3a26b2093c5290ce61a44405874f10a619cc34888090d1e0d3c484812712b20c8c50b490995da2ef41688a5891ff143465f4853962229fca2a8832899f184caa8441986c2200a035cb5d00d6332a093c2ad14ee049c5ec4355804e0f6a0cbc5290ce61a4440887db10161d3c347834f06aa1064267819717da2e1c50f8b2d17ee2fbc095855104120c545fa8bfb045e13461db84718bb616320cbc52906aa19cc34888110fb61a3c1a78419032e2e245fe8a21120e301448183c8832f14a41aa86730d2220443ed868f069e1064267819708e2176c88e44718d1e0d3c2868471145227cc2a88a0888e319cc348880b102a1dbc40986c910221f6c3a781ef0a820dd416f82b908e258f40959603062a49740bb81710cba08bc03881c90516090c2688599078e0f14485928a89a32ce42a88c2c88e348dc5c741978a5219cc34888110fb61a3c1a783550832202c26788150ede1d3c79892c70abe11c41db91fd10020bec17f81971446082451741978aee19cc34888150ede204c364880b0e9e1c440f7854102560dd41ae831502ee0b7c11c822f00e206dc14581972c8911c6339869110221f6c23890e4899f1a3c1a786730d22204c36488110fb6202c3a78833186a28b45fc8c15180e04acb0181ef078e0c547bb81770cba166411782df00e258e220cc673150e2a7455b8abf15822ad49628551078e157c55e85990b2a176c6a283ab07b50d5629486730d2220443ed835511fe242420c84d11732133c28685db256a2e7a267cb9b174608245d34419921214a4339869106aa23fc347834f10221f6c20c820b223a40042ed906103ea07bc52a8a47041229ca20cc9090a5219cc348835511fe133c20c88a310221b1c4298a4b00d6293a429c8150ede202c3a7945503de3b245d944cf92120d54294867311fe228c34888150ede20443ed84cf1502157c4298a1b0412283a540ca171502280476f8a4983623b22267c691102a1dbc40487a910221f6c405874f28aa07bc1db8a4916563b245e083c7027e133c0964b2b963e08245954a4997c63b24593490986aa14a433988ff121232c45248b9899630b444ac8a3894932e845cd8ba30ab24d24a5a49098ce61a44405835511fe1a3c1a787d31492082c484896b2001292629486730d2220543b7880923222924568c48b19b12926347834f238123fe4198a0309a34ab476f822f11fd0d5629486730d2220245688355153e2a249568edf05fa51a411781251a662b321aac5290ce61a44404868f069e2b44268881106aa2924105911d2002176c71d9291160a27b2524c3550a5219cc348880915a213442af8a491542214e1db885294930d5429486730d22202456884d10abe204494883b710a62abc451c5db2569214e405874f101247f4a5843558a5219cc34888090d1e0d3c5688355041640044b58959114513461568aab15da27a4093d2ad024e3b7a1aac5290ce61a444048ad1240e0d54524885308310d5668b855f0d22202c40a876f1012)) (q (ReplayFast.packedGroup 6 0x14342848afa9393371c54b89c89c0f216c21f4b71953614345b84df5878e29420f4d10921fa07a49534cbb99760a3a47ad5bf11e9348e72e8e7b1a4639b47238d2b1d110b5e01d82d69b873b1c7624dc1815203cc69d462dab1e14bc3d5862c9b3336646e44705806a10bc382482b9d423cdc4154d7983f235e21dac6732a850b2e1659219076936b61218da98aae165a6d3c46d1341366633495fa8c37186c21d4d93ab0e2bea3afc5e70ebd35ee24594f7280d35e60f78a909a9727f428689d6960f07e40f78b069a8b0b7c6684d3daaee315a69dd49b2049345e3dd918d278d301e5208c0715a9345628886091259108e02d8053084533e667c816f02ca352a67ccd7b02ce3c9255bc46d0a5d1bbe377815f1a2925062858b0e8e031c04a6b82a9128129d655b8a751a7933c6a1b94ad0c9d33b6028808a997701448ce94a9011532e60e88b28996f489c103855299633bec1ee4ca9abae41b25fccd7917f23fea635c0d524fd30d62ea90a2983f0304061863a982b494460a914707d2450a60ac3ef07ca456a603c1f103de31aa5fcc3e71ff92fde2f286a29763134c5134ba5a0c228ea1efc3df08251f3e3e7865d0af92cae2928b2a8a0354fc2804b2b9976446a58fc50b19cd2c463198b1096373d54876831b20ed2c462e0912495a30f9c8294abd89ea381a55bce4b02d2058c756483d907a57e2539ca731ab12a5e1f883eb219929fe53f8a9707e60fbc7074a979bea0fd48a34a819ef650646aa47019c8e1c0472e4a7fa29645bc1f88e1294eb3a3c6ac4a739efe0fc47b54a2994524472501ca0314e5299e5338da49447470417cca2305f1170665485c09447290c5114945a0f2059c79d438187022512539d1051dfe3762533d07307d641da002c0050c0528f68118e1302c63e0a153d0291cce0a9c8324399a86e0e6210cc2191479297e060906a94b736546cc83e31b2528f651e8dac94a751cca284a3d9b4e0f8c6d4421984320fc41f590868433086484849c99b820f8c6e1483d907a2722514d5231bb9257e5d8895f2a3e375a511ca2309c2134c52f4a2394ea136c6624a1fa23244342f790ae9407280c6eb83e91ba5280e1f68ef893a70854af59628880732e420149ad8a2e441a4a2c94521f1262633e94a092cb297c66281f115e1100e66185190805257ea7483e31ba110f604e843c92b3539488a49459bb20f9c882491d9a7633e248dc6f9292117862f09184919352e434940559a660edc81d928700aa02a406180f50862475243cd4a70916573c913926690d3157c30c939f097a16522bcc4911fca484491392168ac3139426c8a56864719cc30691f283ef0ebc19141278a1e1dc420f406ba7b623244394017824e005c0358c2f0ce62b0441992a110161f4c2858c1f2402232c092839b27e64822035c12700d6005c60886770d2620443638b9117ea07dc92f9201024a482432e8b370af2158461845799012464440587e50316132c28885d1273e30b2035d2a110161f4ca3f839b03ee01ac25b84af119604cc2529287098f4a64054848d891a154a0fbc1f7002e131c1db857911961cc655d850b1831131e0fb801700d60edc35c822f098e2e3c55d8ced0a1604949f78c18898f14342848a9d1572131c67646b9aa3a34cc9f08131026621aa0fbc01703ed15e626f85090a1a2ae4902897c802f005c41986790d26202c3a793af045e0bf490481251a6619e400b883305fa48240928579161648042858ce08af30bf433c9209024a154454b92010a162d9a20dd3bb2b524ed4160954a879317241d88ba5090a108c92b92950825005e00b81278c3a01aa00bc6b90792005c0938bbb155213642858967240a2f1a093c6790d26202c3a791eb024a48049fb896709b238e200bc06b024e1ae41e487310a6219e4349880b0fca056ca7093bb002e0e6c465890b0af2142c5db84d90836259a2bcc6790d2620543b788110d8e2a144348ec92aa20ba42bc91808e6319e4349880b0e9e056c39883af11964fdc09291eb23050f2635c8679024e1a4c405874f10f20f2490091871c7e2c3243cc6b90cf2049c349880b0e9e156467888790736232c8c3890a8837022420d920e92173e9c55746b9824e1ae433c8693102a1dbc404919115a121e68f595b71d6d1ae6093806b02b61ae43988879248e19e4349880b0e9e47ac485914915fd242e28691be90f3056c3988959230619e43498809232256840c5485393a62a82398c6790d2620248c8873129c2005c95747318e6232f426f8c808e63136443c8c968d73179c879412780d6049c30ed51d076e4efca9e8f148c37495c209437d8bce3e1a093c679024e049490084b7073653846f741278cf21a4c405874f0c3647aca708a9f0736142c4658b9c80d701ac093837d145a137460a437d8cf2049c1be8a3d0d2620248c8806b14b64a8c52692052aea299a1bec06b09ba049c33c8c510d2620543b7837d15dd07b62858cb6824f049c0f6861d00d6288c26c8a210766232c512850b13b5049e0f6861d1452288c33b89db29c20e6c28581268c3b01ac0f684e509ba2adc5fe850b240a30320f6c06b0d7207b430e86790d26202c3a787308c3b1874250d633045e42920f6c06b0d7219e4349880b0e9e1a3c0f684d90e62277c250895e8e634fdc902812523d63baa35cc06b09ba139433c86931016) (ReplayFast.packedGroup 6 0x2ea42c78c3b1bf632042ac91e7190e183472182370d5e2ff417e867f06c2555412687e110421c7c3a787e510021c948f595a9070a042c47c4e43987617545d485ab0ff22ff26fdcc3b0d0e17546428ba90ac654242dd8b4d17fa090c17e8361239e09343ad8c870e9e4ebc117823525fe3202126c67f049a0c7a6fac84d06b5376e52190d69bab164c22b94ae9b97019c04a844f24dd359e15b85d2960b056c964906103e23192307cb0503e2183c6344935a33224d20eec1dd043d34e66ea8ddb09ea359a694c16502ce362241eca7f270620f2692c2210481347611a936499f3168ca1b4c07888e20625a9c7711a3d2cae924923f09921154af98e68960f4384521d0d91e9a12f47a44a279a72390c5138dfb02d63502513ce431a4a34a2511ca2706c228da4b2ccf916a5239e89688e6903b44ec52a4501a31a0f74a56919687a73d3c1b781631b950f461ee83db01864afa1a0c02707b50cd615b8f3c84b7096c19a834106063b121a0d27307a10cd612d833512ca096c3448f0908b604d442b8340866b0cd41e8c2f916550cd672e84b084b72c1c347825d1446290c88e8269208209bc86182751bb2097412d83170416400440e833508b60f6c1e985011a3a0f447ab810502390f4e2928e6d0c923fcc1b595de866b40048618dd91de20f4c93e83351f765734771496585f2259422d83db22092cae9008b2a960f3d849fd82f91656097417c8d17220a259617c820b2002301c4b28b071bea41824acc9591bb53d8612e8a230ff2097479a85ea9ebf014c1004f4588c218ea79ed5eb0ba535f69418314921b12c4442c6651af90f4e7ab8dd9062e0f4c7788885020e512245ac02f003a090210dc065043512ce045872109650af616d8650829b053401a421b84360af448644818cf622d20fbc4850a9607dc91384810a5d3ce6547851915193adeac78eb68d3b1a2434e4f37a4ae52b4ad5843a9e6b1a2434f4f318a16481467246918d22204436382ca90cb176c4329547075600d2785c67d273e3aaca5044158aca10542b283b70d7254f411f876512420e6446f45ad8b96158c2d64cc1894a429489f93be875b128c4658ed3075a215c6604edd8d12171c34e4ec783de2ba2762c68b1d8938762488f0b27d126d60018ec705523b72013c45b004d0f462518501136a3b4c7b083d101160bba240c0c3084e12048674423a7ee108c70e4e5d8d1235f6334866d1af9140693e8e5d0a013c9630695bb0d513c2e4688fe48f8b1f146934f09803a3b4c33695e29d471a2c12e8ea29a5f46d469784409e07412482583eb14b5140625185009dcf4f542168d149dbf143428484d515cd3b16a2581112bc53ade93390ce87bf030c24483de9d430c0c7504e2189463882751c5d11e791d863b087f688573cd441943998752227c21583989c3b47fc85a93f69b4f0904110932c9a2b369c3004cd99e0656a25a5c89f0c060a7c01a4a99834604cc0e38252925b44cc2c990848c2f5614251859b04a10a7600b829d153224b433c86930aa220543b78da3024a185c28581b128e248045a246178aa219e434988150ede20243ac91910c2e2a22496c6790d2620543b78b4b0cf21a4c40a876f1012464466c850b1a2a3b54acf90df0a220ba4304892d164134565ce842d09464f1c75f85110ad642ac5d14cd9974e3b5486f85110c1224b44854b4b953e2abcacf82e915092a6654c855116960a7400b850b16663b1421684a309fe15ac2888ee6969715445434a99853a005c3398a9d0d2620248c8850b1dbe15ac75b461790ce2a641c186169663437c68a8ed4965f155c70e429d965e005c5988eff053a005a598c55123060a769ab84a3053a270c75f83b90346105a597c86b002e122ca29855d2542202440a91910f521dbc5988b4b1eba2cba5a5c0170916514c2ae85d1254220543b788090f5246445974b31a54220543b788092322122c2a88f0919b23a8a597cb311e162cba598cb3109b22d2a598cb4319b22cc25a5cf2519b22d145a595d316853c965998b392ba62cc22aec4a30aba474a78ac5d11eb93c2e66c8b40929b17ac4a64ef98ee24b82435c3af10d51cc6398850d1df13bfe77d85090a162a4277dcb630a1a2a3a77cc50915713b9e950880923223adc2a88b3d21562ce2762cedf0aa23b145994edf971a3b162518ebfaa224f5430495d09d6f2e5c5c68b932156128cb1b474786121d1a439c56b10e5185eb1982fd2b7a4354acf83611daa473c30b81cb2a1e587a41bc4dd05a11d1e2b988368adf0c6c3a3422d8ade08b2252c4a52ad934c60318d30849f014c1274023808a008a675c0eb25612ab61bd8cea86170c2c556474785861d1a4dac9b524013ab6a2b94f290d7232c2bc43bba89e128c4658df107750c1e331830710d523c642e88f09d4b3b64b40854e998319bc80584b09937330464d4ea184ae20da747c34722393a262588ed323ad08b6182822c9cf714b4af6846d0ca939b6292911b220a444c6ec83eb1a6d39760ef8d4c9c970e6c8564e419c82137ca9d4e41977213645d64e3f840608142d24e3b885a54444d08c1f08c2433a71cc2392185384e10a95eb02811e660e58798917f19dc45f490590d62412707cff30cad381e42d8e070fda154a366c56b0d99088e111939080ab4fac02a4d9f9fba3ce40b18d9e9b8f49b47a24a97a476))) (q (q (ReplayFast.packedGroup 6 0xdc5a6ce8320f12c4e0dd801920ee0ae415d82b520de41945898e67169a41c47128b1f1b492d3668f84f508ad2c7e061838708020f5a589c0ef1b4a41f483f801920ee047c0e2c13b20e1017e00c907720f6112c02f8e6701de03c44a88da51fbe006483b81bb01b204640e249518376006483b86d781b211da0e2c0610f421e74369800d000201e202fc01920ee41ec22581bb038a3f7c07b805f1b491ab66d28495806e006483b844b03763caa0e2d07b0382023c00c9077089606ec06c91a303c606ec00c80611b4a021c2a689508377006483b80c307c241e41f783e920e2071483941959da203d619c9074803303d407d8e671b4a06549b1801920fe03ec6d281bb071641e222bc3591f390e2e1f983ed20e241f408f907283771b4436e8195003241fc07d8da501ea399c0809069044a06ea19cc1a91f3a044c35642939db63e72112d3fd1d3e0a948148bd320c906ee83a8225037641ca112d0790d9e48fc00c907f01f6369403080f51cce023c07f8fdf020241a405f844f1202502455384bd0b1e41bc83d9347092a39ea0ddc01920fe03ec08082930c92168c60f419581f6369407f8fdf023305bc83c4019a0f20064838810120d20aec07d8da500c203d47338037011e03fc7ef80d907e63a0c367811920f611640e087908233036407d80f51cce03fc7ef801920e2369401b83f31d061b4436e811926de3e7208cc6d10dba1b3c080906901f6369403080f51cce00dc04780ff1fbe036408c8aa720de029605282a502370d648324119817e030405d845320ea13f442d91c48033040483482bb01f6369403080f51cce00dc04780ff1fbe03641fe907308ae41e41f68e830d9e1b4436b8aa70f221b743a5906f037606f47ce8f3b003240a439582a91ce1006607d80ff0032065493e4019823203ec07f80bf0176381408d8339111e0e2c1128018960b087c7684ae386ba1c7a56bd4e31a8a16aa540c68306c2184ca5f4a738c6644921a5c6890695293e0ef95ec93db08bc48849cf8df2383a4e5d1371f95183e30789ec936b2c145d249a982864b82473c1bf0f2115fe589850b19ce128c2868cf51352122c47383b70afe110c9f780531b81239e589850d19ea26a45f2848b11ce142c67389cb19fe1574ad78d072aca0c524d4cb130a16339c2518b7f18f234241748be5135233fcad795710e7a1daca4b49a99626142c45e8ce692db105c77348e791ce2c4a47cc2050919239e0929201163d1c160d1870491b319f430692b28c5f51bc317489991ce49923f0c4db24051efe18b815b027e1efc1e88f71051225bc0be8dfd202a05a477e43d187c20f44ad583db295a00c40aa8a808f7f056c1f087bf07a256ac1ed94ad0062055453947bf82b63dc44b7817d24c6406478081691c010f4e5cf8bd505d22c8a196c67304d609c4133827304861a4c40887db0f7e0d1c193832d0fc2329c4198e8707a62e846d486090c2619445d343d38ce61a4c40887db194e20cc74383d3142a36a430486130ca2286a1e9c6730d2620443ed8ca710660f4c44c8da90c261824384839b0ca2242c21694771ebe4fba44cc6730d2620543b78e87164a3b245ee8493248d1f865d18a1707a62e8c3398693102a1dbc5938ec917c6124c7228bd087a7078c1e981f903de367c7a789cf1bd51efe00b8e870f7e0a745ec47bf802e3a1c3398693101246443df829d17422e4466890de8f7f0a745d08b9107062f72377c6ef136a370a13cc01f28d509b63df828704da09e4821907d135244923dfcddf0b2637741378da48ea313ac29246a9806a215cad645c7845e23621bac56527c10c4e5718bb30626328c1db850b1196324a189c313195e15445aa431386265204604431386260bf45d9431395c60dd4651896d16aa142c64984a3240212944658ed3024a09441cd8bb3062632aa20cc5110ed61efa1c2c51705450c7e33f831f2b9647c21bacec106920a8c1ba8c0917660d34527813f0bbe311486a8d870d9608bc4148e870b82437a1bac5c711322ecc604822f275e1d343ac82fd05460d34527841918890a8e5d48c3b070a320c15186130c32321c64287e11902176c8c742a3854616ac5fe8375190e1aa464487e10d423202354d2a110221b1caa88b4c86eb0a8c1c295530fc232041ba8c890be71a4c405874f062a04949f14375854616ac3a842a3870a554c3f08c81045e0a8c1ba86a9297e20843f28ad7190e403c9a185550be632121bac37511f2321c56bc2e9169923e611787e109a232021bac36117fa0e14aa987e119022d3456b86a1191240b484092a10a2231fc40888150d8e1dbcaa88375193a321a151c22f070a554c3f08c81054652fc1b08bfd0d4232248f4947d0bb6321a151c2a316991f863f08c890aa22d323f0cc3b0fc24fec2f28bfd06c22d3411a85ab1a8a4cea3f0cc3b070a320c6438613169a146e3a2851a8e3f0d2475843858e3e32041c28609169a2ea411a87e117fa16ac61d47e1969a2ea438f8c810aa21abc644471f8b5a2d3447b8c8718762ff42e585630b120ba45d4822f29c50e161c28c8917522d3438f855119011c7ea848ba917fa0bf438f880b0e9e0c3c1178dbc8e3f0e149508c88870b0e142b58c35236a4e921c2cba9070a322438f87e119025424b198bfc8fc332142ac8fe28e3f2ea41178dbd190208d45a64385990a) (ReplayFast.packedGroup 6 0x301c83a92570b4641fc226881882bf0ebc465907102060f8483c805f20ee00640af9073080e36949d186d50f66139c0b4c5450a723f7c83d8469235d057e1d7907107c241e402f907700320ef471884130f061ecc27385450a723f7c83d818503aa49c2081c10300be3d920aac4bd098241ec8d88f3a820748140814119a36a41d2081c0190a4a040a02fc05f20e602de25292f720f9017e2529079003202dc7ef811920e2232c1f283790c96017c83d847f0a4e06e40f081db03be0cec7ce8f3b021a13040a286fb0e061dd43da83a1053a13a208cc0b71fbe41e400c843320ea0dfc08c813b1b4a0fb43258a4f20f504ee0bd919c82730fb409c4119886641d42278439035a399c05b8fdf00ce41e40038f3b0982046483e804107da1c846d240419fbe3cec0de80dd0032064c1408287205241a40208e9f05521b7c36d922b0dfa2a9c15a8be920de115c832411989820dfc00c864b1202455c83d878309d6117c29591b903b62fa47ce40b7a0f2006405b8439075e10cc7339075023246f40bc8da51e760fb42608139ac5a389a08cc019000e083c0e781d51a9a040eab5907a816f41e400c9071119646840d28ed920f63e7479d84bf231225d202fd33d20e60f9415184c1097a3cec83d81df233d010e02f86d0803300647ef80431b4a41e44a2816d1db23b42021c04320ee056c05b8ed11246103c83e40f9826a036608b84ae816f010c83b815b233a37ca027d3f72949010e02180191fbe056c05b9295009e369205bc043252a00647ef81d1016d013e94c92f51da200740af81531e75010e0278043016f25146d24043808641c40ad800700a24e02027c15b00323f7c0e88157110a39ca021ce6701c2056c003804307c20f8c1f890731b4a41f4140808b050e40a4010906905523a7c68d86e120fe1d2c15d968a8087399c1cd846f009e02dc21e8da5008600647ef80a502763cac36886dd0a1a3ba205bc04f1b4a41a47338b550dbe1e543d087e91d3e5834152902920fe41941108bd305aa0a8483a85ed2d29013e73380d90042013c814907d008602dc14390691d3e1b7c37187770f4a583483f8d1b027241ca06cce6702b6001c045907d016f101c83c877d20e50296226844b20fe217c83d401980320294768816b20f102960ad81191b4a001c026808b075e04440ad81dd2996055202fc775027100de09f8ab2803341e40b28f3a801b1ecc2734007806e399c83c80071b4a03c47ef816f03764af400c9077006e399c83c80071b4a03c47ef816f0a8a03cc834800d01b21b5438d805f016e41ba02fc0c30aa64e5a02ec3ff20f900de0038da520f202fc02f805d20e202ec061800d018200dc7ef884320d2001c6d290790376006483b8e2727fa1b3c36c82a9054a1dc43d2902920ca4b049de907f0bda17f4b4a907480bb02ec061800d018200dc7ef884320d2001c6d281bb014a4ff415482a52052419402e8d250b0a41f207ac44720e902960038da520f202fc02fc15b128a05b45824037800e369401b9079001a06ec00c90770a8a3a0c36886d90dba1e940dd801920ee036405f8e8b014611dc768844701e9001e83c800d0376006483b80d9017e03bc07b8e671fbe151402f9071000e06bc0d48ed11f3a0ce4081907509d6111c77c8d1e800f03bc733801920ee017c838800720e603e483481bb1dd21b8c3d2960d20fe41f42038cf880bf001c58f9072800f006483b844901ee3f7c0778e6720f200340dd80bf1ede1e843cf926b0f261b747458ed100be001c1e684c11e7605ec10f405f81de399c07b8fdf1d163b4406c80bf0146017c0d484eb02063e7202fc0d9017e3a2c0518e330329003600c907720f6003429c9078801b41ec02f9073038a399c0068fdf01ee1ab2006c08f00ce006483b844b0376036400680a5003241dc22581691b4a03e483482b9056a41bc83289510f3e1e4c36e818d20ea0dfc2fd8456831b03042fe8e9f277a40a20b4c01920ee112c0dd80d9031a00dc0dd86d31699029683f80a520d203e46d280fd1fbe019c0dd801920ee02fc16b847d102e1e843698e2702b605a4402447d814a41a407e8fdf01f2369400c9077089606ec06c8615031a06ec05f926b0da638dc7138f3b02b605a60b48b0485af3f7c047801920ee112c0dd80d9001b003497040a5811e019c00c9077089606ec06c82bb0c82400c675879f0f3a3f7c36e814323de03dc8378f9d1b4a00dc05241c580be41cc033907b0376006483b80f301e241a47ef81c520ea025416b907f0576190467542d781de369400c907720f606ec23e82d720e111f6225940485af41d404a80f11fbe0704079906901de3694033801920ee06ec16b9065056a1b0424a8cea85af015c83a80f301de369400c907708fa0b5c9908d2485af369416b902888fb006483b844b0376036436786d9247e1e94965847d092b163c31f8c1e838b071436c87a50376006483b844b0dad07160778da50032071483b405f803241dc83d844b00be2c4c83a84951cce03bc6d289510f421b4c0e2c4370389125683d801920ee112c24a86e30f4a254224ad07b00be2c4c83a838f017612546d280f901ee41a47ef82bb056a41fc83285fd239a3a7c74590291da2579c110921c96ab1b4c7124b13803241dc22581bb12a21e843cf86d30f262c4c83480f301fa03e47338fdf1b4a)) (q (ReplayFast.packedGroup 6 0x4bc27581a7217a3e72050c0a10213003425b40a1a0f604240508da520fa0784003845f1062419406c8281050e40a4834815520fe192416d863926aa4d1a0aac21701b241d40068ed10bde1cdc058c4391ccd0286084907901420fb41fe90728143038c0068ed1007241ec0f080070212117c418906520f23a0c36886dd0872399c0d780a10b420a9c0589068821341e406c9075001a3b4400c9077002603ac2a28e670212369401c804107ea3a0c83886d901eb1e9407a41098026399c83c90770a8a03ac83d800d1da206340aa9073032641c4084887c832741f42068193032b0a1c83e41938026399c83d907701d641e42a2818d02aa41cc0338007012e1eac83f80d920ea025483490030576190437287a306261d2c32982f305e20a042ed81e7099a40a20aac007012e1eac83f81e101b241d4234815501ae20c415982cd20ca41a480186410f462ab43e190710c4a0e1c200934a831b41e41f083ef07d241c40afd39920e5055606c80071b020784418946c82a7203c55387428027003476881af002505167838524823313ac218411787c6112473484c90e061e1c9a84115801a209a084c7770f423dba06cc0d91cce0034a9340db800e07440bf808b003a054a06cc00d01b2036a081c981237625d206dc00d1da206d400940d9886612da03cd62d00f102ce81482a920d241f40068ed1007e00641438da501b649a2009c013022902c613d907c8027004c140907c802741f408a9029001a3b4408181091f3a02640838f3b002641dc070803f0032001c143872120d205fc154872b20f23f7c37085451e4e02c43a580b3038241bc178907b0f56036208acda5001a3b4483b80e1007e00649344103a0ee03840068ed1007e006496640d98c8241fa009d07720e2004c1f79078802741dc8388019001a3b4477486df0dea0384a0680130e9102962e891ac810b3a2c733407d81d207f202fd34100f1010e0068ed10032077c0ea81db1e763f7c7ce81a70dfd01069d192c3180d003602f8041008641cc0068f3b00fa232c76c854d03be485a03ec04320e6117403e83d7008641cc020908280fb121402f400d801a010406c400d808641cc020907120f200341f780b720ed003602190730082017c0068f9d014a01f46d2804d026a12bc332866d010a153423480890dd101f67ef804120e241e402f85310032001c03e86d50e36363c08b40a580be001c081907b0a9241dc08a8da5014a045e9258e66822b01340c28134820700347ce907900be14c400c84bf033647b2006c041001a232c0d2400d820641ec83c84bf008641cc020907100be14c400c8fdf0a9a04546d2807d001a1b5208ac4050545040e02084fb095d01f601e8e8280870104838907900be14c400c83e5095e045c0218f3b098250943d8923f24922cac4808be920f60a4c83a4043808212bc08b907106f241e41f280191db23f7c325907b2d0205ec6d2803d01c6010c03c4041a0f2017c2988019000e01f48398067020641dc21c8e67011e045483a844f008204646d28e2701b604e436786d5097a13040aa871b20f63cec22f854903be3f7c6548d8f1f3a026406b8f210566239c8374119808201f4839810320ee41e4205813b1e761304151404180fa41cc08a9075089e040c83b84391cce023c033907907c20fb46d2907d027646748de8f3b0982010208ac103086641da081c07d20e641e41f481151b4a039c08180e720f20fa4224925300bd0456839907907d206541d782a280fb016c83c8007070e01f46d28401011605ec79d8169022a41dc0d482a2822b01f46d28387233501f603e83fd20ed01f608a8e6700fa029600c907907ea389c36c87a50daa1c6c36886dd01b6017c298847708961134223907b20fe41d476d809d044a3e748348d8f014a3f7a08ac007249501f61c3805b20f2017c2988019000e00bc01481050222044c79d8f9d03860454733843920ee01f40b481450e061e9408c8da51e3a022a08cc43920ee41e402f853101ce0fd407a407d80320f842008da501ce01f208ac38700ba044479d81131f3a070c08b8115020a41e402f8531003205a40a286fd23721c6436a8d8f1fbe46f46d28e2707ea41dc83e845d0b4d040e08187a081eb10dc07a847680fb10dc03e90748207369400c92dc80bf049400c805f20ee41e4081815f20e6063479d81a9035a36940738119070e06ec5238193175a2b6c0f1816909ce1ec43d992490daa2fa47138d9b1f7e06da0b4c4bf02d106ee0af907302320e1c02f907720f2040c29c8169a67e41ea08cc1ad1b4a017c83b90790206057c8399071119605a400c93a30db21e946038118835b017c83b90790206057c839818d1e7606a403191bd1fbe03ac2a281bd12aa41f425282871a3641a483f9003089a0aec35e41a980c60fbc1fa907120fa36941408287023e46f4814906920fe3f7c076844d057619042a281bd17c2399c21b86b3012a41d20c6c10320f2017c83b8007031a0fbc1fa907120fa3694256817b0965063683c805f20ee040c0af9073035241ec29c91b5031906a69cc88cb2385063683a907b278e322c85e8d7482bf41e402f907707d2040c00382a3097a130483d8f3b03be14b423290ce820741e402f907702060ebc83888cb031a41cc209815f032b13040aa817b1e75063600c84071b4a4e8c36c87a502d2) (q (ReplayFast.packedGroup 6 0x2ac21684290a7e0e540568425083a02c4327922d0c1247fc1158229044e0a54296851103c2077cb0c93f5002e19c434386a7104224743f285f4816302ac216853f08660e5425740ad854254bc7b440ab86ae4e4a050c1cd06cd02168158eab041101e623995c680bf48140fb405d80aa0edc09984a5008f4a1c05492a50401010e021890b094647dc40587d311fa129446593bf1da60e6c5ee947f0e120a74419887317c5010e48592052b85010602991d68073005c18b8833141619cc950880b102220243e987e50fb61b1c8c88039142a51442ac8041142e1864653943b273e16549c28d5308aa0dfc2778ecc808320cc4f892a110161f4c50580170fca20443638809232200e450a94510ab20c8c50d80172542202c4198a0b0fca20443638809232200e450a85590ba220cc4ec850d0996284a01cc9f1108200e450b868b04ba36f4a848563047a1824aa891b714360d742e28eb10606223c87d8344807320cc9cf93850a22107427793c7142100b61ae802d14120d84505402d860600b450e84a313863afc93e86630ad60cfc1968344805b283c0168669138649f4271402d8cfa10b412495110c121a9c28883570a05008633a88c90b2d006601980210481004e5618613157d00461b094be801b4ecc3a787690cfe0bf43a687a70eb219842d594e31b0e55bc8e79471058a0b9c0e584c508b214dcabc40098012004408a805d20e10026008801307ae0e44004800d0969004e0049071000e369400880d920ea006422e846920ee41ec1f893a300820a8c367851316a500260038da500220e1c1fe83d720ee1114234907b20f20fd429c8042800f41f483c8011021210041c380091fbe001c028808b02fe3cec0b4800d1da2041c06c9075002641dc22380950032047c140828720fe40a483482bb01da19043c0928103960724832907b20de11a44234013816e0046009801120e600247ef80d920ea00347688019005a41dc02391ab1b4a299c01c80e700f1011e0169077002600247ef801120e6036483a8531008e4a5473380e1234a0f8406d4047805a41dc06c907520e6113c6d28a67008500b6009801120e600247ef80d920ea0064023853120f200b402f817f1b4a0fb431b890080bf00244b78fde805b00b40048fdf008e41e4009801120e605fc6d283ed090a0a8a023c01300123f7c00880d920ea41cc1bf800d1da200648d58da5007241e409c83ed1cce02b421c877510fa41c2009c01100123f7c009800703a20832009d07320f212f483d80091fbe00440e880d920ea113c298854920ee0fa402180131b4900b6442802c8087003476880190072039c02f402d801a12c2009c00d02fe24340ab4011a0e63cec4b080131e76036483a9073008e240402186fb0f2638cc008907b09ea3e740048fdf039e072c0068ed1020e036483a844f012a006483c810307d241c483b907d050e10e40169069208e399a008d07301b241d479d804700222402027c46d2bc100460048fdf1d72004483b404381b241d48398f3b06fe113c009800d1da2041c0338095003239a45f4962320f63e74837907d050240a4022804308421e5435a82170235010e00380990f5603640214047801a3b4408380d920ea0dfc2278019000e1dfc3c18793237210847348be92c4641ec7ce906f01321eac021c35928d9004e79d907301b241d40068ed10032369401c8043008e004c48040479b4a41cc1f6907880873cec4b0907280271e0c3c391b90db202acaf4401187d241e2004c0110026399c004907100ae001c05440098022004c733800920ee14f406c90750032010494a8da480230044084402d8132001c15980d708c241fc16382c1023641ba008d079002200240e080190a7600b40ff80dd016100b638b86dd087200340428ed08023003476881af0161002606c907520f60024227844720e641dc08a88ed20e1002683d80090022063483b4011816641fc83c80090716369401683e1014241bc0df907b03c6036483a8095001a001c08a9071233a063c0ef9399122e41cc8328b9500ce1bb483e874b05020a1c8148dbf20d10026059907f014241bc0df907920f6036483a8095001a3b4400380091b4a00e40718e8302be1b545ca871b122e004402181db1cce15147ce9077034e187c21c9070801302cc83f80a120de00b400480f5057206548344009a0f6018c00480671e7641cc0aa804720e100b683d81e3001a03ac06e80e920ee399c8348097005a077c0c7804e81eb02cc83f80a120de06fc06c9075012a001c3c88715002249347334011837e00347688019035e004c03e801120d102ce050906f037e41e483d80d920ea02540068ed100321824163811520e203d4733803f01ba06bc00980b302be23b4839806706fe4914944826d0e2a01f4834415f80c2066a059c11520e241e483d83e1016636941f6815e816703d47338013001a3b440d780dd022a41c4050906f058e06fc83d80d920ea0254476907300ce1b9c83e86dd050202cc77240f5822a41c483d80f5031a064a07ac0a120de0b1c0df907901b241d404a800d1da203d46d280610072038c0cdd2211d0503d608a9071014241bc163907920f60554839806701ea064e21c907681eb036483a809501d6151407a94bc82ab10049cc404781b241d41bd800d1da2011c00c83a30ee61de43b886f7083e) (ReplayFast.packedGroup 6 0xde41bd910b0f764442003c1570ac6005401d8289000e41146b395eb1d0a025ca52804b060d00ee6d08df71b6a359c02487250eea0e941bc837b1c061eec704401581ca00548469031009201ec3688775074a0de41bd90990f76427200ac2b70076413c01e8015105900ee01d80691acd029e0ab85630aaa06041a382850512434c81e8dcd009219143fa87f70ffa1f9440687d50ede4a844b88c47195a15fc0538a510be20fec1b2836323b234620c0d0c904de06041ae9195014f311c053857e8103158c0b486330b821a842c18081224a09dc87340818c661704189912504fa099c0c692a1229a3864854880b007a20b415b874f0d9e0874040418d988e0ba45ab418b82ae4c0c2c585870b9609ec13f82690502170431980091bbe432487f803d105a0adc00ac6cf0da249043ba824b002a0e920b4d63f198101e60ab893f120e240c2ed85df0b960c4c6058c05156a4a8440886c70c26465486587852882143403c415f81da112c4d4415782ae013c2df8c8c82af31040ab8967194a057c6968c9e82bf055c6018313130a2a020abd481194a055c64b850d15b9055e18986730d2620248c888110d8e14c44ab895d12b62b742858c8d02ae328430688912a5a555c03c864282af128c75f8617138615c49214155984e0d8463241398aae184c4108823104a1f4c3ea86c71a4e0fec1f18642823f1a0c309811a82071f546d6408582722eb40428bd5173e0f4c08f8bd102062a045c74103820647d45eb4139973e02145ea811f17a2040c5eb8b23027219ec3099597023655441ae8b8f0fee0c0c1a587d504860ddc5dc4139973e02145ea811f17a22c8c30987eb065502160818bd70bca047c5e88139175a040c5eb80850c522ee467883c722c64f245e2413982062f5c71793fb171e2e7c0818bd70fd6564c30485e2823f02140818bd7023e04e43438e2b0b9a4da209ccb9f023e02142b5810317ae17547a08b8f07a65304a888bc4823f2e7c042810317ae2c8c304862717aa0f4caa887f30ffa46443b790df171e2b8c1b84085822a2f544198085023e2e3a08dc3612b2d02160818bd7022a0d2409c8bd510662f44305811b14e617a43198bd706922eb45e78bb901ea3c2c042894907de577209cc1030d5e2f5a08dc10317ae046c09c8b8f06923b7209cc833022a2f5408fc3d3290a2e7a08dcbd102062f5c2ef811517aa046c1a48b8f173e0f4c540411b97a204545ea88330c1629ca084d17b052e5542081c10317a204545ea83d30f09040eb0b8bcf053a04240818115809e460a084c25d0d162c8c2b58ea317aa2e7c1e98673254251f4aa188150c121a941ae876f1e82170c75883031d924e242eb828503c64cfc720902082072f5441983d32aad0386070823505d20ac408181b50629040e3a7876903663b22070c2350e7a1cfc8ef876d14920c5206ec04f0a5101e622582b901da26a2016c0dd14360384506802d0206284c2398109142e1a1c2ea8a0f250a19f403c91d1106618242b58463186a227c1eb41098cf6038450680dd1436040c5098473250a534a081c02d01ba34b4a408a09142e286c5058361071a570469a40f58c263f84073d54f0c85038601680e1142648147be40e1a426121482e8a170a22038450a85dd0de60ec430d827d0d45038606e8a1b215620843e98b511a4e0ef41cd928c81bb27647cd88410916037450e854b0aa6179446840dd8d1e00b201cd47709464fbc02089c2805b282c50e8039254220248c889f11dd619cc0278043005a550a06dc3b327be016602c80f8816f02dc228845922a902de8a8845322c902ce72f8e59099238f2058c50b15c902b655b92d50ca902ae02c8134814f19eca5f4057a1b6425c7ba9019226634ac700404f809e015c0538547016d015e02780ab0032062c02b842517b60e5405685d10162088c05980b7aa023492058c6671bd902b60c58057009e02ac00c8bdb084a02b40598dec815b088405640578316015c8a29141090602c202bc0ab289e013c2e8827b04d2128ca8092390a0a34941a980570c920b747f940ab8156518496788648157013c11e85db015a128c2ed83ab009e08fcafd884d10ca068c282835b084a078437c82bd139d013e0278547201e176c23895470cd219ac3318569015a57ec48281a3259e14141ad84250866078448d404f8156013c053c42d1b321ccc2d786050e0a068431585a51fe6029a027c04f015602dc8a2935701b60bdc17a90cf1fe6120c0d080dd272e140a06dc0ab009e02dc8a293571ece194432b80db01ba3fcc16c828d051e2f9c90040dd8342503c91c40db891e1eac16d850303423fca05bc5d1009e02dc02bc43f0876015c05480f322f102de02780b681b312947a840b78916120c0c580b189460512027c0ab013a1094214853f09fa02cc058801f061254ac6fa804f03c21be432a848b2bd902ce29f809d0cce0d6c0f086f90166013c05b40b1815614fc27e8429084a027405880b303c20d6c6fa80d90772174429180db088653349f740db890e4cf465a85b881b3174463e8656816717444e786f92c3502c61cb853f072a10a404e866f109a0ee446540ab815610b421280b10a7e0e541a880b30ba2109421692f9016f4aac32a40b38bca1744113809b2a5e1be4142944703be1a32058c0ab085a109404d853f0162148c37c84928163))))) (q (q (q (ReplayFast.packedGroup 6 0x8fe0cd82b3051e08fc2868854847f066c149823f01090a4e15981ef03360a34048808f025606dc38991df28aa14344d793fb121d0a3e0cd82b3011e024c9e1873f0eda14344d9885483370a340cd828f05260ad415e948110890af6146808f0336024c1478293278634b4156873923220e0a15ac08f01260a5e9e187410ffa0d3493984cf05590a4e15a82bd052e0a4a15ec08f01264c3215ac2b5123e38bc42242b5a7f6462c430428f83360acc1468091011e024c0f7812b051e427c0db871323be515415a93fb1146244a15ac91f0d4226f20cdc2b3051a066c9fd82b511f607bc147419b85660a3446b82bd005a07bc14788fb0bca23940cd813f11c2136c2f280a717ed0af61a692731c5e0ab408f88fa856b462c01642b390da0acc15e82b511290af615e8881011e21d4433809327861ce43db8091012a13dc43f42bd811e21d4433809327861ce43e4873d23be0a3404a84a3240204948f593d910e2224ca7f909f0aca222a15ac867051a023c04988a323ce222c1568ecb046a155c753873c85670acc4408875110e219c0478093240a21ec027889527861d043fe95328567142444342b191d2142c436428d91a60a344a582b113aa023404a808f01260ba49e187390e821f243fe93d913a2566c2ae428d851a226a158c2b1009e2672158c50b11350a9e0478093139a4f0c4a142a59fa23e942c98fc28543164c727428f811e024c14740f3811a035c18b80910126388c7d487ed01de03cc19483271ac50a5e75785e50bbe26f2149c85911462182147d3c32ace3b22146c50b133909b613685512542204440a86c70ede2a7c04291832b0e013c557427b8aa20212136c55104b7143404242519246467425a424d80363b0a11fc50d10d908f602d82508193026c04e80c701923642114c03b1769025e2f58097045108ae7818a5b07e22b42114c5eb1621039607282b72396359a107ca3d1a52083a113d0bf21d60dbc7fe422589f63a22111c96f26a6153a10bc21709b62ec210bc00d09ae3002107cd5902de3cb2106cead276507fe1fb95ab14fd07f68ae94ad22d907de0ad813f078e136c1e88f711fea3bf20f6c2b71c3507a62ef8cbc804f009c1eb41db8d161b320e8c7df050a257a0e2c8cb10f1011e2528055076e04cc46580468103055c26f81c480bb01740e8808103b619dc26c8693101246440f481ed29c20e6c02f8ad910f2236418941ed80be2b820f4c50b09b2017c0eec5bd1755076e02e81d103b6142c5db855116b1076e02e8aa30aa22a3202ec1d103b6077402e8aea83bb142c02e8cb283b7076c0e8808109b20774285805d02ae26344c7886b02be338a0eec1dd11062b642f08af483bb01740ab83af0af25714586405d80ba01620edc1d10102076c26e84d903ba142c585805d13d5077664883c919c1076e0f68aee83a348140e888cb03b6077426c83b7199107761db815683b70744465839b2402049433992a110161f4c2bd865d241220ca0e8c1d103af19cc47194e083a3481446584a3289e005c950880b10121f948c889cb03a20eec6f881571e3215820e8c3b702ae136466340818102137c26a8edf240a0a8a040c0810d1e513c90088cb024a0e6c90282f9193602146d1917d2066071485283ad045e19c46be41c5a16e055a040c0811dbe1dec26c8f33205a402430c860d160249d454b40818a6640248c9877b0ce6142c26c86931316261c69b88111012057c3ed91910806020487985cf160100de89d81f1006d06ee6c58d571e5d06be0d789d713ea07d44fe41af9af2184454441ad816621bc1528fe91fda132478f41a9a8a220ca014c02f00523c720d3c2fd256e47aa0d2c68f23ea1fe41a485df04b501661db805500b242920cdd317092224f4909828311ea152a0cad14f09923de207cc1392055005607c84b6802327e40068011140a34b4a408a0113e600543e8874d1a4e064e1cd88c1096d00563e38fe0802317944fc867d0926501c16f860927f627d400889f2801b00340c98312801b00b400a8a51001a055c2a889f6801b00345268565032a08bc9f041958aee0054528963300750056518802d002a0d840ca81571aba27da0cac00d149a177c4fb80a593da3a1a00ac9f7005a28841818689001a293401d8349046a20ac525856b0baa0052006c02d146200342bb803b014a0c4ca4282e913ed0296052800d0aee00b401d8a31032a177c0cd86090c321944525827725fd066e33f82fd0b56437c008822f10460b7c238875d114a32ea052c00d0aee00b401d8a31032a177c0cd8313014a47e452586630c3236bc2c4419b85fa0d843069485049a171c2d5400d82ae15640168195109e212c4fb82351462003451093fb0626183428d419594a2213c42589df03260c4c0afd2a10c1a555c408850d232a40b415c86c702be190a0c9c9df009e271a0c7d4931a3901f60df807c831b17242d6418b8ae63a820c0d51d198105a60218bea827b11b431640a782b604f204bc3e103d1020633d886880f7014c263407982223a92034d46111e1012e23090c4807b084432f958a8077055c1db8006802b1a2c12e8db0800f055c0b4818b0ace001c2ed84712a8e037400a9279088100560eb8656800f055c03c81690316158c35083130b8218cc040858d014e001c13a82731bbe43fc82280e5009201ec3688775074a) (ReplayFast.packedGroup 6 0x4fec6098ad7189d057e0518cc716be15fc2a88bbc81472d7c0518c4f16be2ef40af86a1182606d4133c74d0e9e46443b4826684d3177c75740a38afe028c5de42679daa3a74a3841b585fa0c3c18893b3045e04946998cc682bf3d8c65f40a38146128460940a395da23fc950880b0e9e228c66780a3062a0494699800300a9028e95088150ede08bc35c8a5915da26cc62740a181da112c116409f8cf6184c2ab87d70fb6264c6b385968043184c2ab8317254200848658785296646544088d670fb61b1c39383fb28821124076829280fb06fc15c807d0e3602e201fd03918dd00c612e93dd1a8d001e461826d1349000e11780030e7a1fdc0848007052a0aac15782e305d6027c1178003104619cc349880b0e9e0c3c18a865d05fe06d401f8030813f08bc00187f70c861824a8480030fee19cc349880b0e9e0c540da9441159d00c6339869310221f6c04f831708de190405186df0db61c9c1258597129e542449d91b7028640b2003c22f00061cf43fb8551062e20e49a286090c8a190c17182eb08de001c339869310161d3c187831505fe028415781b5007e028c36f8727049600c42c290b304ce419a050c22f00061cf43fb81091072182432282e3014100c62b28e290b0e00ec68d828104d20862003d63f062e00c41c78e9107120e9c13f828112be001a050c5ed045e000c41183170ce61a4c405874f061e0bfc14d87350ec646dc050902c8007477c4068002800300040af41538002054a16bc001266d0b3e0008dd4859b000491842c180020f3a15ec001154d02d600080b48047000401141438002050a15ac0012af10ace00092968563000469842ad80021aea153c00124790a960008e1e8543000417042978002541a149c0011ded0a3e0008780851b000435840b9800202e2121c0010f2108fe000926e845b000437641f180021ad20e3c0012445066e000881a82430c4c090815703362e6458e82e91542555c28588330a8e2eaa0cdc121062e00ea090c58f06260974758800906ba04845cc83b51639048600083130aa246645a08673232a3bd43628eec823b0ee43b240bd9a8602f208bcc6b272d044611a9459275d03e607c81f103de315a07cca3503ea2982079c4db1aaa37f409f83c7183902be5e58b690aa2338a054c2cf22f5025632f87ae812736cc70085931c310246169809b108e3aca047cb170c1a2c52046ca4114d600b445e8a7d009e2a0c4f780e1140d00960dd816502de356a007ca5f0f99002e1e283cb0545000607c800110164a82001d47b061d000600092a101f10006000873b0336023c04988a1278623ec02782b0800308fc04780930002000c1dc83b71b4e349421b8e7504fe39ba001c74f000208bc6f98314800308fc00083b90242002c216873b011e024c001400b87721cec04780930882014c9f7800380063b2c45c850b10cd000e4c7850b11150006252808d0e9e0a3440887db051e0004046823f00060a7c4dd4001811a08fc1468003053e00d43b282fd001602bc0488095024a044c0888315138603cc94c81c701524a54a66921f018600047c980251ad63ec40b1811c80030444089823f001e000404885fd0bfe10dc9f095c904861a2c2979257055a0a4c1528117045a3f2478d8fc71ae213242db41178cb6197408b85988527066c048832f066e3e3c7da836f1f59045e0058091054a3c347cf8d611f423e2c0b18116845b164c6b48f911e261fbc7d740f3811a08fc14f80350226237c07c868f0122023c1998e4d0bfa17fc1a78e551e7e5724156832f24ae0a84724400385fa197411f808d00060a4c0798e230226105c01a93e1045a090a149c23f011a024404a80931f56181c089841681e708fc0468427086e0484121822d006a044c054921f06b603040794243852603e2001c2fd0cba03e40468d330006090c21b8921045a0a4e14e8912848702540499035061a3b82001c08f0126398c1868002845b03e411f808d005e1d1c2b9822d1696090c156860900410a3e40491910e9e08fc0468311024a34cc3618669094e1d945a586090316066c07c829d21be244a146c66d05f60c4409295850b36213211fc28d01f20a3c11f93ba851f0a3407c88330aa22332146c0f9051e4a84405873b051a0a9c466428d851e26e4451804f05190a3e07c828f047f1f9c406823e851f0a3c07c801705260ab43458091012a0a5c4de85632542202c3dc83031eb2265c27b8982852f03e414982ad052e1964349880b0f7223dc0488095009e263c27b8978852f025404985f685270254049855f0bed0a364ca89aa8337236c0cd8947115603e404780930aa224dc146880b0e760abc1178dbd055a13e41ba8942851f03e404a80931f2a4a82146c0f90d2619dc494423f80ba1a5a0cdc875009e08fa07cc0f90336212445588db0126023c159812b213e060449b419b81f20acc0cd823f8a1624ba0cdc0f9051a38bc4a38e2d055a232c1cd92050c3a249449b8949125103e60cd88a103360a3407c88cf047e38bc41f423f833603e446782b3051a024404781ef025606dc38991df28aa4fec45340f983360acc1468091011e03e441f81ef025606dc38991df28aa520445340f983360a348c588a7069a3abc49e92730bbe22c4156836101f2231a0cdc28d011e024c11f8297051a08fc0cd828f1c5e26ba147c50d0565)) (q (ReplayFast.packedGroup 6 0x87412586bf0e49000e0538aa5014a228c57d820915f215949f08003151d029e552812102bd01e603c8ae709b602941f0815b1a5a140457b83c7220a1efc7f84079814e06a403c84b10cca1a7c1f0815b1a5a0d241aa955901e501e60d480a5014e0f840ad8d2d00f20d04079d48101e63bcc6068c1d09b60f1c882869922bd03ce095869f0d36566414485df038a3bcc6068c1d184203cc4a483f101e9071660d8cb303ee337a0d4c0a7025634b462d81570ff231240fb8bf082af316c2ef948118b22fc4ab08b44814f52045db84db02b62e3409f925b014e3d5cacc86991f05029e5c68b9d01f22edc5c6813f09b60f8405386a281f32f2c2ef85d5178e2f2409c8382814b460c0d480a527f607149eb80f915e62ae44f182fd06c2084457340f982ae071407c93d71de655ac75d41c5835238bc05241a9835233740c08cd504da2d8a0d4d29f030214346e3826d151d057e081829d18350296052815f19aa06a462b808519b62d8c1748911150208bc6de8cd682bf02940af81a919b6315c0428d3d1aba3bfa052c50d014906a60af8730814b057c5648ab915f6029457e86791d7a1dac3188a8e814b057c55c8ac915f6029457c948505d22a3a052c15f15f62a9455c8ac906c2029457a8d5d151d02965648aa50bbe0294547415f82be2a5c0d48aa515fa2b240e28a8f0e3e2bdc309851b0d422bd20e2c35d03522bcc5648a97151e0ba41b8876723224a6c57341a982be2a5c0d4850d16c506a612d81a927ae143407086a119a906a62868cdc82bf06a40e280af02be4f5c77f80e11b8d07165528af50aa22a3a0d4cefb254220543b788110d8e06a45648d9315e506a62868577254220443638c5719b6133c66b818d19a9057e590826d178d055e2868c188243128455c410382060c5c14e801712722b346268ba1106e28e478e8573053e09246f741158ae600bc00f8b4a82070c5c00b829d0cf2040c3498809102a46440af8aa90a162cc45e34103862e040c1b08db90cf23bd49e2851103c6507c18b829d0d1e2c3408a816882070a741b08679002e1a4c77a8809102a46443b781032a0614545988af4820719e434988150ede0d846dc8aff28e2040c08ac1b11b4504462868103822a33ba073c0e90382071a058c3ef0019028615d8e1a813f07841b6403b8c3200ea024ccfb0c1a33f201dc6131a0100360068d2d0091003601d8c43013e0124006803b01421994338868909623014092836123d61d343a791910ed21aac74e83728143012434f803b12c62b7c2858c8f2402128c46584a51da64efc11e834d19e5027e024803b1a5a2eba006c03b001a027c2868ade813f00ec64c800d801a1abc024400d801a291461f400d813e01244be80a115b602147798e2d001902864be80a1001a07e41c28eba8143027c7168048813f00ec1518c051932310c28b897315bd00ee01d80b1163900ee01d82fd0162027c5a0831306c20e0c1c688210e9e0c440d88a8a807702c404f831300762d0204fc04f0fe100ee309803b0206019404f836506c6039ca67899305fe1f443e9824b23221fd491790ab0c86028432240e781ce0d8c1b280650aae184c33d82370462354c392872d0e4e1e1c11f82ed0c8a1fd43fb87f30fa61f548c88d2707f642ac1bc9351051a130c180870681cf155c309867b02222d442ca844b01cd0446224845529a9027e2ab861328760e3423c8d3510462094074809f0a861f5439683fb0f4a589a081c5570c2602c433d84810b2e0d8c3ed87d5104a1fdc85586430c8a14d422582ed08ee1e744568142816302c408883130c26040c090810302220c4c0588bed06060124344803b069208d441541218a3600ea081cb990cf602c408883130c260ba4a5f835d17120c0c08181570d420122081c0490d120c4c309867b2aa20d243fb810306790446058804927f6013c4bb40b1816206040ab9561173102c6024818102ae047c18985e50aae04440588609280e214a058c18102ae155c0888049023e0c4c717800d2b2607bc5504049816204840ee822902ae4a8440587d3048206a4419947f00924a8440587d328fe0e6c404919110221b1c3f282a3055e0714189424181620484114824102ad0abea3f860d2a92236466c42418aa21fc4339920100ba4a8440587d3024a482c32e88e30af508a6058812103ba08a42bb84a1007508a6451831311ba20cc0008aa083bb07741148317007607740ab80850a120edc4658baa8453048400b80b083bb0774058412181620604090815703bb09b43fd4121830208a405881570192048461e850b03ba05e625186171a1e053e11e8038824302c44b3815705460d1c12081210bd630f46589109098212f47ad9121029e05e42a9900525aa06cc45488ca82f315240bc92011d6d09060588967068e04848e04229830202c411487fb11662a2c285848b0aba2d3a114d2a11016055c3a28aa10a16013c5d540b1976a2b945ab8c4701620c4c07082290162311c1898b5713da02c41898c4701c242940ab40b1809e02c464a401b8056006cb1f8240855700ac00d8240852f45ac8b984f51f990a4e17e89a680d34b3c03441b585aa4b4431e415fa1be3b5422c836105fa1dbc3ab86cb06e20dcc9d791cf01d2070414b40a3977a028c6638b5f189e057c66780e115d9057e0518cc702be2ef45af82350bca) (q (ReplayFast.packedGroup 6 0x4a84405874510121ea48c880010a162a8c24d85192ba6483445f8aab02470d7409b952880370a7409e801b02ae09b40af814b0946048c710804f04a6185c029896c82bf513c77f415782ae514c064415783163c7200dc29d045e04f400d8577068e22d4950880b0fa6055c1368551296616042be839b0aaa232c25784b700021994099850b11f216a45a5862f1555055e117829d2542202c3e98303296615f48cc8b270aaa2a14345850b1eb200020a7c443252a257a09ec29d060615dc3478017027a00040a584a50bb20d1c02e91c104ba512c85e8fbb09e613c488791b32235052e1368efe827b005c14e85770d1e513c0278e21068e01748e04139802e029a084c94102120002090d36d100504266398b0f021207bc53e8b79161e270425192011196013c68282e91e621294666823d0242340ca428c3282132f7c58789c12a164c44619804f1e623334090810924010486251800d06060d1c0918ed300d615fc68b894c82132de4587808d18e607bc251845b1382013c6828109029e340a084c60d065503e6514800c81eb0c94209800c81e7142c06dc9e10936036a008c01113fd036e4ed89e113ce27a417e86850b6102be1268926815b08d40c74087809e000202ac0551736060462680870baa028c5a1956129022fba043c0550ff2021c69680a2810f2fbc5cd8181189a55845a1405597363154950880b00aa31343a28b4280ab315400b92a110161d3c5cd8087146624ac35c822f062a049420a8054810f2b1c2868c4b010e31345cd85511685021e56388a318a6021c34b88110d8e142c0008017076e09140538c51031a0b2c051408782b6139485280db0019005e00b91ff0cca55a202fd3d11821005e02f9205253e0ebc9028087053a005c7148dc681572c3425d8b0a812308d440f40899fb63e2427a8fd6810f0ebc04488cb27ee1294043924b250d022604480ab015a121493083af00720242056c089075e108c8e992610156024600085091b8e09ec77f4089875e57f4044834727ee15c40998f1d095e12940438257298e2efc925820107aa109c98a80910c0502ae02f91f5240a4a7a010cb7b170200845ba4087875e021c2448a1907bd029e0c0829d014e040c5fa40a78206005c0068b371822136418c88110d8e029c61895510c26497c30490bb1859029e027925e814b04e485540798c1a20ca001c4e1001900060528001000601e430e8ce480f3029400080a719d22bf4055807901c22daa052c0790006462c05380a518422ae405582691836038459940a5814a000c055807904ce47ac09284b1069a199434f40ab800600045e6918b171a029c03c834d1d5e24f407c800c814f000405280031c5e02ac0538347133e0df4006848b2912529c79b922711a2280c14380ac8157000405280031c5e029c12e85d1068e267c345856d04c216ec09e854b28c6218c2a740a7800638bc03c80a5000235dc611407380e63c7203ccb9d00060004630834d1d5e49cc0ab4075876e4efc85284b7094e09e41644003800601d453193bf214a0edc25380ab096d01d60528003146a00b403a8a2500f229a4057823529c616ac16f91e080f3000c0168a350002029404689e301c2017c008407580060004a40808c8003000c03a92a1101601e43a289fb0ce601d414e92a1101601e43a280a7233208bc45d82370e9e15dc0818f1d151e22dcb1e834704ae00240c58b6700ba538481c8001073a0ab2053c0a5014e03cc78e9453133103ce03a92a1101601e43a280af800627ea053c0752542202c03c8745000627ec03a802b0aee029403980ae80f3029400188eb005a3c7403c8073179501e603a829d11d6000c0168f1d060a01e403a8021053901e65e4868b04be000c0168b9d053a4a8440a876f164254c41ae92ea80eb0294339800300ea2e745e3802d11461ae45e5822f0d26202c408873b0d8e011c0848b2080eb19cc001807513c62bd435c822f0be501d603a80a51146000c30e8a69146a27ec17484a1144a06343c28a6480eb0294001810302be31644c8898d14c64a8440888150d8e1dbc78e821316ca01cc6718ec923025544a98834704ae07cc0f382b3058e0d0c00440738bb2522471f811480070294001805f0019000e03c807300ea33940018c6103de029c095815b014a2dac11a83150ea61d3c3eb876913263b242bf8ce90173343c2e8848b280e45147ae804b086101d6001807900e631840f780a7025602944518ce9214a08bc18a874f0ed23b245b540738006029c095867309ca03cc07a81ef211639ac871869505a2580c15c880b1012204c17f83010e221ea4364817502ee05c411c807300ea07240db819d0e1a1c3c37e81f10172052c1df851d2a3103d6052867318b2228c62f908b045e36f49f083b718b615943488c5c81e7139400180a702564a8440588130fa61c443a787450f961b24b1e9613046e03cc0f78b4481e705d40bb817101e6156c0f840f38dbe1c343f481b703860672053c0a500f22f3433984e5173a1a5440a876f000607bc87182df014e2f1c4518bcb1d922c82053cbb7173a02945908ec91796124c94e85d10c122cbc5e44003800601e457e867309ca1a544058aa5014e063457a8745151d000e03c8afd09ca2b9c57e8af7014e0c5c1e380a50a6219cc34a88110fb6202c3a78aa500062bd45978e5b058a) (ReplayFast.packedGroup 6 0x21a003c0070211023e003808e811b001c0464133800e493a098c0070afd048e00395208223001c5b84103800e343207cc007253d03b600388968157001c44e40a7800e334a050c0071989025e0038bc28103001c58b407f800e2a6a03cc007162901ae0038c7a80bb001c685404b800e2e12024c0071705010e0038b3e807f001c56a4039800e2d82018c0071561009e0038af0803301e40b44007804e00642688019002e0034013813900620d1c01f8039000e0a2c14885d10c9a154c79b804f2112012475b8958800f010c1dc83a9007200fc09c8031068e005c95088110f1a0034003825d04ae057c09e88df0299010e09c80312bfa010c12b8f1c808700c400c803902720d1c00b800d004e0a2c14885d10c9a3cdc0a7403980624a5401f801902720d1c0138017000e522401c8f1d04260204747904102ae39fa01cc031007e00e4003888d127207d44d2403f827200c41a38017004e00fc1d483b9008646f40bf8029096219946db86a8808700640188027002e00fc1dc92f51a5e04e41a3800d0086012c145864d1405012e01380430ba204e40188017007e0ee41d492a110221e34006800704ae057c09e913c8093048c0134043827200c41a38017007e0ee497a8d2f01f100fe00c8139068e009c00b803f00863cdc12e85d10521010e09c8347002e0e04006403f802e4a5403f8d2f029500e600c8139068e005c0068027200a3f4c2e88f371ffa00e40a78bf90c92193494a8275200e3fbc72b8e13001100e600c8fd3200a005c00680270c7e00fc76b929504ea0a1c01c403f80323f4c80280270c7e19243268439200e3fbc0508e568073395c7f781ed001100c600380310072009a018c0270916010c1dc8031087e433c97a80bf007d00c600c81391a1e009ca2980430772215c0188d7b0096005c00680070ac24a8440487a9086e013c06e80011d46062c2fe85f90c5604dc42e811d21f623541ad8113033e1be44e782890dde142c54940438032343c09c8017004e00c46bd93f10c12122c29892a11012464418b800d0c7e110cae792950fbe074411580dd0ba209cc4e481b50bda086415b8d67042a1c9439692770f4a0a6c6dd80ed08f6112ca894031804e122c00b800d0062573c8da814e8063006409c8017004e0ee4021803104ba174449840438772009c2458017011602fc07b803fa83e013c75b40319a1e005c1ed8049004d00660188017004e010c01f85d1114600641ed828104fe01260ba800c8087009c01888a3055500fe018803f004e228c00c8493280e122c8a082f704ee09945e9846701ba10b40398f2102a100fe01388a30206001c05389150bce3872018c007030208bc950880b006204949008dc680631d3c00380270c7e0c540888aa8804f060409c92a110221b1c00b8007004e2b345498b0d05d2554433984cf0156182404b8b08804f012409c92a110221f6c1818017001a001c2858001004e04c40218c7118de017402a803f041256241ae8c6d0a2200c2021c049004e513c251804302724a8440986c910221f6c1818017001a001c0358d0100ba332c4c48cfd0d1609746f892b91e0a29ec09581ef0a8253640b84131809204e4003850b0002009c1818b7702ee2dd2013d44f02720c0c00b861702f2062c0988133004d05de09c92a10a160004404919110221f6c00b800d000e2d7433b82092b1222445b9851106ba00c60188d4c80d7513c95088150ede204436382e9230254c4764955108de0d740f7855d02720c0c003955700764f7453c4043a5422044363800711de2aa45d08b2500860ba48c0850b2aae11bc000855d1065012695088150ede202c39d8007045e01245548ba1164a010c1748ac51d910126024822f2542202c3a78001061e196c285813925422044363880b0e760c0c0038acd15262c34aa1917b099e0d7414a8b0900620d6a024c22f02724a84405874f062a049445a8303002e001c34784a3289e540430b806b00ba01220bac48b1405057e00b800d000e13644bd8f1c82af0a1c71c414b894a005c00681392bfa12bc25b80150cca129c1a386a902f60e0209ed5fd12f64b9c72589b6826f29dcae98a568247001c02788f2809317ac3199175007700ec024409784ba076a03ec4a30001014e074807c809b20f40064039809e371a013c035082e1d940358398803b13fc000401ba4020002003c5770036007413680270072001c0bc8efe80731424000944f02f1009e00e826d16de007413681d71dfd0086471947e803b0a7495088092322202c3e98303003600e409184a3289e005cb2095b9004e05e449a80210d163d642aa857b07364fbc00e8135259e0c2c288835d241900769f7825d289e0c0c00e8053009a586401896811a9901361b5836910b6110a010c29d2542202c3e98017001a013c2bb944f02f2156c68784a30fca0c0c34785eb004218cca3f839b073e4fbc04b82790aea3d641978331239204dc01a804d0e464a4a09bc1050346271420d412380720a74181801b002e56e40068001053a4a8440487a92322142c5468f390936574c90688bf02462a5201cc29d2542202c3e988090606006c3a28017001a00b427280390e1215eca3f8555106637240bc80010a162a8cac68aaa8073005c006829d2542202c3a2802d09ca0c0c1cd81370072013c4198935008615641914137853a)))) (q (q (ReplayFast.packedGroup 6 0x102205dc0bb1ffe035c6eb8ed91dde05b488940bb81ae02ec6eb41318192001a06bc00701ae3ffc0ad911302ca05ac7aa8eef043e3fd42a980c50349035e00380d7062e056c49e869d286a529413a8287207e39f400483352181035e00380f702b624f44b7960b1eaa3bbc0b09112819317a488b40bb82de444a04ec0d30186035422f81748087001c12d80430bca3b3a03cc0070916489ca53948923ce32dc05d859f1a75010e0038d2d0302520402180551782028c5dd8b8b06c204c403c4043800e096c696819d0302005c0218ba717462e84309806b0aae16545a887d50a221fdc8684043800e005c0c08d2d290206740218b9717c62f740358557013a3a0486f409d819210aa021c14d000e096ca40850b008600b40f7832b2b262c62021c007069a1a7c332809d000e0d3434f8665095e19f406b85110085035e2a584330039010e0038f1d069a1a7c33284af073612c447c81810d4e4744410882508de1f4c36385530a96489caa88645030a010c06b82df04aa0a2c11785811649053630688330193182406481151e3a00b40f781a30a2214640a641a3800e3aec0d186131a5a52045c941a3800e52045cb41a192d207549ca419f8d3e001a05dc1d512d21adc103939501760174703419d8cf619f4051418f8bd2001a0c6c5df000d062e6ff8df909ea35a20bcc20d105e04ac5614177810a30ac1068cee82eb22bc00e41739ada34e20b8d60b096900f65e08ba7007a2e5a096c1d306d9048628c817081c303840908de3011a44ba090c081014a379a070d1291bc2025c89340419b9e43bc04b808d21d656ac8744037800e00dc02080e115d227945658889034a021455d82fd06c20482070c007008200dc0ba81f9107606944ed91e32981010602081f502e901060d78041010a28dc070818112d5010601b800703de24cc02a8085034a04ac5f9925b027e3d2c7548f570506010201bc007025a06bc174803700aa05d451b8933010a06940958bf324b647ac09f87551d521b240b98071008306ac0d98d3f0082391a0bac50d006f001c565887713ba0694284803724b601f400d8ed3095e04d4089854300c610cc7bd412d800e082c0ba9001069204b4174805502ee2acc09f92591e5105de0039001069214345f985b3010904b6003820b20020d240bb8a8900aa2cb40968b4682ef001c1059001069205dc5488a8d007a2a1a0bbc00720020d242868b5b010a16cc59a41759a960ba40f241718a2a29520b4c227010257320b1c5d5000d057e2f2800682af45648b680971c1903ce079802c82a301f473c8062813b026404e414f9bb243e40529104828b01f402e8145029b017400e414bac42012a01fc05d0002018c3348d1480731e3c3aa4035807e018c01c80348287025c809413d9b0a360c0538d7e82730bf433f8788826f073c6b641339eaa444c0b381651bae46f47ff41318a1601f204ec09d00c5012e025854e824f010c2a5404bab224e5201fc03f0096018a091cd491eae025c7a94095812a269a08dce17157a35ba088d01f203202846c44109896e154c2a7919d1e2e289a081ce7d21820aa481f403d89ae145c1b0803c81f356c46358496804b00940dd8f8502c63852076c45f0de1007603e801c80030174000400d87f2003205cc3c1001902ae1e1800c81530f8c00640a787d20032052c3e7001902861f5800c812f0fb4006408f87e20032046c3f30019021e239800c81030f94006407f87ea0032039c4db001901ae1e3800c80d3134c00640018a060002031c505000101762168000809f0684000404b885e0002023c4290001010e2908000807f12a4000403989560002018c1e90141003e2a4800e804f018c16b40218cfe046a00ccdc91695001e00c808728de0084b0b8007004e05e4000850b010200c401f807f046a146c304942b052a45ec05487cf0e79009e0439617000e008400c856b28de3c7400f802f053e2d2c5ff86090002142c0408031007e146c03f402180ba0064043848b1e290066043805d0032013ca2980730171006604380192c2e001a00cc0270a160004251801902d200843ec875723f64ea40254021804e142c0008021008d006602380270a16000401c8097003219f447185590af624643e8841d23224f9c9e34039804e142c0008039008e156490088cb024a0e6c2bd87d90eae54948f580428073011c2ac80270a16000425180871be2513c0358f05011a04aca92860d007219f4465839b077201a4a3a85112019009e0188081002e00340c08007008e156401380ed00ba14c404780a5073a029c3e8857d046a01fa053c67d23221f2446c86a72b52147409340a58cfa15642bd89b123b63c943e88475057e464446c86a70286143a043c181002e003409880070156011c07c804f1a2e040c3198087078e029c01c8097014a08d4288870b14a503e6000850b02663c2c01340ab800e04c407c80010a1601fc01380010a1602ac00b800d0aae017428c849b014a02040188073046a02342be94ef0fc103e6a27804f0c2e05e42b88e3a810f17ac8b34079a4f61f12035c4a92571017602e88bd01f1017607c9201024a044407c805d008e048c003823528a21f643ab93a880bb128ca2789c30c2e157454c817880b3104460a800c809307fc006404780f2021c02e804900d620cc0708007008e0162043c0790a16) (ReplayFast.packedGroup 6 0x3fe444c90f10a76330a00fc19f0cca00bc0b584af09620e6c092801f18622e5c4178b3c803f05ac00f802180862aba00fc19f0cca12c40928f0f001b0064011800501ae05ac63b8bfb174e007c0cf94ad00aa1994035910500e628fc2a784af096232a41cd812500e247ac01c800c803f05ac06b8c770032008c8ee8c691e6e0154af6806b1359006605d816d08de001401780d702d600841cd85532b56006400f80a700fe15148848dd3050e09d485f800900ca00a41138117220e07040188c6b263a442a018c64102ee0a92014c05300a9007e00280d7004256ac00c80eb02da11bc0b5910500ce112400f911d050e01441408275218641040f58009042a307c045815b005200c498e899b21de573485881bf244900c6069846d18d6056488d90ef1eae13240c1402182da035c01090f9015244141ee918d08d631acaef402182da035c05880a721ea0f7463580a721ea11ac2349036800b0524002401f814e02846ec4005800a007c7de80051972034c0cf866712d200a401880211ada0272018c00518d6035401780d702d60d6c8bf8031234e0a2a00fc141031e46f400f403f83fa13d47e04033814611bc1cd8952800b00140a0818f01ae05ac01990b92352080c1ee804500ae025c01f804d005210cc0b9801c80af05040c78045033e1994101816b235247948838dd3011a43d401484332202007427a8d6d1f6d013604080971ba101161018141031e05ac8d4911b220a0134022802902c90116033818f01ae3d5c0e584c9014602e4022404d8282063c0b591a9223646f40a780290866443c00e84f51ada3eea022cf5702b60644778828104ea041caf4904100121bec10a8045051900ce0a080d7031e008c0198005007f061400f40338066376404780a121f24c8c8824033816201fc0538dd12646374a002c0330282063c06b816b04161adc2a5816d033e489c65b8225013e4e543338005007e065a019c0d702d603fc0cf86650cce198c25784b108660b944d086b7271609e40cb40318a0e3492017c18d028100ae0ca9168804304dc0934019a002029c7fe4005802a0014018801a800b030c00a80fb006603bc21f8119000a09f41388746800b030c019801501f603bc21f81190032001400fc4b10cca067a00cc01f005600bc20b80c30182051c31d8018800b0084256801f005600bc0618033002a03ec077843f0232105c060884d053e015c2ce80048063020c13c40218186005407d803307ae016425786650512067a00ac04d0062007c01080bf005e05240788159026a005400d8a27073603ca02bc02f0056007c20b829f0c0501360c68031006601340248433017e030c010848d0a5a0074060802b1fe618ec080801f109a0f6401781492b62056408a8d6d2c8a046c14b809700ad03c6064906c810f04f403f80a1202900c6061803307ae00c201dc157007637fc0538e10807701fc050915c804303fc07b803301860f5c0188049017e052407e80210a9608149ca82790035008607b80ff009206340af81492b62307c07a839b01e2082c064819f0046198c301843f083a0084043803b24aa0d84020403b8a1a2b4a010c04102aa050c3e88d27184a00ec6778c6300422db20a1d1910f924e1467b8c290706319a07ec0bf006203fc07b80fd018645fc110828b02620324a23807d272a152c10540318206058c12c4003800600c40348a6f064229b2018c0a30642295a001c00300e600c419080a28023360c0a1901a800f0044003416f9f1a001a0b6cf35000d05ae5fb800680db01b400341659c16001a0b0c629000d054e74d8006829b178c0034149a902001a0a3d1ad000d0506351800682671a6c00341318d32001a094c689000d040e343800681d3145465e40c9869a001a05dc93d000d014e034808518d2318c5f98c6516a219fc30982fd0aae12e43ee4023800e032400392731e6e444c0989103012e02046eb911721ee0a1c860810304ea0a0421b8009207e443402980bb1ace008c87682db05a644648578a1f0b261f8a05dd1032226025c6eb8131222e09d4140903f010243dc21b910d00a603441bf8009042a00a414390c1062e02ec7ff815901d200247aa8b1b037a0b6c16791188177002410a806702fe06147aa8b1b1dde041c16d8045051a4464392814080a7444c04b8dd70262051c18b805302fe04b458d4053828e0c5c2279113222e025c6eb8081050e430400482b7026202ec7ff80e900a63d5458d84c129f60db40ec8fb880a703a42278215056e019c05d817b0c6a3bbc8768045057a04cc0df815300a616d438e962b02820c84094823a828f444c88b80971bae0a1c8608009056e04c46b387290e4e46e40a38fff0aa603a40a48dcb1eaa07040bd91150ea2006a0a3c0bb02fe06147aa8eef0982051a011c37f056e04cc0748fff02fe06147aa80231ddd04ce9178727089e372c16081bf1eaa05fc7ff4103800e444c88b80971bae179488b82871cee39f4860806702620a0481f810304ea002415b821513a657ac2e981410016446431985ed02660b5416d90af21da086c1af872e82670c5c00482b70c761ef4635911521da2c6c0e6817f0dd60dbc7ff4131800e444c06b81312206025c0408dd7222e43dca528ced050e39f45fb82750502307c8608009207e384c88c41319e6e035e93980068177035c09880bb0266)) (q (ReplayFast.packedGroup 6 0x163ca92812b0025009e0a4802f004e000430c858f0c1200f4419802d02c2193c32880a100f245dc352892d282a48a40f78a9c807b06040a4802f0002186401e8a2d185e508c59d952502562b0201ec0010292182401386210c46163c0b0864f0ca2028416f82f500fe01e404991770d4a24b41b894130c6a50543b481b90e9e018491480e3045a090c91786cf00ee0c540cd85d31e85009e00086130c12009c0a48b8717f606043288bf5165a01c403c8235205e164c82c4027804e00043098609029205345fd40278002184c2c78609029257545fd80a10c9d000600080270c2618245d3814d0002009c3098ba70c3220cc18b858f0c1200bc0b7815f005a193c32880a105ea01fc03c91770d4a24b4a0a8635041d0006013802f005a005c1b083170c26000401e8bc1010a04fc039806b012a1eb420c4001804e005c30c883306c20c5c2c7860902de057c3288cf100f224b48bb941303b2501c04285150001009e0138065093253441cd8d270fb21d5c8fd91ea80cb155c17e867b2c4a48cc3a68192804f0c5c30c86130b1e1824013818118e231bc0af86510c9e00bc17a807f00f228e404f859300ca0584050809322c61a944968635025a03347ba40a188ba1eec1ec83930c01027e0c080270c12184c638815f005e28e4328807900fe0bd4038864f12721884311867b205e36cc04f86a5214e1e2c3e681df1fce066c7a1409f862e069c84281250c6a04b453a4065805e28e4638875f18c601544df8acc804f060404f82fd0c42184c311867b0c12029c0328591048e02ac86a80ad23be1c1c9d791eb04660284a6080b1098a072c08795e9004e1bec24f9235025e14343cc40b1a98213147798aea8143027c304867b0c46184c31080a7015a477c9d7823300ca164412380ab21aa0bf4383810f23d60b7c17380b11d76072c262828f1de6028458640b1837a471c15880b4815b19ec3118621013e01942c88247015643541b0876b10460dcc1b88ed505ce070417e8537015a47ac3a687a7098a13b415a40ad82ba06c416640ab86c20bf43ad86cb0eba1d3c40088290ed64ebc8f5810b1daa0dcc1b8823303820b9c15082a70f82127424f85370a3d029e1b082fd239e04e418f875d03c614443b5837105be14dc050854f19dd02860af8650813f027c0c08b48813f028417e86210c26188c33d818106c200bc4ff88c5013e200a050c18116b9027e365875d10521dac355837301ce0dc2002cbe70009023e0be8004811b09c4002408b83120012043c2890009020e098800481030a14002407f8506001203cc26b000901c613b800480cf09fc002405784fa0012026c05b00ae0edc0264057800a061c8eb404d800a01148de804d009204c4256805b030e015c031805d19e5015e002804d030e015a02cc5190075015e10581a10a95013600291bd095a016c76c8187008a11bc07f8439086638d41728063003204c472886b7271625a403c813519e60a14993863b020a17b4139800b0a1600fa020c0a3121202b4004400b816e02ac00580a2807f3c44015804d031600fc1bf84210f2e1e6c38786e30332357c020872b1a2100fe6e28d971bca36ac6908b031aa100ae01f805300ae13d47bc90dd21363a5c89a802b01be201a02bcfa31f9e3ecc7cc8e131ca5014e82f8f8121c244e474c8b03214100fe01f914e809b025c0268057211e3a347b6912b00a64142026c0970082393c7cb8f130552013202bc4f51ee6415c84a8e932262014e08681670636098a00cc2970236025c00c405184e60012026c16712fd01160b180308083359404b8fae8073376c5838a4310a100c60818132805f03240024011810e0042014cd731fb202347ea40239a4e155c3e887d30f8e1fd42ca955100d6015200fc055103a44ec7634019a2a6458c27a8fc4801b167431d400980aa2d74665811f1821001600b81490012006401180d702d6015400291dd2bda00346328069019d003600c802302d600148ee800900aa035ca56800d005e01ac3098031003e03ec24b846100524582018c16b0032008c01c8005801a0064002819f0cca198c338854f00621444004800d0032008c06b816b2b8e31d473c8d148063545ca6a401f801201540068019000a00bc06b906d05de28ec51c806b0aae184c3b08642801305ac0048019004603e40cf8665000a052c257843306a6018a004c019004600c406b94ad000a007c11395cd001a0024288819f0cca12bc258813b1e461304a6a80a280130064011803101f6035ca568005003e089cae68169001a00bc0b5854f092e01040048275218d00260118461295a002404e4041898201a425e806b010a303c0aa82928013028c004859322460c840744039a3ba2ca2018c019004600140b58031195203c4a3191dc8063007c006925b000a573400c802301ae52b4113809702d200bc177803109823d1c6a040318146254c52b401f803e0a1c0a0401f82820b7c00c802302d609bc00f911f088a001400c802302d647748368e0505de035ca568d4f001a01040918009144607242b782c3047e07ec976401f8032008c06b94ad001a00142a785111952088c17780410246002418d94d51455003600c802302d6007c8ee80f9001a035c79b8b29006230dc60b8039185500c600c802302d64774af68361006100e6034806b220900c6002816b21de) (q (ReplayFast.packedGroup 5 0x2401782790006129c256824f0881000e002802f0002082c0b18f37010e1d44001801100b2007a001c08302be058c0008009005e00147699427031a33cc257827901b21d4479b80031346002c1a885ed020a0e6c092814924b6019c0288081010e11bc21c802b007e010c0208013001e01a451140038106057c0b18001001200bc0028ed3031a33cc25787510bda0e6c1058f370292496c0338081010e181430480070022022421c820b0006242401c80b31d3e1b6c94782991fd63c7c25f8fec800700442378e6500de06b40018a5c800f00040b1815f031a00bc4b5801f0c1e26d40d7868100450016004802f04f2058c0c6808300fa3b4c67991d700ba00d2000c00d095e01f404381631e6e03d40048015024a00bc0a4806702be063403d8001271625a435b81a1000a18ec010802d000e006c80e4021810e058c79b84af00fa0204017814924b6019c028818d0a160084012801b001e2a8a00dc235003500960078a8c8043003c575401b804e1a948268d9d014a415a000c4af00fa021c0b18f37005e052492d806702be0634ac8804b02960344070863b003620d4012850b0001006e0168007203a024428589e8801b058c79b8009024a057c0c68149005e0e6c256804d00b6154cac8854f08de14442528439109a08940a8804b0296034400680f3005e052492d806700a202040b1815f031a021c41a80bd12ca009415c800100860104039849b1a461c040658e1b29aa2ce2000c00116f9005601780c1017e030c75a939500fa12bc02680ae8013021c25b84b10012005408e400f80e614640294009896e0e6c00d81631e6e00bc0a4925b00ce0144040815f031a00ec65b87ff08de10cc030803d2716003c35b8f45001600ac079807301462424004803302f2008201ec061096e0e6c00d81631e6e06340a48087005e042401e802c80c312c4253801b005e089409b854e807712c4253801b02c63cdc017814924b6057c043820b144e01841128d6d23ba048401d4061805e052492d80870416289c01684b70736006c0b18f37031a1ffc01ec0db1a26191c04b831c804f368482d809720c500160228f37009a0012009c7510a3237a489c80972261001600280e08003004c0c7803d004e052400980010c2600bc0af8067031a02040288b97145e30c460b806b00e6415486b9093046a039201ec58f007a3cda013c013031e163c79b8013031a009c0a480130002184c0af8b972b6630c2013c01300ce004c0438051004d00f60c78012804f36342c98d948027005c00980010292184c0138619231e30e2009c0010292184c0138c31167a00042ab81490c26009c5cb802f145e) (ReplayFast.packedGroup 4 0x1006200140038553000612bc017919d000201b4126854f044a04cc094808f041e0e6c03a80f302a1001e00180070012022c2584009802e001c005807f0011002e00182508013001c00b8057294a00241ee80010016007c4da806b20b23a5486d82a9035d002e003801700ae529400483dd000a000480f90191fee3f7473080a9202233b404680c11fce195c709863b204d002600b80070006030c0178ced02e1001e017800700063b4c258875123ae005c79b8017000e000c00084af009210cc00c4007802e001c00e80031cf2000402440078002001c04e8049000223d2003c5110006001c031852d24ae10740028001002e051402380dd23ba00bc08889b529ba29c2003c04f0a5900160228003095e12c400b95ab0099000e0a98001831e052400080c7018a026c04c802f06da0d6c12694028003058c79b815f010e00bc0048001000a000c08991d71ada016c8ee80f4800700bc000820b02c63cdc0af818d0292021c00180070866004400f860f001600da003c18d000a00bc00081631e6e052492d806700a202040af808701ea10d407c8006801701a40398217010a27f4536956114dd001e07a91dd01da0384003851900a601a40398a22800f082c02a801f00520d8402f8b8a8007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34886 : (runProg 6 (evenMask 217) (s34886,get4 s34886 0) p34886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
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
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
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
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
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
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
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
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h84 h93 h94 h102 h106 h107 h108 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s34886 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R (R Z7449 u28 28) u108 108),(R u1 Z4 1)⟩,⟨Z783,(R Z4779 u86 86),Z783,Z783⟩,⟨Z1848,Z5447,Z1848,Z1848⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6867 u52 52),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z182,(R Z4091 u78 78),(R Z7601 u108 108),Z182⟩,⟨(R u84 Z1012 84),Z4895,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u102 Z2058 102),(R Z5674 u107 107),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z3032 57),(R Z6998 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4318 u96 96),(R Z7748 u28 28),(R u71 Z370 71)⟩,⟨(R u57 Z1245 57),(R Z5037 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2344 u110 110) u125 125),Z5857,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3428,(R Z7156 u52 52),Z3428,Z3428⟩⟩,⟨⟨Z578,(R Z4610 u107 107),Z578,Z578⟩,⟨(R u1 Z1674 1),(R Z5307 u86 86),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6787,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3645,(R Z7287 u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3882,(R Z7483 u108 108),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),Z4801,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1894 u38 38),Z5485,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u63 Z2842 63),Z6887,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z268,(R (R Z4191 u86 86) u90 90),(R Z7627 u108 108),Z268⟩,⟨(R Z1072 u86 86),(R (R Z4940 u78 78) u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2105 u42 42),Z5694,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7041,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨(R u65 Z431 65),Z4362,(R (R Z7766 u28 28) u52 52),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),(R (R Z5200 u86 86) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2429,Z6725,Z2429,Z2429⟩,⟨Z3491,Z7191,Z3491,Z3491⟩⟩,⟨⟨(R u93 Z641 93),Z4650,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1733 u38 38) u42 42),(R (R Z5346 u90 90) u96 96),(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2644,Z6805,Z2644,Z2644⟩,⟨Z3691,Z7327,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3988 u90 90),(R (R Z7527 u28 28) u108 108),(R u1 Z41 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R Z4836 u96 96),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5592 u96 96),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z2888,Z6905,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z321 71),(R Z4227 u86 86),(R Z7692 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R Z4962 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,(R Z5798 u107 107),Z2198,Z2198⟩,⟨Z3328,(R Z7080 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z512,(R Z4454 u96 96),(R Z7799 u108 108),Z512⟩,⟨Z1391,(R (R Z5235 u86 86) u96 96),Z1391,Z1391⟩,⟨(R u46 Z2467 46),Z6749,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3534,Z7224,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z714 7),Z4688,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1768,(R (R Z5387 u90 90) u107 107),Z1768,Z1768⟩,⟨Z2664,Z6831,Z2664,Z2664⟩,⟨Z3742,(R Z7379 u108 108),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4039,(R (R Z7562 u52 52) u108 108),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,Z4876,Z961,Z961⟩,⟨(R u71 Z2013 71),(R Z5630 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6944 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4267 u90 90),(R Z7727 u108 108),(R u7 Z338 7)⟩,⟨Z1184,(R Z4998 u78 78),Z1184,Z1184⟩,⟨Z2260,Z5824,Z2260,Z2260⟩,⟨Z3378,Z7112,Z3378,Z3378⟩⟩,⟨⟨Z550,Z4495,(R Z7829 u108 108),Z550⟩,⟨(R u63 Z1560 63),(R (R Z5283 u86 86) u107 107),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2524 57),Z6766,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3609,(R Z7261 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4742 u78 78) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,(R Z5408 u90 90),Z1818,Z1818⟩,⟨(R u84 Z2708 84),Z6848,(R u84 Z2708 84),(R u84 Z2708 84)⟩,⟨Z3789,Z7416,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3858,Z7454,(R u1 Z9 1)⟩,⟨(R Z806 u78 78),(R Z4784 u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1856,Z5451,Z1856,Z1856⟩,⟨Z2825,Z6873,Z2825,Z2825⟩⟩,⟨⟨(R u84 Z187 84),(R Z4096 u78 78),Z7607,(R u84 Z187 84)⟩,⟨(R u84 Z1016 84),(R (R (R Z4924 u78 78) u86 86) u96 96),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u102 Z2069 102),(R Z5678 u107 107),(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u121 Z3048 121),(R Z7005 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4334 u107 107),(R (R Z7752 u28 28) u52 52),(R u1 Z392 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5042 u78 78),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5866,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3441,(R Z7167 u108 108),Z3441,Z3441⟩⟩,⟨⟨Z586,Z4622,Z586,Z586⟩,⟨(R u65 Z1692 65),(R Z5315 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6791 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3653,Z7293,Z3653,Z3653⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3886,(R Z7491 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),Z4807,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1902 102),Z5490,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2854,(R Z6891 u28 28),Z2854,Z2854⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4202 u86 86) u96 96),(R Z7632 u52 52),(R (R Z294 u78 78) u86 86)⟩,⟨Z1088,(R (R Z4946 u78 78) u90 90),Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z5699,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7049 u108 108),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z446,(R (R Z4435 u96 96) u107 107),(R Z7772 u108 108),Z446⟩,⟨Z1373,(R (R Z5204 u86 86) u90 90),Z1373,Z1373⟩,⟨(R (R Z2450 u107 107) u127 127),Z6733,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3503,(R Z7198 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z654,Z4658,Z654,Z654⟩,⟨(R u106 (R u102 Z1743 102) 106),(R (R Z5354 u90 90) u107 107),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2649,Z6811,Z2649,Z2649⟩,⟨Z3716,(R Z7333 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3999 u96 96),Z7539,(R u1 Z45 1)⟩,⟨Z935,Z4843,Z935,Z935⟩,⟨(R u7 Z1984 7),(R (R Z5617 u96 96) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2910,Z6919,Z2910,Z2910⟩⟩,⟨⟨(R u71 Z326 71),(R Z4234 u86 86),(R Z7696 u28 28),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R (R Z4983 u78 78) u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2207,(R Z5803 u107 107),Z2207,Z2207⟩,⟨Z3337,Z7087,Z3337,Z3337⟩⟩,⟨⟨Z518,(R Z4462 u96 96),(R Z7812 u108 108),Z518⟩,⟨(R u84 Z1429 84),(R (R Z5241 u86 86) u96 96),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2489,(R Z6754 u28 28),Z2489,Z2489⟩,⟨Z3548,Z7241,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z722 7),Z4703,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1779,(R Z5392 u90 90),Z1779,Z1779⟩,⟨Z2695,(R Z6835 u108 108),Z2695,Z2695⟩,⟨Z3757,Z7391,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4057 u78 78) u90 90),(R Z7578 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1000 84),Z4880,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2021 71),(R Z5635 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2961 121),Z6964,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4283 u90 90),(R Z7733 u28 28),(R u7 Z342 7)⟩,⟨Z1197,(R (R Z5022 u78 78) u107 107),Z1197,Z1197⟩,⟨(R Z2266 u42 42),Z5835,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3385,(R Z7124 u108 108),Z3385,Z3385⟩⟩,⟨⟨Z557,Z4502,(R Z7837 u108 108),Z557⟩,⟨(R u93 Z1590 93),(R Z5289 u86 86),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2542 121),Z6772,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,(R Z7268 u108 108),Z3615,Z3615⟩⟩,⟨⟨Z764,(R Z4746 u78 78),Z764,Z764⟩,⟨Z1823,(R Z5413 u90 90),Z1823,Z1823⟩,⟨(R u84 Z2712 84),Z6853,(R u84 Z2712 84),(R u84 Z2712 84)⟩,⟨Z3806,Z7427,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R Z7466 u52 52),(R u1 Z15 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4791 u90 90),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R Z1865 u108 108),(R Z5475 u107 107),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2829,(R Z6878 u108 108),Z2829,Z2829⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4103 u78 78),Z7613,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1020 84),(R (R Z4930 u78 78) u86 86),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z2073,Z5683,Z2073,Z2073⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7018 u108 108),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4346,(R Z7758 u28 28),(R u65 Z415 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5047 u78 78),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2401,Z6715,Z2401,Z2401⟩,⟨Z3452,Z7179,Z3452,Z3452⟩⟩,⟨⟨(R Z596 u108 108),Z4628,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1700 65),(R Z5321 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2626,Z6795,Z2626,Z2626⟩,⟨Z3661,Z7300,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3927,Z7500,(R u65 Z32 65)⟩,⟨Z873,(R Z4826 u96 96),Z873,Z873⟩,⟨Z1923,Z5496,Z1923,Z1923⟩,⟨Z2864,Z6895,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z309 7),(R Z4207 u86 86),(R (R Z7648 u28 28) u108 108),(R u7 Z309 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z4950 u78 78) u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R Z5789 u107 107),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3319,Z7055,Z3319,Z3319⟩⟩,⟨⟨(R u106 Z470 106),(R Z4442 u96 96),Z7779,(R u106 Z470 106)⟩,⟨Z1377,(R (R Z5213 u86 86) u107 107),Z1377,Z1377⟩,⟨Z2454,(R Z6738 u28 28),Z2454,Z2454⟩,⟨Z3519,Z7203,Z3519,Z3519⟩⟩,⟨⟨(R u46 Z665 46),Z4666,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u102 Z1750 102),(R Z5359 u90 90),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2656,Z6815,Z2656,Z2656⟩,⟨Z3725,Z7347,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4014 u107 107),Z7546,(R u65 Z65 65)⟩,⟨(R Z942 u20 20),Z4847,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1992 7),(R (R Z5621 u96 96) u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2926 u118 118) u128 128),Z6926,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4246 u86 86),(R Z7708 u108 108),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R Z4987 u78 78) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2214,(R Z5812 u107 107),Z2214,Z2214⟩,⟨Z3352,(R Z7097 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z540,Z4485,Z7820,Z540⟩,⟨(R u94 (R u93 Z1475 93) 94),(R Z5251 u86 86),(R u94 (R u93 Z1475 93) 94),(R u94 (R u93 Z1475 93) 94)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6758,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3566,(R Z7248 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u71 Z736 71),Z4715,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1789,(R Z5398 u90 90),Z1789,Z1789⟩,⟨(R u84 Z2699 84),(R Z6840 u28 28),(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3775,Z7396,Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z141,(R Z4063 u78 78),(R Z7589 u28 28),Z141⟩,⟨(R u84 Z1004 84),Z4885,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2036,(R Z5640 u96 96),Z2036,Z2036⟩,⟨Z3018,Z6975,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z362 71),(R Z4294 u90 90),(R Z7738 u28 28),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),(R (R Z5027 u78 78) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2299 46),Z5841,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3412,(R (R Z7133 u28 28) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R Z569 u28 28),Z4507,(R Z7845 u108 108),(R Z569 u28 28)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5296 u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2550 121),Z6778,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3620,(R Z7274 u108 108),Z3620,Z3620⟩⟩,⟨⟨Z771,(R (R Z4768 u86 86) u90 90),Z771,Z771⟩,⟨Z1831,(R Z5435 u96 96),Z1831,Z1831⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6859 u108 108),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3825,Z7437,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,(R Z7472 u52 52),(R u65 Z19 65)⟩,⟨(R u1 Z819 1),(R Z4795 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1869 u108 108),Z5481,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u63 Z2836 63),(R Z6883 u52 52),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4114 u78 78),Z7617,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1046,(R (R Z4934 u78 78) u86 86),Z1046,Z1046⟩,⟨Z2083,Z5688,Z2083,Z2083⟩,⟨Z3106,(R Z7031 u108 108),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z424 65),Z4351,(R Z7762 u28 28),(R u65 Z424 65)⟩,⟨Z1355,(R (R Z5193 u86 86) u90 90),Z1355,Z1355⟩,⟨(R u63 Z2413 63),Z6720,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3471,Z7185,Z3471,Z3471⟩⟩,⟨⟨(R Z620 u29 29),Z4640,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1706,(R (R Z5340 u90 90) u96 96),Z1706,Z1706⟩,⟨(R Z2637 u52 52),Z6801,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3668,(R Z7316 u108 108),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3974 u78 78),Z7515,(R u1 Z37 1)⟩,⟨(R Z887 u20 20),(R Z4832 u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u102 Z1963 102),Z5503,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2875 u127 127),(R Z6899 u52 52),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4223 u86 86),Z7668,(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R Z4958 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2190,(R Z5793 u107 107),Z2190,Z2190⟩,⟨Z3323,Z7070,Z3323,Z3323⟩⟩,⟨⟨Z497,(R Z4448 u96 96),(R Z7791 u108 108),Z497⟩,⟨Z1386,(R Z5217 u86 86),Z1386,Z1386⟩,⟨Z2459,(R Z6744 u108 108),Z2459,Z2459⟩,⟨Z3527,(R Z7213 u52 52),Z3527,Z3527⟩⟩,⟨⟨Z705,Z4679,Z705,Z705⟩,⟨(R u106 (R u102 Z1756 102) 106),(R (R Z5383 u90 90) u107 107),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨Z2660,(R Z6819 u28 28),Z2660,Z2660⟩,⟨Z3735,(R Z7357 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4027,(R Z7550 u52 52),(R u65 Z69 65)⟩,⟨(R u84 Z947 84),(R Z4871 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1997 7),(R Z5626 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2939 57),Z6939,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,(R (R Z4262 u90 90) u96 96),Z7715,Z334⟩,⟨(R u71 Z1174 71),(R Z4994 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2250,Z5819,Z2250,Z2250⟩,⟨Z3359,(R Z7103 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R Z545 u107 107),Z4490,Z7824,(R Z545 u107 107)⟩,⟨(R u93 Z1487 93),(R (R Z5277 u86 86) u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2512 57),(R Z6762 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3572,(R Z7254 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4735 u78 78) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,(R Z5403 u90 90),Z1814,Z1814⟩,⟨Z2704,(R (R Z6844 u28 28) u108 108),Z2704,Z2704⟩,⟨Z3783,(R Z7407 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z163,(R Z4074 u78 78),(R (R Z7593 u28 28) u108 108),Z163⟩,⟨(R u84 Z1008 84),Z4890,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z2053 u38 38),(R Z5645 u96 96),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z3022 57),Z6985,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4302 u90 90),(R (R Z7744 u28 28) u108 108),(R u71 Z366 71)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5032 u78 78),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2332,Z5848,Z2332,Z2332⟩,⟨Z3422,Z7152,Z3422,Z3422⟩⟩,⟨⟨Z573,(R Z4599 u107 107),Z573,Z573⟩,⟨(R u1 Z1663 1),(R Z5301 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2570,(R Z6783 u28 28),Z2570,Z2570⟩,⟨Z3637,(R Z7279 u108 108),Z3637,Z3637⟩⟩,⟨⟨Z777,(R (R Z4775 u86 86) u107 107),Z777,Z777⟩,⟨(R Z1841 u52 52),(R Z5439 u96 96),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨Z2757,Z6863,Z2757,Z2757⟩,⟨Z3829,(R Z7444 u28 28),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R Z7450 u28 28),(R u1 Z5 1)⟩,⟨Z791,(R Z4780 u86 86),Z791,Z791⟩,⟨Z1850,Z5448,Z1850,Z1850⟩,⟨(R (R Z2767 u118 118) u125 125),Z6868,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4092 u78 78),Z7602,(R u84 Z184 84)⟩,⟨(R u84 Z1013 84),Z4901,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u102 Z2059 102),(R Z5675 u107 107),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z3033 57),(R (R Z6999 u28 28) u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z386,Z4321,(R Z7749 u28 28),Z386⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5038 u78 78),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2345 u110 110) u125 125),Z5858,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3430,Z7157,Z3430,Z3430⟩⟩,⟨⟨Z580,(R Z4611 u107 107),Z580,Z580⟩,⟨(R u1 Z1675 1),(R Z5308 u86 86),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2590,Z6788,Z2590,Z2590⟩,⟨Z3647,(R (R Z7288 u52 52) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,(R (R Z7484 u52 52) u108 108),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),(R Z4804 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z5486,Z1897,Z1897⟩,⟨(R u63 Z2843 63),Z6888,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4193 u86 86),(R (R Z7628 u52 52) u108 108),(R Z269 u38 38)⟩,⟨Z1077,(R (R (R Z4943 u78 78) u90 90) u107 107),Z1077,Z1077⟩,⟨(R u121 (R u106 Z2115 106) 121),Z5695,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),(R Z7043 u28 28),(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z436,(R Z4422 u96 96),(R Z7767 u28 28),Z436⟩,⟨(R Z1365 u28 28),(R (R Z5201 u86 86) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2431,(R Z6727 u108 108),Z2431,Z2431⟩,⟨Z3498,(R Z7192 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u93 Z644 93),Z4651,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1734 u38 38) u42 42),(R (R Z5347 u90 90) u96 96),(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2645,Z6807,Z2645,Z2645⟩,⟨Z3694,(R Z7328 u108 108),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3990,(R (R Z7529 u28 28) u52 52),(R u1 Z42 1)⟩,⟨Z917,(R Z4840 u107 107),Z917,Z917⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R Z5593 u96 96),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6906,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4228 u86 86),(R (R Z7693 u28 28) u108 108),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),(R Z4963 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2200,(R Z5799 u107 107),Z2200,Z2200⟩,⟨Z3331,Z7081,Z3331,Z3331⟩⟩,⟨⟨Z514,(R Z4455 u96 96),(R Z7801 u52 52),Z514⟩,⟨Z1392,(R (R (R Z5238 u86 86) u96 96) u107 107),Z1392,Z1392⟩,⟨(R u46 Z2469 46),Z6750,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3545,(R Z7225 u52 52),Z3545,Z3545⟩⟩,⟨⟨(R u7 Z716 7),Z4695,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1770,(R (R Z5388 u90 90) u107 107),Z1770,Z1770⟩,⟨Z2665,Z6832,Z2665,Z2665⟩,⟨Z3743,Z7380,Z3743,Z3743⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4042,(R Z7563 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,Z4877,Z969,Z969⟩,⟨(R u71 Z2016 71),(R Z5632 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2955 121),Z6947,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4278 u90 90) u107 107),(R (R Z7728 u52 52) u108 108),(R u7 Z339 7)⟩,⟨Z1186,(R Z4999 u78 78),Z1186,Z1186⟩,⟨Z2261,Z5825,Z2261,Z2261⟩,⟨Z3380,Z7120,Z3380,Z3380⟩⟩,⟨⟨Z551,Z4496,(R Z7830 u52 52),Z551⟩,⟨(R u63 Z1562 63),(R Z5285 u86 86),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2535 121),Z6767,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,Z7262,Z3610,Z3610⟩⟩,⟨⟨Z758,(R Z4743 u78 78),Z758,Z758⟩,⟨Z1819,(R Z5409 u90 90),Z1819,Z1819⟩,⟨Z2709,Z6849,Z2709,Z2709⟩,⟨Z3801,(R Z7419 u108 108),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R Z7457 u108 108),(R u1 Z12 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R Z4786 u90 90) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1857,Z5452,Z1857,Z1857⟩,⟨Z2826,(R Z6874 u108 108),Z2826,Z2826⟩⟩,⟨⟨Z189,(R Z4099 u78 78),(R Z7608 u108 108),Z189⟩,⟨(R u84 Z1017 84),(R (R Z4925 u78 78) u86 86),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z2070 102),Z5680,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z3059 121),Z7009,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4335 u107 107),(R Z7753 u28 28),(R u1 Z396 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5043 u78 78),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5869,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3443,(R (R Z7168 u52 52) u108 108),Z3443,Z3443⟩⟩,⟨⟨Z593,Z4623,Z593,Z593⟩,⟨(R u65 Z1694 65),(R (R Z5318 u90 90) u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6792,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3654,Z7294,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3895,Z7494,(R u65 Z29 65)⟩,⟨(R u65 Z856 65),Z4808,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1903 102),Z5491,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2855,Z6892,Z2855,Z2855⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4203 u86 86) u96 96),Z7636,(R u7 Z304 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4947 u78 78) u90 90),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2128 121),Z5702,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7050,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z452,(R (R Z4436 u96 96) u107 107),Z7776,Z452⟩,⟨Z1374,(R (R Z5205 u86 86) u90 90),Z1374,Z1374⟩,⟨(R Z2451 u127 127),Z6734,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3505,Z7199,Z3505,Z3505⟩⟩,⟨⟨(R u46 Z656 46),Z4659,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u102 Z1744 102),(R Z5355 u90 90),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2651,Z6812,Z2651,Z2651⟩,⟨Z3718,Z7337,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4001,Z7541,(R u65 Z62 65)⟩,⟨(R Z938 u20 20),Z4844,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1986 7),(R (R Z5618 u96 96) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2914,Z6920,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z327 71),(R Z4235 u86 86),Z7698,(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R (R Z4984 u78 78) u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2210,(R Z5804 u107 107),Z2210,Z2210⟩,⟨Z3339,Z7088,Z3339,Z3339⟩⟩,⟨⟨Z519,(R Z4463 u96 96),(R (R Z7813 u52 52) u108 108),Z519⟩,⟨Z1430,(R (R Z5242 u86 86) u96 96),Z1430,Z1430⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z6755,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3550,(R Z7244 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z723 7),Z4704,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1782,(R Z5394 u90 90),Z1782,Z1782⟩,⟨(R u84 Z2696 84),(R Z6837 u52 52),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3760,(R Z7392 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4058 u78 78) u90 90),Z7581,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1001 84),Z4881,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u71 Z2022 71),(R Z5636 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2962 121),Z6965,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4284 u90 90),(R Z7734 u28 28),(R u7 Z343 7)⟩,⟨Z1198,(R (R Z5023 u78 78) u107 107),Z1198,Z1198⟩,⟨Z2295,Z5838,Z2295,Z2295⟩,⟨Z3386,Z7127,Z3386,Z3386⟩⟩,⟨⟨Z559,Z4503,(R (R Z7838 u52 52) u108 108),Z559⟩,⟨(R u93 Z1591 93),(R Z5290 u86 86),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u121 Z2544 121),Z6773,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3616,(R Z7270 u52 52),Z3616,Z3616⟩⟩,⟨⟨Z768,(R Z4747 u78 78),Z768,Z768⟩,⟨Z1825,(R Z5415 u90 90),Z1825,Z1825⟩,⟨Z2713,(R Z6854 u52 52),Z2713,Z2713⟩,⟨Z3809,(R Z7430 u108 108),Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,Z7469,(R u1 Z16 1)⟩,⟨Z811,(R Z4792 u90 90),Z811,Z811⟩,⟨(R Z1866 u108 108),(R Z5476 u107 107),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u63 Z2830 63),(R (R Z6879 u52 52) u108 108),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4107 u78 78),(R Z7614 u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1021 84),(R (R Z4931 u78 78) u86 86),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z2074,Z5684,Z2074,Z2074⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7019,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4347,(R (R Z7759 u28 28) u108 108),(R u65 Z418 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5049 u78 78),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2402,Z6716,Z2402,Z2402⟩,⟨Z3454,Z7181,Z3454,Z3454⟩⟩,⟨⟨(R Z597 u108 108),Z4631,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1701 65),(R Z5322 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z6798,Z2632,Z2632⟩,⟨Z3663,Z7301,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3939 u107 107),Z7505,(R u65 Z33 65)⟩,⟨Z881,(R (R Z4829 u96 96) u107 107),Z881,Z881⟩,⟨(R u102 Z1951 102),Z5497,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2872 u127 127),Z6896,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4208 u86 86),(R (R Z7650 u28 28) u52 52),(R u7 Z314 7)⟩,⟨Z1129,(R (R Z4953 u78 78) u96 96),Z1129,Z1129⟩,⟨(R (R (R u106 Z2186 106) u108 108) u122 122),(R Z5790 u107 107),(R (R (R u106 Z2186 106) u108 108) u122 122),(R (R (R u106 Z2186 106) u108 108) u122 122)⟩,⟨Z3320,Z7061,Z3320,Z3320⟩⟩,⟨⟨(R u106 Z481 106),(R Z4444 u96 96),(R Z7780 u52 52),(R u106 Z481 106)⟩,⟨Z1379,(R Z5214 u86 86),Z1379,Z1379⟩,⟨(R u46 Z2455 46),Z6740,(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3521,Z7204,Z3521,Z3521⟩⟩,⟨⟨(R u46 Z667 46),Z4674,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u106 Z1752 106),(R Z5360 u90 90),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2657,(R Z6816 u52 52),Z2657,Z2657⟩,⟨Z3729,(R Z7349 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4022,Z7547,(R u65 Z66 65)⟩,⟨Z943,(R Z4868 u107 107),Z943,Z943⟩,⟨(R u7 Z1993 7),(R (R Z5622 u96 96) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2927 u118 118),(R Z6928 u108 108),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4247 u86 86),Z7711,(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R Z4988 u78 78) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2247,(R Z5814 u107 107),Z2247,Z2247⟩,⟨Z3353,Z7099,Z3353,Z3353⟩⟩,⟨⟨(R Z541 u107 107),Z4486,(R Z7821 u52 52),(R Z541 u107 107)⟩,⟨(R u94 (R u93 Z1476 93) 94),(R Z5252 u86 86),(R u94 (R u93 Z1476 93) 94),(R u94 (R u93 Z1476 93) 94)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6759,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3568,(R Z7250 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z739 71),Z4722,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1790,(R Z5399 u90 90),Z1790,Z1790⟩,⟨Z2700,(R Z6841 u28 28),Z2700,Z2700⟩,⟨Z3776,(R Z7401 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z156,(R (R Z4070 u78 78) u96 96),(R Z7590 u28 28),Z156⟩,⟨(R u84 Z1005 84),Z4886,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2047,(R Z5641 u96 96),Z2047,Z2047⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6978 u108 108),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4295 u90 90),(R (R Z7739 u28 28) u52 52),(R u71 Z363 71)⟩,⟨(R Z1207 u20 20),(R Z5029 u78 78),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z2304 46),Z5843,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3413,Z7145,Z3413,Z3413⟩⟩,⟨⟨(R Z570 u28 28),(R Z4590 u107 107),(R (R Z7849 u52 52) u108 108),(R Z570 u28 28)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5298 u86 86),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2551 121),Z6779,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3632,Z7275,Z3632,Z3632⟩⟩,⟨⟨Z772,(R Z4769 u86 86),Z772,Z772⟩,⟨Z1833,(R Z5436 u96 96),Z1833,Z1833⟩,⟨(R (R Z2741 u54 54) u61 61),Z6860,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3826,(R Z7440 u108 108),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z7479 u108 108),(R u65 Z20 65)⟩,⟨(R u1 Z823 1),(R Z4796 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u108 108),Z5482,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2837,Z6884,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4115 u78 78),(R Z7619 u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1049 u29 29),(R (R Z4935 u78 78) u86 86),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2095 57),Z5689,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R Z7032 u52 52) u108 108),(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4353,(R (R Z7763 u28 28) u108 108),(R u65 Z427 65)⟩,⟨Z1358,(R (R (R Z5195 u86 86) u90 90) u96 96),Z1358,Z1358⟩,⟨(R u63 Z2415 63),(R Z6721 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3472,Z7187,Z3472,Z3472⟩⟩,⟨⟨Z621,Z4642,Z621,Z621⟩,⟨Z1712,(R (R (R Z5343 u90 90) u96 96) u107 107),Z1712,Z1712⟩,⟨(R Z2638 u52 52),(R Z6802 u108 108),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3670,Z7320,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3976 u78 78),(R Z7518 u108 108),(R u1 Z38 1)⟩,⟨(R Z888 u20 20),(R Z4833 u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R Z5589 u96 96) u107 107),(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R Z2876 u127 127),Z6900,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4224 u86 86),(R Z7669 u108 108),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z4959 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2191,(R Z5794 u107 107),Z2191,Z2191⟩,⟨Z3325,Z7075,Z3325,Z3325⟩⟩,⟨⟨Z499,(R Z4449 u96 96),(R (R Z7792 u52 52) u108 108),Z499⟩,⟨Z1388,(R Z5218 u86 86),Z1388,Z1388⟩,⟨Z2461,Z6745,Z2461,Z2461⟩,⟨Z3528,(R Z7217 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u7 Z707 7),Z4682,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1758 106),(R (R Z5384 u90 90) u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2661,Z6824,Z2661,Z2661⟩,⟨Z3737,(R (R Z7358 u28 28) u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4030,Z7551,(R u65 Z70 65)⟩,⟨(R u84 Z948 84),(R Z4872 u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u71 Z2007 71),(R Z5627 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2941 57),Z6940,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4263 u90 90) u96 96),(R Z7716 u52 52),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),(R Z4995 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2251,Z5820,Z2251,Z2251⟩,⟨Z3372,Z7106,Z3372,Z3372⟩⟩,⟨⟨Z546,Z4491,(R Z7825 u52 52),Z546⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5278 u86 86) u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2515 57),Z6763,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3574,(R (R Z7255 u28 28) u52 52),Z3574,Z3574⟩⟩,⟨⟨(R u71 Z746 71),(R Z4736 u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1815 u107 107),(R Z5404 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u84 Z2705 84),(R Z6845 u28 28),(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3784,Z7408,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4075 u78 78),(R Z7594 u28 28),(R Z164 u20 20)⟩,⟨(R u84 Z1009 84),Z4891,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R Z2054 u38 38),(R Z5648 u96 96),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6988 u108 108),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4303 u90 90),(R Z7745 u28 28),(R u71 Z367 71)⟩,⟨Z1235,(R Z5033 u78 78),Z1235,Z1235⟩,⟨Z2334,Z5853,Z2334,Z2334⟩,⟨Z3424,Z7153,Z3424,Z3424⟩⟩,⟨⟨Z574,(R Z4600 u107 107),Z574,Z574⟩,⟨(R u1 Z1666 1),(R Z5303 u86 86),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6784,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3641,(R Z7283 u108 108),Z3641,Z3641⟩⟩,⟨⟨Z778,(R Z4776 u86 86),Z778,Z778⟩,⟨(R Z1844 u52 52),(R Z5440 u96 96),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2758,Z6864,Z2758,Z2758⟩,⟨Z3830,(R Z7445 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3841,(R (R Z7451 u28 28) u52 52),(R u1 Z6 1)⟩,⟨Z802,(R Z4781 u86 86),Z802,Z802⟩,⟨Z1851,Z5449,Z1851,Z1851⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6870 u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z185,(R Z4094 u78 78),(R Z7603 u52 52),Z185⟩,⟨(R u84 Z1014 84),(R (R (R Z4921 u78 78) u86 86) u90 90),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u102 Z2067 102),(R Z5676 u107 107),(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z3034 57),(R Z7000 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z387,Z4322,(R (R Z7750 u28 28) u108 108),Z387⟩,⟨(R u121 Z1276 121),(R Z5039 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z5860,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3433,Z7162,Z3433,Z3433⟩⟩,⟨⟨Z583,(R Z4614 u107 107),Z583,Z583⟩,⟨(R u1 Z1677 1),(R Z5310 u86 86),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2602,(R Z6789 u108 108),Z2602,Z2602⟩,⟨Z3649,(R Z7289 u108 108),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,(R Z7485 u108 108),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),Z4805,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1899 102),Z5488,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2848,Z6889,Z2848,Z2848⟩⟩,⟨⟨(R Z270 u38 38),(R Z4194 u86 86),(R Z7629 u108 108),(R Z270 u38 38)⟩,⟨Z1079,(R (R Z4944 u78 78) u90 90),Z1079,Z1079⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5696,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u63 Z3231 63),Z7046,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z440,(R Z4423 u96 96),(R (R Z7768 u28 28) u52 52),Z440⟩,⟨Z1370,(R (R Z5202 u86 86) u90 90),Z1370,Z1370⟩,⟨(R (R Z2448 u107 107) u127 127),Z6731,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3500,Z7193,Z3500,Z3500⟩⟩,⟨⟨(R Z647 u78 78),Z4652,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1735 u38 38),(R (R Z5348 u90 90) u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2646,(R Z6808 u28 28),Z2646,Z2646⟩,⟨Z3696,Z7329,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3991,(R Z7530 u28 28),(R u1 Z43 1)⟩,⟨Z928,Z4841,Z928,Z928⟩,⟨Z1977,(R Z5595 u96 96),Z1977,Z1977⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6910,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4229 u86 86),(R Z7694 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R (R Z4979 u78 78) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2202,(R Z5800 u107 107),Z2202,Z2202⟩,⟨Z3333,Z7083,Z3333,Z3333⟩⟩,⟨⟨Z515,(R Z4458 u96 96),(R Z7808 u108 108),Z515⟩,⟨Z1393,(R (R Z5239 u86 86) u96 96),Z1393,Z1393⟩,⟨Z2472,Z6751,Z2472,Z2472⟩,⟨Z3546,Z7227,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z719 7),Z4698,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1771,(R Z5390 u90 90),Z1771,Z1771⟩,⟨Z2693,Z6833,Z2693,Z2693⟩,⟨Z3754,(R Z7381 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4053 u78 78) u86 86),(R Z7568 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z997 84),Z4878,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2018 71),(R Z5633 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2956 121),(R Z6955 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4279 u90 90) u107 107),(R Z7729 u108 108),(R u7 Z340 7)⟩,⟨Z1191,(R Z5000 u78 78),Z1191,Z1191⟩,⟨Z2262,Z5826,Z2262,Z2262⟩,⟨Z3382,Z7121,Z3382,Z3382⟩⟩,⟨⟨Z553,Z4498,Z7831,Z553⟩,⟨(R u63 Z1563 63),(R Z5286 u86 86),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2538 121),Z6768,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3613,(R Z7263 u52 52),Z3613,Z3613⟩⟩,⟨⟨Z759,(R Z4744 u78 78),Z759,Z759⟩,⟨Z1820,(R Z5410 u90 90),Z1820,Z1820⟩,⟨(R u84 Z2710 84),Z6850,(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3803,Z7420,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,Z7461,(R u1 Z13 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z4787 u90 90),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1860,(R Z5473 u107 107),Z1860,Z1860⟩,⟨(R u63 Z2827 63),Z6875,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z194,(R Z4100 u78 78),Z7611,Z194⟩,⟨(R u84 Z1018 84),(R (R (R Z4928 u78 78) u86 86) u107 107),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u102 Z2071 102),Z5681,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R (R Z3069 u107 107) u127 127),Z7016,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4342,(R Z7754 u28 28),(R u1 Z398 1)⟩,⟨Z1296,(R Z5044 u78 78),Z1296,Z1296⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6713,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3445,Z7175,Z3445,Z3445⟩⟩,⟨⟨(R Z594 u108 108),Z4625,(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1695 65),(R Z5319 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2612 u118 118) u122 122),Z6793,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3656,Z7295,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3899 u78 78),(R Z7497 u108 108),(R u65 Z30 65)⟩,⟨Z859,Z4809,Z859,Z859⟩,⟨(R u102 Z1905 102),Z5494,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2858,Z6893,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z306 7),(R Z4205 u86 86),(R Z7639 u108 108),(R u7 Z306 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z4948 u78 78) u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u106 Z2171 106),Z5703,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3317,(R Z7051 u52 52),Z3317,Z3317⟩⟩,⟨⟨Z454,(R Z4438 u96 96),Z7777,Z454⟩,⟨Z1375,(R (R Z5209 u86 86) u96 96),Z1375,Z1375⟩,⟨(R (R Z2452 u107 107) u127 127),Z6735,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3506,(R Z7200 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z657,Z4662,Z657,Z657⟩,⟨(R u106 Z1746 106),(R Z5356 u90 90),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2652,Z6813,Z2652,Z2652⟩,⟨Z3719,(R Z7343 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4002,Z7543,(R u65 Z63 65)⟩,⟨(R Z940 u20 20),Z4845,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1987 7),(R (R Z5619 u96 96) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2923,(R Z6922 u28 28),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z328 71),(R Z4239 u86 86),Z7705,(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R (R Z4985 u78 78) u96 96),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2212,(R Z5805 u107 107),Z2212,Z2212⟩,⟨Z3341,Z7095,Z3341,Z3341⟩⟩,⟨⟨Z522,(R Z4478 u107 107),(R Z7817 u52 52),Z522⟩,⟨(R u84 Z1440 84),(R (R Z5249 u86 86) u107 107),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2502 u108 108) u110 110),Z6756,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩,⟨Z3563,Z7245,Z3563,Z3563⟩⟩,⟨⟨(R u7 Z725 7),Z4711,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1787,(R Z5395 u90 90),Z1787,Z1787⟩,⟨Z2697,Z6838,Z2697,Z2697⟩,⟨Z3762,(R (R Z7393 u52 52) u108 108),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4059 u78 78) u90 90),(R Z7584 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1002 84),Z4883,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2023 71),(R Z5638 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2963 121),(R Z6967 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4286 u90 90),(R Z7736 u28 28),(R u7 Z344 7)⟩,⟨Z1202,(R (R Z5024 u78 78) u107 107),Z1202,Z1202⟩,⟨(R u46 Z2296 46),Z5839,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3388,(R Z7130 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z561,Z4504,(R Z7843 u108 108),Z561⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5292 u86 86),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u121 Z2547 121),(R Z6775 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3617,Z7272,Z3617,Z3617⟩⟩,⟨⟨Z769,(R Z4748 u78 78),Z769,Z769⟩,⟨Z1827,(R Z5431 u96 96),Z1827,Z1827⟩,⟨Z2719,Z6856,Z2719,Z2719⟩,⟨Z3823,Z7431,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R Z7470 u108 108),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z4793 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1867,(R Z5477 u107 107),Z1867,Z1867⟩,⟨Z2832,(R Z6880 u108 108),Z2832,Z2832⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4111 u78 78),Z7615,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R (R Z4932 u78 78) u86 86),Z1023,Z1023⟩,⟨Z2076,Z5685,Z2076,Z2076⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7020 u52 52),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4348,(R Z7760 u28 28),(R u65 Z421 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5052 u78 78),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u63 Z2404 63),Z6717,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3469,Z7182,Z3469,Z3469⟩⟩,⟨⟨(R Z598 u108 108),Z4635,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u65 Z1703 65),(R Z5323 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2634 u52 52),Z6799,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3665,(R Z7303 u108 108),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3947,Z7506,(R u65 Z34 65)⟩,⟨Z882,(R Z4830 u96 96),Z882,Z882⟩,⟨(R u102 Z1954 102),Z5499,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R Z2873 u127 127),(R Z6897 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4218 u86 86) u107 107),Z7660,(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R Z4954 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z5791 u107 107),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3321,(R Z7064 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4446 u96 96),(R Z7783 u108 108),(R (R Z487 u78 78) u90 90)⟩,⟨Z1384,(R Z5215 u86 86),Z1384,Z1384⟩,⟨(R u46 Z2456 46),Z6741,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3522,Z7208,Z3522,Z3522⟩⟩,⟨⟨(R u46 Z670 46),Z4675,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1754,(R Z5361 u90 90),Z1754,Z1754⟩,⟨Z2658,Z6817,Z2658,Z2658⟩,⟨Z3732,(R Z7353 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4023,(R Z7548 u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z944 84),(R Z4869 u107 107),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u7 Z1995 7),(R (R Z5623 u96 96) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2928 u118 118) u128 128),Z6931,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4254 u90 90),Z7713,(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z4989 u78 78) u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2248,Z5817,Z2248,Z2248⟩,⟨Z3355,Z7100,Z3355,Z3355⟩⟩,⟨⟨(R Z543 u107 107),Z4487,Z7822,(R Z543 u107 107)⟩,⟨(R u94 (R u93 Z1479 93) 94),(R Z5255 u86 86),(R u94 (R u93 Z1479 93) 94),(R u94 (R u93 Z1479 93) 94)⟩,⟨Z2507,(R Z6760 u108 108),Z2507,Z2507⟩,⟨Z3569,(R Z7252 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u71 Z740 71),Z4723,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,(R Z5400 u90 90),Z1791,Z1791⟩,⟨(R u84 Z2701 84),(R Z6842 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3778,Z7403,Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4071 u78 78) u96 96),(R Z7591 u28 28),Z159⟩,⟨(R u84 Z1006 84),Z4887,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2049,(R Z5643 u96 96),Z2049,Z2049⟩,⟨(R u57 Z3020 57),(R Z6980 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4298 u90 90),(R Z7741 u28 28),(R u71 Z364 71)⟩,⟨(R u84 Z1215 84),(R Z5030 u78 78),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2310,Z5845,Z2310,Z2310⟩,⟨Z3415,Z7146,Z3415,Z3415⟩⟩,⟨⟨(R Z571 u28 28),(R Z4594 u107 107),(R (R Z7851 u52 52) u108 108),(R Z571 u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5299 u86 86),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2556,Z6780,Z2556,Z2556⟩,⟨Z3633,(R Z7276 u52 52),Z3633,Z3633⟩⟩,⟨⟨Z774,(R (R Z4771 u86 86) u96 96),Z774,Z774⟩,⟨Z1836,(R Z5437 u96 96),Z1836,Z1836⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6861 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3827,Z7441,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,Z7480,(R u65 Z21 65)⟩,⟨(R u1 Z825 1),(R Z4797 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z5483,Z1871,Z1871⟩,⟨Z2838,Z6885,Z2838,Z2838⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4116 u78 78),Z7622,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1064 93),(R (R Z4937 u78 78) u90 90),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u57 Z2097 57),Z5691,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3119 u122 122) u128 128),Z7038,(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z4355,(R (R (R Z7764 u28 28) u52 52) u108 108),(R u65 Z428 65)⟩,⟨Z1361,(R (R Z5196 u86 86) u90 90),Z1361,Z1361⟩,⟨(R u63 Z2418 63),Z6723,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3488,Z7188,Z3488,Z3488⟩⟩,⟨⟨(R Z625 u29 29),Z4643,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1715,(R (R Z5344 u90 90) u96 96),Z1715,Z1715⟩,⟨Z2640,Z6803,Z2640,Z2640⟩,⟨Z3689,(R Z7322 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3982 u86 86),Z7521,(R u1 Z39 1)⟩,⟨(R u84 Z894 84),(R Z4834 u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z5590 u96 96),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R Z2877 u127 127),Z6902,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4225 u86 86),(R Z7671 u52 52),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R Z4960 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,(R Z5796 u107 107),Z2194,Z2194⟩,⟨Z3326,Z7076,Z3326,Z3326⟩⟩,⟨⟨Z500,(R Z4450 u96 96),(R Z7796 u52 52),Z500⟩,⟨Z1389,(R Z5219 u86 86),Z1389,Z1389⟩,⟨Z2463,(R Z6746 u52 52),Z2463,Z2463⟩,⟨Z3530,Z7220,Z3530,Z3530⟩⟩,⟨⟨(R u7 Z710 7),Z4683,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1765,(R (R Z5385 u90 90) u107 107),Z1765,Z1765⟩,⟨Z2662,(R Z6829 u28 28),Z2662,Z2662⟩,⟨Z3738,Z7367,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4031,(R Z7557 u108 108),(R u65 Z71 65)⟩,⟨(R u84 Z952 84),(R Z4873 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u71 Z2010 71),(R Z5628 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2946 57),(R Z6942 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4265 u90 90),(R Z7719 u108 108),(R u7 Z336 7)⟩,⟨Z1177,(R Z4996 u78 78),Z1177,Z1177⟩,⟨Z2252,Z5821,Z2252,Z2252⟩,⟨Z3373,Z7107,Z3373,Z3373⟩⟩,⟨⟨Z547,Z4492,(R Z7827 u108 108),Z547⟩,⟨Z1553,(R (R Z5279 u86 86) u107 107),Z1553,Z1553⟩,⟨(R u57 Z2516 57),Z6764,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3575,(R Z7256 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4738 u78 78) u96 96),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1816 u107 107),(R Z5405 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2706,(R (R Z6846 u28 28) u52 52),Z2706,Z2706⟩,⟨Z3786,(R Z7409 u52 52),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4086 u78 78) u107 107),(R (R Z7595 u28 28) u52 52),(R Z166 u20 20)⟩,⟨(R u84 Z1010 84),Z4892,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2055,(R Z5672 u107 107),Z2055,Z2055⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z6996 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4304 u90 90),(R (R Z7746 u28 28) u52 52),(R u71 Z368 71)⟩,⟨(R u57 Z1239 57),(R Z5034 u78 78),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2336,Z5854,Z2336,Z2336⟩,⟨Z3425,(R Z7154 u108 108),Z3425,Z3425⟩⟩,⟨⟨Z575,(R Z4602 u107 107),Z575,Z575⟩,⟨(R u1 Z1668 1),(R Z5304 u86 86),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6785,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3642,Z7284,Z3642,Z3642⟩⟩,⟨⟨Z779,(R Z4777 u86 86),Z779,Z779⟩,⟨Z1845,(R Z5445 u107 107),Z1845,Z1845⟩,⟨Z2761,(R Z6865 u108 108),Z2761,Z2761⟩,⟨Z3832,(R Z7446 u28 28),Z3832,Z3832⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R Z7452 u28 28),(R u1 Z7 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R Z4782 u86 86),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1854,Z5450,Z1854,Z1854⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6872 u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4095 u78 78),Z7605,(R u84 Z186 84)⟩,⟨(R u84 Z1015 84),(R (R Z4922 u78 78) u86 86),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u102 Z2068 102),(R Z5677 u107 107),(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u121 Z3046 121),Z7002,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4323,(R Z7751 u28 28),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R Z5040 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2347 u125 125),Z5864,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3437,(R Z7163 u108 108),Z3437,Z3437⟩⟩,⟨⟨Z584,Z4621,Z584,Z584⟩,⟨(R u65 Z1689 65),(R (R Z5314 u90 90) u96 96),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2607 u118 118) u122 122),Z6790,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3651,(R Z7292 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,(R Z7488 u52 52),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),Z4806,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1900 102),Z5489,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2852,Z6890,Z2852,Z2852⟩⟩,⟨⟨(R u102 Z286 102),(R Z4195 u86 86),(R Z7630 u52 52),(R u102 Z286 102)⟩,⟨Z1082,(R (R Z4945 u78 78) u90 90),Z1082,Z1082⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5698,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7047,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z443,(R (R Z4434 u96 96) u107 107),Z7769,Z443⟩,⟨Z1372,(R (R Z5203 u86 86) u90 90),Z1372,Z1372⟩,⟨(R Z2449 u107 107),Z6732,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3501,Z7195,Z3501,Z3501⟩⟩,⟨⟨Z653,Z4654,Z653,Z653⟩,⟨Z1741,(R (R Z5349 u90 90) u96 96),Z1741,Z1741⟩,⟨Z2647,Z6810,Z2647,Z2647⟩,⟨Z3703,Z7332,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3998 u96 96),Z7532,(R u1 Z44 1)⟩,⟨Z932,Z4842,Z932,Z932⟩,⟨(R u7 Z1981 7),(R Z5596 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6913 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4231 u86 86),(R (R Z7695 u28 28) u52 52),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4982 u78 78) u96 96) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2204,(R Z5802 u107 107),Z2204,Z2204⟩,⟨Z3335,Z7084,Z3335,Z3335⟩⟩,⟨⟨Z517,(R Z4459 u96 96),(R Z7810 u52 52),Z517⟩,⟨(R u84 Z1428 84),(R (R Z5240 u86 86) u96 96),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2479 u64 64),Z6753,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3547,(R Z7238 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z720 7),Z4702,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1773,(R Z5391 u90 90),Z1773,Z1773⟩,⟨Z2694,Z6834,Z2694,Z2694⟩,⟨Z3756,Z7382,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4055 u78 78) u86 86),(R Z7576 u52 52),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z998 84),Z4879,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u71 Z2019 71),(R Z5634 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2957 121),(R Z6961 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4282 u90 90),(R Z7732 u52 52),(R u7 Z341 7)⟩,⟨Z1196,(R (R Z5021 u78 78) u107 107),Z1196,Z1196⟩,⟨(R Z2264 u42 42),Z5830,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3384,Z7122,Z3384,Z3384⟩⟩,⟨⟨Z555,Z4501,(R Z7832 u52 52),Z555⟩,⟨(R Z1574 u29 29),(R Z5288 u86 86),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2541 121),(R Z6769 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,Z7265,Z3614,Z3614⟩⟩,⟨⟨Z761,(R Z4745 u78 78),Z761,Z761⟩,⟨Z1822,(R Z5412 u90 90),Z1822,Z1822⟩,⟨(R u84 Z2711 84),(R Z6852 u108 108),(R u84 Z2711 84),(R u84 Z2711 84)⟩,⟨Z3805,(R Z7421 u52 52),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R Z7464 u108 108),(R u1 Z14 1)⟩,⟨(R Z809 u96 96),(R (R Z4790 u90 90) u107 107),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1863,(R Z5474 u107 107),Z1863,Z1863⟩,⟨Z2828,(R Z6876 u52 52),Z2828,Z2828⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4102 u78 78),Z7612,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1019 84),(R (R Z4929 u78 78) u86 86),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u102 Z2072 102),Z5682,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z3071,Z7017,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z402 1),Z4343,(R (R Z7755 u28 28) u108 108),(R u1 Z402 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5045 u78 78),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6714,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3446,Z7176,Z3446,Z3446⟩⟩,⟨⟨(R Z595 u108 108),Z4627,(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1698 65),(R Z5320 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z6794,Z2613,Z2613⟩,⟨Z3658,(R Z7297 u28 28),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3907 u86 86),(R Z7499 u52 52),(R u65 Z31 65)⟩,⟨Z864,Z4810,Z864,Z864⟩,⟨Z1914,Z5495,Z1914,Z1914⟩,⟨Z2863,Z6894,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z308 7),(R Z4206 u86 86),(R Z7647 u28 28),(R u7 Z308 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z4949 u78 78) u90 90),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z5705,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3318,Z7052,Z3318,Z3318⟩⟩,⟨⟨(R Z462 u42 42),(R Z4439 u96 96),(R Z7778 u108 108),(R Z462 u42 42)⟩,⟨Z1376,(R Z5210 u86 86),Z1376,Z1376⟩,⟨(R (R Z2453 u107 107) u127 127),Z6737,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3517,Z7201,Z3517,Z3517⟩⟩,⟨⟨Z663,Z4663,Z663,Z663⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5358 u90 90),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2655,(R Z6814 u108 108),Z2655,Z2655⟩,⟨Z3722,Z7346,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4003,Z7545,(R u65 Z64 65)⟩,⟨(R Z941 u20 20),Z4846,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1990 7),(R (R Z5620 u96 96) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2925 u118 118) u128 128),Z6925,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4243 u86 86),Z7707,(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R Z4986 u78 78) u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2213,(R Z5808 u107 107),Z2213,Z2213⟩,⟨Z3351,Z7096,Z3351,Z3351⟩⟩,⟨⟨Z525,Z4482,(R Z7819 u108 108),Z525⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z5250 u86 86),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z6757,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3564,(R Z7246 u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u71 Z733 71),Z4714,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,(R Z5397 u90 90),Z1788,Z1788⟩,⟨Z2698,(R Z6839 u28 28),Z2698,Z2698⟩,⟨Z3763,(R Z7394 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4062 u78 78),(R Z7588 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1003 84),Z4884,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z2030,(R Z5639 u96 96),Z2030,Z2030⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6972 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4292 u90 90),(R (R Z7737 u28 28) u108 108),(R u71 Z361 71)⟩,⟨(R Z1203 u20 20),(R (R Z5025 u78 78) u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2297 46),Z5840,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3390,(R Z7132 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z564,Z4506,(R (R Z7844 u52 52) u108 108),Z564⟩,⟨Z1614,(R Z5294 u86 86),Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z6777 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3619,Z7273,Z3619,Z3619⟩⟩,⟨⟨Z770,(R Z4749 u78 78),Z770,Z770⟩,⟨Z1829,(R (R Z5434 u96 96) u107 107),Z1829,Z1829⟩,⟨Z2735,Z6858,Z2735,Z2735⟩,⟨Z3824,(R Z7434 u28 28),Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7471,(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4794 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1868 u108 108),(R Z5478 u107 107),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u63 Z2833 63),(R Z6881 u52 52),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4113 u78 78),(R Z7616 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1044 u29 29),(R (R Z4933 u78 78) u86 86),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2081,Z5687,Z2081,Z2081⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7023 u108 108),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4350,(R (R Z7761 u28 28) u52 52),(R u65 Z422 65)⟩,⟨Z1341,(R Z5054 u78 78),Z1341,Z1341⟩,⟨(R u63 Z2407 63),Z6719,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3470,(R Z7184 u108 108),Z3470,Z3470⟩⟩,⟨⟨Z599,Z4639,Z599,Z599⟩,⟨(R u65 Z1704 65),(R Z5324 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2635 u52 52),Z6800,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3666,Z7313,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3967,(R Z7508 u108 108),(R u1 Z36 1)⟩,⟨Z884,(R Z4831 u96 96),Z884,Z884⟩,⟨(R u102 Z1957 102),Z5500,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2874,Z6898,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z316 7),(R Z4221 u86 86),Z7662,(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R (R Z4957 u78 78) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z5792 u107 107),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3322,Z7069,Z3322,Z3322⟩⟩,⟨⟨Z493,(R Z4447 u96 96),(R Z7787 u108 108),Z493⟩,⟨Z1385,(R Z5216 u86 86),Z1385,Z1385⟩,⟨(R u46 Z2458 46),Z6743,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3524,(R Z7211 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z673 u30 30),Z4676,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R (R Z5382 u90 90) u107 107),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2659,Z6818,Z2659,Z2659⟩,⟨Z3733,(R Z7355 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4026,Z7549,(R u65 Z68 65)⟩,⟨(R u84 Z945 84),(R Z4870 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1996 7),(R Z5625 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z2930 u118 118) u128 128),(R Z6936 u28 28),(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4255 u90 90),(R Z7714 u108 108),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R (R Z4993 u78 78) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2249,Z5818,Z2249,Z2249⟩,⟨Z3357,Z7101,Z3357,Z3357⟩⟩,⟨⟨(R Z544 u107 107),Z4489,(R Z7823 u108 108),(R Z544 u107 107)⟩,⟨(R u94 (R u93 Z1481 93) 94),(R Z5256 u86 86),(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩,⟨(R u57 Z2509 57),Z6761,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3570,(R (R Z7253 u28 28) u108 108),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4734 u78 78) u86 86),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1813 u107 107),(R Z5401 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u84 Z2702 84),(R Z6843 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩,⟨Z3780,Z7405,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4072 u78 78) u96 96),(R Z7592 u28 28),(R Z162 u20 20)⟩,⟨(R u84 Z1007 84),Z4889,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z2052 u38 38),(R Z5644 u96 96),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3021 57),(R Z6982 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4300 u90 90),(R Z7743 u28 28),(R u71 Z365 71)⟩,⟨(R u84 Z1227 84),(R Z5031 u78 78),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2321 u61 61),Z5847,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3417,Z7151,Z3417,Z3417⟩⟩,⟨⟨(R Z572 u28 28),(R Z4598 u107 107),(R Z7852 u52 52),(R Z572 u28 28)⟩,⟨Z1659,(R Z5300 u86 86),Z1659,Z1659⟩,⟨Z2560,Z6782,Z2560,Z2560⟩,⟨Z3635,Z7277,Z3635,Z3635⟩⟩,⟨⟨Z775,(R Z4772 u86 86),Z775,Z775⟩,⟨(R Z1839 u52 52),(R Z5438 u96 96),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6862,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3828,(R Z7442 u52 52),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R Z7481 u52 52),(R u65 Z22 65)⟩,⟨(R u1 Z827 1),(R Z4800 u96 96),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1893 u38 38),Z5484,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u63 Z2839 63),Z6886,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z247,(R (R Z4190 u86 86) u90 90),(R Z7623 u108 108),Z247⟩,⟨(R u93 Z1067 93),(R (R (R Z4939 u78 78) u90 90) u96 96),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u57 Z2100 57),Z5693,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7040,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z4359,(R (R Z7765 u28 28) u108 108),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5199 u86 86) u90 90) u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2423,Z6724,Z2423,Z2423⟩,⟨Z3489,Z7190,Z3489,Z3489⟩⟩,⟨⟨(R u93 Z637 93),Z4644,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1728,(R (R Z5345 u90 90) u96 96),Z1728,Z1728⟩,⟨Z2642,(R Z6804 u52 52),Z2642,Z2642⟩,⟨Z3690,Z7324,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3983 u86 86),(R Z7526 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),(R Z4835 u96 96),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),(R Z5591 u96 96),(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨Z2878,Z6903,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z320 71),(R Z4226 u86 86),(R Z7690 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z4961 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,(R Z5797 u107 107),Z2196,Z2196⟩,⟨Z3327,(R Z7078 u108 108),Z3327,Z3327⟩⟩,⟨⟨Z503,(R Z4451 u96 96),Z7798,Z503⟩,⟨Z1390,(R Z5220 u86 86),Z1390,Z1390⟩,⟨(R u46 Z2465 46),Z6748,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3531,(R Z7223 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R u7 Z713 7),Z4686,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1767,(R (R Z5386 u90 90) u107 107),Z1767,Z1767⟩,⟨Z2663,Z6830,Z2663,Z2663⟩,⟨Z3739,Z7378,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z88,Z4038,(R Z7561 u108 108),Z88⟩,⟨Z958,(R Z4874 u107 107),Z958,Z958⟩,⟨(R u71 Z2012 71),(R Z5629 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z6943,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4266 u90 90),(R Z7723 u108 108),(R u7 Z337 7)⟩,⟨Z1182,(R Z4997 u78 78),Z1182,Z1182⟩,⟨Z2259,Z5823,Z2259,Z2259⟩,⟨Z3375,Z7110,Z3375,Z3375⟩⟩,⟨⟨Z548,Z4494,(R (R Z7828 u52 52) u108 108),Z548⟩,⟨Z1559,(R (R Z5280 u86 86) u107 107),Z1559,Z1559⟩,⟨(R u57 Z2518 57),Z6765,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,Z7258,Z3579,Z3579⟩⟩,⟨⟨(R u71 Z749 71),(R Z4739 u78 78),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u107 107),(R Z5406 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u84 Z2707 84),(R Z6847 u28 28),(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3787,(R Z7413 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4087 u78 78) u107 107),(R Z7596 u28 28),(R u84 Z181 84)⟩,⟨(R u84 Z1011 84),Z4894,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u102 Z2057 102),(R Z5673 u107 107),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6997 u28 28) u108 108),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4306 u90 90),(R Z7747 u28 28),(R u71 Z369 71)⟩,⟨(R u57 Z1244 57),(R Z5036 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2342 u110 110) u125 125),Z5855,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3427,Z7155,Z3427,Z3427⟩⟩,⟨⟨Z577,(R Z4603 u107 107),Z577,Z577⟩,⟨(R u1 Z1672 1),(R Z5305 u86 86),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6786,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3644,(R Z7285 u52 52),Z3644,Z3644⟩⟩,⟨⟨Z780,(R Z4778 u86 86),Z780,Z780⟩,⟨Z1847,Z5446,Z1847,Z1847⟩,⟨Z2764,Z6866,Z2764,Z2764⟩,⟨Z3833,(R Z7448 u28 28),Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34886 ok34886)
