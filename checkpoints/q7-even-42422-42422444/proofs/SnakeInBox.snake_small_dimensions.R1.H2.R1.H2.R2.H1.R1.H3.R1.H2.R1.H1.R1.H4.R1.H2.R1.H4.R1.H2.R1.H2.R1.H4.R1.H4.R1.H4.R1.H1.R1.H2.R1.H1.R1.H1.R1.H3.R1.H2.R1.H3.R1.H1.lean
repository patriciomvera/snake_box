import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s32032 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211529) (lf 8781415875692177211418) (lf 90117)) (node (lf 2214846487) (lf 13691347020) (lf 2214846487) (lf 2214846487)) (node (lf 106115624206496) (lf 9150422824656682041388) (lf 106115624206496) (lf 106115624206496)) (node (lf 1843421) (lf 6051198663690790535176) (lf 1843421) (lf 1843421))) (node (node (lf 352267) (lf 3309887) (lf 8560081975002093977638) (lf 352267)) (node (lf 15235113123) (lf 131950724382792) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852041) (lf 8486457135990288580660) (lf 48933703852041) (lf 48933703852041)) (node (lf 129757943185572) (lf 7231889363602151653384) (lf 129757943185572) (lf 129757943185572))) (node (node (lf 14027202705) (lf 3441009) (lf 8560226107782356140102) (lf 14027202705)) (node (lf 90673421238057828838834188) (lf 94568200896536) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893198023) (lf 136353804124246) (lf 13893198023) (lf 13893198023)) (node (lf 1062978719843958954) (lf 8781325796003048243212) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1677910037) (lf 1035913685531148316) (lf 1677910037) (lf 1677910037)) (node (lf 4094074901) (lf 810733699665920028) (lf 4094074901) (lf 4094074901)) (node (lf 119311441748119) (lf 8855491109851092566092) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367650955440) (lf 8781343814799604269076) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1138823) (lf 3326229) (lf 7305658338692754096160) (lf 1138823)) (node (lf 12819095703) (lf 16107266160) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 8855355984270085161004) (lf 14161633475) (lf 14161633475)) (node (lf 15101321423) (lf 7231799291609604079624) (lf 15101321423) (lf 15101321423))) (node (node (lf 95118293049477) (lf 3457353) (lf 7969930279830390702118) (lf 95118293049477)) (node (lf 126455515504774) (lf 112159515197516) (lf 126455515504774) (lf 126455515504774)) (node (lf 13893198019) (lf 1116991672091082804) (lf 13893198019) (lf 13893198019)) (node (lf 131407277777063) (lf 7674701293364533772296) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3288719403) (lf 126454038577176) (lf 3288719403) (lf 3288719403)) (node (lf 101553901350691461298454544) (lf 16644030584) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1941709) (lf 7231844329804901122060) (lf 1941709) (lf 1941709))) (node (node (lf 119307280507029) (lf 94567328710700) (lf 119307280507029) (lf 119307280507029)) (node (lf 991257) (lf 131951865233436) (lf 991257) (lf 991257)) (node (lf 9076770979996205891734) (lf 8634112172065223917654) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1859795) (lf 7969930269934786052116) (lf 1859795) (lf 1859795)))) (node (node (node (lf 4630618117) (lf 3522845) (lf 7010510435711887654948) (lf 4630618117)) (node (lf 123705863954589) (lf 1053944574500093963) (lf 123705863954589) (lf 123705863954589)) (node (lf 56630687899719) (lf 116560312827956) (lf 56630687899719) (lf 56630687899719)) (node (lf 123710025212065) (lf 6051252706886319079432) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1433745) (lf 3424597) (lf 7969849220534656024624) (lf 1433745)) (node (lf 860197) (lf 1035945571368353878) (lf 860197) (lf 860197)) (node (lf 130306155323595) (lf 128655746220096) (lf 130306155323595) (lf 130306155323595)) (node (lf 66528037642343) (lf 7674755336560062316552) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 99516339658901) (lf 10200743947) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452267) (lf 1080947480969412632) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 1008922871206674504) (lf 14295916739) (lf 14295916739)) (node (lf 132507192090831) (lf 7010528436916257636364) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10404224882845061103626) (lf 12080021515) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4094124085) (lf 8486457122796149047324) (lf 4094124085) (lf 4094124085)) (node (lf 53332287332377) (lf 936833392740794394) (lf 53332287332377) (lf 53332287332377)) (node (lf 16577781975) (lf 7969849206241004863510) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1122439) (lf 3506477) (lf 7674737337554715590692) (lf 1122439)) (node (lf 8265006124671624773784) (lf 1080969471201902603) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 48933166964805) (lf 918833285130944564) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925347) (lf 7969732104954111623176) (lf 1925347) (lf 1925347))) (node (node (lf 5435957261) (lf 3514795) (lf 7969930293024530235454) (lf 5435957261)) (node (lf 129205167038635) (lf 126453166358630) (lf 129205167038635) (lf 129205167038635)) (node (lf 8707854109071898083468) (lf 126457528238156) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 59930564976683) (lf 6051198665889813790732) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 47830433718291) (lf 810733704162213916) (lf 47830433718291) (lf 47830433718291)) (node (lf 132503030833297) (lf 9150593950447406153752) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510330671253) (lf 1080992560946430024) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856716849) (lf 8191291194421656813580) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10478020867438799912972) (lf 1080962874132037643) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 106115691405471) (lf 810742499382820908) (lf 106115691405471) (lf 106115691405471)) (node (lf 136903762026649) (lf 5682227753418909384712) (lf 136903762026649) (lf 136903762026649)) (node (lf 1941725) (lf 7305631313796454940698) (lf 1941725) (lf 1941725))))) (node (node (node (node (lf 155659) (lf 3178765) (lf 7453340374375221149722) (lf 155659)) (node (lf 4228112411) (lf 14362435670) (lf 4228112411) (lf 4228112411)) (node (lf 12953452704) (lf 864785694911365164) (lf 12953452704) (lf 12953452704)) (node (lf 15101305045) (lf 7231790284410349322248) (lf 15101305045) (lf 15101305045))) (node (node (lf 1400971) (lf 3547567) (lf 7305793449980110340134) (lf 1400971)) (node (lf 99517413499043) (lf 9329164360) (lf 99517413499043) (lf 99517413499043)) (node (lf 99135754527523827993837576) (lf 8486511179185817124916) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1892455) (lf 8560054936911655288840) (lf 1892455) (lf 1892455))) (node (node (lf 1812111379) (lf 3252619) (lf 8191291228506517274698) (lf 1812111379)) (node (lf 95119232770189) (lf 8855211858086892765208) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040714439) (lf 131956428636256) (lf 16040714439) (lf 16040714439)) (node (lf 7315742797) (lf 6493947545257412608012) (lf 7315742797) (lf 7315742797))) (node (node (lf 1677910025) (lf 1080949681804935196) (lf 1677910025) (lf 1677910025)) (node (lf 12148162708) (lf 8633886960198017777692) (lf 12148162708) (lf 12148162708)) (node (lf 135804250415303) (lf 8265105231896812109908) (lf 135804250415303) (lf 135804250415303)) (node (lf 958547) (lf 7231844334202947633172) (lf 958547) (lf 958547)))) (node (node (node (lf 1204363) (lf 3293463) (lf 7453250305681208459296) (lf 1204363)) (node (lf 53328528793629) (lf 16644137080) (lf 53328528793629) (lf 53328528793629)) (node (lf 46734412161093) (lf 9150539918246993887276) (lf 46734412161093) (lf 46734412161093)) (node (lf 14967038111) (lf 8191029983444245594120) (lf 14967038111) (lf 14967038111))) (node (node (lf 7527046280383705464964) (lf 3375437) (lf 8560262118987189125158) (lf 7527046280383705464964)) (node (lf 2617548809) (lf 1008922873824018516) (lf 2617548809) (lf 2617548809)) (node (lf 8634004080183119200394) (lf 117660227125306) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131407143526599) (lf 7305793433487435923464) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 46731190542357) (lf 3359103) (lf 46731190542357) (lf 46731190542357)) (node (lf 3154468903) (lf 10201579544) (lf 3154468903) (lf 3154468903)) (node (lf 132505178579089) (lf 102263037689914) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129856929895) (lf 7969714092754625363980) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 88520954912905) (lf 963864887586111532) (lf 88520954912905) (lf 88520954912905)) (node (lf 94905178124558541550665770) (lf 837755297430192156) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287348821) (lf 9150639026026098540640) (lf 53332287348821) (lf 53332287348821)) (node (lf 991349) (lf 8191048005539336503318) (lf 991349) (lf 991349)))) (node (node (node (lf 11074084997) (lf 3277089) (lf 7674593222366639472676) (lf 11074084997)) (node (lf 88521223381137) (lf 1116994971498381370) (lf 88521223381137) (lf 88521223381137)) (node (lf 98531217821732469624815622) (lf 128654940913716) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 7231844327605877866504) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 1695883) (lf 3359063) (lf 7674737344151785357360) (lf 1695883)) (node (lf 7046832137) (lf 1117010364661170262) (lf 7046832137) (lf 7046832137)) (node (lf 112713566560397) (lf 13690830920) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121032807) (lf 8191291192222633558024) (lf 8121032807) (lf 8121032807))) (node (node (lf 117110136316053) (lf 918817891967762443) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 8855355973274968883224) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 116556688949320) (lf 14430134419) (lf 14430134419)) (node (lf 131407411994831) (lf 7231916387398939181068) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12550643867) (lf 864790088797028363) (lf 12550643867) (lf 12550643867)) (node (lf 4362575917) (lf 1008892086894460956) (lf 4362575917) (lf 4362575917)) (node (lf 66526963769417) (lf 936845487368699952) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872496543863466164312) (lf 7674728322658879438870) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1122313) (lf 3424565) (lf 8560262117887677497380) (lf 1122313)) (node (lf 1335331) (lf 105562445430848) (lf 1335331) (lf 1335331)) (node (lf 57729796874311) (lf 1053941275965325364) (lf 57729796874311) (lf 57729796874311)) (node (lf 15504007363) (lf 6272640657369000624136) (lf 15504007363) (lf 15504007363))) (node (node (lf 3288604689) (lf 3457383) (lf 7969885260326791331908) (lf 3288604689)) (node (lf 8633859947400709554314) (lf 1117021359777448042) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 13691240524) (lf 6376005711) (lf 6376005711)) (node (lf 109412288176133265261412394) (lf 7010429357724455305228) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 10256777027746147745798) (lf 837755301926486044) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1080961229026328720) (lf 9150666008041444212760) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 990909030104334484) (lf 131949851967560) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13577312605488510795824) (lf 7010438369321756573716) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 121506572230797) (lf 98964502642699) (lf 121506572230797) (lf 121506572230797)) (node (lf 864796144299262110) (lf 112161729380396) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1117012018962530456) (lf 6272523563778688778248) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 14093884496544902529086) (lf 6125057707475405668378) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 548883) (lf 3162383) (lf 8191246166121964421146) (lf 548883)) (node (lf 6375858207) (lf 15436144742) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 1035922479140896812) (lf 5033746499) (lf 5033746499)) (node (lf 14832803997) (lf 8191020976244990836744) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217707533) (lf 3162439) (lf 7453376409769309945894) (lf 42334217707533)) (node (lf 12148121765) (lf 1008918476045942860) (lf 12148121765) (lf 12148121765)) (node (lf 12175202411205714526218) (lf 1008905281033994292) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 61029808136231) (lf 7305703361494888349704) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 10403094675) (lf 3449251) (lf 8560289163674697580624) (lf 10403094675)) (node (lf 130304007577741) (lf 8486313005409049673752) (lf 130304007577741) (lf 130304007577741)) (node (lf 53331750412361) (lf 131956831289446) (lf 53331750412361) (lf 53331750412361)) (node (lf 7315497005) (lf 7453178237092054122508) (lf 7315497005) (lf 7315497005))) (node (node (lf 1677893641) (lf 810742500255236140) (lf 1677893641) (lf 1677893641)) (node (lf 4362510361) (lf 105563585773596) (lf 4362510361) (lf 4362510361)) (node (lf 118211661586583) (lf 9150593983432754987092) (lf 118211661586583) (lf 118211661586583)) (node (lf 974931) (lf 7969714097152671875092) (lf 974931) (lf 974931)))) (node (node (node (lf 1597587) (lf 3277083) (lf 7674737335355692335136) (lf 1597587)) (node (lf 53330676293661) (lf 864793387331960843) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758931139) (lf 9150638997438796218412) (lf 13758931139) (lf 13758931139)) (node (lf 53332690018337) (lf 6051225685288554807304) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 385035) (lf 3490125) (lf 8781695105466144456742) (lf 385035)) (node (lf 7046832167) (lf 1080980468130512980) (lf 7046832167) (lf 7046832167)) (node (lf 42336231399437) (lf 131953878499386) (lf 42336231399437) (lf 42336231399437)) (node (lf 135805189808295) (lf 8191237149027105013768) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 83418980840614172431630340) (lf 3473791) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7449468967) (lf 8486367048604578218008) (lf 7449468967) (lf 7449468967)) (node (lf 8855446076609906966672) (lf 8486457142587358347328) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 69826572574767) (lf 7010510422517748121612) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 720660063086346376) (lf 1053936877918584843) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015911276699) (lf 864776895194464284) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287348809) (lf 1080992561886003306) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523817079) (lf 7969714098252183502870) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 8781397866791225835556) (lf 13221601413)) (node (lf 123705863938193) (lf 918839882200645643) (lf 123705863938193) (lf 123705863938193)) (node (lf 127007486173379) (lf 864790089333997620) (lf 127007486173379) (lf 127007486173379)) (node (lf 1013431976714764496) (lf 8560009900915381501960) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1433759) (lf 3277151) (lf 7969930285327948841008) (lf 1433759)) (node (lf 58827831877675) (lf 1080987063388209163) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301325) (lf 15435874376) (lf 121510062301325) (lf 121510062301325)) (node (lf 7584161865) (lf 8560262102494514708488) (lf 7584161865) (lf 7584161865))) (node (node (lf 117110136283269) (lf 1008889885857349643) (lf 117110136283269) (lf 117110136283269)) (node (lf 62125695672337) (lf 8265096191712208519192) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308436063486623764) (lf 1035951066443415624) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 8855513644349823500462) (lf 7305766414088694906892) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6862900449933387776138) (lf 954862082686615563) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 4094009373) (lf 1116978477951549468) (lf 4094009373) (lf 4094009373)) (node (lf 123709622509781) (lf 936857581996605510) (lf 123709622509781) (lf 123709622509781)) (node (lf 16712122584) (lf 7969930271034297679894) (lf 16712122584) (lf 16712122584)))) (node (node (node (lf 684626317392527492) (lf 3309881) (lf 7305676356389798494246) (lf 684626317392527492)) (node (lf 11208532131) (lf 116557561364552) (lf 11208532131) (lf 11208532131)) (node (lf 57729259986953) (lf 7822338320538517733428) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638225061) (lf 7305658325498614562824) (lf 15638225061) (lf 15638225061))) (node (node (lf 10805715085) (lf 3457387) (lf 8560226106682844512324) (lf 10805715085)) (node (lf 1417261) (lf 136348771008632) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 128657088397396) (lf 7449731147) (lf 7449731147)) (node (lf 130307900137643) (lf 7674512144379207122956) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 711652314142883974) (lf 85771235688476) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1466419) (lf 7084324429206577840156) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 9150539935839179931724) (lf 52232775720983) (lf 52232775720983)) (node (lf 132507191877809) (lf 6125012668180596998164) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 121506572181645) (lf 12885426183) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362592317) (lf 128654404042796) (lf 4362592317) (lf 4362592317)) (node (lf 14832722075) (lf 7453115184498247565320) (lf 14832722075) (lf 14832722075)) (node (lf 3227907) (lf 7969741122048971030554) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1138821) (lf 3293455) (lf 8191291202118238208026) (lf 1138821)) (node (lf 14966595743) (lf 15704612970) (lf 14966595743) (lf 14966595743)) (node (lf 15235326147) (lf 94566456295468) (lf 15235326147) (lf 15235326147)) (node (lf 69825364418639) (lf 6051207670890045292552) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 81000834017446539126980612) (lf 3293511) (lf 8781541983078813581350) (lf 81000834017446539126980612)) (node (lf 10847144907794593103878) (lf 1080976068271767563) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129206509478091) (lf 9150639001836842729524) (lf 129206509478091) (lf 129206509478091)) (node (lf 128108608643271) (lf 8191147077034557440008) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 1062946280693907596) (lf 112160387203096) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62128917192777) (lf 136355146301546) (lf 62128917192777) (lf 62128917192777)) (node (lf 15906726061) (lf 8781343810401557757964) (lf 15906726061) (lf 15906726061))) (node (node (lf 5972959257) (lf 837764098019508268) (lf 5972959257) (lf 5972959257)) (node (lf 8120606745) (lf 117658213859356) (lf 8120606745) (lf 8120606745)) (node (lf 135804116066455) (lf 9150639019429028773972) (lf 135804116066455) (lf 135804116066455)) (node (lf 679987) (lf 7010528441314304147476) (lf 679987) (lf 679987)))) (node (node (node (lf 2483101701) (lf 3391773) (lf 8560226086891635212320) (lf 2483101701)) (node (lf 87046201075363972919787536) (lf 954865381221548043) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 13758931077) (lf 102266661453876) (lf 13758931077) (lf 13758931077)) (node (lf 1585320401457315872) (lf 7453178234893030866952) (lf 1585320401457315872) (lf 1585320401457315872))) (node (node (lf 81605370723245044590002182) (lf 3244369) (lf 7674728333653995716650) (lf 81605370723245044590002182)) (node (lf 401445) (lf 116557561708628) (lf 401445) (lf 401445)) (node (lf 12249124496039062568972) (lf 116561118134336) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9076843046387410583718) (lf 7969885227341442498568) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 99516339626131) (lf 702645106632753163) (lf 99516339626131) (lf 99516339626131)) (node (lf 12819243183) (lf 963853888912949272) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 1053954470104891464) (lf 5839167571) (lf 5839167571)) (node (lf 110620845065368920025317422) (lf 8191102043237306908684) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 972865490711117960) (lf 94566456066059) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 104466155389082) (lf 1080949679992668188) (lf 104466155389082) (lf 104466155389082)) (node (lf 48934106505241) (lf 936825696159399948) (lf 48934106505241) (lf 48934106505241)) (node (lf 8523800663) (lf 7969741119849947774998) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 73735) (lf 3326251) (lf 7305703376888051138596) (lf 73735)) (node (lf 123708011454617) (lf 1008911876090232843) (lf 123708011454617) (lf 123708011454617)) (node (lf 1035945575395639430) (lf 8486367063997741006900) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1013430876934635680) (lf 7231862342004387381256) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 1187857) (lf 3408225) (lf 7674737351848366751806) (lf 1187857)) (node (lf 102816082665643) (lf 123153758814219) (lf 102816082665643) (lf 102816082665643)) (node (lf 8117504253868195217548) (lf 1032264) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803303) (lf 8781695088973470040072) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 7822230218758660702340) (lf 83571944439832) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 132503030849709) (lf 8634040080386325397528) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307530389) (lf 1053968763756265544) (lf 119311307530389) (lf 119311307530389)) (node (lf 1974385) (lf 7969876222341210996748) (lf 1974385) (lf 1974385))) (node (node (lf 15944730714125) (lf 1008905281906409524) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705567) (lf 8264952087519248678956) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709622509721) (lf 1071971068376105040) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007723) (lf 6125039693076896153626) (lf 1007723) (lf 1007723)))) (node (node (node (lf 83572548509828) (lf 3473723) (lf 7453277330577507614758) (lf 83572548509828)) (node (lf 11476983971) (lf 123154631229512) (lf 11476983971) (lf 11476983971)) (node (lf 57730333745221) (lf 8855355988668131672116) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709669) (lf 8191102041038283653128) (lf 15906709669) (lf 15906709669))) (node (node (lf 11879456905) (lf 3309935) (lf 8560199086184591867974) (lf 11879456905)) (node (lf 26941055082509) (lf 702645109585575960) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 123159664394326) (lf 14027448523) (lf 14027448523)) (node (lf 129207851638955) (lf 8781316788803793485836) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 963857191810515078) (lf 963856087935844363) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12148170899) (lf 8633850931400998748188) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 963882478899740748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 132506789224625) (lf 7305604288900155785236) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 990878240020267148) (lf 1105992) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4362575905) (lf 7084387488397454164012) (lf 4362575905) (lf 4362575905)) (node (lf 122060556353690) (lf 8781280757807751200776) (lf 122060556353690) (lf 122060556353690)) (node (lf 3350935) (lf 7453250302382673575962) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155653) (lf 3227913) (lf 7453277323980437848090) (lf 155653)) (node (lf 4228128799) (lf 14228185172) (lf 4228128799) (lf 4228128799)) (node (lf 12953567408) (lf 837764097147093036) (lf 12953567408) (lf 12953567408)) (node (lf 1810645) (lf 6124985639985762959368) (lf 1810645) (lf 1810645))) (node (node (lf 614411) (lf 3350935) (lf 8781442903887011250214) (lf 614411)) (node (lf 8338730055520019054755) (lf 136348770959432) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874249) (lf 8855392017465150701620) (lf 57729796874249) (lf 57729796874249)) (node (lf 127558517031076) (lf 7305676339897124077576) (lf 127558517031076) (lf 127558517031076))) (node (node (lf 7674638256168252833928) (lf 3457393) (lf 8560262136579375169606) (lf 7674638256168252833928)) (node (lf 90673421238059478307602444) (lf 7084324427007554584600) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14966972619) (lf 14362329174) (lf 14966972619) (lf 14966972619)) (node (lf 1071985919098699946) (lf 5903651734897633214476) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 18143619768329) (lf 1053928081825431563) (lf 18143619768329) (lf 18143619768329)) (node (lf 93091568025196665124454420) (lf 7527082315773431414812) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 122610110881991) (lf 9150639015030982262860) (lf 122610110881991) (lf 122610110881991)) (node (lf 1085497268139327664) (lf 6125039689778361270292) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 1204359) (lf 3211543) (lf 7969741125347505913888) (lf 1204359)) (node (lf 14966579351) (lf 16643981319) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 9150503889449974857772) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162959) (lf 7305586267904576503816) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 112711552966797) (lf 3195211) (lf 8191291208715307974694) (lf 112711552966797)) (node (lf 1035923583015338118) (lf 963886877550231636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206509461699) (lf 105565599039546) (lf 129206509461699) (lf 129206509461699)) (node (lf 135805324288199) (lf 7969849198544423469064) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (node (lf 3288719399) (lf 128653061865496) (lf 3288719399) (lf 3288719399)) (node (lf 132505178595533) (lf 864793391492759610) (lf 132505178595533) (lf 132505178595533)) (node (lf 1941677) (lf 7305631306099873546252) (lf 1941677) (lf 1941677))) (node (node (lf 88520954929289) (lf 918828887084204043) (lf 88520954929289) (lf 88520954929289)) (node (lf 1405189058732654616) (lf 136349911810076) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 9076798002144061472918) (lf 8855491115348650704982) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1859763) (lf 8560262109091584475156) (lf 1859763) (lf 1859763)))) (node (node (node (lf 4630683653) (lf 3178785) (lf 7231871364596804927524) (lf 4630683653)) (node (lf 106113677910169) (lf 1053944576715079738) (lf 106113677910169) (lf 106113677910169)) (node (lf 56630687883331) (lf 117659824472116) (lf 56630687883331) (lf 56630687883331)) (node (lf 123710025179345) (lf 6125039683181291503624) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1695889) (lf 3473749) (lf 7305793455477668479024) (lf 1695889)) (node (lf 7046733833) (lf 1053959967663112203) (lf 7046733833) (lf 7046733833)) (node (lf 114912724082829) (lf 131954281152576) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129454243913) (lf 7969903241739952013320) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 117108525703317) (lf 10201686040) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226791) (lf 1116976278525247512) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 1035944469373550664) (lf 14295916691) (lf 14295916691)) (node (lf 132507192090799) (lf 7305676342096147333132) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671595675) (lf 12080734260) (lf 10671595675) (lf 10671595675)) (node (lf 4094124077) (lf 8634031075386093895708) (lf 4094124077) (lf 4094124077)) (node (lf 66526426865737) (lf 936836691275677728) (lf 66526426865737) (lf 66526426865737)) (node (lf 136356019618006) (lf 8191210135125922136086) (lf 136356019618006) (lf 136356019618006)))) (node (node (node (lf 1237127) (lf 3522861) (lf 7969885242734605287460) (lf 1237127)) (node (lf 8265006124671624773776) (lf 1080969473014235200) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729259987013) (lf 954862082686779444) (lf 57729259987013) (lf 57729259987013)) (node (lf 1859779) (lf 8191093033839028895752) (lf 1859779) (lf 1859779))) (node (node (lf 2214731785) (lf 3539297) (lf 8560226103384309628990) (lf 2214731785)) (node (lf 129205167055019) (lf 1080992560946429963) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 128656551526476) (lf 1695823) (lf 1695823)) (node (lf 61030076604459) (lf 6124985642184786214924) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 47830836371475) (lf 10469212171) (lf 47830836371475) (lf 47830836371475)) (node (lf 132504104607889) (lf 1008889887871205400) (lf 132504104607889) (lf 132504104607889)) (node (lf 990910679573217476) (lf 1117021358502264904) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 62129722695761) (lf 8560262104693537964044) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 88521223397525) (lf 1080962875944468532) (lf 88521223397525) (lf 88521223397525)) (node (lf 864796144299262110) (lf 102266124582956) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 136904298930329) (lf 5903588682303826657288) (lf 136904298930329) (lf 136904298930329)) (node (lf 1933532) (lf 7453205266386399789082) (lf 1933532) (lf 1933532))))) (node (node (node (node (lf 286731) (lf 3195149) (lf 7674701303260138422298) (lf 286731)) (node (lf 6375596059) (lf 15033491552) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 918828887084433452) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 7305577260705321746440) (lf 15101305037) (lf 15101305037))) (node (node (lf 1663115) (lf 3178821) (lf 7674728331454972461094) (lf 1663115)) (node (lf 11611185315) (lf 954875276826345483) (lf 11611185315) (lf 11611185315)) (node (lf 99135754527527676485861384) (lf 8634085131775761973300) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 61029942616135) (lf 8781415865796572561416) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1812127763) (lf 3375481) (lf 8560226109981379395658) (lf 1812127763)) (node (lf 130303739125901) (lf 9150359763266782461976) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040845519) (lf 136354475212896) (lf 16040845519) (lf 16040845519)) (node (lf 7315742765) (lf 7010456379322219577356) (lf 7315742765) (lf 7315742765))) (node (node (lf 48929945346057) (lf 1116978478823964700) (lf 48929945346057) (lf 48929945346057)) (node (lf 99517749035156) (lf 9150395794262824747036) (lf 99517749035156) (lf 99517749035156)) (node (lf 119311441649815) (lf 8634040113371674230868) (lf 119311441649815) (lf 119311441649815)) (node (lf 958515) (lf 7305631310497920057364) (lf 958515) (lf 958515)))) (node (node (node (lf 1335435) (lf 3326231) (lf 7969786161343779700768) (lf 1335435)) (node (lf 35736342732825) (lf 1106046) (lf 35736342732825) (lf 35736342732825)) (node (lf 11953832472922519257092) (lf 954857687458938924) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1008928926440472734) (lf 8559964864919107715080) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 7527046286980976582794) (lf 3391821) (lf 8781623047872106397734) (lf 7527046286980976582794)) (node (lf 7046750245) (lf 1008922874092453972) (lf 7046750245) (lf 7046750245)) (node (lf 1679437) (lf 123157785346106) (lf 1679437) (lf 1679437)) (node (lf 127008828350631) (lf 7453367386077380771848) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 46732801155093) (lf 3383707) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228243499) (lf 837753098406936600) (lf 4228243499) (lf 4228243499)) (node (lf 1080987069898670284) (lf 7896125300132025040954) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 69826572574827) (lf 6125057699778824273932) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 119307817394325) (lf 1008900880973791243) (lf 119307817394325) (lf 119307817394325)) (node (lf 94905178124558541550600218) (lf 7822257242551085383708) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 48934106603593) (lf 9150666047623862812768) (lf 48934106603593) (lf 48934106603593)) (node (lf 958549) (lf 7010483406417541988374) (lf 958549) (lf 958549)))) (node (node (node (lf 13221568645) (lf 3457315) (lf 7969741127546529169444) (lf 13221568645)) (node (lf 106113677893785) (lf 102263037575179) (lf 106113677893785) (lf 106113677893785)) (node (lf 98531217821735768226848774) (lf 131953475846196) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123709890961569) (lf 7305631303900850290696) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 1302663) (lf 3408215) (lf 7969885249331675054128) (lf 1302663)) (node (lf 860169) (lf 1035951068926492768) (lf 860169) (lf 860169)) (node (lf 130305886871693) (lf 14227767368) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047274569) (lf 8560226073697495678984) (lf 7047274569) (lf 7047274569))) (node (node (lf 99516339626117) (lf 954846689523597323) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362477613) (lf 9150503878454858579992) (lf 4362477613) (lf 4362477613)) (node (lf 1728707) (lf 1008923970718318664) (lf 1728707) (lf 1728707)) (node (lf 131407411994799) (lf 7305703363693911605260) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10671579283) (lf 864790093830291508) (lf 10671579283) (lf 10671579283)) (node (lf 4362575901) (lf 9150620974244193681436) (lf 4362575901) (lf 4362575901)) (node (lf 53332287234073) (lf 936845487771353136) (lf 53332287234073) (lf 53332287234073)) (node (lf 136905775456473) (lf 7674737329858134196246) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 4899151881) (lf 3522869) (lf 8781623046772594769956) (lf 4899151881)) (node (lf 2617548835) (lf 112155286896651) (lf 2617548835) (lf 2617548835)) (node (lf 44535120453641) (lf 1080962874132201524) (lf 44535120453641) (lf 44535120453641)) (node (lf 15504007331) (lf 6494001586253917896712) (lf 15504007331) (lf 15504007331))) (node (node (lf 5436088337) (lf 3359083) (lf 8560181070686570725444) (lf 5436088337)) (node (lf 8633913991695816810634) (lf 128651317035019) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449747535) (lf 117661971955796) (lf 7449747535) (lf 7449747535)) (node (lf 109412288167125515646877738) (lf 7231790286609372577804) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 10256777031044749778950) (lf 864776894657298443) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8855301943827497320592) (lf 1116976278928293912) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 990910679573102740) (lf 136347898544200) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 13577312604388730732592) (lf 7305586274501646270484) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 88521223348365) (lf 98965375664180) (lf 88521223348365) (lf 88521223348365)) (node (lf 105565935485086) (lf 117659287601196) (lf 105565935485086) (lf 105565935485086)) (node (lf 1117015867454570648) (lf 6493884492663606050824) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 14093884496544902398014) (lf 6494001596149522546714) (lf 14093884496544902398014) (lf 14093884496544902398014))))) (node (node (node (node (lf 548899) (lf 3211535) (lf 7674755346455666966554) (lf 548899)) (node (lf 10805829787) (lf 15435874315) (lf 10805829787) (lf 10805829787)) (node (lf 13356277955) (lf 1053936877918814252) (lf 13356277955) (lf 13356277955)) (node (lf 14832738461) (lf 8559955857719852957704) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 3211591) (lf 7674737338654227218470) (lf 42334217805837)) (node (lf 11611185285) (lf 1035940073810214988) (lf 11611185285) (lf 11611185285)) (node (lf 99740291179273090748661770) (lf 8855473082258443518004) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108203214782563847118798918) (lf 7453277314084833198088) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 12013707411) (lf 3473785) (lf 8781650092559614853200) (lf 12013707411)) (node (lf 130303739076749) (lf 102264782405656) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750395977) (lf 136354877866086) (lf 53331750395977) (lf 53331750395977)) (node (lf 16175177963) (lf 7674539165976971395084) (lf 16175177963) (lf 16175177963))) (node (node (lf 5972893717) (lf 11543085067) (lf 5972893717) (lf 5972893717)) (node (lf 8120705077) (lf 10469572636) (lf 8120705077) (lf 8120705077)) (node (lf 135804653068487) (lf 1008922873220038740) (lf 135804653068487) (lf 135804653068487)) (node (lf 1007699) (lf 8781370836397368541204) (lf 1007699) (lf 1007699)))) (node (node (node (lf 1597603) (lf 3293467) (lf 8560181050895361425440) (lf 1597603)) (node (lf 53330676293657) (lf 864793392365174842) (lf 53330676293657) (lf 53330676293657)) (node (lf 14295802051) (lf 1053936879261270060) (lf 14295802051) (lf 14295802051)) (node (lf 53332689952801) (lf 6125012661583527231496) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 385031) (lf 3539277) (lf 7969786166841337839658) (lf 385031)) (node (lf 319497) (lf 1117009264881107028) (lf 319497) (lf 319497)) (node (lf 44535388872717) (lf 136351925076026) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394310) (lf 8560172030501967134728) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 86321931657363) (lf 3506559) (lf 86321931657363) (lf 86321931657363)) (node (lf 7449600047) (lf 8855301930079440338968) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898670224) (lf 9150593972437638709312) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 69826438324327) (lf 7453232280287582666764) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 972865490711134356) (lf 1053936880133685292) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 105015911211163) (lf 7822284264148849655836) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526963769431) (lf 1117021358905032810) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 8560009908611962896406) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 7969759141945038684196) (lf 11074183301)) (node (lf 123708011454621) (lf 918839886428602432) (lf 123708011454621) (lf 123708011454621)) (node (lf 127008023044291) (lf 7527136372163099492404) (lf 127008023044291) (lf 127008023044291)) (node (lf 1013431976714764448) (lf 6125057697579801018376) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 1695903) (lf 3318163) (lf 8560262124484747264048) (lf 1695903)) (node (lf 90067113590792198824411146) (lf 1080987065200279648) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323533) (lf 15704342600) (lf 130306155323533) (lf 130306155323533)) (node (lf 8121032777) (lf 8781623031379431981064) (lf 8121032777) (lf 8121032777))) (node (node (lf 6641530511650192507012) (lf 1035911486239457304) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583834161) (lf 8634031073187070640152) (lf 7583834161) (lf 7583834161)) (node (lf 102762974708232082422267924) (lf 1053965465221333064) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1080995317913600174) (lf 7453340366678639755276) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1286173) (lf 954862086377865268) (lf 1286173) (lf 1286173)) (node (lf 1564735) (lf 98967589650476) (lf 1564735) (lf 1564735)) (node (lf 136903762043093) (lf 936859781019861066) (lf 136903762043093) (lf 136903762043093)) (node (lf 136905708339416) (lf 8191291199919214952470) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 79174032212100) (lf 3359035) (lf 8560054953404329705510) (lf 79174032212100)) (node (lf 11476967587) (lf 117656804573256) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 8265060178308352278580) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906660517) (lf 7453232278088559411208) (lf 15906660517) (lf 15906660517))) (node (node (lf 11879456909) (lf 3506539) (lf 8560262135479863541828) (lf 11879456909)) (node (lf 26941055131685) (lf 6346382606463792283672) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 131955623329876) (lf 6375989319) (lf 6375989319)) (node (lf 131407411962059) (lf 7969660049559096819724) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 7895918115861830975622) (lf 918820090991050763) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3959857203) (lf 774704902646890524) (lf 3959857203) (lf 3959857203)) (node (lf 48934106488855) (lf 954875279644983372) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507057856721) (lf 6272586620770541846548) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 720662262378037388) (lf 12886007872) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592305) (lf 131952938975276) (lf 4362592305) (lf 4362592305)) (node (lf 14966939803) (lf 7674476113383164837896) (lf 14966939803) (lf 14966939803)) (node (lf 3260675) (lf 8191102050933888303130) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3326223) (lf 8781623041275036631066) (lf 1204357)) (node (lf 10671579287) (lf 16107044871) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 7822338316140471222316) (lf 13624729795) (lf 13624729795)) (node (lf 12913153249393488019486) (lf 6124994647185017716744) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 112709673787525) (lf 3342663) (lf 7969903258232626429990) (lf 112709673787525)) (node (lf 95668720124038) (lf 1080976070084001868) (lf 95668720124038) (lf 95668720124038)) (node (lf 13758980291) (lf 1053941277307781172) (lf 13758980291) (lf 13758980291)) (node (lf 128108608643239) (lf 8560081958509419560968) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 14161207443) (lf 3375485) (lf 14161207443) (lf 14161207443)) (node (lf 1062944631225090188) (lf 116558433779736) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750363153) (lf 15704506474) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974509) (lf 6125039685380314759180) (lf 1974509) (lf 1974509))) (node (node (lf 5972893705) (lf 864785690750451723) (lf 5972893705) (lf 5972893705)) (node (lf 532505) (lf 123155772080156) (lf 532505) (lf 532505)) (node (lf 9076798002144061571270) (lf 1117009264277127252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023651) (lf 7969759133148945661972) (lf 2023651) (lf 2023651)))) (node (node (node (lf 4630585349) (lf 3440925) (lf 8560262115688654241824) (lf 4630585349)) (node (lf 87046201075363972785569808) (lf 963872580610506763) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 14295801989) (lf 105565196386356) (lf 14295801989) (lf 14295801989)) (node (lf 1585320401457250336) (lf 7674539163777948139528) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 1187979) (lf 3342673) (lf 7674737340853250474026) (lf 1187979)) (node (lf 3288637449) (lf 1008923973335646294) (lf 3288637449) (lf 3288637449)) (node (lf 12249124497688531337228) (lf 117660629778496) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9076870068535266164902) (lf 8191246156226359771144) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 117108525670547) (lf 702645114081869848) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040468655) (lf 1008889885857742872) (lf 16040468655) (lf 16040468655)) (node (lf 5704933395) (lf 1117004865827602504) (lf 5704933395) (lf 5704933395)) (node (lf 110621361578709332299202606) (lf 8560036924712169029644) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1269787) (lf 94567329153068) (lf 1269787) (lf 1269787)) (node (lf 102816283967642) (lf 1116978477548503068) (lf 102816283967642) (lf 102816283967642)) (node (lf 66526426882073) (lf 909808496844292116) (lf 66526426882073) (lf 66526426882073)) (node (lf 7986798679) (lf 8560036930209727168534) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 188423) (lf 3375405) (lf 7674638258362913259556) (lf 188423)) (node (lf 123708011454609) (lf 1008911878976176192) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035945575865442438) (lf 8633941016587685855284) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 1859683) (lf 7305649318299359805448) (lf 1859683) (lf 1859683))) (node (node (lf 1140957193) (lf 3440993) (lf 7969885257028256448574) (lf 1140957193)) (node (lf 129204361732267) (lf 1053968765970890854) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707800064226900869260) (lf 116561923440716) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16712081641) (lf 5534689831825006821388) (lf 16712081641) (lf 16712081641))) (node (node (lf 7822230220957683957892) (lf 774704900767711243) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 9150548914451132366872) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510599237829) (lf 1080990361923141704) (lf 121510599237829) (lf 121510599237829)) (node (lf 62129856946281) (lf 7674737324360576057356) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143888187405) (lf 1035926879670681652) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893935505438) (lf 8486313016404165951532) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 136903762043033) (lf 1044953869060997208) (lf 136903762043033) (lf 136903762043033)) (node (lf 1007675) (lf 6272613645666841002010) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1138699) (lf 3506491) (lf 7674638259462424887334) (lf 1138699)) (node (lf 12013854883) (lf 126453166161992) (lf 12013854883) (lf 12013854883)) (node (lf 48933166948361) (lf 9150503893848021368884) (lf 48933166948361) (lf 48933166948361)) (node (lf 15637979301) (lf 8560036922513145774088) (lf 15637979301) (lf 15637979301))) (node (node (lf 14026940553) (lf 3342703) (lf 8781560015069509140550) (lf 14026940553)) (node (lf 90671650296583557193433100) (lf 7822122132363240767512) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027448519) (lf 126458199326806) (lf 14027448519) (lf 14027448519)) (node (lf 1071986469458690250) (lf 7231799293808627335180) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1253401) (lf 963856091493089308) (lf 1253401) (lf 1253401)) (node (lf 12550824099) (lf 9150359765465805717532) (lf 12550824099) (lf 12550824099)) (node (lf 103367511405016791359471638) (lf 8634085144969901506636) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1085498367919587536) (lf 7453178241490100633620) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 990879889489035404) (lf 1138760) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4362477601) (lf 7822257251347178405932) (lf 4362477601) (lf 4362477601)) (node (lf 122060556288154) (lf 5534689829625983565832) (lf 122060556288154) (lf 122060556288154)) (node (lf 3482023) (lf 7674611231267590848538) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3260681) (lf 7674638252865355120666) (lf 286725)) (node (lf 6375612447) (lf 14228217940) (lf 6375612447) (lf 6375612447)) (node (lf 12953567392) (lf 864785691287486508) (lf 12953567392) (lf 12953567392)) (node (lf 1810637) (lf 6493920521460625080328) (lf 1810637) (lf 1810637))) (node (node (lf 1155211) (lf 3408193) (lf 7305766428382346068006) (lf 1155211)) (node (lf 1351717) (lf 9060728904) (lf 1351717) (lf 1351717)) (node (lf 57730333745161) (lf 9150539922645040398388) (lf 57730333745161) (lf 57730333745161)) (node (lf 129757540286628) (lf 7674611221371986198536) (lf 129757540286628) (lf 129757540286628))) (node (node (lf 1204243) (lf 3482023) (lf 8781623065464292442182) (lf 1204243)) (node (lf 97318390292645) (lf 774702703623634968) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 126458870415456) (lf 16040714443) (lf 16040714443)) (node (lf 1941613) (lf 6125012663782550487052) (lf 1941613) (lf 1941613))) (node (node (lf 2214797335) (lf 1053928084040663068) (lf 2214797335) (lf 2214797335)) (node (lf 99517816152213) (lf 7822230220953321111580) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804653084887) (lf 1053954471447314508) (lf 135804653084887) (lf 135804653084887)) (node (lf 974965) (lf 6272613642368306118676) (lf 974965) (lf 974965)))) (node (node (node (lf 1335431) (lf 3227927) (lf 8560036935707285307424) (lf 1335431)) (node (lf 14966841503) (lf 16644104312) (lf 14966841503) (lf 14966841503)) (node (lf 8338874188302428700867) (lf 8486457131592242069548) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025162911) (lf 7674521149379438624776) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 6346382602072256233604) (lf 3244363) (lf 8560226090190170095654) (lf 6346382602072256233604)) (node (lf 3288653861) (lf 963886874261880843) (lf 3288653861) (lf 3288653861)) (node (lf 15772278987) (lf 12482838586) (lf 15772278987) (lf 15772278987)) (node (lf 135805324288167) (lf 8560145008904202862600) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 46731190509587) (lf 3506557) (lf 46731190509587) (lf 46731190509587)) (node (lf 4228259887) (lf 131951596797976) (lf 4228259887) (lf 4228259887)) (node (lf 132506252353743) (lf 963872580610621498) (lf 132506252353743) (lf 132506252353743)) (node (lf 15906480301) (lf 7453205258689818394636) (lf 15906480301) (lf 15906480301))) (node (node (lf 119307817394327) (lf 954857684640038923) (lf 119307817394327) (lf 119307817394327)) (node (lf 1531963) (lf 10470015004) (lf 1531963) (lf 1531963)) (node (lf 9076798001593970114710) (lf 9150639020528540401750) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1728691) (lf 7010456384819777716246) (lf 1728691) (lf 1728691)))) (node (node (node (lf 9463472261) (lf 3211553) (lf 7305658340891777351716) (lf 9463472261)) (node (lf 123705863954585) (lf 1080966172666970123) (lf 123705863954585) (lf 123705863954585)) (node (lf 98530627489893313900199942) (lf 123157382692916) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 123710025179297) (lf 6493974564656153624584) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1302667) (lf 3490133) (lf 7674728336952530599984) (lf 1302667)) (node (lf 401417) (lf 1080981565829988363) (lf 401417) (lf 401417)) (node (lf 121509793849541) (lf 136352327729216) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584161895) (lf 8560199052099731406856) (lf 7584161895) (lf 7584161895))) (node (node (lf 99516071190661) (lf 837753097467133963) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040452263) (lf 83571340017688) (lf 16040452263) (lf 16040452263)) (node (lf 1761491) (lf 1053958868151468104) (lf 1761491) (lf 1761491)) (node (lf 132507192058063) (lf 7453250294686092181516) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 102814874558611) (lf 837768490630152203) (lf 102814874558611) (lf 102814874558611)) (node (lf 4094124061) (lf 954848891365916700) (lf 4094124061) (lf 4094124061)) (node (lf 48933972287513) (lf 1044923082332766240) (lf 48933972287513) (lf 48933972287513)) (node (lf 2039929) (lf 7305793441184017317910) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1368199) (lf 3309873) (lf 7969903257133114802212) (lf 1368199)) (node (lf 8265006124671624741008) (lf 1116998268757737483) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 40136939708425) (lf 1008905279020531764) (lf 40136939708425) (lf 40136939708425)) (node (lf 1859747) (lf 8560027915313891016712) (lf 1859747) (lf 1859747))) (node (node (lf 3288473609) (lf 3359079) (lf 8191327250706466537534) (lf 3288473609)) (node (lf 129205167022243) (lf 1080992562758418538) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 131955086458956) (lf 5436465227) (lf 5436465227)) (node (lf 109412288176133265261609034) (lf 6272559594774731063308) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 10256524826167014998022) (lf 10470121500) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 864788446912544912) (lf 8855491081263790243864) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 990910679573217428) (lf 128651317035080) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 13577312605488510992464) (lf 8781650055176219508748) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 88521223397517) (lf 1116991672695062580) (lf 88521223397517) (lf 88521223397517)) (node (lf 105565935583406) (lf 105564659515436) (lf 105565935583406) (lf 105565935583406)) (node (lf 1117015867454570708) (lf 6051162634893771505672) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 69826438225983) (lf 7674566195271317061658) (lf 69826438225983) (lf 69826438225983))))) (node (node (node (node (lf 548875) (lf 3244301) (lf 8191210137324945391642) (lf 548875)) (node (lf 4228112407) (lf 15033171979) (lf 4228112407) (lf 4228112407)) (node (lf 4765294659) (lf 954857684640268332) (lf 4765294659) (lf 4765294659)) (node (lf 15101304989) (lf 7674512142180183867400) (lf 15101304989) (lf 15101304989))) (node (node (lf 1155085) (lf 3195205) (lf 7969876236634862157862) (lf 1155085)) (node (lf 12148056227) (lf 963882476215304203) (lf 12148056227) (lf 12148056227)) (node (lf 1663051) (lf 8855446060660679245876) (lf 1663051) (lf 1663051)) (node (lf 61029942616103) (lf 7010555456314998652936) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 3422740499) (lf 3408249) (lf 8560262138778398425162) (lf 3422740499)) (node (lf 97318390243469) (lf 98966247473176) (lf 97318390243469) (lf 97318390243469)) (node (lf 8781650092566125297862) (lf 15033417824) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194637) (lf 7231817308207136849932) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972893719) (lf 85770362912779) (lf 5972893719) (lf 5972893719)) (node (lf 12148048020) (lf 810733703289798684) (lf 12148048020) (lf 12148048020)) (node (lf 135804250415255) (lf 9150548947436481200212) (lf 135804250415255) (lf 135804250415255)) (node (lf 1007735) (lf 7453205263087864905748) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1597579) (lf 3195163) (lf 7305766425083811184672) (lf 1597579)) (node (lf 53328528777241) (lf 1032203) (lf 53328528777241) (lf 53328528777241)) (node (lf 11953868501719538221060) (lf 9150593961442522431532) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1843297) (lf 8781325793804024987656) (lf 1843297) (lf 1843297))) (node (node (lf 7527046286980775231620) (lf 3440973) (lf 8560289140584953397286) (lf 7527046286980775231620)) (node (lf 401447) (lf 1035944471856726100) (lf 401447) (lf 401447)) (node (lf 44535388921925) (lf 126456320278586) (lf 44535388921925) (lf 44535388921925)) (node (lf 135805726941383) (lf 7674728314962298044424) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 46732801187861) (lf 3408255) (lf 46732801187861) (lf 46732801187861)) (node (lf 7449468971) (lf 9150422813661565763608) (lf 7449468971) (lf 7449468971)) (node (lf 1008921229322190992) (lf 1053944575842664506) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 69826572574823) (lf 7969732107153134878732) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 119307280490633) (lf 1008900883859898412) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178115550791936065562) (lf 8486340029205837201436) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 66526426882133) (lf 1117015861346893920) (lf 66526426882133) (lf 66526426882133)) (node (lf 958517) (lf 7231844335302459260950) (lf 958517) (lf 958517)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 8191102056431446442020) (lf 10000375941)) (node (lf 123705863938201) (lf 102263910547514) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217821735768159698950) (lf 136351522422836) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123709890896033) (lf 7674566185375712411656) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 1433735) (lf 3424599) (lf 8560181059691454447664) (lf 1433735)) (node (lf 1400875) (lf 1053965465221333003) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 14362001480) (lf 121510062301381) (lf 121510062301381)) (node (lf 66528037642313) (lf 8781587002582412951560) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 117108525670533) (lf 963853892201398296) (lf 117108525670533) (lf 117108525670533)) (node (lf 7583703085) (lf 918817895323631640) (lf 7583703085) (lf 7583703085)) (node (lf 1728659) (lf 1053959967663112264) (lf 1728659) (lf 1728659)) (node (lf 1080995317913796814) (lf 7453277316283856453644) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 12550660251) (lf 98960878764043) (lf 12550660251) (lf 12550660251)) (node (lf 4094074925) (lf 1035913684658733084) (lf 4094074925) (lf 4094074925)) (node (lf 66526963769369) (lf 1044931878425788464) (lf 66526963769369) (lf 66526963769369)) (node (lf 136905708339416) (lf 7674755344256643710998) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 79791760533807327459983364) (lf 3178809) (lf 8560289139485441769508) (lf 79791760533807327459983364)) (node (lf 2886000675) (lf 116557292929096) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 1116991671688036404) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772442819) (lf 7010510420318724866056) (lf 15772442819) (lf 15772442819))) (node (node (lf 5436219409) (lf 3391851) (lf 7969903274725300846660) (lf 5436219409)) (node (lf 8633913990596238000266) (lf 128652189614186) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 123159530176596) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176132714901618730) (lf 7305577262904345001996) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 10256777031044682629126) (lf 864776899690758172) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1080969475564880016) (lf 94568469331996) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1761367) (lf 8265096220299510841420) (lf 1761367) (lf 1761367)) (node (lf 132507192107185) (lf 7674521155976508391444) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 121506840682645) (lf 12482723851) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015844126878) (lf 123156845821996) (lf 105015844126878) (lf 105015844126878)) (node (lf 1117015867454554264) (lf 7231754255613330292744) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 14093884496544365527102) (lf 7010510430214329516058) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244303) (lf 7969903251635556663322) (lf 77978150488493595035746308)) (node (lf 10805829783) (lf 15436177510) (lf 10805829783) (lf 10805829783)) (node (lf 13624713411) (lf 1080958476085690412) (lf 13624713411) (lf 13624713411)) (node (lf 1826911) (lf 8781316786604770230280) (lf 1826911) (lf 1826911))) (node (node (lf 80999653353768227677749252) (lf 3227975) (lf 7969885243834116915238) (lf 80999653353768227677749252)) (node (lf 12148056197) (lf 1053954470104891403) (lf 12148056197) (lf 12148056197)) (node (lf 12175328513094792527882) (lf 9150620987438333214772) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 108203214782563847118569510) (lf 7674638242969750470664) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 14161191059) (lf 3506553) (lf 8560289168072744091736) (lf 14161191059)) (node (lf 792728653582860428) (lf 105563317338136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62127843418185) (lf 15436071014) (lf 62127843418185) (lf 62127843418185)) (node (lf 1941739) (lf 7969687071156861091852) (lf 1941739) (lf 1941739))) (node (node (lf 2214797321) (lf 11543863340) (lf 2214797321) (lf 2214797321)) (node (lf 434201) (lf 112160655638556) (lf 434201) (lf 434201)) (node (lf 122609976533143) (lf 9150621005030519259220) (lf 122609976533143) (lf 122609976533143)) (node (lf 811091) (lf 7305649324896429572116) (lf 811091) (lf 811091)))) (node (node (node (lf 7158066364012550996100) (lf 3326235) (lf 8560199065293870940192) (lf 7158066364012550996100)) (node (lf 87045020344130017658339344) (lf 918836583665713163) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 14295867589) (lf 9150666019036560490540) (lf 14295867589) (lf 14295867589)) (node (lf 53332287299617) (lf 6272586614173472079880) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 385055) (lf 3178833) (lf 7674701312056231444522) (lf 385055)) (node (lf 860199) (lf 1117009265149542484) (lf 860199) (lf 860199)) (node (lf 12249124497688531386436) (lf 12885491776) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9076870068535266394278) (lf 8781532959386884407304) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 99516071190675) (lf 3539327) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879702699) (lf 918817891968155672) (lf 11879702699) (lf 11879702699)) (node (lf 1080987069898653840) (lf 9150639008433912496192) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 69826438324303) (lf 7674593209172499939340) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 972861642219094152) (lf 1080958476085461003) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 104466155454634) (lf 9150449837458353291292) (lf 104466155454634) (lf 104466155454634)) (node (lf 53332287348761) (lf 999873891919446024) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147479) (lf 6125057705276382412822) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 13221666949) (lf 3195179) (lf 7010555471708161441828) (lf 13221666949)) (node (lf 106113677861009) (lf 954868679756480523) (lf 106113677861009) (lf 106113677861009)) (node (lf 963883583311200390) (lf 7822284277342989189172) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1013431976714698912) (lf 6272631650169745866760) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 1695919) (lf 3342687) (lf 8781623053369664536624) (lf 1695919)) (node (lf 90068884478223274941366282) (lf 1117015861950873696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121509793800333) (lf 16107044936) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175145191) (lf 8560289124092278980616) (lf 16175145191) (lf 16175145191))) (node (node (lf 7822122132367603810436) (lf 1053925882802143243) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 91882494649641645491191824) (lf 9150539907251877609496) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544308434414017740820) (lf 1117015860944044104) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1080995317645164718) (lf 8781505939988143390732) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 18143888236565) (lf 963869282075574283) (lf 18143888236565) (lf 18143888236565)) (node (lf 69823350956091) (lf 7527082324569524437036) (lf 69823350956091) (lf 69823350956091)) (node (lf 119311441764505) (lf 972891876573773904) (lf 119311441764505) (lf 119311441764505)) (node (lf 16712007896) (lf 8560262110191096102934) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 83572078723204) (lf 3391803) (lf 7231916401692590342182) (lf 83572078723204)) (node (lf 12013838499) (lf 117657073008712) (lf 12013838499) (lf 12013838499)) (node (lf 57729796874309) (lf 8486421107193269551156) (lf 57729796874309) (lf 57729796874309)) (node (lf 15235326117) (lf 7674593206973476683784) (lf 15235326117) (lf 15235326117))) (node (node (lf 14026940557) (lf 3539307) (lf 7674755370644922777670) (lf 14026940557)) (node (lf 26941055131661) (lf 85772107743256) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731143) (lf 136353669906516) (lf 7449731143) (lf 7449731143)) (node (lf 131407411962027) (lf 8191020978444014092300) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 963853893275631750) (lf 954848888546885643) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12550840499) (lf 7822194192156302082076) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 8486466156383682871372) (lf 52232641372183) (lf 52232641372183)) (node (lf 132507057856689) (lf 7010456383720266088468) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 990879889489084564) (lf 12885426187) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362592289) (lf 136350985551916) (lf 4362592289) (lf 4362592289)) (node (lf 14161633435) (lf 7969624018563054534664) (lf 14161633435) (lf 14161633435)) (node (lf 3293443) (lf 7010528444612839030810) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335429) (lf 3195157) (lf 8781650062872800903194) (lf 1335429)) (node (lf 12819095707) (lf 16107233392) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 8486421102795223040044) (lf 14161600707) (lf 14161600707)) (node (lf 105785658228184424395685918) (lf 6493929528659879837704) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 95118293082253) (lf 3408201) (lf 8560199068592405823526) (lf 95118293082253)) (node (lf 1035923583015338118) (lf 1117004867103031372) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 129206375243971) (lf 9150666023434607001652) (lf 129206375243971) (lf 129206375243971)) (node (lf 135805726957799) (lf 8781442887394336833544) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 12013756563) (lf 3391869) (lf 12013756563) (lf 12013756563)) (node (lf 1062946280693858444) (lf 117657945423896) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 101553310987325458780586000) (lf 136355548954736) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175177933) (lf 6272613637970259607564) (lf 16175177933) (lf 16175177933))) (node (node (lf 88520954929301) (lf 864785695783780396) (lf 88520954929301) (lf 88520954929301)) (node (lf 991297) (lf 126454307012636) (lf 991297) (lf 991297)) (node (lf 8191327264458147414166) (lf 8634085150467459645526) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2023635) (lf 8560181044298291658772) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1409392645) (lf 3473693) (lf 6272640672762163413028) (lf 1409392645)) (node (lf 88521357631641) (lf 1008908580441292858) (lf 88521357631641) (lf 88521357631641)) (node (lf 954875284410613892) (lf 12080185396) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1585320401054597152) (lf 7969687068957837836296) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 1187975) (lf 3375445) (lf 8560262121186212380714) (lf 1187975)) (node (lf 7046832165) (lf 1008923970718318603) (lf 7046832165) (lf 7046832165)) (node (lf 114912724082885) (lf 123158187999296) (lf 114912724082885) (lf 114912724082885)) (node (lf 9076870067985174806694) (lf 8560181037701221892104) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 117110136283283) (lf 774702701744422923) (lf 117110136283283) (lf 117110136283283)) (node (lf 11745452199) (lf 1035911484024619032) (lf 11745452199) (lf 11745452199)) (node (lf 14430150867) (lf 112158642372680) (lf 14430150867) (lf 14430150867)) (node (lf 110621361574202983892762670) (lf 8781397853597086302220) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 85231410240267290920763402) (lf 12080021511) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855786745484361882) (lf 85770363273244) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287332425) (lf 936830094205911060) (lf 53332287332425) (lf 53332287332425)) (node (lf 16712130791) (lf 7969786155846221561878) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 319495) (lf 3391789) (lf 7969786163542802956324) (lf 319495)) (node (lf 7084274890716363292816) (lf 1053947873035026443) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 8486466157489704943750) (lf 9150449850652492824628) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181492323) (lf 7453223270889304653832) (lf 7181492323) (lf 7181492323))) (node (node (lf 2214731789) (lf 3473761) (lf 8191246185913173721150) (lf 2214731789)) (node (lf 102815948431523) (lf 1080990363735162982) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707854109071898132620) (lf 117661435084876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136355549880550) (lf 5682263784414951669772) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 7822230220957885309060) (lf 774704907143184412) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 106114751766673) (lf 8634085116382599184408) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510599237781) (lf 1117019159478976584) (lf 121510599237781) (lf 121510599237781)) (node (lf 62129856946257) (lf 8191246158425383026700) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10478020867438799962124) (lf 1053941275965161483) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 11732696719070832476190) (lf 8633886968994110799916) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 136904298930389) (lf 1071978764957499486) (lf 136904298930389) (lf 136904298930389)) (node (lf 892989) (lf 7010483408616565243930) (lf 892989) (lf 892989)))) (node (node (node (lf 106507) (lf 3522875) (lf 7969786164642314584102) (lf 106507)) (node (lf 15235080355) (lf 128649974579211) (lf 15235080355) (lf 15235080355)) (node (lf 57729259970569) (lf 918833288486420532) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906414757) (lf 8781397851398063046664) (lf 15906414757) (lf 15906414757))) (node (node (lf 11879587985) (lf 3375473) (lf 7969930297422576746566) (lf 11879587985)) (node (lf 90673421238059478307651620) (lf 8633778871607937433624) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966989007) (lf 128657222615126) (lf 14966989007) (lf 14966989007)) (node (lf 1071986469458690218) (lf 7453160222693544607756) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 18143619768341) (lf 1008892084880637963) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824083) (lf 98966515908636) (lf 12550824083) (lf 12550824083)) (node (lf 122610110882003) (lf 9150593979034708475980) (lf 122610110882003) (lf 122610110882003)) (node (lf 1085498367919587504) (lf 7674539170375017906196) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 1302559) (lf 13691314252) (lf 1302559) (lf 1302559)) (node (lf 11806208975238779502624) (lf 8486340038001930223660) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 120960373571738) (lf 5682263782215928414216) (lf 120960373571738) (lf 120960373571738)) (node (lf 3514795) (lf 7969759136447480545306) (lf 3514795) (lf 3514795)))))) (node (node (node (node (node (lf 548869) (lf 3326217) (lf 8191147086930162090010) (lf 548869)) (node (lf 2080595991) (lf 14362402902) (lf 2080595991) (lf 2080595991)) (node (lf 106115624206496) (lf 9150449846254446313516) (lf 106115624206496) (lf 106115624206496)) (node (lf 1810589) (lf 7010429355525432049672) (lf 1810589) (lf 1810589))) (node (node (lf 1269899) (lf 3522881) (lf 7969849215037097885734) (lf 1269899)) (node (lf 3557138469) (lf 8456306699) (lf 3557138469) (lf 3557138469)) (node (lf 99135754527527676485877828) (lf 954862085505450036) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 129757942939812) (lf 7969759126551875895304) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 1543675923) (lf 3506545) (lf 8560289158177139441734) (lf 1543675923)) (node (lf 97318390292621) (lf 8633850929201975492632) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 128657893703776) (lf 14966972615) (lf 14966972615)) (node (lf 7584194667) (lf 6272586616372495335436) (lf 7584194667) (lf 7584194667))) (node (node (lf 48930482233367) (lf 1080949679992307723) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148162724) (lf 8486313007608072929308) (lf 12148162724) (lf 12148162724)) (node (lf 122610110881943) (lf 9150666036628746534988) (lf 122610110881943) (lf 122610110881943)) (node (lf 958563) (lf 7010483405318030360596) (lf 958563) (lf 958563)))) (node (node (node (lf 1597575) (lf 3277079) (lf 7010528447911373914144) (lf 1597575)) (node (lf 1318945) (lf 16643981323) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 8855392013067104190508) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 7969669054559328321544) (lf 14967038159) (lf 14967038159))) (node (node (lf 7526974222789667537028) (lf 3342667) (lf 8781587019075087368230) (lf 7526974222789667537028)) (node (lf 319525) (lf 963886877818667092) (lf 319525) (lf 319525)) (node (lf 15772246211) (lf 116560715481146) (lf 15772246211) (lf 15772246211)) (node (lf 128108608413863) (lf 8781505937789120135176) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 29139004497941) (lf 3539325) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449485359) (lf 136349643374616) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353741) (lf 1116994970222919738) (lf 132506252353741) (lf 132506252353741)) (node (lf 1957999) (lf 7674566187574735667212) (lf 1957999) (lf 1957999))) (node (node (lf 119307280507017) (lf 954857688331354156) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638576050203) (lf 7084387479601361141788) (lf 34638576050203) (lf 34638576050203)) (node (lf 1777753) (lf 8855491120846208843872) (lf 1777753) (lf 1777753)) (node (lf 135255098540210) (lf 7674539171474529533974) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 10000343173) (lf 3244321) (lf 7453232293481722200100) (lf 10000343173)) (node (lf 123708011454623) (lf 1080966174479351866) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 126455917625396) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 123710025113761) (lf 7010483398720960593928) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1433739) (lf 3539285) (lf 7969876242132420296752) (lf 1433739)) (node (lf 860209) (lf 1080981567642140758) (lf 860209) (lf 860209)) (node (lf 130305886871749) (lf 12885934144) (lf 130305886871749) (lf 130305886871749)) (node (lf 66527500755017) (lf 7969930263337716285448) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 117108257235077) (lf 864774695634010123) (lf 117108257235077) (lf 117108257235077)) (node (lf 16040583343) (lf 8265060162915189489688) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 1117009263874179144) (lf 14430134467) (lf 14430134467)) (node (lf 132507192058031) (lf 7969759128750899150860) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 10537361555) (lf 837768496066019380) (lf 10537361555) (lf 10537361555)) (node (lf 4362575925) (lf 8486511165991677591580) (lf 4362575925) (lf 4362575925)) (node (lf 66526426865689) (lf 891809491094913072) (lf 66526426865689) (lf 66526426865689)) (node (lf 8121032793) (lf 7453367393773962166294) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 1630343) (lf 3391797) (lf 7969930278730879074340) (lf 1630343)) (node (lf 8265006124671490523280) (lf 105561572507659) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 48933703852103) (lf 1035926877187407924) (lf 48933703852103) (lf 48933703852103)) (node (lf 15772475619) (lf 8781388844198808289288) (lf 15772475619) (lf 15772475619))) (node (node (lf 5435957257) (lf 3424615) (lf 7674737355146901635140) (lf 5435957257)) (node (lf 6862972516324592599178) (lf 1117021358502264843) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 136353133035596) (lf 5436465223) (lf 5436465223)) (node (lf 109412288176133265261609002) (lf 6493920523659648335884) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 84023517438318590189256710) (lf 837755296490422283) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1080969475564880044) (lf 9150638986443679940632) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 972894631594852500) (lf 1117024657037197384) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13577312605488510992432) (lf 5903633724897170210836) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 86322065875085) (lf 98965107228724) (lf 86322065875085) (lf 86322065875085)) (node (lf 105565935583390) (lf 11543314476) (lf 105565935583390) (lf 105565935583390)) (node (lf 1008925627905638552) (lf 6124949611188743929864) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 14093884496544902529118) (lf 7969714100451206758426) (lf 14093884496544902529118) (lf 14093884496544902529118))))) (node (node (node (node (lf 286739) (lf 3260685) (lf 7674737332057157451802) (lf 286739)) (node (lf 6375596055) (lf 15033524320) (lf 6375596055) (lf 6375596055)) (node (lf 5033730115) (lf 1008900880974020652) (lf 5033730115) (lf 5033730115)) (node (lf 14832804045) (lf 7969660047360073564168) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143965709) (lf 3342661) (lf 8781532975879558823974) (lf 42333143965709)) (node (lf 99517413499013) (lf 1008918473160097803) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829174317131) (lf 9150593965840568942644) (lf 58829174317131) (lf 58829174317131)) (node (lf 57731273252903) (lf 7231916385199915925512) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10134659219) (lf 3424633) (lf 8560262142076933308496) (lf 10134659219)) (node (lf 130304007577765) (lf 810731500642664472) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712209) (lf 128658296356966) (lf 1712209) (lf 1712209)) (node (lf 7584194605) (lf 7305604284502109274124) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214797333) (lf 85771236130844) (lf 2214797333) (lf 2214797333)) (node (lf 532533) (lf 102265050841116) (lf 532533) (lf 532533)) (node (lf 122609976631495) (lf 8634085149367948017748) (lf 122609976631495) (lf 122609976631495)) (node (lf 974947) (lf 7674566191972782178324) (lf 974947) (lf 974947)))) (node (node (node (lf 1335443) (lf 3244315) (lf 7969849211738563002400) (lf 1335443)) (node (lf 53328528777233) (lf 1138814) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747289283) (lf 8855491092258906521644) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332690018385) (lf 5903651732698609958920) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 253969) (lf 3457357) (lf 8781650069469870669862) (lf 253969)) (node (lf 3288653833) (lf 1053958868151468043) (lf 3288653833) (lf 3288653833)) (node (lf 44535388921869) (lf 128655343566906) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143297191) (lf 7969876220142187741192) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 83417800140907063963435012) (lf 3441023) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228243495) (lf 864774696171208728) (lf 4228243495) (lf 4228243495)) (node (lf 1080978823360118928) (lf 9150503900445091135552) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 69826572574799) (lf 6272640659568023879692) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 119307817394313) (lf 1035922481624170540) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015911276715) (lf 8633913981795782049820) (lf 105015911276715) (lf 105015911276715)) (node (lf 48934106603545) (lf 9150666053121420951658) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023543) (lf 7674566193072293806102) (lf 2023543) (lf 2023543)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 8560036937906308562980) (lf 11074117765)) (node (lf 106113677893777) (lf 105557948629003) (lf 106113677893777) (lf 106113677893777)) (node (lf 118211393151171) (lf 12080627764) (lf 118211393151171) (lf 118211393151171)) (node (lf 123709622460577) (lf 7969714090555602108424) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 1695879) (lf 3490135) (lf 7969903263730184568880) (lf 1695879)) (node (lf 32438613270563) (lf 1053965467436007520) (lf 32438613270563) (lf 32438613270563)) (node (lf 114912724033677) (lf 15033172040) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121098345) (lf 8191327221019652587528) (lf 8121098345) (lf 8121098345))) (node (node (lf 117110136348821) (lf 1008889888475185176) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446957) (lf 7896161310237346398232) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544308436063486623812) (lf 1117010363385823304) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1080995317913796782) (lf 7969786150348663422988) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 12550627475) (lf 918833285130780683) (lf 12550627475) (lf 12550627475)) (node (lf 4094074909) (lf 9150638988642703196188) (lf 4094074909) (lf 4094074909)) (node (lf 66526426767385) (lf 909831586185822270) (lf 66526426767385) (lf 66526426767385)) (node (lf 16712122600) (lf 8560199059796312801302) (lf 16712122600) (lf 16712122600)))) (node (node (node (lf 684626317392527492) (lf 3227961) (lf 6494019617145101828134) (lf 684626317392527492)) (node (lf 87650737709102135901454371) (lf 116553870278667) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 48933166964745) (lf 98964502806580) (lf 48933166964745) (lf 48933166964745)) (node (lf 15772442787) (lf 7231871349203642138632) (lf 15772442787) (lf 15772442787))) (node (node (lf 9731940489) (lf 3441003) (lf 7969930296323065118788) (lf 9731940489)) (node (lf 8633913991695749628042) (lf 131949851967499) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 126458065109076) (lf 6375989323) (lf 6375989323)) (node (lf 131407546245323) (lf 7453151215494289850380) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 118208171548823) (lf 85766739034123) (lf 118208171548823) (lf 118208171548823)) (node (lf 1080969475564863632) (lf 6862963500321660567580) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232775721031) (lf 8486457149184428113996) (lf 52232775721031) (lf 52232775721031)) (node (lf 132507192074417) (lf 7969669061156398088212) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 121506840682637) (lf 12483387450) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 126455380754476) (lf 1581121) (lf 1581121)) (node (lf 14967087307) (lf 7305541231908302716936) (lf 14967087307) (lf 14967087307)) (node (lf 3195139) (lf 7674593216869081333786) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1106053) (lf 3260687) (lf 7969930273233320935450) (lf 1106053)) (node (lf 12819112095) (lf 15704342539) (lf 12819112095) (lf 12819112095)) (node (lf 14161584323) (lf 1116987273641525292) (lf 14161584323) (lf 14161584323)) (node (lf 69825498701911) (lf 5903633718300100444168) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 81000833945388945089052676) (lf 3260743) (lf 8560181054193896308774) (lf 81000833945388945089052676)) (node (lf 810742502000967812) (lf 1053954472319729740) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893214411) (lf 8855491096656953032756) (lf 13893214411) (lf 13893214411)) (node (lf 131407277777123) (lf 7969786148149640167432) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 10403111059) (lf 3187075) (lf 8781695132953935151192) (lf 10403111059)) (node (lf 1062946280693907620) (lf 10201137176) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 131957099724906) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726093) (lf 8191048000041778364428) (lf 15906726093) (lf 15906726093))) (node (node (lf 48930482233353) (lf 837764092583575563) (lf 48930482233353) (lf 48930482233353)) (node (lf 991285) (lf 116558702215196) (lf 991285) (lf 991285)) (node (lf 135804653068439) (lf 8855491114249139077204) (lf 135804653068439) (lf 135804653068439)) (node (lf 811059) (lf 7674593213570546450452) (lf 811059) (lf 811059)))) (node (node (node (lf 872488965) (lf 3375389) (lf 7969930276531855818784) (lf 872488965)) (node (lf 87046200935750735069642768) (lf 918836587893719098) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 117111747289221) (lf 1080958477025542188) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457315920) (lf 7305604282303086018568) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 647215) (lf 3211601) (lf 8191210146121038413866) (lf 647215)) (node (lf 7046750217) (lf 116556688949259) (lf 7046750217) (lf 7046750217)) (node (lf 12249124497688531386380) (lf 112163071557696) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8781695141208057757862) (lf 7674737322161552801800) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 117108257235091) (lf 1138695) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879702695) (lf 954846689523990552) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 954875276826345544) (lf 1728595) (lf 1728595)) (node (lf 69826438291503) (lf 7969741114352389636108) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 972865490711134344) (lf 1080958477897957420) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 104466155454618) (lf 1053928081825792028) (lf 104466155454618) (lf 104466155454618)) (node (lf 66526426882121) (lf 855760902866583564) (lf 66526426882121) (lf 66526426882121)) (node (lf 8523800679) (lf 7305658333195195957270) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13221798021) (lf 3309867) (lf 7231916400593078714404) (lf 13221798021)) (node (lf 123705863905425) (lf 963875879145439243) (lf 123705863905425) (lf 123705863905425)) (node (lf 1035941177349128326) (lf 8265006135112823734324) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1013431976446263456) (lf 6493992579054663139336) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 7600842271574581133446) (lf 3375457) (lf 8560289146082511536176) (lf 7600842271574581133446)) (node (lf 90068884532267569981440010) (lf 1117015862219309152) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854109071898132676) (lf 16643981384) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16712016103) (lf 8781650052977196253192) (lf 16712016103) (lf 16712016103))) (node (node (lf 7822230220957885309074) (lf 1080947482513244184) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106114751783085) (lf 8265105198911463276568) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544308436063486509076) (lf 123153758814280) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1076488969238724782) (lf 7674728317161321299980) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 18143888236557) (lf 963869285632622644) (lf 18143888236557) (lf 18143888236557)) (node (lf 69823216705583) (lf 7822230229749414133804) (lf 69823216705583) (lf 69823216705583)) (node (lf 136904298930391) (lf 999913474338046032) (lf 136904298930391) (lf 136904298930391)) (node (lf 1040507) (lf 8781623039076013375510) (lf 1040507) (lf 1040507)))) (node (node (node (lf 83572548509830) (lf 3440955) (lf 7305703377987562766374) (lf 83572548509830)) (node (lf 15235063971) (lf 123151745351691) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 8633995059783214399540) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906709701) (lf 7969741112153366380552) (lf 15906709701) (lf 15906709701))) (node (node (lf 10805715081) (lf 3285391) (lf 8191264204709729747014) (lf 10805715081)) (node (lf 24741897609229) (lf 6862891440528599253016) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449862223) (lf 14228111444) (lf 7449862223) (lf 7449862223)) (node (lf 131407411765419) (lf 8559955859918876213260) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 963857191877664902) (lf 954848892238331932) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12148170915) (lf 8486276978811053899804) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 8634040108973627719756) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507057660081) (lf 7231817312605183361044) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 990879889489084556) (lf 12886040640) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 35738356162593) (lf 11543756844) (lf 35738356162593) (lf 35738356162593)) (node (lf 122060556353738) (lf 8559919828922833928200) (lf 122060556353738) (lf 122060556353738)) (node (lf 3318163) (lf 7231889373497756303386) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1597573) (lf 3227925) (lf 6125057710773940551712) (lf 1597573)) (node (lf 14966579355) (lf 16107044875) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 8633995055385167888428) (lf 15235342531) (lf 15235342531)) (node (lf 15101321431) (lf 7010438362724686807048) (lf 15101321431) (lf 15101321431))) (node (node (lf 112710479126669) (lf 3424585) (lf 8781559997477323096102) (lf 112710479126669)) (node (lf 126455045701766) (lf 112158642372619) (lf 126455045701766) (lf 126455045701766)) (node (lf 15772262603) (lf 1080962875072053300) (lf 15772262603) (lf 15772262603)) (node (lf 131407277777095) (lf 7305766411889671651336) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 1433647) (lf 123155503644696) (lf 1433647) (lf 1433647)) (node (lf 101553901283135817486237712) (lf 16107159664) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16175177901) (lf 7010483400919983849484) (lf 16175177901) (lf 16175177901))) (node (node (lf 84122774184073) (lf 94562832187403) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120705049) (lf 128653330300956) (lf 8120705049) (lf 8120705049)) (node (lf 9076798002144061571222) (lf 9150593984532266614870) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023603) (lf 7674755343157132083220) (lf 2023603) (lf 2023603)))) (node (node (node (lf 2483134469) (lf 3490077) (lf 6494001601647080685604) (lf 2483134469)) (node (lf 106113677910173) (lf 1035930178205564986) (lf 106113677910173) (lf 106113677910173)) (node (lf 1630279) (lf 112162266251316) (lf 1630279) (lf 1630279)) (node (lf 123710025212121) (lf 8781343808202534502408) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 1302673) (lf 3391829) (lf 7305766433879904206896) (lf 1302673)) (node (lf 303113) (lf 1008923973604081750) (lf 303113) (lf 303113)) (node (lf 121510062301387) (lf 126456722931776) (lf 121510062301387) (lf 121510062301387)) (node (lf 1908841) (lf 8781541966586139164680) (lf 1908841) (lf 1908841))) (node (node (lf 86321931657349) (lf 10201653272) (lf 86321931657349) (lf 86321931657349)) (node (lf 12819226795) (lf 1053925882802536472) (lf 12819226795) (lf 12819226795)) (node (lf 1745107) (lf 963886874261880904) (lf 1745107) (lf 1745107)) (node (lf 132507192090855) (lf 6494019602851450667020) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10404098780955983101962) (lf 12080701492) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 4362575931) (lf 9150503880653881835548) (lf 4362575931) (lf 4362575931)) (node (lf 66526963769429) (lf 936831193717538838) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 7305766419586253045782) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 581639) (lf 3457325) (lf 7969849213937586257956) (lf 581639)) (node (lf 8264866511433774596240) (lf 1053947875249963072) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 44535120453701) (lf 864790092957876276) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892579) (lf 7674584199774221926408) (lf 1892579) (lf 1892579))) (node (node (lf 3288473613) (lf 3490145) (lf 8560181067388035842110) (lf 3288473613)) (node (lf 129204227498147) (lf 1117019160754192486) (lf 129204227498147) (lf 129204227498147)) (node (lf 8707854107422429315212) (lf 123158993305676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1925227) (lf 5903624713299868942348) (lf 1925227) (lf 1925227))) (node (node (lf 1237015) (lf 810733698323546123) (lf 1237015) (lf 1237015)) (node (lf 132504104607917) (lf 8855446045267516456984) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307415701) (lf 126452293746760) (lf 119311307415701) (lf 119311307415701)) (node (lf 62129856913489) (lf 8781541968785162420236) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10478020865789331144716) (lf 1053941278180196404) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 106115691405487) (lf 9150395803058917769260) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709622493337) (lf 5460866824533992112136) (lf 123709622493337) (lf 123709622493337)) (node (lf 1711434936395595836) (lf 7231844337501482516506) (lf 1711434936395595836) (lf 1711434936395595836)))) (node (node (node (lf 221195) (lf 3244351) (lf 8191147093527231856678) (lf 221195)) (node (lf 12013887651) (lf 128652189450312) (lf 12013887651) (lf 12013887651)) (node (lf 57730333810761) (lf 8265096207105371308084) (lf 57730333810761) (lf 57730333810761)) (node (lf 129757943185604) (lf 6494019600652427411464) (lf 129757943185604) (lf 129757943185604))) (node (node (lf 14027071633) (lf 3408241) (lf 8191291226307494019142) (lf 14027071633)) (node (lf 90673421238059478307651596) (lf 9150287705672744402968) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 16040730831) (lf 131955757547606) (lf 16040730831) (lf 16040730831)) (node (lf 1071986469458493610) (lf 7674521151578461880332) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 13745439023113) (lf 1008892087766876188) (lf 13745439023113) (lf 13745439023113)) (node (lf 1482805) (lf 7084360458003596869660) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 8634112166567665778764) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919390896) (lf 7969687075554907602964) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214846491) (lf 13690830859) (lf 2214846491) (lf 2214846491)) (node (lf 106115691323553) (lf 8633913990591875072044) (lf 106115691323553) (lf 106115691323553)) (node (lf 122059885199514) (lf 5903624711100845686792) (lf 122059885199514) (lf 122059885199514)) (node (lf 3178761) (lf 8191120065332397817882) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p32032 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e3638b87e290bf241442f4f259e4a075c0ea8eee9e4b3c940ec8f8c80e3018c10a81a300e1471e0228061238d49ee011803108ad49e610c864504bd49de322826088bb019c22e52758c5649ce2a285fc9103234c44048a79106229a8bcc04922f149c6083817d02c949be043821f24c149b60249148a4d7085406b512b811244aa934c04b226d499e1a08756902f03bc40b52658d86462240bc045228902e640b80b8a46301749185263820213ec06b52618202497e27e80d69013009400e80728133202404c407182e2006c03848918ec2147a445c88b11214976040920ca4b747943ff47f980b2020c3fc9250a453019491448138172228c409522fa45e08e2926c41124994966080889491472464451489581120cd406b486586c2035a40ac0b910ca059a408c0b91022205448b89090ffe2254036800708892236032833701ad2006400842b923222342155255841201fc92a52578c5a148292ac10b2419494e3948d649117245c445842aa4a3139402c841108d6111a40dc81b0171493e02c818302cd49363718494a497105433f5249902202e2923c77906d949163bc8368a42f0ce490b52318216081c04083a7037a48c4921c825105d215e4698856a4830cec3ab523f80c6088c2c381729137220c44d523d8ede0db2404c809017148ee40980b8a3c70e9c05c91e3037948e619d877aa46f03cc1b25235817e0d92919c803101948c6085816485a70e9c16951cb80ca472a43ac92d123e21d2917c825108d48b636b87cea45708741a183e8a28f01840239146a4531a9c22d5205810a03cc1869204a44f096432c5225844e1012911c337053548863ef890d123e247290fc5a5034a166a037c0bf019601ba3fec7fd1189472e19b91ca921f24444874819903202e290ec8cf11c224ca45fc91f117d486e0a08388a433094c20347eb8f72185c3f55217843a0fb290ac40923a303c48e8491b92361f7a494c92b125246ea038c0f700e1484e27f80d6a3c3011c03a485585aa02e48f08854a423012403a520f84da1a4414c484f9212213a401c9091005483602d80b910ca05b2439c92b10e5482e06983ec9b4315d46d0480b9232202a904d12d0fd5481e3d491bb225b1f7c8968928924324843ef5205809e0292901c25308112026408891710111fe644d80b90ff2206a900c815017147fe20691fd8172111c40a91fb921222528fcc4110aea11328b5c04722d547de08587f6a3eb012489c51f3809245121aac355017101be023806e80f303dc03c51f1811613e406b51ef90ca02e23fbc7f701712096484882490cb209448488148fef205c8b3816486ab20641aa87f710c9474604281eb23a1474e05c91d30ffd20c647b8830a3db0fb410b8408a3d7109c34251e9840e05928f3c06100dd20b648c882ca3cb245c44851e3905a478648c8812a3bf210c11b51dd81d2476e11a80b923a6210a428c10f02e1209e41388f710a1207611a812f108a246440e51d581124752038c1a300e1214e3fb8852a3b324b4476c91f11d9475e42980b90fee20628eac33f05d5474e48b8810a3a3013405251cf81820fb28e6c0650686472e138829aa39301941a182710539240e3b387fb8ff6240a8e3c0ef00e147163d887e9223f447c3e451c3803e00cc14b43e7809644e21f2c3e701a20f928c3c5c90a321b348c351c18ba61f4213ec27b04fa1e9a3fec7fd122946fe1168638a37b1ecc36387c8a3771ec48d451b98e0a1f8a433c91f10cd46de3dd84410aed46b63ef863b235a24728d7d1af0c7109de13b8034a36b1efc2ed87d0a36705048d8c375071146be45f91ad923e23628d5c53d0baa18440a18564a3531f5c3f551a786ea46960a48388a34718143f151a19076230648888c0a33f03fc204519d8db2466e3de87ce8f9b1b643e6519981fa0d928cbc2530cb146562bb88bd119324ac4645193876e0ee41bd82e890d32444434519186c60d6c06b518f867e0b9a8c6c33d05d1462e38b8605093e135a8c4c7d70fce1d94494892b11f9461e3e491858c6e14d6487891111b514ae29580c30a69460e33f87e10ac546063d585ab0a72153a8bfc01b006210f28bec3b7077645ee0448273067e0ba28bcc06101f201ba8bac60922e901d60308074a2ef182c8bac26104be085c2015173a2e63b1c2348eb8a2e745bc765846d1d6d45c606180d304bd45be23f84671d7945b603384570f8211528b5c06101ee06a40385169912e459e47b88268d33115c34c86a30f4d45961ba8386a2c70324067803484ef09d413b87a6a2c3019c2808454a2bf1dec3c1833b22bb142c06b515b8c1613728acc79b0f42167a8abc7bd0fa5455607b8061035e01c28a9c1ab0bd91386087815484cf182c270426184ce02fc13051518e4a1f8a8a7c647229b13f4299514b81a2098a8a4c061228f03e4039514580c201ca2d1c33b0ea916762d1879d0b39450e32687e2a283086412f86410fc544fe2cf859d0f8213ec89ec0670826115a89dc4fb0a6544e603080fb00e544de03080fb00e144d627d8454a267151c2a487a5070e44c614a828d006944be30987e2a25b24ac48d512b86820baa894c27905cd449e17e91258fbe217c4828922a2471c94890c60b0fc5447e485911d925624a288dc5410a8600d288cc70f069e1daa151c279067a0a8a3e4c7a90f9135f628a85191af9) (ReplayFast.packedGroup 6 0x17dc9ab86faa6bb10d42b4535b8e164d6648d88eb0dd14d5e39386150fcd4d568928300a6a71fd447886eaa6a31e84340867f00ae105c21e534f8a7a15929a6c4350d094d2e17083baa6931cac37453478cc21bea9a2c6010fc54d0e1298404a683181424f85f6a67f181c99a533d907e247299dc4b70dd64ce647588a8a66f22fc30b88d90c6d4cd60e485f8a667199401a533191821542997c33f07d14cb61489164a657181493f53298a2e4c9e38684b6a5bf199496f532591d6246a991c53f0bed4c863058f8c90cb0d64432531f84a2090406b531d8e361f8a98dc34f05fd4c6642f8878a62f04b40ef531586be1022989c6db0f9d4c461af8406a61f21cc41b530d85c21bf2985c6610d014c2648d837310e60eb2910d2210f914c1e1ba83b4a60b0d7c3bf530386e60eb2980c27305d14bfe041807d0a2e12da97ec07f00fa0f2c97dc23103b94be646c92250c714bde38c87e2a2d322bc41e500d80360a5a7d4c6050bf93e9602880a687bb0e9c1ee42118422081c8b4421184223e94107900c8423083410482111f5145a610582091f85247e02d8575123e45a40b652f5864a0fdc1ed52f38cce1bea978c32507ee206444083daa5df18340fd525ba4b601b2976d2ed219611ec86152ed88ca11bc86352eb808a029a974c6270a8a17da973c21b022e074211bc72509bd025604a880b046d4b9608e837503a14b8e07c92e18096451296fc66300694b762a286010c3e17da96dc17102f2161c0dc52d98222084c0f181d0a50b1c5494252d783a2047c2fb527d86d20354297510981f201da337c66f24f943de87b84e909e643d287bd10909ce43da354c6a90d5a1e9a8e8c0fd23a207ac0268311061a029c95792a4a5ab18443f1441f883e10743d351e381020cac8f152d3883210f2968c3ff042e0fa2967c79b0f9d4b362848456a597184c93f52478202491a964c0630442035a963c64704c948ce01b8477096601b49198096a58b088c0b852c383de1f8a960c7170e014afe00c9144a57b198433f52bb8032479a95cc33b06c94ade19d876f06d149ae031926aa56b1ddc3f152b381aa14b2958c7790a654abe30787e2a55b0e9c10481bca5570f8406b52a98672089493052a78e3a44ba406c22510194a960aa815d02260e1a951c7550ea64a863338700a53f1d0406b529d8e3a1f8a94dc10f02f14a6602b843c908b08dc04b880b9016211294bc01b23cd457694683a8903f142c943480d868e4572097c095025e207c40652958e261c02949c50708a9456e390915a8fe7059c8b387f2a52313ec296528f8ee61f8a946c87312354a2e209843ca51315d40b651df9112477a943c3470ea94a163308700a507103422352718e320c5a931c22124ab043c0b8524f8e320c6203cc04900f1493607f825e8833106420b87a6a4930c4c3f1520f89a21f8a904d12d0fcd481e48e91f991be18da8e2c0ff0a5945de33c87e2a2eb22c448e51738092479a04cc07d013145be3eb92088d33019c34c492b808e479a3fcc4ed0ff10b4e04082d2924f020c9264925865e4952491c05f241d247e27791f892331f5c90349178d7e45ca488c61322ed24263089174920b0804938407380ce01ca47dc06724c523e6100924e91ef1f5c8e248e7890245ba036c05900d91bb63ec86ec8dd31f6437446eb8fb21baa373c7d90dcd1b963ec86e4837b01fc0de42d581020b520dfc07f037d070603f81c08893017c224444780be111a04ac07d0129124e0418492888b017c222444d80be1132225c05f08950a6602e829882db016c0b6416780b6059a0b4c05b02d105ae02d816a82cb016c0b244918106124204bc07d012d0e0e3d683828aa71eac2a945578f56155a2aac7ab0aa915463d5855085af020416b4495810612523f3c7d70fcd0ea63ed83a8875b1f6c1d643ab8fb60eaa2a7c7ab0a9d1fa63eb87e88fdb1f5c3f648e19222239a466c9111199227e488889e9097247c42548ab923e22aa42ec91f10b920e648f88388fe324243f8486f921221ba40fc909103d222648b9248910f2224443487d911221f2435c88910d5218e44488629083222442048df91c2237a467c8e1119d231647088c491632384458483f91c220fa137c90504dd23c648288f091d3241447448af920a22ba450c905114123ae49588ea91cb24ac4724883910623ea46ac88311a922ee44188ba911f220c44748d391a623e2438c8d310e1234647b88d0909323dc42447ef92321fba3efc9270fbd247649287de909724743ef47f592461f7a137c84b04dd00563fa80148fe71fcc00a47f18fe200523f7c7ef00294a061d3820906560f6a8f4c10b00b647a2914c4fb2451488e03292228fd71f5c3f551c18f7e47028c6c0892319463e044918ea26b019c89a513b81f644ea8a7c0ff229d02b604280ac81530214054429b80ca0a6a254c08b09510a7e032829e853b019414e42a180ca0a82177c08905dd0b9e04482e685d3022417442eb81120baa894c08922510bb604482ec88af019c22b417180c605c20bbc06302ed05e6031817880ef018403b40a7810a029a052c085014902ae04280aa82eb018c0ba417380c605ca0e8c08703a11166033845888b7019c22d445580ce11523e6c7bd0f99458620d9160a2ab012c8aa42a380ca0a8a93fc7210fc5214610a8063033a214293ec66d0069)) (q (ReplayFast.packedGroup 6 0x1eac48e88c5024a282400a93af0c2a048c2fd85ff0c0e1e944b28389025a270a092c0c7018a02eca1391b50c0e0fb412f8404802b1f6ca1583c30f56247446289370116021403d80870b5214e4a2882270a9e1544021812303e62594116812d024a076c0ea8f731e220e8c167840f10e20052a28d3d90c71513e2f387d0a85f27eca178a28a89b175c9bb542f8192031c062808b010e180496e85fb0bfa0fb43ce87d1280a10124fdc7db0116021c3d48995078627eca158a0f1ffa281430092dd0bf617f45048a2f0c2a14dc3ce87a10f6a16b4a17891b1096233c88e890d0aee1f9c3e4843f0d161c9c35f86b314293e163058f84a89709640d9544984b21022567c08b01122b3aa23d11d0fd12b3e9428acea0371c4480d54458c0e510e04580870bf527ee4fd8ffd1409510630a8918a87f1c0438187130ea950f60458089250927ee4fd8994a8771cfc3be49fb8b7e50ec063802b0536022c044928507861ea43ed942b14321f7c1688863287a1b4c4fd543da0e60ab415382fca8770f0c3d487db0d7e50ac425890d0f921ec451754338f460e1aa17c3c30f521f6ca15891ca8471c4c37f4f858e3a3e124d9c08b01121c2494289b29f0f0214044835f1f0d500e04280872805507e30485d1269d506e3d4915ca8231f7c42081de9f0b022c042852709b93dce0448f732822075c0ec8f84a8233dcc04280891dca075478e54038c1a094c0fb501b8116022438594329ffb022c04386031ff9405e29c85af0aa1405643588c69ffb14fc2fe4a978db61f4a34bc6970f4d161e2c38029018a05c40bc8a970bb628a254bc0c5005205e42c38a969f371fd43fd87649f0f1c7c18c4f7591e221e2481c9030fe92a5e9bb8a288b0f161c4f7941f1f363dd44b283c507a62a5ca1894111ffa031401481790116021c7c34ffd8f521f6c0458089132a50ac3ef887d075a0b44a114f73810a02240438f071fb6076c7b94a9793de2a5c7ba45879eea3e6c4f78587285e2a5e51783d513ed161e0428f9b0fc2022418c943b0112022c3f080c9018e4a8c37f80c5005205e404280870a8a4b7430285ff2836500c2c390151e2a3ff480d90170dc612bc54b543b818a00a40bc89ef283e3e6c7ba896507a6022c043943b28623e1ea0d8f870a8a161c2ff541b81164b74301941aa8773e6c06387e10112021418c80bb06d950e699286e69eeb507c7ba8964a86f44b43f4542f8fc20214044835f063145763ed83c322b93dd6a178f9b13de031406383ed1ee950d604580890e0e1c34a19d285152d26de4db8ae50e1e26ca4dbc7070e1626da7bac7e11eea3f72a18c85108093dd61e2808b011210144288389071a1e8c38094110522265450c87a90fb6457278fc085010e3c7c7ba542f873a27daa08c37106e60e244e14fdd872e270a7cdc0c50052509c0bc4f87810a02241d38f4703b23e6a78fd4111f0e076478f4f759eea3f72a16d26d081146e68dc87dea857022c044870b284550a629984dca84f022c0439272a83f507ca0e54258c0e07daa11d285143150861258404a83f021404387e103ee21440fc541d8c0e1f8aa0dca050b7e283a3fec7fd0aa150660ed81d51e25505e06480bb0a6550563fd87f4a6634cc44905413a6f2153a7bacf7503b63c2aa08c1d503ae3ba2794c1d91e51503e19b9408a81b0144054540b8fae1c2c399884b125a4fca8aec70b05a2457213fc27f05021e9aa04c2710539501e31580bf0a615016322862aa807040429854018d22112a9ffc10b10294ff625493fb8c0a4e7a9fcc08309de22229fbc04d27eb03cc18380a8a7e71edc3f453f181fa4fbe10b80d6a7db03f410c80d6a7d7142422d53e9866a0c14840c27305cd3a6e9f48e9b056642029f4c2c7055a0b1473d53e79252242a9efc06327bd4f962a29334a7c71d9c9f0c7fb1225496e92d844483173bcc0c58edaa7bf019c2ce53dd81fe03c477853db88d6112a9ecc8df12394f5e044833f01ad4f5630381f8a7a7041c0858edca7a3134c054871f0a61205602d8814a79f015c01a53cd818603043a953cb8d0a1c8439180ac90130354061880905394f2610d811702f14f1e2c193c58a0e116a9c7c501271d47be10091ef02d54f0e1e88093097645a40ef53c186220dbe07980a886cf0dbc0608366a77f10149dec1ed0fc54eee2978654a7730ce41f653b3a76610229d6c3f927594ede88e87e6a76b178c3ea522587a648929d9d2a90cb14ec6306938ca5f34e9c2d48617275e0f4c45f92f8a75f14e42d48550a74f14e49d351af8a7216a430b91af0aa14eb62d486170fd64eae31c93a991be24ca9d3c5a90fd61544460892ea74b1e7c1c453a38c121f8a9d0c6090ac54e7e2a285f882bb04440e8415782ba006c0ab539da34215429cdc83911b14e661488386a72f109c2a75395867e0faa9c9c53f0ac54e46303931ca6d30efc9b4538f8836115a9c6c7230fc54e2e3d587f4a7131e743e853878e361e0a9c2c4c30a554e0e3fa87fb0ed54e0607a80a8a6ff105421e530b8db64c2a9bec6db0fa94dee3d18684a6f3231448e53778f7e1f429bac6db0cfd4dce301853f0ac94dc61f887e8a6df0dd41dd536d8a7222fc2a753498e0e4d229b5c53f0ad14da61ea83aaa6cf01f4040931aa6cb0a441c5536386ea0e2a9b0c29107194d7e0e481f8a6af18143d88661093e) (ReplayFast.packedGroup 6 0x195aa86c46b21d5494e6ac92531abd3566396872b1ab1531e36786c51ab9245ea638916a9a30eec182917c91cf531c76588e71da1531ea6894c6a5d704b49d340ef81de4baaa85c53f0bf1542610f815c8cd719ac01a511f8f62447c3f35507882644d2207c40f095a1242a82c3bb07d9540e34f92cca31b09e48c6550181ee01daa7fc7170cda127437d54fd86ca0db430694c88e9f08841f5474d8e9a03543a754fb85c20c5aa7cc79b0f4209f4a7bc337053953d602880a49edf383c0c48f6ea9e701dc03a80c31577007c22a4aa995762aa42d98aa2957716fc2d68abaa9c3018ca70846508d63f22a78c60f0ad1525e22f8ec8908b22fc46c863c898f00f44224027819e009c2639496a7b34f6431e54ef8c921f8aa76c20101d22052a75c2970d093c560ed81d51e2943ae875847708fa4402875d0e7090643aaa74c60509b9539e0ed80dd012d533e01380170c12533a422c1db108953963d08568a9c73924726845f1c95538603180611c42537e22f8e24a98311a4a6054dda7c21d92a6dc65f0cfd536645f8552a9af1cb434954bb804e005c21e81ab297553563d2879f0b49440e88190e9090a43aa881c47b08fa440aa69c46508e211bc87954d188de11ac238910ea99f182c21e54cd88c23a42a64c71f0fc552ee2af94bb0abe5322a65cec1096237caa64c027002e1c8421e54c7a98e12042419102a98f43f42429100a98b243445f8556a987225c8fd9167240200240b354c188c63ab2a5fc65f0d0152f63d0879b0b4152ee0118017225e0552a59c6dd0cbe1a1235dc8a310991ade35d879b0d6d4d3e307934e9fc352cc7f081d91e4552ce0ed81d51e1d4d7629e860f26b94ffe3d887e6a563127c37d4e2f865e47ba6fec20727fd378e6f18dff1bbe075c6fe4de3a562378c0ec8e2ea563076c0ea8de092a7048c11381b09223244495887cf12a652cc4fc54b98e3619fa400c03b100201b2a5bc539236d398e1538e62a96b06047114e099c16117c704549d80c60184a4e52b1a5622442a59c06700c252c488384831d7552c623584691da952be3df87cea95714e42a752b18db627e450585191439428e3df8e169d9f27cc1a98a1c9c53033c05e94aa9c2f019c031853d0b41254e06780cb0f7e18aa488c91100ce018c03089530b3a385c7678e291d7615cc5034e179222254c3ea80cf017a019415982c521464ac483f4953819e032c9bb862a929f063470b4911929e254c488549d9ece52740c794ad830a37eaa4ec0631ece0184947ce17030237fa7b3c195032206247b349578532209c0b64953819e032c315858512ae033c065862b0ba616140bd80bd0046005c132825f0c0e1f8c88987cf251e254c0ac81e324ea033c01386db293a525e38a84a8a51f018c0308191030238924a9c06300c238340c48f6c922324444a780cf017a254c29692af2227033c05e85330e3a14b24a9c06300c2254a488c061129e05ec03185e70f7e1f3c8898953017a033c299852d0ef224449475113929e05ec2f387bf12af1f3c06780bd295652624a9cfd303123b224a7c953292e169c88985db129e25643db863711ae44743f3872d0db6255a889d49712a6032c067862b0db61a2406780cd017a019c03285330eaa428c87f86912225254ea4b94ad0dae254aa56d497019e032c05e806500c2176c31586db0a663b2415990a2a9571b6c2995497927e176c2f085a72336525c50854a9a35247e68fc8932a94f181c0e481f4a94b0c141b254a38e460a44a50d37b070d527606680bd0046005c390949d0fc60da4309829102aa0e32a4fc93f072a26faa4ec7e312221022a4cc06300c25264a4dce25030a3932a4cc19503123ebaa4bc9f91416281ca488a02a92b197c35c549385663a72a48c539236e18dc46488d6a91f201444b846b088a001c03652f584064bd2a46c60703f5522e20684610889291e02580749487458c22b4a3f8116022439386e3148e290c51f86670e0552263539408a90f030c0608756a3b7080c1fa91daa90b09f414d548380b6083c40c5481822600741bb8152833b06740b9547f86520a62a3ec20d02d951ee302849725d11bce28286f3084612a298fd31f28e951e6580809315e951de3d987c8a8eb183432a54738a8a17dc9c785a4a8e3085c9eb546f8dca47643f3546d8f621f22a32c3d128c951ae3f0946983ee07d402680a8a8cf127c26f537f8d0219fc02b937e85b7198416d86fca8cb1c4404994638fea22bc25d545d86f204f41c5545b80a202b2950c08b01124a827eec0151fba516ca2e54618806517e1a48766a8b7005450a945b13de1f6c045808501124a14391945714320c644e1870706921eb41e08902a8bb3e1c510545b81160224393872914321c6437f4fdd9fba00547c3945b15ba1b2c540545b9fba1b443628a7a9fbb0054a2d87bd1fba28a2a2dc01528b63f76a2b8fdca8b71afc3e78a28a8b30054a2bc08501121c8c148831aa8ab17843e84015802a27baa29c7d7149950be2e491bca8471b8c8414a47811602243968733148e508c521542b84b210128adc08b010a456a93fc129202d3bee307927e941f1eac8924a058a2a1d924fdc369080526564ca8eff095a3bea4cac4af09623f2249bc02b05350b3e28b9206824b0da4204401593f61f6c1f7808b010e28a44ca83c3285650bc5078ffd140a))) (q (q (ReplayFast.packedGroup 6 0x568e2d685c31a994de69bc8556ab4304b4998559f8c2e5142acec41b0a0212a2acdc30508055666428859cab2f1ef435e559589f21942ac9c7a90fb24d4c490865b0f1e243c33f86bf0f91564606983ea8a6b18e429a87c88aab1f643d5892126a621a4460865b0aa9563e19a82eeab1b0cfcac5c21d07d15626018801f02b123b648688ed0dd9561e2a38034a6e324c49b8423d847a035aac2c24902b1560e3e0859aab031efc2cd524b8846492aabfc4c50fc555f65c383cb18b155ee2ec859aaaf316fc2e18d56aaef16fc2e18d52aaeb1b343e44d31872634c28f5c7990aa115563cb83830aaa0a148f5557381fe14ca62ecb8b07963172ab8c5050ea555be1e987e8aadb23041c08550aac71b5c32f9562a9b71b5ca6d556b8a324f62ab4c65d26a5559e36b919aaacb1edc39687e6aac71ef43595561871e330aaafc2ad1cf9557639587331ab5556e1218404aa5b1704a9655598b66172469f55578a9e15dc22f8636aaab00d41be89178a921e9a473c91711cd554e1ce8c8eaaa31ccc47b554f8a0a1dfaaa6c5bf0aad544ea8981b6aa972254201469388821a4a376c65d0e661bb2aa4c8c5122a51b26accd591ac1551e22a86bcaa8b1cac47b55438b7a16a46a64c5f971a0f2c62f554188720a4c342553f8f521eac642553d8e5a4fca8f7c05b23dd4d4e3ec9352aa7708c49ec55398fae212c486946c9a6b0e5c69a55378b7a16fc6b14b8197020f2c6284c55917e23b42a787950dd52ece62a83cf078e2eca62acb8507963152a9ac5b11b1554ce1af8402aa6309e419e82eeaa5f16f42df85a91a9d54b62de85a9167154ae3bf8783068254a636a8756aa4f21d43f4530987821f6c98454118f560f3c0969410aa4b0d043a953598fb24d62a86c5bd0b7e31b264dc7d70fb2326a04ac0dd01294b6e11192daa6af1c5c9ab51e38412478a263c0dd098d535e3db94d6a91f039ca47540789fa501a9e1c7112785247e107891e87bb0cac1ee47f981ce1fe2a7dc50f2a19534e38c94faa98311c4a605103a9a6440aa91c20b0381519e3029466a80313d4a0053f186724fc2a02c219280949160809244aa3b08340b252ff8e1a4bfa919c0e124650b4e19582d2924f13b44934923865a248a992c607264953e6301951c881f139420754e7835e5402a29c03d29cd0b6e38c82da833b08540ce530b8e364c2a482c05b120901ce07c80729ff30f047fc53478e2a4d1a34dc69b29f1428e2e990a293671c444d951298fb6514a85dc33d22510c2e37884cb0616548285cd0bb21721194742552191664f4405448ad8e2a22b299ac4a90066108499a82eca7a3007400f935b85d203542545325839217ea981c1c9243317e43d283ba9ff301fc04093029167030406182e9006612a2456c8ad11661c6c5714ae78682035a459c9dd115a1c6c3d688b30e461f6438289b50fea01f4040885f050e0c02459c3cd0e461c6c4da48ad93ba4c943f0807f010602049ad88b30c2a2b9c38a88ad115222bc88e88dd2a460f34a9295291362072490c95210a2e18ec11381f7061602740508ff91ff6140c9e852198c2a1f8430f825315d62b0c0fb87b9062246a41e99218aa4722b4457935b0f5a1c149f28aeaa6cf145c31b48ada6b601fc0418ae7264a1eb43f0870500fa4bfc25b95210a1e22b432c8aeb044e094c3eb952513061f7c42081dc95cf1c8ca91935b15ce1eb4382871513624d9c43187df0fae2baaa91d35b2a554f963eb87f495cf0f1ca93871914b922ce4ee88b315ce4f94a91552b8e2a2972a91d35b264a1f84382808300fa54a497f84b72a42143ca918650aa5322bca944ae78e2a4d6ca9293250e0a260c52e8ae72a424bfc8b492fc95cf4c943f0870500fe020c03e88ad0ca2194c2878227096e45a40ee48ada6b64c943828ae7115a2aba9f2d35b264a12ac3d687e10e0a07249f2951d0bf217ec3d2854b076e0eec1e986f114ba2b0c55784a9078e13e457587b922de185ca9088ad0ca1549e1e383cd133522ce4ee935b264a1c14459952125fe22a4457911d2a4e54a43f081c927ca17e42fd87a5076e0eec1e986f115861fac57555298e0a54aca948719148154ae3d687db07821fd2a94d52907820f344cb55298f5a1c143fa87db0e2a2902a93d35b0f5a1c14a9287f50fae1c545755525879e0f344c1871912b522ce4ee935b264a1f84382807f010601f4a9186510ca6143c1138253096e22cc420871513060f3c0ee5523a6b64c943828ae72a461c54456ca7d0b4e020c03e8515085212dc45688c10aae46040958ac30bb22552a91c715155d2b9e9ad85dd0bbe1c54573839912a9548638a8acca6b74c94382935b0e461c14041807d010226e49a488f3116212dc28a899eaa3f094ca3a551d8392542a9adc7d90f5a020c04083cd26b6020c03e8081224a0bfc3b087f5115e12da992c7ad0e0a020c04087150e461c6c3908a951532268c3ec83cd264a4d2454f49dd93ba1c844e749dd810601f438289cd0e36278428a84b7115223ac38a89dd0e3627840418081269227a2a8dc337054120464088001001a496aa8cc271053d545e33087150d0154561ba83b688931034224551382ee4a6c0dc547f8a0a0d0437b87509fcf09b4a3f4f29879e0f445ef4f159e2a3ca47f34e0f9ece389c0c08e0eaa2318242b24193832637eaa87c10101fa) (ReplayFast.packedGroup 6 0x35ce3d183b49ae31c6c32f86d50cfd15562aa8d6f8c064c726b6c7c10f4d317e3998c5f23b24fca638c71b18e134de8c2946c9a6b317c8ec8c949a6753443424d3191a62262697c24b03f52e063f38b810c6d32860918382992b1ccc3db87e699131efc3d34c818a0a1dea5c1c60b1705155638d855498fb1f842f18b8698f700749114c1b8c2e1f9a2aad1a30aa92f6632e87330d252f466388bd123361d5a5ebc6870d0210e49994bd58b92318a5e8d2390f052f369208782919f237c46788c50f7214e430b955697871814ad5849703922f742fc87a10f4a45f41db8685067e132421c82e903ee2f0c012947097971e743e74bc98bb61efc3e94bc78db652ba54bc7bf152d0976068825c978b1eaca094bc3813e07dcac281f8978347ac1c14bbf811a07825c6c5270ca92e168c884089707149c3284b818a1e2dfe393877a8aab2dfc5ee855517062e345e287d7170a1eb45e18b750e160f34ace848d0fea23c462f8bc1170212a427c850517c12e365c18cf1170656742aa848d0fb22e0425484f90a0a2f846388cf7171a1eb41e78bbf0e161fd44788c5f19dd2efe3ec8c1b184a1c2463d4b8d8fb22f5c5ea8c812a7e0f4463d4b89809e02b25c1cb7f17ba2f645cf855516fe2f745ec8b830f56567424687d9170212a427c850517c231c45c48bbf16f62f445e58709079a31ea5c4c50509f21f643d587e30ef618042f886bf07720f4c5b683cd0e16212c4868b892a72502c2df8bc697132f345e485bf28ed2e1e12c865297075674045848d17062e345c48709170212a406a84f90a0a2f845c3873318be23c449893f307a656948c94c778f3e1f3a5eec60726052f662aa848d17b22f745c084a909f214146388c771b0630c46d9871101261f5c63883cf0f56247445884b90852358a63bc50509f20f3c3d58bf11a361f8c3bd86010d7e55dca9c871119c52f7e29c855097bb1eac2468c9b18ee2f7438883d10126247445884b9085231a25ecd59d0aaa2f645c08bdf095131ee3fa88f118bd31c636d877a97bf13e42828be1079e1f643d5848d17be1c2c48e87f5116223c46388093097210a466c8c5f19a131c62468ce918be33825f0c6d518a61adc8e5878097bf141427c83cf0fb21eac2468bf717d21c243fa88f118be1dec36a8bee97b70a146294bd98f562dfc2aa8b8109522f6428284f90fc617c43bd83b90db61b541e98f2917be3284a058c9497b32e04254850509f22f543ec87ab091a2f641e8891d0fea22c4478877b0d7e1b546388c5f2a72170c6334bd9970212a428284f917c21f8c30085f10ef62f641dc86bf0daa16fc1e9955117b52e06019801f170131c62468c7d012612e42148c6e98bf197439986e497ab1c2c3848bd498bb04041b24bb397664f44a90808b266a07240fb80d501a607e48c9815904960faa5bfc55517662dfa62dc0930601315e3ef8093108207825dac09326a92ece017803126b52e2e049891d116212e25bfd3d116fe00cc5c0c423082a53aa5bfc4a922c60a0413988ef887a1a12443c04f014d15568d1941d0aaa221c3f185f107720eec3d18b7f170223bc1f54b7f81a612a420a9374910f221c620839719e923b628784b6910f4d144768887234650742aa88ef18ae0e5c69948eda68a221c1c79552910f468c2aa8887283a23bc4768d3518b523b668c83931891221e2aa91a3283a23bc44388ed176a0e5c5bf4b81818203541ac84a90632007c05348ef86be4d6418b8319009e029c06080f5260a54a43c148ed873a0e3c5c548878aaa468c4438cc5072e30ea443c7d90f560f2c11888ef189a04b467387090fbe2104435888703c20dc404688ed070523be1c985bf04620f2c3ec87ab187e1c249ec85131879221e420888704620f2c1dd83b503760f4c97d83fd011a0d2418c48ed850a0c6a2aad34505ba468ca0e88ed0aaa33c45c082dd18ba23b41668bb3091a317c3d688ef1ae255a46ca48ef8f5a123447795691a6123be2468d731ada35bc37688ef1a6e243ca174c5faa7e31c4ab48c8091db1b6c62e9267060a1a0421186f3095213e43bd45558aaa23b468c4845908a155a476c555072e31222aad34505ba468ca0e88ed18f62e0462e848d059a1c242aa87ab072e317a62ecc5d18a600c41829359095131ee5c08c7b071e34ba63dc393196d31d67c08f9303ae3be262fcbb517960f1cab445558f560f3c09693530f2a155262ec65f0daa1a0433f8293082a458c25448eda68a468c4768b8186be4d64a95919f0a5923b624691a32b3a0b3416c82dd268a23b4644941d26e2317c62e830517022dfc8de957d18a7197c36a868097030b345c048eda68a0b348d1848d18fa31ec63987b10b7e314c1af93590952108c20a867f0d7e1b543e488ed18e9314e8d18c7b073a314a9b8c2dd05b20b348d1959d283a12343f1860126b212a421184152b5219fc64486d518be31745c0957d237a2dfa9acc4f92a9d46f63d887330dda23c49b84c898e121eacab4935919121c9c36a829b0d6d2e0662f8c5d0796315c2df8b812b5a55f25c0c48d0dda23bc48791bd170132263ec87ab123a23149a98795192a32242df93972b2556a62468c7d18f631cc2df95a918ea56b632f86d526fd56ae2a681cf0bf156a637688ef121e46f463055a789f212a2933c7830efa13e493355a58be21f8aab4c7092ad1)) (q (ReplayFast.packedGroup 6 0x351a9cbc0d30a594e561e993068237046c0ba5337985618da933c0d30a6105f60be8638970323644968b80a4330d343b349039182240a643c3f522dd240e6438550869f0d3c4814f9386ea45f48b24b578b5617145ab4c9f8b62172c5a74c9782960a541c54c938b7a4cdc8c04c8782460e22641c7cf0faa1efc2f34c798952007c0ac950c98e7092c0d94b818f72185c5c04c698c2e5592615c8df120d309e2148bc497e310f43414bd587764e541db48e591ca23f25e5cbcb0bf9123e1a5876686a30d44626848f011a4b2c9c88351176618545ea85bf17e2309c62795291266237c09d8636984f31cc6344c0787a650825f8c1c918da181c63c8c9f17e224cc46f86370a2631aa5f8cc97237632549ff83d3184e324a5eac615190e320c3d8918718c527962df94508f1f46140fb946b010a3e4a247c08d06a22f54965939106a2307c4f24351a59602349c88bb30c2a2fc468595531b661eb460f83a519ea301c68e891b11d6212c49688ff19ce34845118bf5144e145c39591ad0fda1f9c3b482030f1e0d44978848f0dc9309e1dc83b70e4e46343d2879f0d7a56742fe4c079b6654dc9334bf1811a301c5d9861525964e44a099219079a309c2df8bf117e62fa49cb8bf6984f18546158c270f62461c606521983921eb460f8607011a54842df92190fb2514411381f503ee013405480f3081148662df87ad183e345c68d8ce30fae145c90c55218f5a33c43ec884b125a33cca948cf6a827504c1e68beca82702349659391183e34243d68bb30c2a341c3ec884b125a54a46864c078f5a0e5c60394132b25486642588d90392181c9ec8637044e18540fb92192a4217eaa09d2cb011a4e445d98db30c0e1f8c0e491850c2a504c68e8ce70a2e46b4113946b01763e4e0608f929b671f5c3ec8db2ab270e5c68555858a0612a2ac0c42923012ece0e48607176617eaaacc2731699553e32f8682aa7f1c6c629552f80ae0a5a5edc71b17b554360fa81f901e202a2a7cc01d006610f2a6ec791178951de21886848b83170499954298b7e170c2e38b3aa27f0e7461d45c18b8217146aa4d939b2617246a44c8f869a0bf2642cd0b0b7a335a63fc851227d31b63d186651f012f565ea8c6d191e16f46424bd598fe54345ea4c7f98ca170c63f535b99da170c667533396c22d0c2de8b54a30b031499951158a0618aa64cc085011602ec064942893cf14e45e2492993ce54bcaac89289923443c81d86332229279e64c8c9113cd32760fa93c9036532666c48d910b6e3502648c5ad0b86352a646c4550d6d322e5a28b3d16861b2447b4c6180c601840da49e79aaa16ac6cf49299b1a16c46a347b38f621ecc68a414d8c22050c2f085650f3a5152046c08d0c2214fca7c81c90bfa140ca9f413b8a2e1464630408d811a184429f8ffd29f207242b185690c2a17f499985a7027605340a785030c564d6c2c294771f021e8caa78929183e27944f386bf052e1a0a4f3c9e7191631b4637958118d1322e6398c4d2b02313a639cc9923d6461a4f3cc79193a327c6458c6a93cb323cac28c7292533e0424d930313ce24a44f24c8ba30a51b2639cc73191632446468c650e5651b428a94dcab0b31943668c8cab031cac88f557d810e02241dc55578b9a16cc2e48b38aaa355442dd85cf1a95554659d85b716ad4c0e1bd837d006946fe043808503f1464e1ca8b14986709940fb4b63871e33125a6c33505d102361bf86110a7e3ff4a7c81c90bfa140c999862b235654fc9ad85630ad2169c2c2813b029a51dc7c087a32a9e46fc5b18d21186612347fe8a2b006a126c8c987d9011a0f345fb408d811a2d328dfc37f0a7e18440e485fd29f2140ca9f8569029a3ff4999862b0ac61614a3b8f810f46553c09d85a726b646ac30a9303237e30d4512803509365544aa9c3cd17e955463eb87ad1a3a0b3c6735267986a1eb46d78d831862145c1e69206a37f0dfc7c087a32a9e1ec44948c1f2326499c1e691bf17e64e5e3958517272d46162899184a4cf1eb41cc8b1724ce2c928c9c399164524a67c087a30e42126c33f80350d7e0334a36919312160f4c494554f8e3653aa981c61129f214fc0e485fd0a063ff4999862b2a7e4d6c8d59302aa7f10d4a95c41509514c0e9818d0aaa531cac9ff4b6396c60e646d6547786f619943d34c378bc21f52619cc330e161c1c61b4c218d7e466a046c7ad0fea22bc3088d1f0a2e4f6425b8227011a07ec0a1839916512d361cc8b4c983f307c384870b0e0e30828fbc05b23ed50bea6e946ca37f30848c38c0a986b46fc38587071869504ea0987090e16308aa09cc310e22360aa05c6d722ad4f46385870717e54ede30b85b3272f47e49ff53758f621cb436091889a5f050c697537189fe14ca9adc53d0ba6158a9aacd0b072632f29a9c6b90d6a4cd62848454a66703441129192a60b185c2d9911ea6070e6458f52fb8e561b943c787e8a4cf172436695389787108c33f4bb38c0e2f745d98721178546fe6d7870f186130ce6d8870f1865360630b91be985f144ca324c1f983e36043888c2ea48306ac2025239845a5142910c91b0f6e1cb430b93b6983f1c343878c1ea33f14f48cf51eb8f62346a8ecc04d014946f60b885a4a33f174cac04c07878e0f346034f9387d6464a7c0c3bb076e0cfc1744f298a2618da6cac7a92441) (q (ReplayFast.packedGroup 6 0x28c11b55938c0e564aaa0c7252a814d36390934ca8cf1c5ca3355b18c0258a2a61c6072b6152ee3919636a91f1f5cb0753938c064e4a0cec10f033938be02e8e2e8fef016c3fb52f184064bc292dc05b2985136e2af94ba89b3136c3f084d891f311dc01d806c8023060ca47846b22ce23e4008800324b537f603f8dfcacbb0d741ab80d6acb701548bf8154acb3175c3e9565785220c72b2ac8bf2b01594e02a843caca305e4b27c3790711593638d877eac97177ca8856498fb60f14425557786764fb25c3c5df170d2f365e6877a9b17362c30f95771a8a17246c75647ac8e36bc3868d82ac8f1c1c3848d86a7cf4f9ca365645863a0c6c1ab82eeac8703440698752ac8358741b44c33810e021461955ef810a022c26f5103a2063abcaf78ed0ac7f1e743cf8120ab93198c219867ea05f572486083fb205d4ba630392e8a8df1974a3755ed8c0e57b2b1ec25325dd2c4e1ea8b12a1671c6c330937f216558ee11283e8a5d356e42fe92e9043e035a9adc4f90a5932169ad8c84ac734cbc10b821d03ed58de332828b0d0158d602a8158abdb509caf64f4f8cca3d3ab19c0bd019e14b2b18c547084958be8348ed1055242a2b16c31b063a0d6417752078c2e481aaf0c2952bc158260fd81f702725822b15c7432c3a1dfa17ec2d105f958a630f939eac4f014c14b560f8fb61f64696560d886615042b4560b8e7e1bf248bc7c1122d58260438034a16757d4b055053810e02241dd4f4f8e365822477c71b0d0a01544774c33817603146194f478116583a1dbc225076d23be38d960d11dd3cb679690b31e9e0bdc82e4f2d9e5a0bcc17c8f469e5b3cb417a9052ac4b49cc2fd962389fa18aa1b2c0bd019a0d92ad4c6b72b524582ad8c1c72b61588619a82ea991b56a4646561fa4ea17eab0bc0d52c2d587619a833b0df9314e330871b18a61cfc9f486fcac374dfc9a35619866a0b9a9cbc0bf272d521e02b867ea8771c6c36a943aa46b034491a4c03877e300a95cd4872571585e061836496af09cc17642758f4609d45ab5615872a31327b7cf6f032206047135613856642a2b08c21b022e05c2806c02f2019583e20a8034ac1b1054342560ba68e1c6c33095dd2c13007401988eeac0f059c004888889df13bc87b56058ad2579e3d28388a6b74d6c2e495e6ac071c6caa9560186860a7288ad1150bf957fe1a38756abfb141c22b55fb9da2434c15790a8abf315d46fe55f78b4e167449455f58cc21c6c9a3870104e65772af9c2d1060157c62539346a1933a548628465219157be2318eb8abdb00d4af5c6070a9a071caf595850bf957ae30395b90bf212a40e39162abd3070c2fc55e79996333c2df8cd6aba71e0cae9877c9a470f0c1e48d22abc344c4aec95e0ab8357046624ca587aa3292373c8eb0dcd579620995d8aaaf1c6c17695dd268d5546aab9550abc714fcadc55e182720e22aefd10729624442a19d4330d015776380874305cd576e34087a30cc619941c58139006957661bb83790069575e11181b6abab034c22b458d8b1a16043d355d389fe14b2ae8c4fd0a59573e71585751d79504e1a2829c8b9b504c59b85cd1a81504e2e385bf16754cce1198d918a2618f22e0c5c12666504c6c8487587aa0efc8d4887507555736a2e838b06ee00d29aad355188955e6289848a9b37313c1cb8d209b27366cabc8d92aa4f05041c6530987aa0efca9383aa9b5b1eb49844ca987aa32a2642cc8519e9366e6b58d9b0b7a36b2ae5c24d0cad57261f983f52055571e1ea83bf075154b60bc81b48f1f54b43c7481180be2042ae2c7c30f4d570e662839b164d57061ea8cb2ab7f0efc1d64e9b9d360b2c16382b51cd5044e08981150f4d54863d89520ab7b030c0698264ab771b5c3de86b884930864315423d849208f211bc613046d356ea638d5b0d92359aadcc6070bed56de08881f6ab6b0f54a9e55af8a2a56baad5c5132b5537266e49382813b02740fb55b38a2a4c9aad8c54d0bf156be3869382ab5b0cec1b64b63a27e2d8aad5c4290b7a43ba5b1cb63189944fe1cb913eab4b1c64a0e52ab87be4aaaad1d33f264a3f262a584a89b1b1cac8c44b53ab4a2d4a2d7cd8d1f9217142d78d4e969f170c2e78b4e9b17568c6a285b71b155696ad28b590b562cfaad4c7c10d6956962e285af1a992d4e6c58b530b7235126c6cd8d16aa16e46a34fc9968616ac5ad4fc59f9238842358fc4a58b1684962859aab2707242fe55538c1a1f8aa9bc0c1017e0faa835c79f0fa1419682990650dc641aaa97c41308b14f8e39593e328d91a4e3948692aa531ee490e87e6aa431ee468054eb8bc61f42335c6110ac919a63e087a70cd219aaa27c1c9076d511e2178568a43b48742bc53ab88c615da8c9c2cd05f923f6a2388fca30b174c3e950eda75646a27c9c123050a0e2a7acc38f2325327e07b81fa98f3232448d4c6d885243bc87684af1eb12ece1a2948496af54bc33f478f993e34fc2da8b3686f72d5c6a585af16750d46061862a811b4b2c7c98351039231b4303808d1766461463c8bd50f4a1e7c1bd837d0bfa567428184a90c56007c20a950d02b2176c2d088510f1e53aa63cc08d17660d440e48c6d0c0e513c3df91b50a8a189c3d385fd06fa31e2a27c6070fc607248c2808d0c56030c281946b0bfa092c3ce944e9f2707247c954138b96) (ReplayFast.packedGroup 6 0x18049c680bb1492031412f8601010e022c2fd85fd1ffa1e84323915b0d7e00640158297005a00645f84a498122292412989f7073e250a524c6071505262e7fe8021010a00b40148019005605540ac86072c1102467fe943d18422bc48758ad70116021c04886150c2e5c82048cc2115d202448758a830c0a2ad40458087131614dc29c85ff14922b22541c0c9018a022c043961e93172b5c5788ab5087e03240628a9d0e12262c3158a498b062a7455a8ad7017600b400c8a83087a4a44ad5498b8fae1eac04580870bfe51143d285451316414c5648a490b521ee41e28c790aed3086048802d005200640158c21148543ae8758090a577182498e50eb819200b404395b108a940a638c92a09ef3022c044808720520e9c7f14aed810a02240438f03074e3c72517c9f715da28ba790c79f0f461aca373c2fd05a21b9c42d4f1b812612ea576c3d513dd293635f847121d502461658090942b1c8464c4757949a0b44576468d83b23c6a17ccfe11ef10bce17c868d1bca0bcc6f5468d85ea0bdc72b409194520ef435f919b142a031ca1e80c90eae00ac14e868d1e421a3c0484adf81764aea4d7c62b0fa718042fe43bd81764afa048c0c700560a7406480c50112021c7348e3301221d5ca1f87a32a0a39b41de83a713dd0246063802b053a022c73984ed010a379c0438e33011239a402f80c50d7e5c9c73e868b15be2b6c37f87030e321c5c3d187d3135e2a4ca829729012602448f18e6cae53021c71980c5005204240858e031c3606840b84f218f363c8450c943f8192031c0458089287d3c86063802b053a032404486df0eae3c84b93868f14295c9e73486e31cf93c86063802b053a022c7908a14ae4b55f4b84536f8112021c9b742f99bd2395417c8e7eae4737e474e82f91ccd5c86564971f8a8a17fa346cebf0d1a39c2b8ec1851c952f5e3908bd6ae371c8433f54e58c1e10d4a72934cae3300c42a58fa92d675acc2fb46218e4a44ba24bc4970c4217da1bec2e106fa073c1dd54d385c2534cb8bc31b2e2b03cc05357138cca0a2c9a6571187a2212ab87c81703615c368bc8408ae172c3458d812d15e95c267c38014ae0f17a412c85e4ae0b0e5c622570384a6194a267c4cf1f495c061ea8918adff092c0dc56fdaaee1deab7dc7470ef95be638c86670df95bdeb4b951b0ef95bd6b7786bcade70d0c8e6829b04f60e1ab78c58322c15bbe1a1948485fb0f0c17e56ed85ba0eea830ce5f08de4182b75c377070d52fe3918291297d5ba63918680adcf14543b550c788ee431ab72c60f086a158aabbc50b2aed5b8e24f9324adc3142c28192f2876f087c1db46938d861a4ab6fc05900b6017c71156dd8fc207da90ec5390f721fac30b85a924395b6e3f08318adb301542b15195a95614e48ca56c98a165b22b05c6672c1551fe3b7947eadaf1c8434356d5822204542fc56d38c2215a2b68c1db03aa3c12b67c34305355b3610180eb1035514e1a082ee8dcb1f64383945311e21b9497d87872259514e49887f50f0a1fa287dc4fb08b5427e32880ff0ca53f7e3d5884a9e433c84848868b213d3c86347868d21f53c3678681d903aa3c82786cf0d03b63f7a7bccf791dd93dc67b88ee2a6eb44d47c8c01f22893dfe7798f7f03ae3e427c1cf7703ae3e227bccf8b03ae3de27b8cf7103ae3e0a540c70f2705202e5408a7b15064dd4544423b81ba076ca29880b047524de49b80d6ad9700e403656c9868e1d4ab63c185032a066471356c59d0e3a0c2368e88ad8700bc0a956c18e2a1f8ab5fc27f05cd5af610e83b325ad5aee13c86a105395ae613f918ead6f1ed466656b5817e034c297552b89f254aa7b5c46b1ed55ace10f81d0ad63088c0bb54ad831e089c7b394acad5f10cc01a56ad810201fc78356ab81f21022917c201245e0592b54c0fb00ed5a9e32f86d70d015a9613c833d053501be087806f02e15a8e0bb8175017e4a5ab50c50108361172698c68b089a34c439c569f89ee13ac31b56698e2a59a2b4ec71f062d5a6e24f8fa8ad33043c0ba5697868a0a82b4ac22102ed565631095950bed552e955954b260d5a4e65b8393187d5a461a4876aad1f05241c6451f89ca147aa6cc8cb084e5362b46cc77070d5a2eaec8035026a0e22b44c5390b5a55242a844238f4217e42fe84232b09167e3d2879f0b3d51861e988ff28c15a1e8c78402ad0b1f5ca1b5683a6b21d0437d568191d224c2b3fc4a70bed59f619f83ecacf7015c7a347e791b224b431b875f0fcd59e610981d0912303b4448567784fa0a7ab3ac6a7227959ce138829aa4bf03ec030822524bd59c607b8658acdf13b42088444acdb0bac17382810df54a261079288acd703ec32195d0aa4b1bdca9256698cc21bf2a85c6032a15599e03180612ccd227645f889c9567199c559494d929a2442b31ca2b2cd226fc1cb9662acd3282c30b8a06accf092c0a181b0ac6f26fc1cb9636accb14e42bb565f9416597c488495988ca43c24a6c9590c2e2532542ca730c2e2a12b1bd6371416597cb31c9111449598630187e2acbf281c30b8a2aac6f1efcb1b8a24acb304b42ab5637872e26fab14c5390ffb1ff43e455bb8aea0042986c71f06be1df256ac65f00ce0194add4ab38e324c32554c56d15522acc2d48ad487bb08241ee560f8f7e5962277c61509dd582e389960a846f))))) (q (q (q (ReplayFast.packedGroup 6 0x555c63b83b68de71c4c3bd85e10a6e2f2a370c63f0fc51b06235845f1d6514de24f86f326fd0ff6a57862a87d33b2423890fe87c7190c3ea43998a7a35b2048c14f0121098e213971a812318448df40219ffa0084a2b809083c305048df409180424dbc89483e3073202443d480c5017626cc37083e90d8207841a48537134e2fa44ce899912ba1d5c4258263135a22142df82312a760ff457684af1ef114de1cc802107c626cc1f486c103c20d2429b46c790be0bfa29bca0112ca024c9b78091225250f43d487f510be0bfc9b78a1905a227ba1f4c1410f8d078637083e3136600849b780910116021c29b83e90eae07844b486010d8e263a3abc08b010e266430089bb0d8f17ec1ea944087d3022c043860114d217ec30a8a2f1231078636385370dc20f8c4d9802126de44a404887a9018e031404580870d7e212c3fa891d125a217c457883f287a18041f485fb0bfa18543d2880b012607843ab891927fe0f543938a3f11da1e020f0c08501123d0479f83f703c1202e51b9701154107861808f9303c114de4b883e3136600849b7912901221ea4370884b11b2031405d8263010a02244a185371522296c5678a3d01260b4479f83fb1e3914de01083e30d8e1b849b79129136602443d4884b11b2202c4a1808501121afc29b823114a628cc04982bd1e7d14de8948536928702444d38be9133a26b42df82311b222682405c02107c61b1c370936f225226cc04887a91096236435f880b134e26744ae89ad0b7e08c44b6863c901700841f186c70dc24dbc89489b301221ea43fa885f0d7e250c4b0880b0a6f14dc4b6c50f270d14de3d4884b11b2022c043863b27b21854b8f853692c300849b783e3136644a404887a90dc21fd442f943d12da25a44c2834b05f9250e5488acf147a25fc04995f2901708c45298a3318b51b8654e80208d8f008454e8091156a0e7453146c1a6de2fc44b483c312b90f8e010898b010e022c30285fb0c2a02247d487a125820214a2b8721136e53a428786c0804302140148019010e00841f18ffd284a056a360c087011617f43d0879d24e602443e280c9018e00b435f84550ea61acc40586c70d9a2b721f1c02107320f8c12681ed15050f8e010802900323ff40ad402181221ea4045808707c6089c7fe89c700421b044a189b30f8e25844bd85450bfe18544bb86e113a650f44ec8c9b13c91b8604580870a8a17fc30a94270fc226cc7fe80910f521afc4c086e10b7e269c4f18ab92e2246b4496850f16fe4ffa4c0c9b31ffa02443d48acf15562a444d687d913b51b8631c898111b21f5c4f1883915421b844dd497792ee25fc4e5898092c325841e78ad692c325841e8899092f702441138ffd138e1b0401089430f8e14dc4c489b312f650f44ef89d70fb2260430b89ea92f73ff44bd89a9154e278c4c086171571278e7fe87d7157126a63d489a9140125ee4bd89cb1302185c4c749cb8fae263a4d4c08b025a272c9d7855113521e4c4edd33d0dc1272e46388c5117e210448e88d903c236ec257863c931327645558abf152225fc4d68539025a4e7437049818f5251424a1c0c501763e1c4a146c1804210fe300931c8043271c1cc8091287a10fc4f1802104b20e4c531402195362b9438487d91ffa2ac411387a915a616fc0108ac70a720e4c531824b13120f3cad0402195362b9438487d90042022c01680190056021c2a295ed0bfe262430a83cf28a110fe4e3943d1ffa0084045802d003200ac04386bf286a272c21f94270a8a57b43f085ff0c2a1b0432f843d0cfd1b0604886c113b62ab456d8acb15c226043ec85bf0f621f9c1e78fde887f272c4e3943501221b04a1e8ffd044e1ea429b843f13b62ab456d8ac115962a4c3ec85390a2e18f49ec956d11b510fe4e589c7286a10fa4a1c2630f8f021404393d48a6f14dc2d685bf157d14de55385b3155510fe32f943d1ffa024406480c7018a022c04386bf0ea62a0c31587e10c0e17fc33f85370f3a1e9421386b320a610fca4789430f8e1ea442588cb178a2a9c5558ab90f6a185c2bb494394920f3c4a14a4992c20f044b449cb938e024436086cd287a0324063808b010e1afcad886010ea617f4211879d019200b453d84550d65271e4c58087011618142fd8085229e1c84a74498b8c0a3e1454147e98a2e18f2370c3cd012604b40f043e3810a021c0f9809107c650f44c5896113be3dcc57486e10dc627ac3ec87a90f621fa44e58f8713220f44168884b138e24b4ab7957c8fd31ea41e5912d0fd1262e1cb809092ef3ff44bb80870b5a16fc4bd95b112fd1fa63d887e907a60f54abe89c6927714e42d6855087c73ff4042808703e60324063943d156a278c572898915623dcc57486e3025a1d4c63a439f8e422b221ccca49010a021c1cc898b03e50e661cc8a4926de2a741cf898b018e03141f18a2f1e3d0e7e0488a491316297c1cf893a92e30244369897094bf2a744b68f7314674dbc519943d28ae297c168899c97e34dbc1e883c528ae2662578cf151efd2ba60458085010e3c945748fe303b63c42574c08b010a021c7928f7a95af0f344ae4ac98c1e10d4af74ab58d9e02424a1c0910d9e278a1ccc09112860e644e149b3a03626cc5f44a9da6de5162524c0c50176022c0148019010e3ff4524825f02aa18042fe87a50712031405d8a4904be) (ReplayFast.packedGroup 6 0x249650c8ef109ce0af477181730426086410b8ddf1dba3bd477480e70aea2492534c01f23cd298e06980bf01a21de41b4853322465ad250cca531bbe47d477082bd1431297e20d950294b70abc7714a53857a278a524c7710a6528fe13f82ee93df034c05f853281cb03a407289a19dbe01c46ef4893817e01da403c1891bbd1f1e0c28ede88931f1c22447f981a602fc55d9144857b034414d801d017e451415e47ef858e3b9a190c4f51df10af66ef80d1053609c44ab4199842a066476f42798596377a134c2c91bbd058e1828368804b09e4772808104e23b8476d82bd068615d477a822504d21a2401283211dde058c778810113410c8613c827b068608942f99504804b3b8476d85751dea09a40158025003a035c27e85031de23bbc0b191451bbd058e208805f007249443fc889302c61fba15ec2791dca09c4770856d006600ac012832d1df20af44068ef50aea3bb4357850908b90af61968ef906423b9c15e8806931f08840bc4971a81e255e15f8ee0910703f4935480b854e0ae477187cd9dce03e44c747c780e23b7c0c2820100be191c77884e7054e3b8c16082b91dee3b9c97180f9066e4514775801d081a117c14e86890d42111c77c889711360ccc8b396cd00120592323ca1901f6263c15c8ee680e301c477b80f7058211268f98ee082e7191c771407181ee255c776817311063be4774880b1dce4b8c19d92b729ce3bac77984610f8e3b8c0388edb0ae608343e6882b11361124a4584e313dd1f1e35087230f8d255e07b86471dc63e44500488382e63be407b888310163b9a441c34707fe48f23e6c573031a05aa323c0f712e10fde06a80d10fca3bd4315862d0c8e190c76f8ef307ee061c11c473b867a3b9404083371dce0d1477c805b063e03b42758761103648ec441882d0e721cec37187e51dde3bd42f98edd27a60e9c0e04735841a016c0059201241a213c007829880170024005895689ef3be406a80c109d613d427b84f11de23bb477a8eef0b063bcc39a960b0c3e14ca39ac5832b3a4d3c30f914d0f9a364c39a8d8b1ac636a42de8d98947b479c6ef42bd8d423bdc06180bf018202ec51e8ddf13d60af47734a3d8d420b0c77b48bb82023bc427284e709d213ac7778eed1dea3be420d85952669201e07c8ddf02023bc406082b31dc6201c51e829c900f03e46ef82b31dc603044038eed147e0a72403c0fd1dbe03e46ef81830402020402c81011de2036406180bf08d600442ba96cb0ada3bd43ff88071006222445d832b065a3ba477c881f0eb2495c3154a3f8066030c22b4a3d89ca139c2748eef1dda3bd42c996a0935f089437b89ae946f03ec4b8d1f312e128ce0248970916b22e445a88252c0d28be8f991451dc2007c5008a19854e3b8a500c6a71012115a4f7c6890d1e1d543b78ef693d7018407c80d693cb18cc6a5432b81020cac90049e385663b8a4efc32306523b9c92c8ee493b7107c89a49d9868a0cec77189d3855a3b9a4e3c419279d26ee4dd845f1dd64b8c77382b90cf63b824ddc0eb0822017c272808300c2271c77389b31376229445c92010406081410081ff1dd23bd476d8edd022e274c28f89d79de6069c91f49d3810e13943ac87611df220349e686df0929271e9718eeb082213944e384471126272e451840e938f03e434491f3228a3b8400e82a729ee3b8a4ddc4e5082247ec22389b78d120ae477091f3018250244ce49ad810611a477b845f1dd64b8c77389b313223b7c07584e700be081444489ac93670c7c1908323064e3b9477196bb1df126b64c88edf0c66081422f8eeb25c63b9c02580eb108601d44d4c17b134f0fec11c49a185763b9a4c4c4f313123bd2405c80b133b0ab4771480b82e63be41a286a1281206be15c8ee082e705cc0388edb133a3b9ca80817b055a3b8c0d78ef309ea03dc9708eeb08c2522c44b91fb22ce22e4030816902d64f4c0fe820d041e021c7748ef50686497c06b8ef10a06202c448499d82e613d49718eeb29ce3bcca4588971132459c429950102f6267477183310d220a640078168933b03dc4c74999911a068e4bb8ee282e715b4a738ef30ae63b6c10a80f703464a5c0b9499188d6119c22f8ddf1de64554775498f98f645124c5c4bd2a55262627684e71dde3bc4045925e930b1ce425586df095126062f98edc92ff0b146ef497b85763b824bbd26d12e30a9c77046978d3a1a5a4b4c7232965173e38e946a8b9b1734757846b21dd173622f84651d8d17062e085cd2852173c2e48b50812b075c01f86330129259665f83d5195925862c4857f0f4d164e2c7859304f91b863708b28929f253c72781891f61253e0cd894e92bb570469049438c0e57a248cc61309ad23b60ca81891f5922164058f9f09623bc2405c4b3095a3bba28fc4e70c6a119c2904107820e1fda249c4ad0a3e1b8c45b88a30925056e02a815a8a3f12b428f47c78546503c18d47818f02413c1658e528f030afc1608e7a8de70eec10e83b48dc32c4c58a43e387c61f3a1fec11d03a10f8e1fe83e30f7e1e7427e862b272e087cb4d43fd8faa1c4c1fe92bc8a6f0f241e58b7287fb1c4c3bd87410a6e087c1fe87130dc114de38986e10a6e1c4c37987e28eaf3d9ca56928e8de7156ca5785e68a6f1c4c3bd87410f06178c2f085db0c5614dc379860529f2545c3309285060a)) (q (ReplayFast.packedGroup 6 0x16c05881050172459c9448ef50a160c8a08fd63f1e421acc3d08120800b00142838ef5022e3b6c271820f09f63bc44d081050162140477780830fee05ec061801b23ce201a002c01b000a3bc408f91391bbd047e08f8ee70062115c1578ee30d4e0b2477b411f800a3bc4018845708aa008c014805d023e040447d875f112a13da002c03108ae1a2422a81171db602c44d085491dea160c779882f1bbe186c0b4818b09023b9c4149167104e214c4028ee300da001414c482f80e2068c0c38ede8c3700c422a85491dea160c08b816922ce062c402882f14b515264d0803108ae1a2422a85490ada045c76d80b1020a083c274920d00fe002c76e8ee3023a186a417c0e511f20b2477596751ded209e017805d023e0cdc4174169822e3b6c082856d0b06062c0b4411f822e3b6c0828031023e0cdc19c83351dc63ba4772845508ae15b4344947d0d33209c7f3411f822e3b6c05881050062008c014805d01ae23ec4f580d901fa3bc46ef8edf030608040b287f722ce01fc00088051dba01b408e811f09061a6477b482f89e23be4357829c85a720cc440885704da0b4c1a59280822f20bc08b89d91df1045e41789ad1dce0cd419b8ee51dc6045c42689770d123f9a4bbc117109a20bc4d68ee7066e3b8c19a8ee512ee248c7764977905e035493d4117822e3b7441789ad1dce0ce477483351dca0e9c4bb8105135f20b40e049ad92fe20bc060801b228925de41780d5022e3b74011802903fe082476f8ee900e24fc41a18ddf14b63b9a224c9eb0891235676f8071089122de25486050bf1224e773888d855e377a432c0230052017406c89a101ae13fc778482f881e1fc677186f5854e0ab41598ee11dce1aae9368dde8c371aac35887a6881f00bc14d40b1863e00bc14d80b086470174944816502da3bd42b685730c563bcc32287c684d33bc408080fb04d23b9a05ac02f053902ce23589ad1bbd02c618f8023005200bc02e8ee306620c8c1948ef91dce3b9405880b305d221943a940b39dc60ca4772832f1dd202cc1d980310052008c00d930301620cc477c802f0dea02d477a840f0a9255542cb8120881f15344d740b59dc60ca477283311df21bdc77786df065e3ba405983b31dba0e941918ee7005202c401193f11dbe223477880b7016a041401886332a4620d445388d5092a186c208856d266a3bb2059cee306463b9c02e8029063e02c41978ee90046035c1948ee5005e463c1ae932e81633b8c1978ee9063e01741f683311df2141477785091dda10442858ef50046223477883291dca0c8c773832f1dd202dc05980b1020a00c400d8029074a4c0c1d98edd2a4620bc41a88a7092a103c36f8eeb29a23b8413587f100724b8c6ef488d86623be402e84ff13bd22163718ee489e313ac27a84f11de23bb4777808b11f51a6e4d088f91dd61064036846b090612047768ef71de61a6c353896108b12126275833324011fe65198ee28ebf0cec909419781c6065c036458f9342017c03892e31dbe3bac102845f23fd0af60388edf13763bbc281808b00ba26dc77380f9111a1dbc77186911df10ac644681991dc50aae92d8444834701c40d1801f0826106c15e8ef70a3a03ec89b82ab056206ca28ec01f00e63b9c0388edf01d2106c77784131dd63bc444284e50b1e3bcc31a84730a3a272c45b458fa78e1a9c4ce42bd8346007c8a487ee856316549ba42ab8c8659ac89d871d0473181426f41a38a0e01c476f95fd08aa15b42c185951de63b6c0d18ee30d5e1a9c77c8ef7004208e415582b11de10aae27582aa8473017418f832704710ac607d83e723e6553a155c20100b6268431a875f08fe22d429041a38a0e11542ca8edb0b1e15b4afe868900ba28dc77881a31342066477b869f0d323be41988dfd0e6a3b747748a330762473c8a2423993d63b9a0d1ca371de213ac77c95031dee066615582b11dc249b4773417390a63f9a02eca191de201742728eef09d23bd40d18eed02e65bc4779417394323bc402e84e91dea089477482231db6086476f821f27a6268431a818707ea48ba02eca191de226840b98edf14a6377c02e8ee904423b6c0c282251dea18cc10e93d3057a3b8c91783fb12ee3b9a02eca191de226844498a531bbe29ec0b98edf03463bb415e8ee300ba07f406980bf065e02e442487f91db6088c77a863307ea08e40bd81990b1629a422a419983323bca3fcc2bd1dc6286477889a1065e068c77687350ada1fe253dca191de226840d18eed057a3b8c069808300fe02c47778edd0836086c10e8edb1dd21cd42b6845482e70af477181730891268607380eb1341224e3448a531126377a492c273060a0ba2449c0711dbe068c77682bd1dc6034c05f845708b64e3c00f841d0ada3bbc8f3808302f605bc76d8e2f1dd2087411285fe83470af477181a308930acc6ef41a383463b6c22481a71125112650c8ef103463b6c10a8edf04463bd43198ef30cae1124233856f167605bc6a544499de6068c0cc8eda8347286477884e7057a3b8c0fe89251dbe03ac0d185751dea089410f8ee91dba4f4c197807f0fee05ec0c188931bbd068e50c8ef1124a3b7c07584e708923ba410e8edd034606146fe41a3857a3b8c1918ee714323bc44928edf09ce03ac0088ddf057a068a224ca191de2249476f84e701d600446ef80bf0891) (ReplayFast.packedGroup 6 0x3bac4db812082d30184002804b1e8e09c40d7412189ce117c9414117a4da202c77040b9817201c476f89bb1dde1f3442380711dbe069c76d820109ce017c4d0832713524804319807f13023bd205cc0711dbe26ec77784e7221201dc5238075016a3b9c06080c31dd6007400f889923f60c9c3b0845f053a234c45c88910d12261205ac4e700ee291c03a80c11dd6007422f840d053a1a2422340b392e2141c77380b308ba164c14f40b3a78e3bcc24089a10066102c209841b1dd63bbc27282a328263b9477c8761092502c677c82cb057e3bdc77086a1281d02be96d8ef4805700e40cb8edf057603f477340298cc21a12009c52f0c1614ca005cddf002600a402e800b06764982014c00500560064016808b00423bbc77b84ed1dda1a7c521401380ca278a005c97f1dcd00160028eed01663b7400584f309da047c77a400b81663b7408b8edb01620414011802900ba002c77a8013015e048477c80b50a16035c05c8ef127ba49bc07d8edf1dce377c0c194ec8173048477c82691dc6002c77a8023005202e476f80712aee224a05cc0af02423be405a800b1dea02e400980051dda045c76d80b1020a006c100801103822052090c00b1dea02bc05c801301663b740028eed022e3b6c05881050036008c014805d02423b9c9378ef102d23b7c10080111bbe27ac07c850323ce3bbc0bd8083102905a6057800b1dea008c0598edd02423b9c9378ef10026045c76d82691dc602e405880051dda1a4439a8ee9005201c49f683ff01fa26446ef85032c2e0db4a0082a91dde1d6444c8ee111a60c144428738824309a44ce40af802609a477180051dda045c76d80b1015e048477c86910e6a3ba419c89d2815f004c1348ee3000a3bb408b8edb020a02bc0728ee706760cd40b68ef91dca20a434881728243004c08b8edb016204141a383411dd23b94106925c802709a4771800b1dea0014776801301ca02e4773833b066a3be477286911fce1aec0de4013822e3b6c1348ee30026080446a4013800a3bb408b8edb0ae63bcc2b6800b1dea02c4082812100263be405a818b0f8e1fda009c12104d23b8c0058ef501663b740028eed022e3b6c02d80b1020a008c348816924021fdc8fd884f02f60ab414c8ee7002609ac93784471dc23bc423591791bbd04860058ef501663b7409082d31dce03041348ee3022e3b6c058810500361fdc0bd82af14790b4e1348ee3000a3bb408b8edb00b602c419d83351df23b94348808123ae3f9a134c00b1dea045c76d805b0162103c19e8343066e0d147728ee91dce3be4040820d01ca206c45381bc838305ec03a8dde837b02cc76e80051dda17cc4938eee8317142ca02416980163bd40598edd0243020c08fc5f31ddd02e6011802900ba03644d080d709fa3bc2005c02f00163b8cb67800b1dc600bc09080e51dce0cdc08f80b882433ba40028eed020a045c76d92891056226c412800b1dc6083c2ba805b016200bc906832b001a3b94226833d023f1a2414e400b855a3b9c0028eed023e3be43488121022e3b6c10785750162041405c800b241904860028eed022e3b6c08283351dca1a64944411f855a3b9c08b8edb041e001477685750162041419d8865241a02d60598edd005e02040418ee51dde1bdc0e782ee8167047c77480b31dce062c05a8ee3000a3bb40b4811f1dd202cc773818b00ba039408b8edb040e01fc02d80b1020a48ec41683ed074a070208fc0b302423b9a059c11f1df202d4771802900ba0cec4328449023e3be408b8edb040e01fc0028eed00b602c427185050a1613fc40d8eef1dea3bc444d84110aea02cc222416993122232090c18b01ca047c77c80b51dc6045c76d820700fe0014776805b016200bc0de923b024205a44518ee5074a0bbc36f86f71dde104424a41bd800a3bb4011802900ba138c27380d71de203ec446418b823e3be405a8ee3022e3b6c1038105068e0d047748ee5074e0b4c0e0411f816a3b8c4e9811f000a3bb405a8ee3022e3b6c1038105066a0ce47728ee9074e248c4d7884c823f001477680b51dc61a4405c80051dda13d408b8edb040e02c403f805b1036226c40c8853016a3b8c34881050fee0a64156801304d63b9c2238ee100d61aaa05cc0051dda045c76d8105004600a402e80d91342035c77884fd09f23bd448f8eee816b00bc05c80b501ca53dc77340b58172047c05a833d06860cdc7728ee902423b9a05ac0b90169047e0028eed005e13d4a098ef8817300bcb67802f0172039408f40b9805e02e408fd2231dcd02e608b8edb0d123ba405c8ef70d423be402d80051dda13d410380b100fe2064440888910860414906856d023e15cc77985751dea234c01781211dca05a41d282e72a620bc438c86df2dc21cf40028eed09ea045c76d820700fe016c058805d07aa0d543b0862b0c863bc20b4c0051dda045c76d807f040e0414058920d0ae63bcc2ba8ef50fee05ec02d8819110248ec41692f107b606f476f83ef03a649da090c0051dda045c76d807f040e0414058920d0ae63bcc2ba8ef50fee05ec02d8819110248ec41692ad074e4a040e992f107de49dc76f411f840e0cf419b873b1dca3b9c77883f707b902e60dd80051dda045c011802900ba1afc08f83450172138c273826901ad02e608b800503761afc08f834510ca3b6c103807f1dda))) (q (q (ReplayFast.packedGroup 6 0x74017815484bb030412e445d81ee51c2225c1f7009a07d20fcc053009e07e2224c1152b0d111696f829102cd103e07883f7809a029a1eec41f08b1066614887e103324dec1c543bd8a9a152c89843558d7a1ae439386bf223d0cf66548cba866f0ad43c0432b8f020acc1538e6486470724a5393f703ed0c8638b92b085a700cc17382ed068253fa161c5bf1b290af638f85ce85774b7c34142b78e320b8418d42b18a2e1d92155c71d224109ee0a5827a85531c7c1af8782854b1d0c94f429dabb20e2a14cc6830f460e2a147c43729e109f63c8878d266109ee147936284f3182432c426b8e1a309a134c031003e054a0ffc1ff1eda064471241ff8302062470641c1a2e218aa0dfc4410d2906f62e684771d7106be38f87250a5d069eb63894e834714f4b724199886610ec2b095cc83270de409c936483170f443888b8a830f0f443888bb483071ca4361876482e71e5c32d8435269a53c41428ca082cf1c8c34241658e4e59a2072c2d1217902de112862a81671c6417087008163127c96040af851e05441c54097814a030407a918b05d101ce07a80a480e31c3c394865d0dcd01b67b7818d0336064a02ec34727dd00e6079804f015244bc902400789d2038425781bf106a20c4453880f0922001c04b402b89864e0400f95a6804b1d343aa85050e01002e07195ba800b1324a06400380e2377c4f1800300e2377c0028ee9064a0ccc0588ee6800b000c05b80048007002c77380711bbe0abc771800b1dce000c0388ddf004a25ea005c00300e601c46ef81011de2278c0058eed00e2377c27484eb1dea3be435780b2801701c427384f509e63bc477c800b1de900961388073018201c46ef829d004a3b9c1648ef729121a841908eec804b01cc060805d020213c47788ef909ce1abc776400380061bd47718005800a3b6c03980d9018201c46ef829b0542473477082bb05863b9c77b810101fa1a9c7788edf1dda00940084003800a3b6c03980d9018601c46ef80591dd208340728ee7020203f47788edf030600ac77182b705523bdc0018ee0805703947738ee900e2377c8e58ee1007201cc4b880051db603f476f818302023bc410680d900b20b0c91196a51dee09ec77286a50656200c34d40038056222490087f70ffe213c001800f11f201b414c8eeb08d61a2489e8eec805701cc0808ef1000a3b6c06c80711bbe00240b2867b22ce3bac40288f8800b01cc0388ddf02ce03f476f819502ce06bc0388ddf000a3b8c4b887c1030d001602e800502e201cc0b380fd035e01c40b9802b23ca01cc0b380fd1dbe040477881af0ada03640388ddf000a11ac27394012cde112c77c8eef0d121a3c77b947f1dca0ca44088205015d061e01591e500e6059c0808ef1035e15b406080711bbe25c434494850b223bb445d93da82e706e42c58eec8057059c0d780711bbe1bd477189710f8200ac779858102db09f4911402b80e601c46ef81670dea3b8c3ff81011de2120401591cb1dc1059e0728ee680e701cc072c07112fd01ce0388ddf1dce01cc77b80e50dea3b8c353897081cb03943f840138a5e004c8a840e581ca01740328337126d058e19a836c823f0cd40b14117866a5292072c0e50fe2045c3f096a523960c6a08bc07301aa3bdc1b480711bbe1bd477189570daa503a072c07301aa3bdc0388ddf01ca4adc1b487790eea0afc1598ee11dc62f84a0740e580e2377c3f1830f12ad02e63ba87e2816b1dbcad6407384f201c60388073018605b477380b500e601c477b819910123b8a05ad26d25c2553a039c0711dee1fbc0388ef70042017407c82b080e3047c77889a100e23b7c0398edb0402016c08b8ee7136602e477c80b51dda1a7ca81938f003e147477780751dea4fe43198843135102d60388edf00e63b6c0c2811f1de201c476f89bb1dde01cc76d80e50aea3bd405a807f130102d60388edf00e63b6c08f8ef11342045c77389b309ce080402d920123f6059c05a92111dc60a947704167822e3b9c4d980731db6016c0388edf0402047c77889a109ce222442180e50aea3bd42b680b91df226ec777850500ba26a4316862a81cb01c476f80731db6047c77889a1022e3b9c4d984e723de045c77389b300e63b6c08f8ef109ce01c476f82011342496c05c8ef913763bbc2828081001200347728167055611341a086f7104a117c3448751108e3bac15e8a471dea18cc4d440b9822e3b9c4d9811f1de226840388edf00e63b6c100805b09d61d840728eed01723bcc0c3851f0ae622d205cceed023e3bc405c899c81cb047c77884eb022e3b9c4d989a100e23b7c0398edb0402016c0c281a31dea18cc0728843111202041568ee52d4a3b8a039c0731de2047e8fa86471dc1039607289a680e706bc0388edf00e608140ff8ef51dba165477689bb023d01ce02e816d1dce03e41de817300e63bd4281899882e701c476f8eef1376062c776407382da3b9c1de805d037a3be40b98073083628043fc417389d218540b68ee725c63bac07c81731342143c0d7856d00e23bb422f840d088a225c8fd88d111721874290872d0e6201dc2c781a70cae29da0dec505067627aa0d7c00500ba05e20c5c16d1dce03e4517417380e23b7c00286330c6a275c77a416d933a0ae47708169a3e60304b3940b980e23b7c4dd8eef017247ec08b8ee702d2) (ReplayFast.packedGroup 6 0x29cc2d68a6c819f0e7451280cd06ca033c05e806500c228ac36d8ad506da2874508875515952b4e2ee90a32cc52b3e01180172aa60552565c72d1d9e524c841436593e60194030838f06563a6c4df829106c92afe74794cd1d2d2aee1568e5691db018c03088ed1c421d960c28e488e531c1c3948764955b0c843d09340955716b4a55495994663f0204ec24f01390b963d2854b05ca0eea47dc5a30df915a655f91a506f21e945558149071a23ec2b480572c1a00d247dc8fb157646943d187e10ab619fa360c6c11d96256488048fb829246943d2837915560e3447d967b155923ee0a4838d234a1e9455f83790f4623ec33d8425226123ee55d814911f6180c4214ac982924d82451d26d114606c2563d07305663a22560c34708051ae63d1879f0f4a1ae45d98f20957f469ca2c4abb82920e348d38c61157602ec2c391f303692aee0a4838d234a1e942b3805706f22aacb574ab987860f145b94ab58df61c041a096be95630cfc49b4aad8c0615a2360d4fb0d823af2555c37723492a9e8b0934691170f3c4454aa18c2215aa502c70d14092a6e094893a952719941388680801713bc762910b21f240d40058fce95232a440ec81d71f1d2a4600181d51e4d29ee37d964494b7176c8ab49918126000a4a1d26d13221022445d659025a250a206c62b2b710486259804108be1034445812094a73d6c87a84b121cd292603e80831e21208e03f91f68dcb1cac372442b8856208a46ec7b511b928f6040807d01063d1251bc40d13d5224603f8890946728cc2ba857121b528ce86e857321c928be6808a19873a32ea500c39d197127ae02f84f523f926561a2829a8a9b1e9c2a5c54d0a9600d2097cb91073a2e8a06fc0df007a04ba276c99509da3bf42598fcc93c713547d249dfab9e3b524ecc1890302381a4ebcf690322387a4e9c2e1249d0ff63008654876308741d883fc9397333c682844119f1271e201840904aa01724c0c98122b1083e102820f1f6518c631890390c5e3242318c631192126ee09981f2936f0f445fd49b3807a037c17a812e935f088410a8405246904be08481d9025d04563d38389022a271a4d6c1010a6526a62b695511aaa16d45a149a7810201f47a149a181c6036c791489d85c259a22b7d55116b6353c2e58d9e89bb15bc2b88fbe89af1374a7a84d6890f16ac8c0889d090d2676386891a85070b7c14141a38ba6068a4ccc5170ed5264607b91f2931319843d344cf899e0c724c2c72b0e0e3e6a4c0d5fd297925fe3a592f292f730e45c7812d194d25c65c789711721056e8bf815a92ef14f49d0497187aa2e924abcfdf11b21eac21485130b7a13dc31e81db28c5254e30f8b82929f58dc70b4943a02a0e0a034c4290a26122c6c8954d00d2254a49bc79f0f4a28fa495cc450b9230f2493c119131d248ea8496790cad247eb5985fc91f717548b0845511f3141c44c48dd8f62340a0a3d5211a4104de09b81470069123e387848e8f1f03fc3c748118b222042467c5ab119d23563dc8c1a8d8311a4360449b89365c6217ec70b05f9234e10c92c691a31804aca484f8e265a0a017c02f109d1bd608086f488bb018422e48bb8e4a468a45cc1ad125522d63079446892f180424b419f86be5a72037c19f00dd228e19c92d091371414a9248998c064c8a207c1eb081d225e38a92bc912701f4b5644cf81ea133a448c4f32bf122362a292e8910b1c4caee48818e3e58b2432c70725f521563d4953890a71ef4aa340e981d24bc2427c01b2bd521361e793168b771c4cb1545af8b7616ba421c413083a15a241ac6fb0e021424573427780a609da419c15302ae01549c94039861a00e240cc60b0cb1173602d820d103111861a086f7260106f60de85cd08de119c2308eac837b06f4419847b08e63ada419d0e709023aa20dec1bd21d120c63cd87a307b920be1a182a0905b5374161469b8d360eb2415c71f283920a62958dd6904f185ca5448158f7e4612408c6210119203e21394b890174e1c5e680d32771202639685c6900f228446e48058c0a4a720e0c21903810ac638682b09007442420447ff8f564cc23fcc60d27664d0a3f8c60d232d1fbe28587528f9b1c8489047c78c1a5c0a3c8c7dd2d2210223c7c4ff00b91a5634a93a08f070f4449047818c122e1a3afc60b17191cf62138d70837b06f487e473b8e1e323a39cd09f0a5e194239ac70727c5137e3028721093610c426f46f589fe2922373d51d24864ab235dc62912851ace1e88093224a0c0a264c4c905720ab482046af8e225c42355c7010df60d043aa45c791fa1d922ddc5bb0b6e2d3a2ddc6ab0b76171c69f46ab966e16b459c46a5adfa1e0a1bdc78f06f635045a885b91b111a6e04088548d33193c8e246958ca231fc329468f8cbe35b2132c0fd04c9191e2d0810f2589056602a855f22fe056231ac6db0c3b1c6c340461b870e1e7c98945cfa0d60e1a2cac5dd0fa9164e3b38c2b0c71164638b912e80531c54014458f87aa1faa19bc66f25290cae19b832a8b0307241f6401189ce00422a4c76d0fc5025e33080b10e4200a4a338273009e0c2404b45218d425a5a28fc51f16e20efc5b7451f87920f0c5d3451d80ce579227bc7ab26f113c675684af1d5513b64ca8fc68993415415f8e8c807f2c5c1cd8cb4806f00dc01f80411cb1124e20f84548923)) (q (ReplayFast.packedGroup 6 0x206260dc22501ad30160af921c93d71c4435947e7827a00d23b1c41113d51d6e30b87a90fce212c3b1875b276d2fee1ce8cb497e314e41e887fe97c30f447ef4bd78a8e19a2508c11102a902f60e48375142202f41128bd49797085c8e7825e8d2b14f4304869492ef17444bb4695a83e174434a48198a4e20623afc60d04a6480c9a193152772089410e951f0ebe07dc2259380976b129c37d4bb38146184c0fb47f99a520f145de47c784a6500c3fc87c68e971d243a580d6965f32d46528cd884ff09fc1764b0f961e31441ca8b2e961f0e3c1cd8b0e97630e8458b4ba78a7a19a2419d6d510652e36060914a87270e4c66b44ed842a05da256c4ed0312008e01194cb095a12cc6f84b8b872a30f25c3ced103123f525c2d3810cb10e4e1c98cb496ff575492a4b73829e579a5b8d155238e4bba5b7c0c501a2034c10e8217066e2d4426996dc8a9b12441c540ab81e602aa00bc0170a99152e00b854a938f005c4e34569802e15a213bc01704ed045600b8114826f005c09b4835802e20d23c7c0170f1d1fe600b87f88d4b005c3524199802e066215dc01705750a7600b829c877b005c1de4445802e1112224c01708912d4600b931e8cd3005c33442a5802e0a925a7c01723e12c4e00b967a80bb005c02e4ae7802e4b7a572c0172aa92b8600b965c95bb005caa54adb802e5a2a11ec0170479223600b888c95ab005caed4ad3802e3d1a567c0172bc12b2e00b92aa9553005caec4a85802e2e12539c017260528ae00b8bd6912b005c44a4a25802e4fb2505c01727ad203600b880c940f005c95449f9802e49ba4f2c01724c126a600b9190929f005c8af494d802e44c2488c0172265035e00b80d6806b005c01a4903802e446a1c9c393187916b629c85ad120514de29b8bb107a230123c8d2d70bf50cde00b80d32d6a4c7a0e7c7fb0f21026e00b969b039e4d0424f871307660cdc37f880d0a52026ca74490985c235cc059436bac3a03cc1b546cd8d9a0eccb4d48c58a1649d2366c717093e02c437f8667103d19be9a096e30f4219ba349c7d719b10b9630382e489e31c54b3042e5802e0724278933f02960b92337c605093e02c4b5e85fa8adf005c2a5967f006913c69b1837503925b8c0fc934b2a19136e3d38365802e19ba13dc6010ca5099e2ba89e4817b09ec05e4165935215ba0b1c2cd02c9054eb089472819f30ac15840cd8c0a3e32065c8a7092902f600b8bdd267e0b742a540678e42099a032c0fd02c5009eaba86cd27c22812011c4f11bd9005e00b80cb019e0194011802715520e342e7916515961774952836527724d0a031c6770fc5009e03289110c2a008c0678027070e2b840318b130811018e032802700460e1c488861515c2173c1c680cb017a06ac26d85e713e6097a013c06515ba598a011c0650046009ca268a0680c314640ff4027804629cc03280271906428c503402795520a4403289f9122218540678a73019a032c05e806700c238a433c86db0cf61f8c1b481bd0812097c48481ed15ca179a011c15300ca28ac05e8a730196018c4a680610046069c036814f04be1f543e8879d0d25008e4a68153145615b45398065019602f42ee8a0b1222253c01191b1029e097c4628a84804728ac03285dd122218540a980230c2227cc3f180272bc5008e03289110c2a032c01181d12a152536515856d14e6019451285dd129928962b68a7300ca28944a6c94d1415289603287d50fa21e743498a2a82a728ac2b68a73019e019401180172cc62b4c3e88a250f3a094c0a9951094572b3c2b68a2a959f019456d8aa9159e01943e787d1019e033405e82910cf20da43f1864b08112b3e5548a73019e008c00b879f07120554306825315cd2aa6539949e954311948454a7380ca2b2c8da8a2bacbe0192349c67b2741197632e8692944b01943e8879f14e6527c1c48ae70fc218245674a0383123ed24fec76b27c21f22476ce2b032a3eca462c06300c2069ca4e855f11da019c0309499118a117c23b971c8ffb06240c28e508f1b1e343c987fc937f0a443919432929f444c9579632927f450c20448c580ce018c03094e11f8a2b547e5453584be10221b2c0cf0046005c901944902a901960328a2480d30acc74a4065927e019403485d914e501a6503894f00ca033c12c806100c606c409183650f6a27e450186d32c5101964a7893f00d215b455485e50f6a282c032806118c2048c50193af118a24543e482cb056a39da034ca07127e253c5158a0b14060e5c4df89f90da63214031946d121a244c48a88bf1142237c03489fd0a6a18549ef8ae1070e0e24302915315cd14d6a36890b223a1ec40678535244a46ea4a7cb4f154224fc50385d5129e4dca5a7cb4f15432a8449f4b4f927e282c2d987b50ada033c065806300c2008cb319667234e05240e881b1044e27e436985350c2a542a573c0cf019a02f457387e29627033c065966322ca2bb69dc840495d3398c73c4ae788120c3c98e836895cb0e24570c06700c6535249fca25074224fa56ed1b5293d2b6e36d931d0f9e533c56bc79b29712b5623b8e228607024c1814acb8bc629ca551c2c520f52a862ef8a73819e018c0308259036d29b6301936a9467053c5504a1d94663f0a4a7c149129d28461ba944e93e7053caf396d2819f033c4f9436586ca170c2db8aa286cb) (q (ReplayFast.packedGroup 6 0xa44a2b87230bb209340c981411dd62b541c392ef0dba1e9405094b3116a187cac14caf8c02187c8b28cae872717241c94ef98fb2365277bc7232cc13bd6391941c9de7205c971831c885f0e7cb89842e83330664a2b8291015e4d94b06843b15512b763ec8adc83f705040fd8ef183ea4f24b874a2b905a25345154eef8e4252ccb6b4c9d8c1a09340a185df19393bb60a093609dd71804a64428f851e0e22774c3a1073a2c52773d165260e0a148c94ee595520e1a771c4531dc317b496249f3851a0e1a048c9f3012210cc5674edf8636563c18e4edd80ee471c8f08c9e942338a41ba916523623e0414a8a109db710cc5544ecfa39a5a9498343618e3e03041b08937926e0c5a754c06b2af139961e583c716f91ca628c872895ab515c39186810f462b526b9c70919c9325e385870917d12b5664b8ad49a630f2c1df8b8e97ff0f2c1e48b6c95bb1c2cb88433781a20cda332d34d073e1994a7240afa8ba11140b387a3015d2ac62ef87c69303197c4c042e5a88a0b920a3c7b5028d00460718010945720b45154a498c0e4d7a24dc6050935234e07f88d2805f00c4017482d8cc635ca3c2c07f14910ebe1d78ab08b7f16fc41643238c0e0c8a13ec78504f925a66b8896889eb13d469846e7a6de2b72105c10b0dcd060e3838182800f082c0034bab8e32534a0ccd45703311116a2b84448cbb1eec32e4acf959e30225bac055254926de5ba83c5136d2dd65d583c316e92ebeb4c964f02e92de65bc83d107862eba5bccbff078a2de21ccc65f07312dce0a78b730cd539265c883d117c930ae65183c51721159645f856497071f043d18e49155105765c184a901a605746154e63a6de0dd48d8813d174d392622986bc916b1474334428f8f4a22d41bb8437051e2aa2717c0792e19326e129860d2b6e58f22fdcc9b0bf51fbeb2187ef237938a6146854c838702fc0e14e21872e312a70bc149283d381e11293b886df013c186c30d06dd150e0ba96990a8654426fec2592856377ea898221036d36ee1ce8cc29b2709640dc4c7f845a18f22fec1b9021e06da2fdc4ff0ea507360e685fd0bf61e941db45fd839a17f20cfc71f18fe067a5eac3b717a925964b28d148d1b3dc4b68868d1fb1348e0958b28975b2eb45bb83c517f92eb61e883c3175932be2a2939f0bee4b9cace859c991f0ec410e8c7782ba0e225f1cbe307860f045e94be397c60f3461c4c19935e101411285a498130e1c1c6814b1551300e6918c031811305611282210b39302e60583c9077e2f8a605cca307862f925e2c39d198d2ef6a3c8b1897730dd48b29301076915361bb854c949b090c0db46c98fae1f6468d40218d9200843698cd092f7334c3858be68d2b187c34a429798fe0c5a010c29700421afca5f42978f8a0a5c3698392852f1b4c0108c77052d25b660a83d1177100863698021052d1d1e5c193728d671acc605870918251ace38587111a71008635f87a90da64e4401087471ae2109ca9f82850d26334c5f38b9319921c2c3599465069225b23c9c693177a5c4460c47478cbe10d23a2c43306ee10da367ca4d29823aa423a8eb68b5b2aa421b838880431b3c01086d319a9153eb2183ec89ef13dc6b0870b182913de383870f18250dce2ec87c6852f1b3c66a42758f26153a010c0210da62fea010c6d318ee332c369953f1ae2008438d865f0d7e0a5c13a897b051a13dc29387450e8e4c049838a8517610a5e35f871b2a7e0a5c14684f70da635c49c883731a961e7c6698be70e1616b2293c77b2a0e1ada1b9d53f051a35c402b865f00421f046c98016852f1b4ca9f865f0d7e470c64782970b4e16fc2938cce852f1afc32f871b2a7e470c6478d7100ae0a5c1388bc50e4e0a14213939106e52f163bd8523191925ee38d888b8fc6470c3028c8e8f07180448f44f7a3965bec14d42758f82015c32f802104ea0a346c9841915c909d601086bf201a09d42a2866886e7523c1b987a909ed0dce6578c4906e62e7a27bc7830e1613da3c1c88b17c513de27b878311172f4c5b6837386e6222a3c1c3c305a22f143ca943889ef30e45f1897b079a13da2d6c6930f52332c5f38ccd172616b43c14a8587c22b2c12a8a849b27008435f8d8b8d72114c5544d898806101412189a89ae710c4b8d4d6d82260552027c04f00a607ea6a5c65f292a104c9a94435886a5c6a2a0c6630a82460a60ec70f0e1a307269fc3cd07820f3c5fe808d16ed04de48181369a530094b344a07880a194c5038658995b1c8cb2b46658cc6199421b4ca981a2328605f83689937030406a85308d0f4f349b842fd85fa217c4614137826e592a267c4cf0d0d3246300938c85470a8ca0986fc991f1c6ca5c92990d0131fe443831898f752e42ad87e298f304d44a64c77a62a008435f8c75a61a0aa43c795329303198c4c045298a52148c06b4c6188521c445e24c5b879e04b43ff4bf986a2135a38ec3f50c71147e28f871d078a0f445fc4c518ef61f842fb4c2baa16140c5c141c3847e181c0e194688d77151435d4c27acda1bfa610c1b3036e011c89c42798bbe096413c4b838a7e180c3f3c91f022217f21a8c0bf06a115ae9b6892c8acb109ca55443782a21f9a217c60f086e15942b1842f026d10de3078541120604dc21b856a8e3b0f2c28f46a5adb21592293c0210d7e1c742938b830d4a) (ReplayFast.packedGroup 6 0x4114235904894e30afc1599051207a1b8c823418d8dae0632493ca7114f229d49d38a88896739bc22f8e7083b30e2449381b083373a743718e7e831b0a1433d82910cf2076450884b3069248146fc840501fa4adc1b480d101aa0c7c56a825f08b620045d79143228206f4736818d03362d0459e8b0500e22caa6fcc3ff0ecd12ce508840908064d145e5419b833606247eb418d9da638b40c684b29123179c400c64b0fc5076614a828d052219ec0bd8eed1d6a4814a0781a50416556c20280fd023e4adc1b49307018e035418f8ad51cda18ac56d8e4908b600c40bc81d9035612cc15990ab215e4264853862f139512ce6fc8e2d1c7e3b3475f8ed701c222420ecc40b03b20acc79e908f214e036c259880083b33a9c70a8df91d1638b473e8e3f03b248c2105c3ff1bbe0a3414a829106720da405d8adb006202fc1ff820a834b3bb414a828d052219ec0d2840506720da405d80bf01862b6c7558031041705e40d883851c2d0696a0792051dda05ec148867b07de0dfc07e83ff0486047c95b8369260e035418f8ad51c92116c3158eab034a06ac1058aa1856621c6438847708d64222438caa12125082e10896df11263b0c10580e1074621b443888891e4213ac75f420ba172389471d8ea11c1a07641054ec39bda37cc22f8dee9d6b0a3420196011d6a3b0c3a68e6d058a0acc8414ec38e9a39b4aaf8e9c9d6b102414684032c0219e414882950fc645ec1218eed0ce219ec75a8c97070a06ac755874d01aa54142f882c5056641bca119078992f100c77691b107123f743d28aa9192e36cc22d82c50566432423b90749d6b19e42018291052a102412a80a50fc645ec146960104863bb4338867b13660e140d5874d1d560354a8285f126563a042958ec108e63a1c76986e31d853aae724845b037926ce204824308063bb40bd837f23620e247ee8c8f0f4a2aa44938c9707da369c6d9831f08b63aac4d980e11d6a0ab477ece8f08be3a4275ace1b1c6639c44488e789d57379c1568dea9cdb494c77e46cfae4e39ca199ce7d066639b2360c6cf0d813a067408eb50dc63aaa793c1891e4a3f123b2c7651f893c9623b84651f9506460c881891ed53c8e02a8057071926ce74a8e3b1d0a26cc70641ad8b9e06b41c64f2188be139c7e294831d613c7e2048f1d9796100a760cecd1d821b8c7424d9d9d8a3a243718ed896d714646ce45c7820249f20a3cb5b16d6051c39585c69b3f367c2e585b116b5367e5b085b91b3d3c568f0921107193c4606a8125818645c40924247a396488c1c394810719004e0bb96952d62034405f80d3048e101c32b801306d12d2e3dc8bd88ed714643b588ff117e560493f932b16953bf6aae8d689df35c54a518723052229eca7c916528a60c6a53dd4a30e460a4414e835d271a10f420a89e329f2459453d4eeda892178c2e7926d1bf93b96b21850b0c55361e2898d869c9326b4ab984089c2f1f2c1468671002d36ce06a920a9b4f089405b80d507d9368e49383889b3b4cdc3b54d9bad925bd26cbc0ff0a6113861c3838900a613826b1c33b0ea134b629c92f91ac634b26c7c5391ac535ce09187ff8ad236646d987fe9ac71f6c1e287fe9943169c2b491b50fa2173c3cf8389194237f46accd591a9a35142d48d529ab33564aa185ab1b393566a9a8d8e9a6330d414e9646995f35346a28d65274e354a650c1a9285932766d38da31b2e4e9c6d84c978a5643ec25f8424985711948074b759ac61b446d74a19a2e255ca45ad4a30abe0662440d4a305221ed65ba838c8f0735646b24767881210149dc83391941187e28a85bf8852121a222c4290882121a13ec27d1b290d863da85b31b29064e0c9839d198107ee1f9876683270d847748021227e064c0fd829d17fe4f4422241fb83260d840108c7703f62ffc222c5bf088a0e4e5fd85c3140107ee0c9913f07263ba40fd85d9052232ba0c9d13f07263ba40fd87c50326187a1b0cee9072607ec9c8844500420d8445a8bff192e28045fd85c30b7d0d86774913f27221114148829d1e9e45941c68387028a0d820fdc783185607ec5ff8a1900422202615c70b073a2f92440c7c5145e2fec2db8ef88f0744fc0fd844507263ba4148829d29460e341c3916529f245fc0a287a515a61e0a1b0c361014e22020fdd13f07263ba4126860d03f511161c987d91dd200843e28445185644fc1cf8ac91c2e325c46e8d95145e16dc5fd4c778e0e35ca222d1ab19390e4e1c98ee90f8a44fc1cf8c85073a11122dfc855178911167748393227e0a74222802117ca1c2c698439387260e7465e4393872631dc1ce8021196e32e42df8429196916fe3ec8cb719721c242df4c779dd244fc222c44517fe4cb460544459dda11121c9cee9004231dc1c981491b36169c9b94d9b873a366a50cc7b51431366e63b8ee900420e4c5648c971a63215466343938f8a4d54b49870907261f1442a8d9a98ef3ba43e28c2b028611140cc8b6298572ffc5648e6518760f3c5c84c0b9a6230aa5ffcbff1c9111160468c0a873f0e7c0a4828e864f145c38682b10fd24d9c3b5969f064e08148ee429da8ae0a4414e8145026a11142188ee4853b0a44392838b053a1e8ca3b429d8522515c1c5829d0f46550256ad2e518ed254e2e18d94916b17644a9461f849a050497785d925ba187c01595ca8327)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b746d98b5b081e32b400a805d1a9e5bd25adc38d028a0e1c1bb916517e12c2e00b8387071a05148b28071161651243d18d8e96171f145ad401780e200843e28b0b002e300412c89291da2308c8e5961298470b148694b69a8921f342e38b6892db14aca0b8a2a802f2c2c14a82910cf619e46118259185208e420180710f8a24a414a82910dba19c433d828d12da45843518d2726de0dd400b4d278522323c00a8da7185b0ef42ff496d87a600840de96b70f2713dc3d487d90f923654486896d2a8a1e4a11cc255014a096429582392ae530a658580710f8a308c12c892904aa090c36e867b052a0a3414880210f521f641a481ad06d2031c56d88dd00621f240bc890d036a0e1471f81bd09ee36543c9873512d9308e5858c01852224925b4c601244d24966ef892508012c2e14880710f8a1794a24942b06720da412c81d922f60e140808b0b239602fca8293cd07fa17cc5634b0b80e228663e287e78bca153e33c9344814f263ca184071814e01c41c3838d0f46153c95280550d05153e038838d070e0ddc1bc87a30f4a459405381450d0650cc56987e10fcd0636911832a80e3029c0c680710bd216bc5d789bf052a284478a8b571616069c0368b8702aa00c450c87cd22fe153c22c9103165b531c6b3454f84b6197c5968403239a36cc2a78c8c965b472c1b480d50676323250cc5af0bd245c450c84550596239c7438c1705a2349a585cb4316d22c2c59686d101c901c6053818d137e0a3414a8071289250ac12c8943067207641b48385026a02ec5738c010f86005a600c0a7137e01c4a24942b06720da405d894304b2076409a829515ce45ec8e593cd184501c64a1818d0bca029c60080711d365bcc201407184aa179414a828d137e0a141a483ff23960da408f9307018e035419d8adb135a198c611845b11ce359c6ae8c1700e2349a611d5a9158d30066008ddf080130064df892496f70c14aac4b6189f626b20a3d1711432051a5adc5e516ab377c202414788aa06f2053c0a7028e248e1c6804722d61daeb559144828f250c053c18d0dba1afc0a3838722ca0e343d2879f06f21e3c05392a50bd2220400f8055186a09fca508eef0fc21dac3e9c651124656143e9476b871a4a940268055175e16bc2f48e590bd20d243b581a712d303f412f80d106d11dae5a18b6915fe2d6c5aa876b16c1029e0c686dd028e1e3c1c383770f3e1e941c691650fb234c40a28e251bfa24a472a89690cee029c00a827f15b610c4a2d8f2d182e2dec6148c2d184630041e28956814f0e340a29165053a32b418b80a7018228fa4b4c6dd0cbe4f2c4b48eef04fe39667968c17185230b4ad58c229cab051c7128dfd071a05140c686dd070e0ddc3cf87a522ca197c9118e550cee396412a87e313c6591400a92b70a3a1af272cc38d028a0e1c1bb91652a26249405f829d014e591272ac9290dba197c4b4827f124a0954716d2b70d7a353e8b09065057e353a712c147071a05140c686dd22ca197c2f281ab2892363e3e68ef90ecd353e36782a715111e3e1c3879f0f4a0e3432f8649254a220400c801f00aa44d477785c70812100c3c796f48c930e1c1bb838d22ca05143248dfd0a562fc6777829d0862005456d4649a2ca1794321864f289250ac32487cd020236cc9dd4147831a0a4461a8e2517e2284435f86790bd22ebc0a382950cf6363a0a3c93f0a1e28640d3840116d20f4c0a34bf19c4a06341488c350cf219ec36e87d9289224a42f28e2d052a0a34148867b17e20e240dc81b506f2090c0bc4bf182460e1409a8e3f037a353c5dd8d4717e2305a71fc6a30927107c8b184929c5b0634a2485e5052a0a4429589ef2a260954ab980a5047313e411c4e25831a0a4461a82950cf606b47128a11175e363e2f486dd0cbe363c0368b269b1f17a42d7812302aa044c35181bd1a9e2eec6a38d8f1a4d38960c68679268a06b414a828d052219ec36e85e5124a090c12a8369018e2b6c7128031070a54b2712c5e50712048c71281bd0d46107a712cd4f1a8e35ac97c8d54924b06dc4d79512835b0a4492285c701aa1f344d6418d835a06348cd87cf0f3e0e1ca8c89251d361f543e7879f070e320c1c4805302aa04443ce94d11c4a385e3258e169c4b22043b34ac7958e3952492c1ad031a1f3c3cf83870712466ca8c874d0faa3bb409a81ab2482102419c86551c4a38b471f8b13124a3952589c28d162539566ce82b50d9d38fe360916108b6030c08f8d9d1d8211d47404e2d8e9a39b476c82b51cf938963a68e25052245ec716952f1c770b2c159909708d64292716c6c122c22b1e16582b3158e42c4371909c9c4b1d3473682cb1c2b0acc8584655867214ac08088bb06d106b678a8943035906360c686d70e9a195253dc2c5057e0acc81f4655870e173c3d2838d22ca1954202840324824b6407e85e724f2192c2fc4655870e0ddc14f85cf0f4a0e341d883af14f622042f392a50f9a007c02a804d29421f8470a86551c2f19142fc465588b21954ac28a7102420a9c3674e158b8e193c2044a7b870e45943d1838d0b9e05140d5840914f61d9a17bc2a71cd20bdc6f341219cb6399c6f28e531cbe39643488120967b0afc159901f1e5641248218fe903ae48ca544ce5d1cce1b8c72a4a799cb6397c22f8e58896712cc73a454f868e153a53ac2bf0566) (ReplayFast.packedGroup 6 0x2c1af86b10342067449242778f4e198c13b46b180160d7c35886870d7e1ff43ffc69304b2335c5f38b93199e33344bd83d106c10bf617e893a8ffb002c34381b70bca1dd49a246b180160d7c09a835b26021dd434380a70d621e4c1ff93072cf11e4e32a81b68d631a1c005835f0d621dd48b087e3070a45f4b848793048626a42838c2c8fa7423423b90a08f2706dc3c7c6010bc91ac600587790d0e19ec0de843f0bc90cc619483311d151a1e36d800a8ceb36cc22d44b3897e569a249c493055a0acc74b44939cee0b1483e43039cee425423590a0834b41d42329076828f250c491400b8016248c4a1800a824b1ff4476401390e212ca005c013001604945a981470b9e0c0c0d2800b028e173c36e8013024a1ed48b2838d11021e3c952801f19a606f422a80d5018636cc4fd4147802604945a9800b028e1f5418181a584762c8a0a3c54f002604945a9800b028e1f5414883031bb61f545088b7904762d9c5ac8b5d034a0d82181c02116e908ee5d78b86834b2d943878b06828f004c0d28291024a002c6698baf1422051c0368b22828f1b74338867b052a05546b680310d46051c0de81ad13de10020d2c12500161f443ce879f0712014c0aa811111022844018876722e2070445b85fe824b002c009823b034a2da46ac8125070e0e348b287a306ee051400a8493060614743414493802645945bc838d02461afc5ad8c1f291e124c6d28d990a721ffa249d1eb1b2904960d2823b0016004c0928925048608e41c28053026a0a344b68cd311ce124c418952f0ce9124e32f88e709261ac435686750826458c64646759ab22484b8d80211b063664ad58da8824b002c11d89250486049411cd651036904960d286dd051a002c0098d59052a049409182390476249412a867b080606b408f81bd260e2edc6a68d4509ee34b46a94239801608ec0d286dd124a19ec33c8295051a004c1e982390cea368c0da4675824604940de8cae834b002c00987c51dda173c3e887d528161e7c1c481230cea100c0d28d4d1a8a359497c8d528ceb002c0098ca10faa173ca0586790fc61f443cf838902460a5411d892504aa029433d82431dda0f4c8bd8caf1d560354a8285f1234614ac6788c6d1af636149d38d7684770a4411d44d58522173a005c00b0bce19d43da838722ca0e343d284d529421f843b3864525b217e233ac00b0bd2179c26a86750f9e1e743cf8389052a28440aa81111c2e1d9a33ac4d50016179c33c8a110cea20042024675801637e4448840889ab002c44043fd964612b467143038d720a7c195400b80160e348b2830303561d9a181c00b04770e1c1bb87a30f3e459426a400b8b4e004c142823b084e3c8c1fe8291051a002c5db8a7f1ac235346a28c1309ee2b6ca55834d07a220b44618d3910be0c0a005c23b0cfa002c32ad3450bc9002e14883fd04763c8c0bd801307de0dfc3e285e323361f3ca97879d0f3e0e240918135034206ac9208b1308120f4c19c865506d232741a885f70c0a10f420586d12bbe002c2778495114a12c643783a287fb19ec11dc5a7002608ec3e285e5289250ac12c833907a60a441b4810100420ff430a93e71a3508ee2d38013052208ec5e78da51b32179461a8c310a7250ac12c83d11ae6076211dc23b0026178c8cd87cf0f3e0e2409181ab248210241e9833906d2195465780c308b61b0211dca190026334c0098291047636bc5e78d990bca30c4a249205035a019c6c185150852024c7ab423b8cf219c414a829129b6069420184092a3245ec12a81ab014a1f8c64b89b282ff263c4514125870a04d471f4017a39647342014013802e3c540094071887a14ac20988e68027005c71480710f8a16bc01085e9024a004c3da954f053e58ba009c0171c5201c43e285af004217a40928ed1052a0a4411d86750cfa12c400987cd1faa4dfcb2d843d015a44347d184131ec605fc343910f11ce12bc59a46878b8e24fa258c8dd0f8a16bc2f480210fb21f24486890f117e1a1c85e84b109ee1e4c9ca87d28d0f5a9417483352bf512c625888e722c244343718413266a445a258c98b0d0e4434371911684770a4414a80710f8a005c2d780210bd204941f78937002618b43e680ad1ec62ec48798ed1220611dc8b0910f221a44d427d84b1006214bc0aa80ff1f4640ec707823a926f01c43e280170b5e00842f48125176224868798ed1220611dc887852b105a44d226ac1670e461f8cb22805109aa278cb8a92d3018224da3e9c7a912422ae44db8ba91a4a2a6c595479380421e4a092c0710f8a1b7400b85e9110228445e58387071a4a943c787a506f2007c02a94b31dde1f843e981250812051c5d8412592d2101419c812508aa2c2a5e5c679268a30045e58402835303040d44bcb802e308c4408a111795308e600840893df36cc4f791cf0a65300633c8017110228449a2876a961706f45d8476b92d21d9a0d4c0d104bd06364a181a8802f005c0c681a9871a05140d4876a831b250c00bcb0b002e0e341c3837700e200843e28c01031a2fc2600c259035624a476882bf20d12fc6a2484010bca377a585cbf108062c2c12c80710f8a005c5ad86dd12520e340d58255028a0e1c1bb87a30f3e1e948b292231df209fc7164bf1802e0e1c1d78b0b07fe01c43e2825912520e340d582550f461e7c3d291652dde)) (q (ReplayFast.packedGroup 6 0x46c4091820b0dba0a8c5d785e90b5e35b476786a3035a108424941ad8bd21afc0d38409035a06f45a18b4516725a2459b42a384161b7433c8671052a0a34072837526de002c56d840705c60a8c12a824301ae1d2425186fa85470a4449287e7041703948d886790ce219ec14a8291051a002c36b87e3054617f416682e304162ebc0aa8d6d00621f2c22c861d08421a5a35bc37b09251a5e249860106f518761428409034e49140de869316822c1457c8b370e1e0f44507873a8417002c07286710cf21b5c2fe82e3236219ec14a828d26de2b6c10581ab04aa090c3e880d70f3a128c41a84248417101410584088bfb4c1cb3483df004903fe75894971d75039607280ff001626fc14686610e2a1084b438527912e1c5433092852afe4dfa210c0fd2c8103fe07284210a4e2ebc0d389bf081203940058897084e1c5433080ff0b5e4fa4b0e928506d2458408088e70d262d045828af916722cdc38783d113cd149e20484210bfa039400593e9287a198438a8a2b02fd108607280ff001617a42f2932128924fa4330871502ff4dfc942408b8dfa1bfc045836481ff002c3ea87cf23361e7c3cd838900a603fc0d585e702aa4c848bf889681ff101420487671b664fa438c88fa81cb03940bf97070cf20a44146800b0cc21b7407f84210b5e149cb4386fc8a4f1a84249442181ca05fcb83829505220a34005943d0dba03fc121825915b608e44948385080e42ec2494407a50a59a4210869682ff039407f800b0806085c0bf87d10f361ef46d983ed250e0cfc33c86fc82ff039407f8403001650f414682910ce219e48c788910dfa1c0428289c681ff002c07e93e905224adcb3440e585221d9a005c17f1e2a002c07280ff0c390c0e87990ef09063aba07fc17f01ca0c0c2e785af0a9a002c07f84032d9e124a194d2232d9e101a11dc0551ad90676730906708d6418a07fc7b50eea5282072c17f2422002c38d80ff02fe03940ce85270faa16bc005877b0652239c66b8b17004208ea194d33527d6104c6b840ff80161c6c07280ff02fe067419485270faa16bc00587e309de450c0688217272e4c0420184cd1ae2472c87d9103097e334a293c17f0016179c325931c86530674072868b00150676005817f06061b6c19484030b5e0672277d14324990c0e0bf830300150ca635f817f00160d7c5d783030db616bc194806d00a61b5433887c31ad90ca65938b2315ea2c0459483d10e16215217ec7710eee0ca42938ad684cf431c86840e584ce05fc0058baf262a1d5c204840523620e2490283af07621e7c17e87cf0bd216bc5788aff15fa2bdc579802101c90bf613383890f3e0dc400591b1080a0ec41e98409240a05fc5d78757262a1de417e83031c0e195a181c6db0bd10bf62f3837b0fa22bc457f8afd15ee506c5794267801605fc091805308122ebc98a840502aa00c4508871b04ce0bf418187d5034e20642d7965b1ae211648818b16860717a4181919b10150bf6005817f0246014c2048baf262a0e140aa80311422099c202917b0bce320c0d391cd05fa116427788e7162d13be1e983630f8613ba17ec00b080a05fc98a8a11263a35c4b2d84c51a4d099e1a482850ef219ec36d86d50bd211640d381bd167e2ce459b8b0516860bf4595417f831a05fc00582670c3b0e1c3d1861c84cf05fc133852987121e7c3e781d9048609642f2823883b30764202426782fe002c09a82670486095434586b708060d6c5dc8ad52e4a26a4294871b129a28ac9a8894f094217fa294c00b2e4a100c1ad8bb915aa05fc3bb8b4f13ca14a49a885fe8d6f002c0bf826704aa09641ff86b723923a6a35bc3ff0e3635c49c3931d099a574a345cf8718e9099e005931504ce2492277c7d512524ad42779103097e32ba277c4cd25a50ca63b889db0d6d004600884ef21ee13948884267801610241338eed034205fc18183290eda1e4a291c5230d0f38ec3434523abbe13bc00843298e361dea181c77729dd099e0d0800b080a0f4c204920506c64c548bd812302fe05ec2f2919b281e0c0c4938caf097e31c49f5880d2bfe14142718a3d00220b2c15a8e431ce2386c73a82671cf1004619482b3214a425c85690251f7615d400844bfa56a1dc456384bf26b50c0e005840902fe466ca0787cf0f361e741ad920506c6101498a917b026a05ec1818087043a035c27185230d1645849f593c518a11a2e3608b1318e228f44068e3b06521a1e15a8e7108d239d2194ce7b1d1239446fb8e2b13be0ca406e91ee8a47021c06b84e30ee227e487d8523169e5b7ca5c96530816080434382b51b3a277c67e46879cf639e47388e7d1c361b3c3458da084030acc51e80db08e23edc8109099212241c44d082010d0d036e51e8f3b215a409484e90732162036c10286878dc6125419688128607002c204817f23360d6c202931522f60e1409a917d2a0a36ccaff8c712e1228ac9cb417f831a05fa138c7d31ced05fe343817f070e1e943cf82712892100c49485e52dde124a138c17f22ca002cb84838d028a0e1c1bb83790d0e1afc1af87750ef2488c0538271036e37f43ff892906061474a50430386061ac615982a71cc109c600587750fc61a1c3c7417f8d0e05fca2485e51252002c201819d892609c436a960082ff1a1c0ce91b107120de40bf942b080a17941218238833b) (ReplayFast.packedGroup 6 0x4e84322838d25b2542a17ecfc51e4a0cca033c00700ce4aec056419b83363a4a033c067000e02b430484c480cf001c033939285d34dbc00a40678982001c17e80ad0c1258142ac85dd035a03941c28017051a019c3f186732b890b8e5d88cd680cf06b405682e9000e18240338569175e58140a8865f0f4e0ff417186ad0ab655c419d8ac08ab710942d680c71d350b8ead482e287fb02b400380670ad22ebc36091610d520ff2174c2e905da030406880d50dcd0ff656383fc8a831d34294c6c109ef063427b85279c2a3b6227bc021165913060d680ad0c9e1024202810109470ce41b442fd800e02b4304917681cb481490a40ad835a001c072838722ca0e3400a874501ca0e1c00380ad0f461e9417e8007070e1e8c2b486350bd502b600380e5070e0e340d69165002a1d1407283870f461e9400380ad05fb158c3f0868485e7538c2518764815b03941c387a50f46001c1bb838d02a206b48b280150b5a15a42f5855d0fc60bf4b4682ed1e22130405686d708b60a7c2778be70ed629ec179412189ee0bdc09044f7857e0acc5018b3c89df004c55082a714f113060728665000d128e0c28333a9be388a17ec52b1c92130427d842481cb03946b7800685c72b1c0bfcd39095a2cfa072c333000e0bf417186dd02fe03940a8828d0a82128a17ec333000e0bf43ea4333800e0ccc2ad84c58cfa1f8a199c295051a0b8c0038569035a17ac788845b1c920bf43e786c10f3a1e6c3d784f70666123421284a38b5a10869b78fdc866706346688cd9199a334c667861728dd0bf633c966085c7001c171817f80ae0a342198ffd0b5905960bf816485e310cc2d640c78176031c1b442e385c64e4c00342e3800e15a4ab385ea8547004c1568aa11d22432422f8e8e84771b744df41ad800e06b4304938c835b001c1488723035902662048403081e0ebc18a403784720a9c15f8e751bce386c1998e730046139401b80e100b6026211cc3fd041729c454441ad870e0ddc3cf87a522ca15a4b2281ad062e0ebc51f81a9080106b61c3838d02a21e8c9a69714831b39b43c140df8a2614645a4406981be0ab403440df9f2e3cd483d80df1fdd05feaa88d9e81cb579c2b340a780522b4c942400b801639d423d908a801712042398e6e800f001c78a818d000f06b4053817f035a039417180070d16002c0fe931c82ff05fc20441fd912e42cc26295f482ff001c1ad835f035a03940058713175e10141e981fd0e4e1cfc3b893eb02fe17a42d781a711ce322a0bfc42119061f3c84093210f3605fa0fec007035a039400587130ef607f4b3493e906ea46c476782fd0f86198411d889683fb320ca7787d4835b03940058007035a07f41058713070e459420187a30545082e07281ad0a9a002c003835f0ede4594b0c966883fb03940d6854d000e002c389931508120e1c8b2876f2c3207f20d6c20b01ca001c0058713035a46c41c487a30472100c151c21709de16ec1f64239835a46c4003800b0ede4fa4b3441ad81ca06b4003420b81ca001c005871308121dbc0d691b107124fa40fec7a30df906b602981550db61b5433887c30225039600580e52a2e001c0728529026a05140058713035a0954121808b287a0a920d6c00701ca14a409a814500161c4c204840501161d040d692851626225a0d6c089150a4fa2045c08b01120d94515961a822b3b5415990ac81cb002c003871301ca0e1c1c691650f460de41bb81452e122b6c08a825504860a945da41158e264c54204876f2c32022a072c6db0e26039412a82432e0e08e40298135016e100ca1e8671054a1bf44278a0a816f1c4c3b7808b011209cc44a80b715b5039638981d90812101402981350ede022c044827327d22b6c54280b789464d1a053d5170015001e072800700161ed40144095ab2e5bd49118402800f03940059517016e03941c68145070e0ddc1bc800b0dba50f438a802915a64d1c4bf8749000e095412180d6800f03941c3838d06f2001c05381b6800f002c05b943d01ca0e1c3cf87a50e2a1e8c8b28377071a05141bc802915a62ad436e93470e922fc457081fd16b65c5417886a1041619240bd85e5034250ac3f1863f191e0254664800705660afc8248f2b095e411a04ac38d03421b743508094816f03941c68145070e0ddc1bc87a522ca002c2e79241191e02dc0148ad3268e207c2ff40b781ca0e342e792410356102419c83870f3e1f3c1bb87a322ca002c05b91610d3e1bec381871905cd02de072838d0b9e49040d5840906720e1c1bb96cf22ca323c776879f028a0de43d187a500161af43a480b707da1d9c0628035022a17fa04ac17b14ea001e5748095054e397470c8e311c8237940038e5e812b394c7218de71c66025473a41158e32226c24e971681cb03940d682a3022a0b8e00584210bd23b3c8d8805302aa0444a8a83ff112e596c99086b6822b0a8c0d680e506ea4dbc0058255048646c4029813503560d943ea828d112e04545898527268e0b8c06b87490f850a8e151800b01ca06b48d888972656596a210d1b119064c84b2d889685470a8c00582910e2a19544924407982e2eec6a387ab13d5001e08581d7000d0a8e072936f001646c4029813506ca06b48cd840508120f7c1488715112e0da458980c30d55082e8b0869f268d06b633c86710cf60a5414880e50016))) (q (q (ReplayFast.packedGroup 6 0x2ac283844f016e03761c6838906f2253205bc85122a6051409a859f13e6458a055c01301a609c41b18011080a097c06d80070c4e022e04583890f4a1e7c90f408b90a2454c2ce40118026034c06d827106c6001c1af82e906b64ee41b791b1002214042278c790b5a2842008c0070026189c1388363000e0d7c174801301a64ee48d880db06b60dbc05b80dd02f60a14b7983ff011602ac1a4850d0ede0a9498080110342239c3498ccf03fa00842038d3a83fb18c408a4011947a07f4008802119ad07f651e852281bb0dd431380dc816f09c4003801301a64ee48d8835b06de014c1ba80db0a06037409a8b13016e54140ddc5f1263902de1b1835f22f602dc44b40dd8bda13842ce401381b609c41af82e906c60d6c00380d7135e004c1c6838901ba362420285ed144a167a06ed1b1044a228c2f6859e802709c41af835b06c60ba406b80db000e004c06e8d89080a12441098a252a2a5864488826d0bfd0376009827106b60d8c1af82e901ae001c5658225043a5c7c2a2841b04da45b4b5c401384e20d6c1b1835f05d2035c06d808b000e0374112821d00265c7a06ec35f06b60d8c06b89af1b1210142f68a250b39004e003835f06b60ba41b180d70a8a08043cf83870f82546c3d7879b091a26bc055856d07a60ffc5658225043a30549f495f7112617b40bd8135162606eca4795ff29721afc00986b319a603743fc8d6b1aae0b0c6a440dd99ae317c23c401380260bf415994e301fe0cc476180dd09e647ba0ddd3e90e264c7437e876f03f9036e0458271000e15a406d80d322e210149dc91b124aa06ec28088f8837706ec313850d0b3a15742a441bb8a0606ea16bcf230a3909b6ace960b271d08064d78c19144a169206dc27106be0d6c1b182e901ae036c2028213144a542a0ddc61d0b39036e138835f06b60d8c17480d7043a0894a85408b84e20d8c0039397252214b4ae884f901160ffc12f971f15aa46c49209598811709c41b1852d09c613e43bc86f52ba21ddc2429291272e143c003835f05d202ac1ad856d080a4ee4b79836f074a0dd48d88053024611cc2b4813501161514b8f930104ee06ec3cd80db0b1a52e42139653081609b423696df040109b69cb840527720e941b1852d09c613e43bc86f525221d6425f826d1cf639c473e8e69065a13d2136c26d056a3a2206dc12306c614b427184f90ef21bd4ae8835f015652e421396530816036c16b446d897e11b206dc05905660b2c06d42d786c614b427184f90ef21bd4948850f06be12fc16b846d976e34e49e18c1285af5b141368e7b1cee11b4738426d866209b416b8859114e125415a8ec488e74e5c92a86250aba17b2138c40908e6100c10b863f07da36cc1a391c52c99002e00582708c7f1024201800726de2a148d89165026a06ac428863f089e253231fc6270b39189694895d10b3911ce20481a90806085c1f684730bda46c430ec55d263911ce2018409042e06a423983ec8bfb2144b27817088e7100c2049171238a45949c396f30cf6124c1718267055a002a133c26708e611ec24090c488e73a542398e8e84cf099c74b447f8c1a4ad423f951e8bd719643298101256a13f429745e58abe596a011c023199116be06a80c306d101c6341954f00e1121695a852a88ff189431189a888f32eb442a8d5e887b40e423590328607239c945843d0606121423c847f1d5916b633087151069159e33385588ab70a3432f855888fb0be46f184651e1a000c23e81d71eed156648b8bd7006914ce9c792cd268d0bd674a8df305ea3a12279c4f309d23ada27dc47708d6430a278ce091c1911f67c484651f1511463e08d9b0b4910f6181843d08f611cc765443d9d661204878440d88ee30aa038c7a10f461e6c331898107162dfc3234007881a01c4003838d24da10241258078881b01c4003814123c10dbe8b283ec80e3001c965807083b308945b74071800e13c403882530c1a480c1b7814b03b20a4418681f703921d9a0ecc36f029607621b7d2030c1a094c1c6836f2c7907669a1920304a64594aa993c1242e5b72038c00703b201c404885e680e3001c03887d50b9e059633c941c80e313c4003840d00e2184c3e38431142a2b3a038c40d000e2dcc23e816509e21f1c791807105c5059620684f1000e1f1c0b286130cf610c450a8c0882cb1034791800709e22dcc21e841308fa19ec3e3852b02ca114458b819d01be0afc7634451800e103433d838d16e645fc23e81750cee4ef40d3440d881a001c519847d0b5e13c43e394a305d22b3c018896d06060b8a206c00708fa0b8c00394a305d22b3c27d81bd083a007c018803309e21b7471f845106ea06f48b087f10ece08fc20644fb800e1f1c00384f1259614aa04fc09f0a6511f60a096fe88eb13ec7244303860611f423a84771da111f6763847d221d14866b38d3b0a2e3552278d391000d0766125814103b10aee19481a905350a665a08b350a2e2cea033c29902a20aea003c0070ad23c5403344c5a3da100a065c0cb1035037e06f8b5f0a2a2d1a260c68b262910968b093eb268d0ff6253842486675a94290966880cf001c2788066835b2a845de8ec2815b145c6674067800e06b40338387071a0ba43a280ac8417128406b419b94e2066c15c820a815b001c0568609263a06b4056806722ca1d9c00383870f4a) (ReplayFast.packedGroup 6 0x1e9c09a810f0bda2602034ca9d00d21b74005809500e20e2204ac011153a01a404a95190dba002c5158291026a17b417188e71d3602b62d789ac812b2a7403486dd0016022e1c3807186f228aa034c00b100a001c008800b00e2022c1c48053051a01a2045c00b002201c41bc837509362532038c0070f820e1c3d2837916b63b82034c7c1070a112433481350bda191a009d36f00260052008c00b00221084147800b00221084307929d0dba04f45154011800e004433240138e4a3262008c08b26b9002e003800b236a1efc9bb91c10f9e00442bf8583002601a49c782950ce235b43d391b106f217fc1d89679080901a601e80068027001c3df87cf238246d48b2838d254a007c00986d708ad019e06282bf0566412200cccd5015a3322008c00b000e1efc3e791c1236a004400c80670812100c0d4821707da46c402986711ad9019e00391c1236a220400387bf0f9e46d40638295122219c433c867b0f4e1f8c1bc8aa92c6217bc2d289af02e100f63df922c8033002c00391c1236a00442959165071a153495287b5003e013415d803d294600a478882ed0952006420481a910a21d44151819b02fd006600391b523821ed4a518f11071a4a9400f802909520e1c3d2837922ca52843f096b30a9a0bb415d852b00ce00640d48339080900668e091b5254a1efc026801906d2080407e925500d204845f34069835a2a84179403d870e1e8c3d291b5238215348b287bf012a3c7c1c691c1236a4a940268019070e0de43d291650f7e0cec03380130fde2b8438c831b0c52226c01e40678f7e1f3c95b80fd0ecd00f62d296110bfd008e06d85a4801701a4008800b0dba008c1c691b107123f743d287a306f200f49c782d70cfe1f8448f403da7d24814a8d86dd052216bc01e8b13250a358c0338ac719a5019e36e852b0d0e38ec5638ecb1d8a3af46fb8ed91cf612bc3488d7e807b16bc36e852b112e1b046ad85a3016d008e034800b2a36004436e80670a56001c01e8053070a4814038938f017604d406c80c70b5e2b9c4a689610b46104c18193471ab6008c0c68e1481b3001c1448a43005a107c2278ae10b12166452640bb82aa220401885af08ad01c6902838500a6546c36e8071026a0a3414880c70b5e2b9c48887a70b4602ec5899347169a13dc51e817b0dba14ac47381ab0b1a161429140bb8dba14ac44b8528816f063429340718a5617b4b2d81bd05c500f636e80708017019c0348011000e1f04005838d23620e248e587a50f460de41bb826d007a1ad435c833b0a1202dc0da81b90b0e220a05bc5090676001c2c581b101fa090c1b480d720521d4a01ec38d07121e9400387c106f20ddc136817b240a472c344852b0ada0fbc1bf867b052a0a440638b8315b61a7c95b840b017e036412a92e503624b6c01e8b931bc60acc346403d88fa2a84a7184f101fe3b0c102823509e600f4423881d23f604242268e36801701a400880070cbe002c0298385051a0a4406385588017019c00383870016553c10996528017001c3e08069070e1e940b6916500ce00440058145016e114cb298aa92946005205bc069000e004403387c1070e1e940b6800b028a5c541bb91650cbe044c35e825f016e594c33b8ad3005a02ec1ae96450e9605bc31485a4818b397c1538e7481770cec2d79619254502de0a2838706ee1e948b287c10cbe044ca5181a10809002e29585ed0b82596c17186b1001501c61c3832b06ee488a033c01100e21b74033838d23620e247ee837903f9019e00880710dba15a4034800702a204f44df80c715ce02dc1c2874500cd02de36e89bf018e14f42958387129a10cc8c189610d820b8a038c069002201c41c6838906f203140cc80c703f901c6034800700220544731807101170e141cc4071870e0ddc003807108a6516421b4071870e1e8c09e80070f8215a4123853d258a1af42af88b5067600a42d7875280d30044038838d016e01c41c68017000e01c41c487a3071a004405d91b106f20ddc3d2879f04da0a5414882e91552114c109867b2c622e240bd852b1706118428282a304e2169c081967901161854034852106aa35a469e85171aad01a61bf806905ea0acc55141038802040c0d88347259109c6642849284db001c2f692c508a6220414a82e9006901c600880bb00e209c40a280b70dba001c8b283871fba1e943cf87a315521a0c209826c84e31b74248829f1d3501c605d800700e204d40a28271070a0a949b7829100290a96488866884e305148b2838706ee09c456d8089010a0c5400a4271870e1e9400387c108a609b6204825fa2a621442d041a18f825ae405396c908a2036e0d0859a80e3001c3e080bb0bda1704b2d94a30cbe0ba40898d6d1222014c96280710d4e124a05dc01101760e3414880da8427114c35c40db87120de41c682e901b61b740fec94d2b921f84b0640db87120de41c68007018a1ae4229894c818b0e3433d8a6c817715a405d80c5070a0ddc3cf813d0ad20044003843701b61b740fe841300cd07f636e813d0a7a4b142af806681b71e8c3cf853d08a64b142af80290806366c1d8950a818b0e1c14880da817702ec062853481b70e1c09e8151000e00441748ba7016f1b74a8c8e9a80230044055cbc7000d004e6d9917108090046138836306be001c17480db0026034c008840504be)) (q (ReplayFast.packedGroup 6 0x8c0038193084e54fc1ba8021071a048c47793470e4e2f143e2809911ed015605383f701820bba011c0b72946001c05b815d032619845648393071a015405b96e9030e057456487c5084e515c01081930666062c3d2879f0a3a2f141aa86150046093a0c5c13500aa5ba4a2b828304722b4c20c869d268d05768b280b7071a01543919457110219940d58433014e0b7c0ae4187816e1f1411d40b7a2ca02dc0148234816f001c05b81a1032502de8b280070f8a062c0c381930052109c06d81ad0cca00845e28a0117f60e2c3d885c3024602da0c5d43d05d2064a0c3c007030d008635f95170041061e12f87d70f52147c0c98029084e04bc1ce8cb717ca024c388818b0fbe12344319285059a061c15c82fe84bf001c5e2425b8b6a3602127ca2f178a28045fd85b72a922aaa123c0bf24cd08fe77495c2847304d40a2803483f307e4a864235800e064a108cbf30e223392105c71f01820d6419f8297063213443bf4201853e5464b7541fd8e2a0a7c1998a92819f033c3f4416d8e1e05b20f0d0c9037b13ec77e41ad8e421e8c55484390d09066e0cd803480073c347c1800281bf037c14c41ab886610da0d0c6610e2a50f45678387082a105c3cf8ab48337152c1fe402586ca009401a4199ab1658ec2fc418d8a161aaa0bfd47b093e1aaa0b7c1c917aa0b920b6c3c9069d05969808151876a1bcc1f54147abae544a09ec5dd27124e82090c43b1db5047e81683fb217d043eb118bf8821327644eb41038c1a5b0207fc0d52b2103962a38c8881bb078461940db8cda0096169802481b303040618754818f0cf468140c58fae482205dc3e9090652c475d409992ba022c59780990f6602dea6287c8815f3a94871846b21bd02ae2f185ce814f5c5c18b409992ba170c045ccf719720f5465340899afa1482042c5f90bfe1f842598c81116d01c63c6827c80d30604370405d8326257201ed0e11d4611ac86d4039807206540c28e1e80733eac0c48e46806f22149a340318f6e2022012c49d2581005688a85f880231aec105888c800f051c003400ba1520ab486940078016001c008934324061834a01955308fe07649c69403240611fc9a183390f8e0da408080f32a3e58f464d857d0b0a0dbc1c282768023002c003801505221c8ca5194571222549c8b2838d070e3024209879f0fc607b4008401580164e44174800b159e198c00f8031000e2444048801523660dd45eb87a70f7e017200ac00b000e00e4a57802505d2002c567801f00724b2c00a8409049e02a40198403231e001c29594af26ee1b5c48887bf2cee198c3d38031070a07b40f180a70fc619dc6d99287006e0a8c2c1939e806f06345f38a7b2e4500560058039000e52bc00a802582ca0e3200cc51919c9005601c85af05d2002c56780332c324b2c00394af0d7e4ddc2d386d712221efcb3b86630f4e46d400f8031070a00946b18767044e08fc2fe91d107fe078c9df8677002a160cace8019042214ac01e80371a2e1464033403d807a00de11c8a7105ee00da01ecb5d095a35ea00acc1f069214acb1885a5091a1854277818d002a354c6ab8d351aa10066295801900cd00e6174800b159e007c01880071222024401c824b007a01762f682e30dba25b4515830280731024174800b159e007c0188039145601740a09527061a523202ec03112da007c00580910bda0c0c1714039801601741c686790072523202ec2e900162b3c00389110122050436e803d80621f0477140258e2a029cb34961d070a156c01240158b263352008c40524c6169411280148017002c21f8010802f3c9c179401180220a44008800b000e5134174803d0806102412d806923620e2400b8db300ba0a545c186dd1d3501a6005803d28920ba4008800700a60a340348155022256c2034c2f112ed00f601e91b11bf200f41c483792362002c00384052cf256c201ec01123960ba40058007070a014c2d7806906720ffc1b4810100e21f34488855b007a176409a81b72a1e165c13b403da89a1b74b2d8897007901c62e88609140d01a62d7801100a60e148e582e90016001ca15840501fa047c1b4833b0f9a156cb3485c7007a19f49d1965a807b513436e89770a8249ec0aa401180160e341c3803d22460044204840f063a1c6404c4011801600f48918387000e0d5c03483ff00222204a5194570bb20b5c60a836e80d300f41c6800b28564e344408561015d00f68b2800b000e00f42018c8f2b6100f68b28df90016001c8b2838d080a4b64ad840118ba218242f5400b802202ac005401595da1022005c00700221efc3e791c1236a002c33d87b48017004400391b52382220401e84211222002c39087bf0f9e528433887a706ea005201ec007007a004200ac76b1e3a1d9a009d2a10acd0046005880500d2002c0388013002211d400a83890f460b5c36e971a802b0054029938f002602142098457051a0a4456d8f10810b136414880e4802b1b7400983870f460b5cb8d4011801601c40098069000e114c00880dc80270224042936f002a5b6c009407180d2002c5b08a9d00e20e341c4920506f20b5c26c841b129901c6005806916c22a74008938f00e2481426c841308ae0a442d740718dba022a008c0690022002c00380b70f8201c205bc38705ae3bba034c00b100a01a204ac67b09b101c61c2891104ee) (q (ReplayFast.packedGroup 6 0x7ec3e787bf199a1e6c3ea85a72336001c66a8c37276a0bc46378c6718c63194396836f05e6098c09d42f1a76a30dc3e787bf199a1e6c3ea85a72336335417887230cfe109c66594ab117a447466c8cd118d2333a178c1fb000e30dc1b193b50f9e1efc66687af233633541788d491a863504606872d0c2e1c3c1e680c485e34ed43e787bf199a1e6c3ea85a72336336417887050e1e19fc6088c0f084e107a178c7d50b4e1f3c3df8ccd276a001c61b836319b20cac66741fb80ce30f41c78cb480cf336417e8ccf007e335465a8bfb19ae019c5f381fb0e1e1afc3628cd12816296c2f08ccd19961eac1784067999e335439194a3053a0a44779852b19925a9c100806683f70bf46678cb519aa0d4c01f8bfb19ae1a4c5f3836707921c3c0fd8cd128161b5c2d385db1b9a10e466641fb8e1e0f2439687b703f50bf665a8cd506a600fc5fd8cd70bc653ac66c87d50f3e1ebc3de86bf2436334426a85370e5a2f9c38781fb85fa07ec1e984431949019e28b806680af1c3c90c4013aa2e225c02b8715051a362c00940518cc2569417080290162014224cc2910041119e5539562833b0674830848108ce396a248c0f725c110f61cb8cd6837710f472840858376124438d924b0f421984ac2808489231c6cb30937e891f20e45c0417d988a3104621817d161912169f4877c88ff1c6c23c86611ade4dfa23eceb90ae2388a23cd5a713162f0a175c08d05d50b9e0468b56824309cc17393e916ae1d0c389877c8133181438b81210131110e42e8ee684d714e42d5826a88571eb41e787f4808714e43db86170b5223541799529125a24bc49988bf119a237c9d785770c72010c4828443085508de1d08d1882fb16a430b853911aa54a44968933117e237c0be9016839b1b44b73409fad6251d204bc49f012e073411b809e88eb11d4581835306962c2223ac34d06962cca239c4dd143911b6187836688d73a7c2338ea088c3120c2348e9e88bf16e4063415182a20ce4983426584ca034422c444fa3c2181c227445981fa0db222bc07701f659c2229c0c12565114663892b9270d113e8e38c9f00ed113622d8459018629a221dc26908b1005630380148873212c17444378a723182219c34b13d510c636185ab037f1cb422087bb2956230c45088e909120acc0df413b827631aa210c52b00cd107e39682f285f314ac26691508007000c17c845f15223f9454894191ef90d3e0c7834e883b1ec48c343618fae0d8498285b30eba34da20dc61707f9106630b83278a320d6209bc6090bbe04dc48184330ac50c5e18b838f064d105e9e296a108b210742fb44158b56316a10ac6c30429104e1138d90880f198469443ff8c0a127c48f43fd8f723254b408bd887e31c444ab43e98b621c4428982f687cf1edc87640bb8176577a1dbc8cf1266163a1d8cdcb1b91057e0af8c72838b1b0c0e243558a320d521d0c66106410e0638786c50e5a0e021ccc5bd0c2e233c17194911266232c466851b0a2223543f588bf11b61cdc9d78639025a476a1c9c70f0703505490c436f8c2e0d621b1c7ab0f5a318a1adc8312a5e19fa1acc637275255921abc72d24c90d5636182f486330c6415382bf1c850d3e0ca8e0c867b0ab486b433b844e2efa198c3cf24710cb69d383f5235d0bc62d482f086570c6c1c092f885e30bc41f893ac864f0c5c1cd8b108637185c3dc87d72b3e48948b7431796620e5462c430d861a0c5a18cd01f0566390218bca7b1576394a186c2b9054e0afc735426984d2210a0fdc8ff125a07ea17ec8fd091d097e28c825e85ef1f5c90342f38ad62352174c8d9125a0bca0e2c2e90e51027ea3381c5013e462a17ac7d70e5a3e6a179c6170e3a1faa0fdc72d03f50bc63dc86170fae321cacf42ef8fae4882174c8e50cb90b962898c9285c716f429c8617236d07ee0fd953c85bf180c16f4089811236ac6c38d6685bf14fc00a418d8e2e4d0424f818c85af040406b852506d10b4e16f82d2833f4c5412a819e858703fc1f583b716a106360c686fa839b0b0c3d081cc85a7181ca61826c838b1c5c06a849905a6309a099c1c5026607d2169c717093213fc48c417f8e2e05fa167cca908010b0e24f9592839b184c24f83212dc607240e688c48577245446f89130ff6243445592ff064d0ade24f8746850709643c0828304f10a9628c8c7e81371814541849f016624243d0809a85470e7465b404d809a3b7a14cc8df07f218f2147c397187d0a261cb8c4e8507177c34a939307ce051a13ec39707422c32008c02d002109de3dc875a84eb1c3416742718e46133a05ed36f0179067e1af819e84db510c2b7409b81361b343374207840e208a12fc7b9104d093e301883326e508ee1a689ea847310a475442358e324e8a10ac72d140908461a6899880ab08446bc404d809a01520dac70d0369008e45f8022842335d4ada8d2a8373184469741a1834208420d5cc770356345a0dac7091b6106ae383870d19c50686387870d17d1062e1e783c1171d061e1e783cd16d905761cb892a8243127c190860501661aac28580d30f2101465d58051056d03663e08ae4816f06e40da821502f1026624f83210d56036427f84d6804709d44254021800e0084a938ee8804302dca2b83870f46059c0908023004210c40d64023800e0e4a010c387016e515c3d181670242) (ReplayFast.packedGroup 6 0x480c1298acb01e60724b6e4079a0a60b0c19c83431d3500e63e7879f289e4d0c03787cf0faa1654237960f08b601e401c86e1011600fa03cc4ed013d00e69a1806f0f9e1f542ca846f2c1e116c01c81ff0212031c4b28b2f08820644a5a8e0a8073583c2ca87d50b4e1f3c237845b00de00e41208251280a4d0c30681d30f5e048c0f592d900f202be98e813a80f302ec045807912c9022e057846121b211c475040798d82109cb6f80c7011614e42208553117a23242bd818902c2573c6f784f31d6e38dc07082c723c63a4444a8e8280734d0ca3a87570072185409180c712ca022c597853908d65364360406fa3c21f545b891c70f9e1e6c97780790d0500560e481c30029019633080b305160a4c1be84a70069017616c83df07710166383872b285d012636d80478f9e1f543cd87bf086a179a022c34b224d0106b0b923511290076022801d210e017405a82a724da417a005c01d00b2002c249804101d2011c0248135028a01bc0328367053a1c8c14880a680df27dc9be8cc503260d94389961d09324662024c00b003a124c02080e9008e08fc12e87d50db61162023c14103da08fc023836704ca554c18785ce808f02e43ea4041803a0114005805d00b201041138047028204e411f86e1034e4ddc0ba4047844e124c4b880471cee0afc0ca904b0dc248140db8f3725ce075c7f84047854e0acc6518e6127d23a1c1d38e3d25ce069c0db8b148017011c8a48059008a007403789f5198e27c40208ca3008e45ac091837f042e002c89c80b507ae0f64075907d2142408c7dc80ed030a2c540a48cb901ce139427384eb2136012484a40eb842e002c4fa89f102460dfc156902b1f7a43440c280eb162a052465c80e709ca139c27590cf2196012652f804881cf06148f788892d1221b41d140b5a10e0ab48604059808a007402c849322d640ba02cd14707360104022801d00ba0fd4370813501d221440a083f501d259e402c80e71cee0afc165904b016a42a2073c2a7056a0acc7308ed1016b491c3bc8b8d08da450a02cc3f501d203f402c82a7056a0acc7308e3d1da2481405a810b1be901661fa80e901fa0e6c8508e771fe23ee40738059059601fc10491e92152209405a88492155042e104807f07360cbc1598ed31c4e3b1c275810b01c21fda074d0230566393a02ed08705663a8a020c045260e45948d8951526de09cc0298111006a010408b8b7b060a03cc08080f906ce137caf88d6f0ede1f541818bfb19ad010602280412182007483e832f2362048c1d2837f0926085c8b5806f205e40ac7de8cc7040606141ed8b1510fe469c412886f197205acb4483a2808346c41d2837f008a0074020819b00ba124c10b82ad01ee01bc07d90231f72428497a8185198e27d44f8887f01d221bc27584e9223e0e8a02ec01d008a01720cdc3f300bb0ab48434041855a46c48b28053008a54541d2837f003a421c1f9832500ba010416390a880bb1f1402e8045003a421c7dc820d09260f6c8f3887f02f612c202ec21b26ee4a6a020ccc5178a4dbc8d89165008a4c1c13980532a2a048c35f823f234e0dd490d805d089215b40bd8111006a102c14282cd003a064c500946d05220d9426d890d1226476433d88bf1e6e42342a8807d00821e543cc853b04de0b142cc819a858b421c7dc89f1041a1fca02eca2f198a5a2465c4045803a54dc1f2804522ca01748f98492842f0b1c15a907c82a3330c3968cbe80bb045c0a84045aa6e2d8c02e804526ee451403b801b008e05a64c781b2808b0174a9b80ff08ba085c1f58339008a4512024d0ab055a4352022c04500920c547968be5071e2f4a02ec01d00ba0ce4249405d87d61d3c10b81b70905007600e8b6300ba472cb75922280bb5a9400e8b6309164c1c162849b05720cccb398169068a3a8cb34805c86672d8c199905e89375a945b1848b260e3a5c8608169066700844ae42c5ad4a00745b1848b260e0b1416590d3218225741998192803b127400e82c5057e126c82e449da816546a00ec49d28160a7c150801d0182451224ece970572398424dd40b2a31122e1f291cd22c9120e0d384819eb22c320b1c70f0f5a0a1c1c98163224d046eb0896b1023617e223dc409094610120d7c4d3035e4e02071c88f104100ee02c847b01c6474c01d41978dee44aa01dc03b032d11ceb11821f1f510c7638d86db18e20f8c2858bd085a72a4c4ca40a18e320c7493880a105a511be3de87c10bd111ae2d594b688d314fc1ff444386be0aa498684ff159657fc07a89d285c31c8c170840688731c4462b441f8e0e3632158c5190562033c4808195113e122a109c0e323bd00f601e821308d505461ba815086df2e8c0968cf486c711cc4ac432b8c02194217ec61723f22352179c397188509ee27e8c1a82a718140a993fa84c70074b6141bb8376098c23884691c99098e81884831c95084e240846f21b100b601682130ab104ee09d843d04c507ee987884c827707ec0038c3d027633348da82f08277559c66a81fb02760e5435f8693162e334466c872d04f624b449887fb00ae2f9c39182f305fa333c9d893a30f9a2e4c6658cc9079e1c347ef42fd8e5a0ac46648043085e332a179c72d0bc617846678ccb0562010a13dd56518d2185466782590bc609ea09dc26302760bc61ca8b1684c707ec0038c3c8277))))) (q (q (q (ReplayFast.packedGroup 6 0x2d8a048d4870d01022611f800700f301e404f404d8c96190419540458e261214b34403798a650ea012c7cf16c5004e03c8b27189a01345fa8d210fae004c1ba9165234e486c1428cf517461eac0128007198a0d2c4f580cd19cd00966268079164e469c67a837524361eac8b2829514520a3456d800717460a145fa8d210fae33140b2834b018227ac05284df19cd004e0268bf51a421f5c5148cb30786004c1c48387243605140a48135050a0a344a68cf50f56009468c870b05a2001c0228cc4804b1eac5148ae717462fd469087d7004a339c11d8d1d094e00da009c00706e232cc0268bf5145233144ae83e500260e7c67a87ab0112036c8ae8d1881130de44a681ac802701345fa834b1a421f5c673801319ea0244b478ba3050a2e240498db713d5004e0268bf519ce1c4469087a30f3e0dc43d283c30fae28a43d5938b22ba246c3fd8d19223a21cc38a95c7059a1bf4393943727e61fb4a908d130c2a004c36a869f2af61afc68e80892231013669087d7159226fc14e94a305221c8c67a8ce71e463bcc1c39165071a549c00394f922fe1eac05383711966302c4ae83e5009a2b4c16696a5075213249a388730ede267468e407982f608fc0038078809354f4b40865c807300e402480190172030e1cd8cbc8173006401c8049000e0e5462240b3873632e2057c74b1565006605780070031012e1ca8c4e808f1eac3d68c408033011c0578049007202cc3e787d5190620543cd85a70172030c09d801901ba5a8c0258e2f0d05037602380af016601243ea8039190620543e7879b0172030c09d80190b4e466c06e822709da07fc0ac855d081e225c33f86c103561b2439196a1087612b40468c3f19ca2f8c3d6956a81bb1f5401c8c83102a1f3c3cd80b9018604ec8cd80dd0fc21c8c38a84052d2a07fc0ac86c10876023433a40dda5aa0d6c33f85e5069e06ea061c7cf0f3600e464187d50e3631ea05cc0390a564e5c38d94b902ee4b540ac92690eae45c434c40b380f20122025c04b23ce03dc059815901723ebc0c08f8e817306140c78f6c81673f440c290368033144c00c4047809200e40238078815f012401c80b3019202bc416861301ba02e406140dd81ba2b3a064c39b198d02be02480af01770e6c65b40af809202ec11980c30166024405740bb816608fc02480bb01920e4405788150122310a057c0af047d032611f80391976205464140bb8166012401f85b50c2e18e446c88bf2b020e6c65c8091018502ce024839b047e02ec40a80b3007209840248cb71722331c65d8cb5045a1f5c12d85b50c2e1ee428988d911b622ac4668f59187626fc5f287110d5e3c6c3c493ab1b8902ee0598049017232dc65c8b91198e1eac094822d0fae02ec4df80c39eb230ea05dcb9117fe10e45f240b987360122059c23f015e02ec11f4049817202cc0248b1901774b3c21a404981661f5458b85a7165200e458f8815163a185c02485131e520bf446c88d70e4e22ac88e80bb1646225c9a38427091a12d205dc72b192a2c948ce8b20809302cc05c8815163a2ca405c80b3007202ec59187090e0e2c640248b2481772c7c58b85b10cc210d458c85130e1a0bf4592872718e211fc9a340b3817202be6418039807202bc593960f0faa16543e787bd16522c7458b85a716361e743cd87af1642110405d91950166185459286010bee1c6ca5c937f097a125c9a08bcc8177109c214971b163102e611f8007013d02ce36181be815f1f1411f80070f8a027c01cc0392c1e01e401c960f000e08fa037cbd3187e2e244c84039807201bc03cc27d2c2901be003806e807301bc01c800700f20e545be40798b2a01bc0038087233601e401c8157072a311c62186cb088201ac7ce844d1c25022e1ca8bd2810f04a40938c4080f3001c5c5406f807208fc3ea85950f9e1ef42d3879d0f5e00fc035839b197632e45c88cc7197e02d493f8441118622f445088e9119212245ec96650852330430a9341196d00e603c803f00f208fc04380c1011645ccb0780d102ee0c7c03787cf0f7a116c3ea80390c86193c0e9862d015e02cc1cd80b58d9632fa059c62d03a601e411f960f0f9e1ef403780390faa193c321845b010e0c7c06881770182022c8b980af0d962c82057c1252dbe25045948b1d164211044ef91072066083c30c8212811701e411f960f010e03440bb80c10f9e1e7c03780390faa193c3de83871eb20c5c03b8b0f0d960494586408780de01e411f80390f9e1ef4043810101f6022a043c60d00de01e411f80390faa193c3f180af010e190c06b931d0e420cda057c1f7089603d40d7407980de18349a1920304a6500c19c80792a3e089406b80f303ee08942c0409f84fa2c9a03cd34324060ce4a01825300de040456580d70ebe1d9c10e8bb30a5d01be306807901a601bc90180d501924e3416b407980f201bc29280d5018608fc3e787bd06da022a03cc0c300ed01be03c87cf0f7a030c06a806f01161f3c3de879b0faa583c306844d11722dc404f80ae81170a8474d406f80de4d0c045409f8d8245cc341408b81860354a7e4079847e030c3f8951f0a0e188c2f492d52c0604ec12992030fe211ec03b83110d82157cb1e406f8c1a03fc3f1931d24061c8c2d74039807201bc1f2875f2406554c0ec93b880df00e4037860d0f9e1e7c3f1905300f2) (ReplayFast.packedGroup 6 0x5603181350fa21e74a059377079e0f341e08d3f16ee2ff42c8801480db3bdc3ea810500c604d41bf804326ee1b6c09c88bb22fe14ac05b817506f601b406f8fa082733bd445d815a80c71f443ce813927421f543048062809b532498a864d009904e609c940b0faa1b6c6884139a81604e4386870f19c2502c8918bee82731f1c09a940b26ee33bc68a8cfb0fae14e45ce841519a104d6003940b188d049e12c86010271041e12c87d10f364ddc63e865716aa04148fa8684820b4b8c248840881f320bca8d840280874ddc082937d029a05f407c8107025a2e645d0812700862e6a093c0f9029a041c096812b15ea096430080d8820f03e40be8169029a041409187d50fa21e6c3cf940b26ee33ac5cb8127026a2c6c9e4810d1b26049c58d825919d603b440b80d908823f843f08405081254bc33a80e51a6503e60be816926fa04149bb87c701f233ac679810719d903e63e3812326fa03e40be814d020a4ddc0958b1d02be2c7a0bec169029a4df4091940b19de04b40958b9d01f22c820b4c12326e5053609193730fa21e7c0918389020a4df46259377188205340948135161a4f24a0587d10f3e0e246239377188630f403985ab188a09646c9881715e104163ea86db0fa21e7c0918389189e04145d2812d26e633da082c7d10f3e048c1c48c4f0f3a19ac07c8d2319ed03e63e8879f26ee50841258ddf081206cc082833901f24f24110801b13760da45d993f52a09057e095812300862c94a10824b07a630140d940438c2e16a4396807306b2145c021414d8fa21e7c1c4940b0faa4ddc6208c4316fa313c62385390f8e311430b85a90db6312c396952902be05f209ac7d10f3e048c1c4940b26ee021c09a8b0d1882310c6278c470366512c1138c450c2e16a431c88db119a0b8c61e41358fa21e7c0918389010e1f54a059377025a33ac67b8cef1636512c086cced0db633cc083c073199504160b4840481ff09a422a40fb8dc2117c59740ef8cf2554a065c67b07190316688844119fd02e61c481b106f24b6a059c34d17c9024e592839b1985023e0598b1a80bf2e645ca8b97088a2e7202dc395163d00ee3d6814d28aa30dca058b9b0f3a343436d8d05079e5b943eb8d0919be0854a0a870f0e1a2fb42178cde801f0f1430b87b90fae15b43168759017212ac386851701fe0314396872f0e62017c13a916f123624748d685b50b620f64439883f116208bc97f805b0a560f140e983a50076024c0eb901925ce3f4c2e687f710ae003c08682d5075900ee25584bb1ec200ec0778ec880b712ac0e983a50ada501c1a8805b0c56140c283808f03ae12ec213803b146e294c0778eb6811f023c06592e720261d8c80740cb9f9a1d8c7e5408f8ae61fdc807810503a1016e25583c5043e088c0478fa700b6041c3fb81df001e0434049869a811f074c0ea81d7040e3db41fb8efe80bf0f1405c84ab0e1a145c06287310e5e18b42b687b90c2e03fc3ac80fb280e023c116822f0452017c315821f044637041038dbe80bf140c2838dd31ba2020c02f84110195023e2b6862d01f602e42558759280e1e241e2870d0a2e0314398872f0e5a1ee430b80ff03a618ec6e188d911b6235c12481c1107222ac466911d0a06141c0bd92ff2352374c6e883d900be104424a88a5114e47ec412881b088e023c2d891e90af103ee05c84ab0a2e18b430b8759105103163ac86170f7215b431688d5018a462449889330ff6237c3b4863b026a37746eb84ff0a6203ec1648db4826b074ca0383511bb2142c315821f1b8207540eb8dbd07ee36e207fc7590dbe1cac06280ff280e3b946ec40ff9bba17ec6eb40b981fe0f1409a87590276146403985b101720bf439381892ace08da0c4c3a11a1d03fe0c4956701fd06261e28ce7026b185c3eb813506c103fe3ac813b19c201ce2d8841880d3513403482670fa21ef487d92ed157d01a62f180390bc651343e5806900e603fc82b905b08ca4164914830c81ff03fc0f08189056641ea0c4c6a72a3103fea2682b3051a559c14f90fb034901ce2f187cb00d217743168e951cae3a3c32786431c8a3a6410282950ce219e4aa98d6d00e638146f5818f098e076c2148afa80d351340de81891cae1b5c00383dd08b60e141bc837501fe38140ba8e8d00d238720c4c47720ae1b5ca8c82b320e906160f881e70fc60c4415e847a83030bcc68040458db60112085c353021505de2148176811f023c11781dc803301e436d801882ef00fc00382f116190396330842501ca14ca0b5c5cb0b8a33b20b2c80f23290146a1e805082c30e3c009415988520b92084c3c9021105162e593328273281c20441358b6609da011c7ab004504962e58238822f0d1c10541118e1a0842085c70d13310426387931a81b351342f186590ca6051c89c8c210036088c0bc409184b2182413c87810d4a44e40a3402d8cbe1c8ca5d8091005a036207ec6d72a9d03de0b387231de62d52076c13b087e1c6c1cb8cd705e2333c36d87d50f9e2f2461b8cd90b4e1e6c6668ccb17021594a5c4045808a545a075d70509821b6c68540e9a61a0aa427f8f8708a64e5c8e2931108860fb2073c2d31a95038665e838f188901963d683cd0e1e2472028c06500a103766f684631bdd036e7ac839b187502e639582fc814f38442ba8dfa814b10a4666409f86fe)) (q (ReplayFast.packedGroup 6 0x4c3415494bb08f209c4a298043147901b64c9870b142d019603f8081148a2b8c00389e11b5a1c2c38489b511762a62031d41d00c3001c456405d810601f4040932926724d2202dc9731176256a025c8ad2839011e00b8950806300c491280ce8077347c6818d0d038a346a00dc4290561005e0bd8063002e5404401401797160e54031803b002e094c622817b00f2005401c801b0bce184402e87e3008e1b5c36d867901f21082023d2cb0075006e1ca817b00f2018c00a85d3188200ec00b8253188a089c2d380390d7e006c61f8d91100e049200dc01700c605ec03c8015072a012c3eb85d3008e00ec1298c45044e169c2c88811189222ec0458be30e1601749ec401780c600ec1ca89c30812101400d8b8b02f601e4031803b0812016c00b810100c600ec0bd84090072298c2028339072a270c13d83ed169e4c9200bc06b080a05ec9318395002a526c02e8c450bae1774a8f8c9b2b124a4cb1a801680bb14642898c4b254e30fa02dc0f30309006e19c817b0eae584411081f503e605c430980f30036046406b93f5077636ca01dc39502f601e4031801516fa016c02e8757171601ac03085d30bae00ec622822d1bfd0186b4a840480bb2e2c02d817b00720e5403c8063002a01ac0329171188a01842e9803b00ba55cc62585191c1901760bd807900c6005402d8395007201ac032917100c2174c01d81a90db20a8402e8e0306be0ab4702406582f6175c2ee864b0c8a13b4621803b014e382c36b841680bb01ac1ca8b7d01160f4402d817b007201e4031801500ba175c2ee86450c9e13b46218c41007649fc70180a7118e0a9c70588411c02458419d809500dd0176035805b072a270c0bd803900f2018c00a81a922e201842e9803b1c060ab4702888300b901860bd803900f213b402ec6db072a3114ab980611895016e0bd803900f2018c00a826302ae157c2ae805b2382177402e81a922e22e2cb13829b01fe0c3427787790159018e0bd80da80bb05ec0ab855d2719016e0bd91e10aba098c2ee805b07360e546228b7d187608b43f1832908120c3c18c405b82f647842af82630bba589c1ca8c4516fa08b407e829f0631015e97e895e8023027402e8010806b00d453996ec8093172c1524043862603d4907888680775c2c0438b9702562df2014c7d7070100563ea86db000e00ec01480150faa1afc9bb8c43189e1cb461e8073188a010cab283fd125e24c462488cd0ff611ac02b8c41046a2f4a021c02926ee310c6278015187a01cc62284412816010c3008417161a115c08d806b08f9010e01486150c2e041c622403b8052001c625402980524df45108049024e00ec014937d19e64ddc67f8d1f00864be4684403b80764e4a024d37d00520e54592403b8faa1b6c014837f002a010ca0587d526ee33fc01d86770cf63354a97810500921f1c03193a302ae016a024d377281654bc00a8cff0882342417c85b1033a0afc75c403b8052502c3ea937719fe2fcc33d8cd52a5e03141439063072a16c459280631a1100a69bb8043002a00a401d940b2a5e012407687d50cee19ec52393a30f8e0dfc0ab805b072a2c7202dc4411c160afc7ca4049805200ec024837f002a0194076807300b501969bb8427002a010c3ea8ccd163a33e42e583270c2a19dca0e8b99049e08b405b403b809200a421387590f5a005402187d10f3a1f549bb806300ca041433d80ed00da089c04883cf016e5b9401d807306aa1c3466e40b7816e33e467585190b7a211205bc431021902465cc8073173501b63e8879b26ee377ca8980f7059d01969bb824b020a2d52031d377020e09640828146809300a43e8879d28161f549bb8d030cf603b4a97804900c616ac2dc8cf701222ca2031c01526ee340c076844106fe1f443cd906300960a1c5948bf704b203da024c01526ee340c3ea80ed0882502c014952f0cf61d6468685190b62418c87e828705f22fda014d3770092340c1bf80150fa21e7c3ce940b01da1104031804b165201b46868519038a346c07281fd0052425487e82b323ea3ae2031c5b10b5634349d08cf680931d6409d80150f5a01940398049016e005439687d50d7e1f443d7806301bd02de1e681870f8e2fb2031c7590e0a1c3c0d087e30c162fb2024c7d100860054220872d0eb21eb43ea86bf0f5e1e6c3ce940b0e46059c14280b700c6012406f8707026a04e416d961d158104e639182e1080e4fa4262413583565b9467840df8fae5a1442594608093005403987590fa21e7ca0583cf01be04d41e983df00920b8468387c7173d04d620183050769037e1e0818b0f8e32aa05bc72d118622f446388e90ff6447443594d72a7a1e5c1e9838308061f74a2f40658f5a00543ea86bf26ee0e5458e806d19f2146403287dd079e00c46038b9880db1f443cd9377020e096406c8409028e1f84936868480cb4ddc3ea80150e5a1f5c35f851905ea0e4c3868beb11763372031c5ab17bd0056a0580631a0a1f54a0586db00ca00546884065a816334200ad377281633ec28c87d5281604d400a8d150fae1f4435f87af0f36185c03685b105fa107c31b83d30e4e237c0328bef1a1e059cacd966880db16c412f40158faa1b6c031940b1a0a502c03680151a2204d4076806d084e04d43d687d10f3a502c9bb8cfb1a2a14642d88c9305ee1c3c60e96e51849) (ReplayFast.packedGroup 6 0x1d843f2877f15dd0216176828100fe01f47878005861600143424079a03a3fcc348901080ab0184017807f00fa020437886f900aa3c5c80e806d203201e41b590070ec22bbc5308a450c0e4e7c43a87b915890156030802f21760154042833518b9021603f807d00da3c141568f0880db13e4036405580c21be4378802f00fe01f402a8f1300f20dac802808525863f92042c3fb13e901e63bf85bb246d0116017804480ab018437c86f1005e42ec02a8045808a019a02ac07f00fa18cc02a80790efe16ec91b91991e050156303805480f32bbc30b8607273e2b1202ac62f0a2e01e402a832114a101e619089a280ab01f4040810910b6217488e8aad094a4e7c2538a9f10a60ba402a406780fe01f4040807880c301fc0408fff00ce018203cca5915b232ac4d58ad126d24c640844061acd2020403f900100c22b643f2806f87ca3fd2030c07f0102224c017802b1ff601ec3198fdb03de03c40f592c3115a132c05481f900c1019e03f80811ffe14143938893005e01fc04080670dde4b0c7ed806b0c663fec036c4c301ea14b2035c07f00fa020452c8ad9195626ac98493690f6e21e4509885f233a042456840678a0a1c9c449807f010200ac7fd80670c663f6c07892c3099602a400f84a880cf01fc041808114b22b6465589ab159a4da43858f750dd101963f28a2c805f019403d807f00fa0204303806703922924ad2878503ee3c1c16e82d9102200bc03795bd00d601ec0e4878500fe020403e8f0705b22044ad1860703ee2924036824880df08f409f84a122c501b630381c908461efc9cf85450f4e56143138375047a5622035d1c100dd019e310806b0c0e5324032807f00fa02044fa807900ce07dc78396391e160214043878500fe01f40368517094a365c78940678c0e532403589f500ce01e2042caef07aa291203cc07f01022a3c56c8cab19da2b4438687d7077e4da43d5928c80cf181ca6495a500cd01ae30394c900ca470403795a500d501be30381f72a16086416f406b80ce01ba032c82b00ca028c3038a0d00f2287c30380a300fe020c040806b13ea021404590131ff6402c1848307067e4cbcb1d819901a602847e4408b8a32145c53540858146021428b8087953e0f5451a408580fe02047fd830707e6401203cd385048e5892035d5a5017a01ac5288a5d00ba299a035c06b153e06d457589e925fe1f643d683c722e901ae4ff805d142d019e0e4806b00cd01be03f8083010229645668ad115b24d2447a887d26d20724655406b80d6144c03f808300fa02040368a6115de2b8c522870926d212dc458887a80db01fc041807d01024ca4454887300da290452e936915d501b6041807d265222a447588730e1a01fc040805d0dd6292c53387972b7d01ae03f80830102294454c8a9f152a4d2447a887d03924da451a406794ee2a1c5358a7d00ba3352032c1e703d21f8c924838d115901069d8804080933ce47b286911eb9010601b80410092554c1c683890f3e19e43e74061803e3022020c0410092554c33b867d2d190106024814f0282554c382860d1dba4b2c02081e303ce0184033806506ce4ad42f5877528ea1b048ce93c680cf1c54033806d00d6251c1a5893c80db020c03e80811d8637c46f480dd09f222cc6fb87730a5d019e041807d010256747a28df1231a0abc7994065810601f40408f491e9a37ac79f84650de256747a5406180fa02043498a4f133e29bc1e4834b0d8e4e2a020c0490282183476e955300fe01f4040806103ee3c1c3c28de104a21bc48c680411e0a0abc7844061a59601240a0860d1dba052caa9840f27024f0403085d7087e01fc0408065061645847fb8e35081a019a032c07f01063f8c71c9003032a11d2030c40f170901264569552806f01849a280368087559c509403780fe01f45138015000e010c01b8c4512a246d42f08abd14ee33b445687e3283a18144be8a8f109a4684ac04037808600dc003804900c21f8ca0e860500b624e44c68973236a25e40ac896e80b7181c3018974809300542d388ad0fc6598430280490f5a0f3c02d894b156e2a2c8da8aa514de0c6c1f48709134a0144557405b802a169c03f807d025a213441d88c10aae4ebc02d91b502ee252202dc0a5151901264f489d1139e2c348da89d502b22732021c007002d00de0038037002a169c0218cab138a292c3d687d70092019451c85d30bc228ec4a286170662016a032c9c500fe01f4a08805b915a50744b340498e1e1c344cb8047917628d2021c03700fe01f402388ad283a016c622804312be46d41e28b0d139a04a4024939b03bd016e03f807d01023fe443c887b115e20fc426897d25fe36b4387805a808f00540328ced0bc2011a032c03700ca00540368ff910f222bc97f806f0bc201e400b894880f3180c97b853f002a174c2c88717093e11a49a0969b0396043a037c0cd15150196041808100ca01b47fc887911e201bc5579349156d01be7fc8879115e4bfc478887710d20f0404180810a7e01bc5758a9f0e0e05cc375406f810602049a48a1680db00544e885d3008501960418081188a2b645668ff900c73dd49a4404393d227744ea941d001e257a01bc043143e1b6c985803700c622ec07440638cc20484afa80b10109010e0318065000e27b4021807f010236b44e040438e0a1b6c03688bb06be))) (q (q (ReplayFast.packedGroup 6 0x16016834b079601f404082fb10c220fc97e8005141a10fc50f4005805a0d2c1e5807d01020bec430883f25fa216c88e802b07ea28b450689412a7a53ac3de8a12800328b40158005006e0004004862d001a25ac00c8a61005e181404d849f1462003c52b87bf0a8a49cc1ff811d131100be006803700322984004800512d6000452892ff0e1a22a44578873005e0144518402f80fe02041e283ad0f164f9200cc037000a00344b580010e3200ac03f807d2cc2295400c8a3126160a444e481fb1ff100660288000801b0024000802b00fe020401692fd106e21cc9b4802f00664c2c02886db052200345e4801880670144522402f80fe0204004802d25fa20dc4399369107a22bc3168001010601f4994802f013627b2017c051146900b60028962801b00dc03f808125fa20dc88e887326d228ec02487ea8013000438c803700124d1452c400980020144000871900124d14655400980021f5c015800500fe01f404083bf26d221ec439883f001200343d6802d12fa0e44426899d12a233b454785e1056d00b63d6807f01024da443983bf0fae4c844ce89fe801b01fc040936910fa24d4ada8a1300021c649a2802b00663112004c71900123bac5064009a68a2b42000c03700fe02040048001001a00b45208a5d15c64da443d883f25fa10fc566402d80120004006803700fe02040168041005e010c51883c500920eaa021c7d700fe02049b480430e12011a020c07f010229149b48a60805f01fc040802f26d23bac52c402f9dd632aa016c0010106020443c887b11e220fc3768a13008200b40174041805600ce3918044805f001401b89c913c2015c21f8c44805b00ac01b919d2ac100360158005006e020c0408983130e00cc43c88f10dda284c36d87bd297e0092000c009000a020c0408001001a260c0318032801b01fc0418081001a4bf441e883711e221cc9a493691481003601b8083146229741e280490dc9000600487d701060204006934911ea23cc478884110fa22c40168033000200ba019c005006e01fc040896726d225aa016c02d006e29448918a58805b020c040934911ea21f403f93691956448c51a400d806e002403f808114822974566936910f222bc53e800d22462a52006c08300fa56ca004c005117600cc01680410012324456640098fae00140418081269223d447988f1108222c40258001192225f2000c707001a0024000807f010601f41e584b927164c9c21581df03ba1454115842d01c604c2025cc91151d01063eb80410e0e017402189728083260c54a92fd22d24bfa016c033117600ac002802d13062b8c54a94c90e3e18043018acd155e4bf4420883911c61b6c0208065028a29f2020c5a9170100b63eb802d00961c24020404b951e3bac54c40418056001403f808300fa020402094c90e3e1804301897d19da0f2c3d594112ad23114509804585225a9a020cc9115a100b600287d70056020c040802d0082010c4bc89870c2e532438f8d3500b6284c2d486d917021cf462a4043810602041e592fd107a2104478806a8083001401587050e1259844b98a8b151a2a6497e85a90db6123a016c02b000a01ec041808100821c244b98a9925fa1b6c41e802d11e21bb450940418056020c04080410dda010a020c005010601f447a88f3108222c497e897312de144c25b403391761f5c0158005006e01fc041807d010225ac52e8a510e1200bc53094c90e3e59843008a5514b250444e483750066295c3df85450f4e293c32d8513267500ce01b8159149d00be01b805d19222962015c0370055001601b8005005705845324005806e01040178005011a012c1ba816e800b27b4516800513ea0f9403f808300fa0f548048f531b9e07a403f808126d221f41df87db237100164fa83e5145a00ac00285f300fe01f44f683d500663c2a015ca2d13ea00142f989ed00fe02041ea806e800b28b44f689f5000a020401583d507ca42da002c02f00fe02040228a1300aa018400289ab1336265c9b48879115e23c4033919d1369019e041808125fe4d244d1849f13610016017804514260154030808300fa02040028cab14624674522810910b6218488e88eb1162219497f8a41093e28d2002c055008a284c015802f00fe01f404083c3075621e442f800500ce582c566870b17b60c02002c02b008a284c02a800500fa02048ce83e51e8207949c290270c6642d2035c6eb0f0e1f7a032cac317922552030c07f00fa02046018a671372292c1d5887910be04248ce8aee80ab01245164045945a01240028055008a079c01581e501020f948138f99031e46d44a04055805628b403e808100920f947a0404993ea0f544f64045805e01140358a2d00fe020430b87b714764c2452b40458d125a840158005009207941f280650e4e0204813806d216a18cc56c80450e662b32024c07d0102269c3488f2f00ca48ac7a0402b800a00bc03e90bb032e563401582eb01a2071c2fa827f0f7e1ef40bc96a1142600cc024805500ca3cc43488f5080ab3d547af8f010aea031a019c60706161f8a015c6f1283900160178061032e00bc03090bb00fe01f402a82eb05ce0bb406080d500660a049fe885314265a8403c8005010a021c348802b1e090016176828100fe01f40028f18810f4754b1090bb00fe01f404286911e0a3fbc7f58fed0616) (ReplayFast.packedGroup 6 0xd64039861519761efc0a9801b017500be0b5802e805300a42d380350b7a16ac9bb8cf8806b00a42d38ced0b624ddc675402980661d6401a87c500321b44014852b006e33b467b8cb919b6146408587d706a61c344838b6b11be185c31e8ceb07f2176c6ea9382806f1d643e280190da200a429580330076337c65b851906a600dc21394a306ce06845f483c9076100de67480371926337201dc7590f8a006436880290a5600cc28a870d085200dc01d83530046073467c965511fd00ee6638cbd192632ea01bc5db1792002c06590ee80471c34011810a806b00cc3e280190da230ec0708c410a3216f40148c3f02161c34214802391fe241c14c802280671f1400c86d12ace001c6238017161a46d401b8c4318821104014861f187d00c6a2a8149274900be2de8b1a8057030c58f402980520e7c2f081a3188a313c621940b00e6311a014d1b52ace00a46218ceb1a0633ec003829d0f561f5c3968cbb02da2faa014c02919da33dc0398cee805300ac22080288057311c6828d15000e0a7428c88cf197e2fbc483911880531eac0148c451a1a001c14e87d70e5a32f40b68bec80531d6428c8073090e00ec21380968033000400c837f005200ac01b802d8db61c6c3e784c10f36222c31a402b80521b6c01c4029aace04ec008839500522c9428c8b290032005401c87cb0d7e169c590832700e61cb430a8b1d02a62c643868030805304ec00c80110c5a46d401b802919ee347c68186d10a32559c68a803b08821c5433085bf283a026467440298022006401b813b002a169c1ca87d72ace00a430b802d00560c9c5f78cef11760564670402980221f5c00c8037236a1eb467d8cff0d9614640158beb11763bd466e805f0e1a0f3c17a401980220e3c663838f196a3d6400c8bc91976185c0148cc3233a1c6c65f80b52dee106c00683e3198100a665d87b90c2e32d4368851900e6107c65f8cc10f7a119c38a80e7112d00661c78cb51eb21b6c36b8cc3197e01cc8da8cba80230e3c1bf80111eb203844fb8cc70bc653aca2687d50f3a1e6c3d787bd197632fc65a860111a2036420b8257049a09145c880d7079e1b6c661801919725b9465b87390a2a1c3430a83568033331c6618151197e11043eb85ab04d6441465b874d068202c2008c39500222ca458f860100320f343f18723160100661ca8015162e177458d944d163a00a445d804d163200645924029872a513458e8015162e177458d85a70f5a2c04ab38b21005200bc59282ab1631004600a87ad236a00dc2f18ced1a1a00445f683cd0066342401495671a0900ce1e68ccf19f200542d3802f100a337a017c7d7086d004600a85e3006e33b466791b519f20dfc45d8cdf0022092c5cd83cf003203ac68440198fae09aa008c7d7262a342436880188003027c02180411a26027c1ca8b2706fe00bc67a8cd7008a2fd45118d21000206040088033008e0d7c68e40119452027c1e783c1174632cc12594a70c0e07240998011027e00d2023c37f19ae0e540208d13013e2c9c0178cf51446348400081810b7a01145fa8a290e4600cc68e93152a664e449c6932b044e090c12a83d3022e067c1f383ed01ae0ecc30a93592e3d00ce0198cd70082344c36587ad0eb2146402489851a31010604f8395164e00bc67a8cd70b7a01145fa80330f5a348402395331a3a1b4428c804b0802089c125863d17460dbc46c83cf10ce22fc02082b91781012e28c85bd013e00cc3d6834900821f741e783c116d62e8c65986150c422f741258322808356bc4c2804119cd011e04f8395164e01145fa8cd700661eb4023824307c24c540258cb31a3a0d241e086d12b5e4cac6734047813e28a40228bf51a42335c01987ad00a20d741af80471a3a34643688519130a0f3c77a8ba280a30f4c04f8395164e28a40228bf506fe34840178cf50096092c12a8ba3008e4bac0c085450e464cac34783af052d012e204809e8087010c6854049808a2fd402586611a3a0334673870d00923482025c3cf2b4a2e8a024c37f1a3a344c04f80431a161eb417a82ef0a2e06040bf8ce6808f1d2c057967d2df101160238d0b013e011468e83cd00660e54593802f19ea335c38d941d17460fc44028ce6808f010c04f4045813e010c6858033087a00ae3d686d10a3200aa021c0330f5a010c5d183cf087e347466b86010da234849c68bf5069a058c1c9872b1a31010e1ca8b2704b20dfc01983731562060467a8cd7008610fc68e40438da200643e68ce68083033468c40378bc20052017c603005e2e8c8d5824b0372050c778402f805e00ce3eb8d20805f180c9c68cd70506342c3d6853f17ea00bc9c996e5084e30bc673402f97ea0a0c2b48d0b079e335c3d685d503023bec67383e91a4100b66798d1f1a22286c000402b879a0d345404019ab02145413581cf1185003eb828d0a801b003c15a82a7001a41b2007d0ad05820b2c163904d1cf249b483f400180020e62006c115215a49b419e40098716302497240058fae10ca000c005073a0002002c9f5000e00041cb89c08003000401b89f4800300044c9802d079600ac03e808106960014142800d0012042417f870b143e4c2c50b400d800a0a1c142802d005608c41158a0d138202ac4a04005869600b41e5807d01020bec004822b000900260168861107e0f2c03f807d03b9)) (q (ReplayFast.packedGroup 5 0x941868007000a10fc1b34025800a008c01c82850cf60a44012843f00090096003809306ce01a41a980b2803b559c100400b800e0f94002944d0046009c3e8879d0f7a006c9d085432a2254bc00585b901f62c545908363007a1104469801d2a36047a00dc0050fa21e7c003944d0046009c00d808e804700142f185cf0a9e4ed200ece9f05664212007c005001e001c0648b29178a3484a2694eb0bc600c4681879f19ee006e2d5800b0711003e62782890031001600787c5003200146278005001e006c00380c91a3e331c594919d1a2a1b2c38d86db0f9e2f244df96f706b61e6c6818bf72972110400e4005801e006c0118025005200146848cbd233a3414365919d0e361b6c3e78bc9137e5bdc1ad879b13962fb4a5c801da12e0d2c15990cd25c63af2002c00f004a00a40188023003600142ed8a97198633cc2de800b236232c41ea801c800b003c01280290062008c00d802b19fe33ac65d8a09233a1c6c36d861b001a1eaca0e87cf137e0a141de861517321e6c5f594b9000a337430293410bee262c228402b801e009401480310046006c30b800d198633cc19683b7024646c4658400da33a1c6c36d87cf2dee00343ce879b063a0f8c1a894b92ba2262c23940298046003c00d80390db6024a013cb1d073632ea012c023001e1f1400c801b01c2312c8ce8c470f6e005c58686db17921f540128c430b4e17843cd8617088205946204023801e1f1400c801b000e005400b8b0d18961784016400f8036000400986d3004e1ec40148007001e38840ae93910f92243448a88df00564c549958022805700045be80130fae1ea45e98add0d5e3124066828e8053000400980270fae1b4c1ce87a90036330c5b18193197a4e4424c85c9025e2f94a36890d0d5e033415140278002004c5e280010026001c144402388260a3a00dc01b0046001c0008013004e0a22000c3970001009e00d8023000e003c28c808907de05ec3688013137a1ea40ae87b10f9201644868913121631243fd911d083a185c0c0854526ae0a3c013870d02220aecb24872717a6227461c402380361b4404f8b6300262f141ce84990f6232f45f285190b921c3c1a689fc80371f1400c80330036008c2f080312816313c0708c4700e647046214023803600cc01c802b0dae008c1cd85cb198e32fc19380730c2a32ec8cf938f1131008e019802b00721b5c00d8b21165201cc8e08b1c803700cc3688029007200ac36b8519005e023c3d5801b162a12045908b290fae0d64039872d0c2a2c740b687bf1602054ca518b19084e008a00dc0330052023c015802f0a3200e436b86d10eb20e6c6638cbf02a2) (q (ReplayFast.packedGroup 4 0x2621f86db199e2f246668617001900160008c3d00070e5c00c4001800a18b40078003002e0004a268011161a4ed4a7585e30d7e1e743de8015188e30ec0058009049a183406c400b988631243998b4b07fa23a447086151262240430093f30ca217dc1ea850f1872060c2aa8c4a8013000c002862d001e00040088017161a178c00a8c3b289a310ca7587bd188e11043cd879d276a1afc4e187d70c02234420b80d904ae091406b8e65087e1c54625818d2c3a0d4c61f8dc72b5d0006001800f0fae0014044800116c631343698601050610fc9c68c411c422f4c2e1834d0e1e51b439a890d1892040c5f08b7c8007003c3eb800506fe001c001808900260e7436987b10326002400581412a4e486c126860d06f20ddc977804f102e02e4136400b800e27dc605843f004212646dd8295051a2f9409b870f12a62802004c37f002602240038375236246cc8d38123140210fc9cc85c31b762f945ff870f00e1000e01180390006002c8b2867b0006002c8b291b100a600140118039001204f400d81550f9619c408940098006002c8b28005004603bc01c400380460014a268007102e01dca808adf148e01d48f0921129e65aa405f801f089e00240018af507362e42005c0050046002c012801d22460e1c1c687a302ce4ec42f2401d803a) (ReplayFast.packedGroup 1 0x1800900260e740008cb5000e0012004c00b00023364004813a801700140008007007d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32032 : (runProg 6 (evenMask 217) (s32032,get4 s32032 0) p32032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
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
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 36] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6505 := (m.poolC false [23, 34] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h46 h64 h84 h91 h94 h100 h109 h114 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u45 := (R u109 Z2295 109)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s32032 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,Z7342,(R u1 Z4 1)⟩,⟨(R u7 Z710 7),(R (R Z4328 u27 27) u91 91),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1653 u92 92) u94 94),Z5233,(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6734,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3611,Z7586,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z856 65),(R Z4504 u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1836,Z5377,Z1836,Z1836⟩,⟨(R (R u114 Z2608 114) u122 122),Z6821,(R (R u114 Z2608 114) u122 122),(R (R u114 Z2608 114) u122 122)⟩⟩,⟨⟨(R u71 Z370 71),Z3828,Z7825,(R u71 Z370 71)⟩,⟨Z1101,(R (R Z4769 u27 27) u91 91),Z1101,Z1101⟩,⟨(R u71 Z2016 71),(R (R Z5479 u27 27) u91 91),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2770 u125 125),Z6916,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u28 Z549 28),Z4104,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1300 28),(R Z4940 u100 100),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2219,Z5747,Z2219,Z2219⟩,⟨(R Z2929 u128 128),Z7067,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3420,Z7416,(R u65 Z24 65)⟩,⟨(R u71 Z748 71),(R (R Z4360 u27 27) u91 91),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),Z5265,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u109 Z2429 109),Z6756,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨Z290,Z3656,Z7623,Z290⟩,⟨(R (R Z968 u84 84) u91 91),(R Z4552 u127 127),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u109 Z1908 109),(R Z5417 u127 127),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2646,Z6851,Z2646,Z2646⟩⟩,⟨⟨Z436,Z3876,Z436,Z436⟩,⟨(R u7 Z1132 7),(R (R Z4808 u27 27) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2055,(R (R (R Z5508 u27 27) u91 91) u127 127),Z2055,Z2055⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6938,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨Z576,(R Z4208 u100 100),Z576,Z576⟩,⟨(R u28 (R u20 Z1414 20) 28),(R (R Z4963 u27 27) u91 91),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨Z2239,Z5807,Z2239,Z2239⟩,⟨(R u121 Z2961 121),Z7163,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3458,Z7492,(R u1 Z42 1)⟩,⟨Z788,Z4407,Z788,Z788⟩,⟨Z1773,(R (R Z5317 u27 27) u91 91),Z1773,Z1773⟩,⟨Z2484,Z6779,Z2484,Z2484⟩⟩,⟨⟨(R u71 Z321 71),Z3710,Z7701,(R u71 Z321 71)⟩,⟨(R u28 (R u20 Z985 20) 28),Z4604,(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨Z1953,(R (R Z5439 u27 27) u91 91),Z1953,Z1953⟩,⟨Z2671,Z6869,Z2671,Z2671⟩⟩,⟨⟨Z478,(R (R Z3991 u27 27) u91 91),Z478,Z478⟩,⟨(R u71 Z1171 71),(R Z4846 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R Z5665 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2854,Z6973,Z2854,Z2854⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z4255 u27 27) u91 91),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u62 Z1507 62),Z5016,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2255,Z6273,Z2255,Z2255⟩,⟨(R u121 Z3058 121),Z7261,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3533,Z7547,(R u71 (R u65 Z115 65) 71)⟩,⟨Z807,Z4459,Z807,Z807⟩,⟨Z1820,(R Z5352 u100 100),Z1820,Z1820⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6802,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u7 Z338 7),Z3763,Z7787,(R u7 Z338 7)⟩,⟨Z1058,(R Z4708 u127 127),Z1058,Z1058⟩,⟨Z1976,(R (R Z5459 u27 27) u91 91),Z1976,Z1976⟩,⟨Z2729,Z6887,Z2729,Z2729⟩⟩,⟨⟨Z497,Z4060,Z497,Z497⟩,⟨Z1224,Z4887,Z1224,Z1224⟩,⟨Z2180,(R Z5702 u100 100),Z2180,Z2180⟩,⟨Z2888,Z7028,Z2888,Z2888⟩⟩,⟨⟨(R Z678 u46 46),Z4303,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1582,(R Z5207 u127 127),Z1582,Z1582⟩,⟨Z2284,Z6715,Z2284,Z2284⟩,⟨(R u126 Z3207 126),Z7300,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3372,Z7364,(R u1 Z12 1)⟩,⟨(R u7 Z719 7),(R (R Z4336 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1658 u92 92) u94 94) u128 128),(R Z5246 u127 127),(R (R (R Z1658 u92 92) u94 94) u128 128),(R (R (R Z1658 u92 92) u94 94) u128 128)⟩,⟨(R u126 Z2386 126),Z6740,(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3620,Z7605,(R u71 (R u65 Z232 65) 71)⟩,⟨Z895,(R (R Z4512 u100 100) u127 127),Z895,Z895⟩,⟨Z1842,Z5398,Z1842,Z1842⟩,⟨Z2613,Z6827,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z392 1),Z3854,Z7834,(R u1 Z392 1)⟩,⟨Z1108,Z4781,Z1108,Z1108⟩,⟨(R u71 Z2022 71),(R (R Z5491 u27 27) u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 Z2780 62),Z6921,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u28 Z554 28),Z4112,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z4948,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2223,Z5754,Z2223,Z2223⟩,⟨(R u57 Z2936 57),Z7074,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3428,Z7428,(R u65 Z28 65)⟩,⟨Z762,(R (R Z4364 u27 27) u91 91),Z762,Z762⟩,⟨Z1723,Z5275,Z1723,Z1723⟩,⟨(R u109 Z2440 109),Z6761,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨Z296,Z3671,Z7628,Z296⟩,⟨(R u20 Z973 20),Z4562,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1920,(R (R Z5422 u27 27) u91 91),Z1920,Z1920⟩,⟨Z2651,Z6856,Z2651,Z2651⟩⟩,⟨⟨Z453,Z3880,Z453,Z453⟩,⟨(R u7 Z1141 7),(R (R (R Z4812 u27 27) u91 91) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2072,(R (R Z5531 u100 100) u127 127),Z2072,Z2072⟩,⟨Z2826,Z6942,Z2826,Z2826⟩⟩,⟨⟨Z583,Z4220,Z583,Z583⟩,⟨Z1469,(R Z4967 u100 100),Z1469,Z1469⟩,⟨Z2243,Z5848,Z2243,Z2243⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7185,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3472,Z7496,(R u65 Z64 65)⟩,⟨Z795,Z4416,Z795,Z795⟩,⟨Z1789,(R (R Z5323 u27 27) u91 91),Z1789,Z1789⟩,⟨Z2491,Z6785,Z2491,Z2491⟩⟩,⟨⟨(R u71 Z326 71),Z3716,Z7713,(R u71 Z326 71)⟩,⟨(R u20 Z989 20),Z4616,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1957,(R (R (R Z5443 u27 27) u91 91) u100 100),Z1957,Z1957⟩,⟨(R u20 Z2675 20),Z6875,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨Z482,Z4007,Z482,Z482⟩,⟨Z1182,Z4856,Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R (R Z5671 u100 100) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2863,Z6984,Z2863,Z2863⟩⟩,⟨⟨(R u109 Z635 109),Z4263,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u62 Z1515 62),(R Z5041 u127 127),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2259,Z6513,Z2259,Z2259⟩,⟨(R Z3092 u64 64),Z7267,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3566,Z7562,Z141⟩,⟨Z811,(R Z4468 u127 127),Z811,Z811⟩,⟨Z1824,(R Z5359 u100 100),Z1824,Z1824⟩,⟨(R u121 Z2547 121),Z6806,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3789,Z7799,(R u7 Z342 7)⟩,⟨Z1072,Z4716,Z1072,Z1072⟩,⟨(R u7 Z1986 7),(R (R (R Z5463 u27 27) u91 91) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2743,Z6892,Z2743,Z2743⟩⟩,⟨⟨(R Z517 u27 27),Z4068,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R Z1231 u84 84),Z4901,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2187 u122 122),(R (R Z5706 u100 100) u127 127),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z2902 u64 64),Z7044,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨Z687,(R Z4311 u127 127),Z687,Z687⟩,⟨(R Z1603 u127 127),(R (R Z5211 u27 27) u91 91),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2292 u100 100),Z6719,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R Z3233 u64 64),Z7307,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3382,Z7380,(R u1 Z16 1)⟩,⟨(R u7 Z725 7),(R (R Z4350 u27 27) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5253 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2393 126),Z6745,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨Z263,Z3642,Z7612,Z263⟩,⟨(R u114 Z908 114),Z4528,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R Z1893 u45 45),(R Z5402 u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2632,Z6832,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z418 65),Z3861,Z7846,(R u65 Z418 65)⟩,⟨Z1118,Z4794,Z1118,Z1118⟩,⟨Z2035,(R (R Z5500 u27 27) u91 91),Z2035,Z2035⟩,⟨(R u62 Z2792 62),Z6926,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u28 Z560 28),Z4192,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1406 28),(R (R Z4953 u27 27) u91 91),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2230,Z5772,Z2230,Z2230⟩,⟨(R u57 Z2940 57),Z7078,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3446,Z7469,(R u65 Z32 65)⟩,⟨Z774,Z4371,Z774,Z774⟩,⟨(R u114 Z1744 114),Z5308,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨Z2461,Z6765,Z2461,Z2461⟩⟩,⟨⟨(R u7 Z309 7),Z3677,Z7632,(R u7 Z309 7)⟩,⟨(R u20 Z977 20),Z4580,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1931,(R (R Z5428 u27 27) u91 91),Z1931,Z1931⟩,⟨Z2659,Z6860,Z2659,Z2659⟩⟩,⟨⟨Z464,Z3884,Z464,Z464⟩,⟨(R u7 Z1148 7),Z4833,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2080,Z5612,Z2080,Z2080⟩,⟨Z2834,Z6962,Z2834,Z2834⟩⟩,⟨⟨(R Z593 u92 92),Z4239,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1485,(R Z4979 u100 100),Z1485,Z1485⟩,⟨Z2247,(R Z5870 u127 127),Z2247,Z2247⟩,⟨(R u57 Z3019 57),Z7198,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,Z7500,(R u65 Z68 65)⟩,⟨Z799,Z4427,Z799,Z799⟩,⟨Z1803,(R Z5340 u100 100),Z1803,Z1803⟩,⟨(R Z2501 u128 128),Z6791,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z3754,Z7723,(R u71 Z330 71)⟩,⟨Z1032,Z4663,Z1032,Z1032⟩,⟨Z1965,(R (R (R Z5449 u27 27) u91 91) u100 100),Z1965,Z1965⟩,⟨(R u20 Z2685 20),Z6879,(R u20 Z2685 20),(R u20 Z2685 20)⟩⟩,⟨⟨Z486,Z4023,Z486,Z486⟩,⟨Z1198,Z4861,Z1198,Z1198⟩,⟨(R Z2159 u46 46),(R Z5688 u100 100),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z2874,Z7002,Z2874,Z2874⟩⟩,⟨⟨Z646,Z4275,Z646,Z646⟩,⟨(R u62 Z1520 62),(R Z5056 u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2269,Z6633,Z2269,Z2269⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),Z7283,(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3586,Z7571,(R Z189 u100 100)⟩,⟨(R u65 Z840 65),(R Z4476 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1828,Z5363,Z1828,Z1828⟩,⟨(R u114 Z2590 114),Z6811,(R u114 Z2590 114),(R u114 Z2590 114)⟩⟩,⟨⟨(R u71 Z362 71),Z3806,Z7810,(R u71 Z362 71)⟩,⟨Z1076,(R Z4732 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1993 7),(R (R Z5469 u27 27) u91 91),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2755,Z6896,Z2755,Z2755⟩⟩,⟨⟨(R Z540 u91 91),(R Z4076 u100 100),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1235,Z4924,Z1235,Z1235⟩,⟨Z2196,Z5715,Z2196,Z2196⟩,⟨Z2914,Z7055,Z2914,Z2914⟩⟩,⟨⟨Z696,(R (R Z4317 u27 27) u91 91),Z696,Z696⟩,⟨(R u28 Z1607 28),(R (R Z5218 u27 27) u91 91),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u109 Z2330 109),Z6725,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3321,Z7328,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3388,Z7389,(R u65 Z20 65)⟩,⟨(R u71 Z740 71),(R (R Z4356 u27 27) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1695 65),(R (R Z5257 u100 100) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2418,Z6750,Z2418,Z2418⟩⟩,⟨⟨Z270,Z3649,Z7617,Z270⟩,⟨(R Z943 u27 27),Z4543,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1900,Z5413,Z1900,Z1900⟩,⟨Z2642,Z6836,Z2642,Z2642⟩⟩,⟨⟨(R u65 Z427 65),Z3868,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1126 u94 94),(R (R Z4802 u27 27) u91 91),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2047,(R (R Z5504 u27 27) u91 91),Z2047,Z2047⟩,⟨(R u126 Z2807 126),Z6931,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u28 Z565 28),Z4200,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1410 28),(R (R Z4957 u27 27) u91 91),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2235,Z5784,Z2235,Z2235⟩,⟨(R u57 Z2947 57),Z7109,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3452,Z7481,(R u1 Z38 1)⟩,⟨Z783,Z4383,Z783,Z783⟩,⟨(R u114 Z1757 114),(R (R Z5313 u27 27) u91 91),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6773,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z3691,Z7662,(R u7 Z317 7)⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z4588 u127 127),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R Z1949 u46 46),(R (R Z5433 u27 27) u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2663,Z6865,Z2663,Z2663⟩⟩,⟨⟨Z472,Z3975,Z472,Z472⟩,⟨(R u71 Z1163 71),(R Z4840 u100 100),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z5659 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2848,Z6968,Z2848,Z2848⟩⟩,⟨⟨(R Z598 u92 92),(R Z4251 u127 127),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z4999 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2251,Z6081,Z2251,Z2251⟩,⟨(R u57 Z3030 57),Z7223,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3525,Z7515,(R u7 (R u1 Z89 1) 7)⟩,⟨Z803,Z4443,Z803,Z803⟩,⟨(R Z1815 u100 100),Z5347,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R Z2506 u128 128),Z6798,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨Z334,Z3759,Z7777,Z334⟩,⟨Z1051,(R Z4671 u127 127),Z1051,Z1051⟩,⟨Z1972,(R (R (R (R Z5453 u27 27) u91 91) u100 100) u127 127),Z1972,Z1972⟩,⟨Z2697,Z6883,Z2697,Z2697⟩⟩,⟨⟨Z490,(R Z4046 u127 127),Z490,Z490⟩,⟨Z1212,Z4872,Z1212,Z1212⟩,⟨Z2166,(R Z5698 u100 100),Z2166,Z2166⟩,⟨Z2878,Z7012,Z2878,Z2878⟩⟩,⟨⟨Z657,Z4288,Z657,Z657⟩,⟨Z1569,Z5201,Z1569,Z1569⟩,⟨Z2275,Z6685,Z2275,Z2275⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7294,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3594,Z7582,(R (R Z193 u84 84) u100 100)⟩,⟨(R u65 Z849 65),(R Z4488 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1832,Z5370,Z1832,Z1832⟩,⟨(R u114 Z2599 114),Z6815,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u71 Z366 71),Z3824,Z7821,(R u71 Z366 71)⟩,⟨Z1088,(R Z4739 u100 100),Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R (R Z5474 u27 27) u91 91),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2764,Z6900,Z2764,Z2764⟩⟩,⟨⟨(R Z545 u91 91),Z4087,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u121 Z1271 121),Z4933,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,(R Z5724 u127 127),Z2212,Z2212⟩,⟨Z2923,Z7061,Z2923,Z2923⟩⟩,⟨⟨(R Z703 u94 94),(R (R (R Z4322 u27 27) u91 91) u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u28 Z1618 28),Z5222,(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6730,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3328,Z7337,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3353,Z7347,(R u1 Z5 1)⟩,⟨(R u7 Z713 7),(R (R Z4330 u27 27) u91 91),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5234 u127 127),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z6735,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3613,Z7587,(R u7 (R u1 Z207 1) 7)⟩,⟨Z859,(R Z4508 u100 100),Z859,Z859⟩,⟨Z1837,Z5379,Z1837,Z1837⟩,⟨(R (R u114 Z2610 114) u122 122),Z6822,(R (R u114 Z2610 114) u122 122),(R (R u114 Z2610 114) u122 122)⟩⟩,⟨⟨Z386,Z3829,Z7828,Z386⟩,⟨Z1102,Z4771,Z1102,Z1102⟩,⟨(R u71 Z2018 71),(R (R (R Z5480 u27 27) u91 91) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2771 u125 125),Z6917,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z551,Z4107,Z551,Z551⟩,⟨Z1313,Z4941,Z1313,Z1313⟩,⟨Z2220,Z5748,Z2220,Z2220⟩,⟨(R Z2930 u128 128),Z7069,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3424,Z7419,(R u65 Z25 65)⟩,⟨(R u71 Z749 71),(R (R Z4361 u27 27) u91 91),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),Z5266,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2432,Z6757,Z2432,Z2432⟩⟩,⟨⟨Z293,Z3663,Z7624,Z293⟩,⟨(R Z969 u91 91),Z4554,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1909,(R (R Z5418 u27 27) u91 91),Z1909,Z1909⟩,⟨Z2647,Z6852,Z2647,Z2647⟩⟩,⟨⟨Z440,Z3877,Z440,Z440⟩,⟨(R u7 Z1135 7),(R (R Z4809 u27 27) u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2059,(R Z5520 u127 127),Z2059,Z2059⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6939,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨Z577,Z4211,Z577,Z577⟩,⟨(R u28 (R Z1417 u27 27) 28),(R (R Z4964 u27 27) u91 91),(R u28 (R Z1417 u27 27) 28),(R u28 (R Z1417 u27 27) 28)⟩,⟨Z2240,Z5811,Z2240,Z2240⟩,⟨(R u121 Z2962 121),Z7168,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3469,Z7493,(R u1 Z44 1)⟩,⟨Z790,Z4408,Z790,Z790⟩,⟨Z1779,(R (R Z5318 u27 27) u91 91),Z1779,Z1779⟩,⟨Z2485,Z6780,Z2485,Z2485⟩⟩,⟨⟨(R u71 Z322 71),Z3712,Z7705,(R u71 Z322 71)⟩,⟨(R u20 Z986 20),Z4607,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1954,(R (R Z5440 u27 27) u91 91),Z1954,Z1954⟩,⟨Z2672,Z6870,Z2672,Z2672⟩⟩,⟨⟨Z479,(R (R Z3992 u27 27) u91 91),Z479,Z479⟩,⟨(R u71 Z1172 71),(R Z4847 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R Z5667 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2855,Z6975,Z2855,Z2855⟩⟩,⟨⟨(R u109 Z629 109),(R (R Z4256 u27 27) u91 91),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u62 Z1509 62),Z5017,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2256,Z6329,Z2256,Z2256⟩,⟨(R (R Z3069 u91 91) u127 127),Z7262,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3534,Z7548,(R u71 (R u65 Z125 65) 71)⟩,⟨Z808,Z4460,Z808,Z808⟩,⟨Z1821,(R Z5353 u100 100),Z1821,Z1821⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6803,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u7 Z339 7),Z3764,Z7789,(R u7 Z339 7)⟩,⟨Z1064,Z4711,Z1064,Z1064⟩,⟨Z1977,(R (R Z5460 u27 27) u91 91),Z1977,Z1977⟩,⟨Z2735,Z6888,Z2735,Z2735⟩⟩,⟨⟨Z506,(R (R Z4063 u27 27) u91 91),Z506,Z506⟩,⟨Z1228,(R Z4888 u127 127),Z1228,Z1228⟩,⟨(R Z2183 u122 122),(R Z5703 u100 100),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z2890,Z7032,Z2890,Z2890⟩⟩,⟨⟨Z679,Z4304,Z679,Z679⟩,⟨(R Z1600 u91 91),(R (R Z5208 u27 27) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2287,Z6716,Z2287,Z2287⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7301,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3373,Z7365,(R u1 Z13 1)⟩,⟨(R u7 Z720 7),(R (R Z4342 u27 27) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,(R Z5247 u100 100),Z1659,Z1659⟩,⟨(R u126 Z2388 126),Z6741,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3632,Z7607,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u114 Z897 114),Z4515,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨Z1844,Z5399,Z1844,Z1844⟩,⟨Z2619,Z6828,Z2619,Z2619⟩⟩,⟨⟨(R u1 Z398 1),Z3858,Z7835,(R u1 Z398 1)⟩,⟨Z1112,Z4782,Z1112,Z1112⟩,⟨(R u71 Z2023 71),(R (R Z5492 u27 27) u91 91),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 Z2781 62),Z6923,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z555,Z4116,Z555,Z555⟩,⟨(R (R Z1339 u94 94) u122 122),Z4950,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2224,Z5757,Z2224,Z2224⟩,⟨(R u57 Z2937 57),Z7075,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3430,Z7440,(R u65 Z29 65)⟩,⟨Z770,(R (R (R Z4366 u27 27) u91 91) u127 127),Z770,Z770⟩,⟨(R Z1735 u50 50),(R Z5276 u127 127),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2452 u127 127),Z6762,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨Z297,Z3672,Z7629,Z297⟩,⟨(R u20 Z974 20),Z4564,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1924,(R (R Z5424 u27 27) u91 91),Z1924,Z1924⟩,⟨Z2655,Z6857,Z2655,Z2655⟩⟩,⟨⟨Z456,Z3881,Z456,Z456⟩,⟨(R u7 Z1143 7),(R Z4814 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2077 u100 100),Z5533,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z2827,Z6946,Z2827,Z2827⟩⟩,⟨⟨Z585,Z4227,Z585,Z585⟩,⟨Z1471,Z4969,Z1471,Z1471⟩,⟨Z2244,Z5850,Z2244,Z2244⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7193,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3483,Z7497,(R u65 Z65 65)⟩,⟨Z796,(R Z4419 u127 127),Z796,Z796⟩,⟨Z1790,(R (R Z5324 u27 27) u91 91),Z1790,Z1790⟩,⟨Z2493,Z6786,Z2493,Z2493⟩⟩,⟨⟨(R u71 Z327 71),Z3718,Z7714,(R u71 Z327 71)⟩,⟨(R u28 (R u20 Z990 20) 28),Z4656,(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨Z1960,(R (R (R Z5444 u27 27) u91 91) u100 100),Z1960,Z1960⟩,⟨(R u20 Z2676 20),Z6876,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨Z483,Z4011,Z483,Z483⟩,⟨(R u20 Z1193 20),Z4857,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5673 u100 100),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2864,Z6985,Z2864,Z2864⟩⟩,⟨⟨(R u109 Z638 109),Z4264,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u62 Z1516 62),Z5049,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2260,Z6515,Z2260,Z2260⟩,⟨Z3105,Z7273,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3570,Z7563,(R u20 Z161 20)⟩,⟨(R u1 Z814 1),(R Z4471 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1825,(R Z5360 u100 100),Z1825,Z1825⟩,⟨(R u121 Z2548 121),Z6807,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3801,Z7801,(R u7 Z343 7)⟩,⟨Z1073,(R Z4719 u127 127),Z1073,Z1073⟩,⟨(R u7 Z1987 7),(R (R Z5464 u27 27) u91 91),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2744,Z6893,Z2744,Z2744⟩⟩,⟨⟨(R Z518 u27 27),Z4071,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1232,(R Z4903 u127 127),Z1232,Z1232⟩,⟨(R Z2188 u122 122),(R (R Z5707 u100 100) u127 127),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R Z2904 u64 64),Z7046,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z689,(R Z4312 u127 127),Z689,Z689⟩,⟨(R (R Z1604 u91 91) u127 127),(R (R Z5213 u27 27) u91 91),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R Z2293 u100 100),Z6720,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R Z3234 u64 64),Z7321,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3384,Z7383,(R u1 Z17 1)⟩,⟨(R u71 Z733 71),(R (R Z4351 u27 27) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1689 65),(R Z5254 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2394 126),Z6746,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z267,Z3644,Z7613,Z267⟩,⟨(R u114 Z909 114),Z4536,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1894,Z5409,Z1894,Z1894⟩,⟨Z2634,Z6833,Z2634,Z2634⟩⟩,⟨⟨(R u65 Z421 65),Z3862,Z7847,(R u65 Z421 65)⟩,⟨Z1121,(R (R Z4799 u27 27) u91 91),Z1121,Z1121⟩,⟨Z2041,(R (R Z5501 u27 27) u91 91),Z2041,Z2041⟩,⟨(R u126 Z2800 126),Z6927,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u28 Z562 28),(R (R Z4195 u27 27) u91 91),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1407 28),(R (R (R Z4954 u27 27) u91 91) u100 100),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2232,(R Z5773 u127 127),Z2232,Z2232⟩,⟨(R u57 Z2943 57),Z7081,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3447,Z7472,(R u65 Z33 65)⟩,⟨Z777,Z4372,Z777,Z777⟩,⟨(R u114 Z1746 114),(R Z5309 u127 127),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨Z2463,Z6766,Z2463,Z2463⟩⟩,⟨⟨(R u7 Z312 7),Z3679,Z7639,(R u7 Z312 7)⟩,⟨(R u28 (R u20 Z978 20) 28),Z4582,(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨Z1937,(R (R Z5429 u27 27) u91 91),Z1937,Z1937⟩,⟨Z2660,Z6861,Z2660,Z2660⟩⟩,⟨⟨Z467,Z3885,Z467,Z467⟩,⟨(R u7 Z1149 7),Z4835,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2081 u100 100),Z5636,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2836,Z6965,Z2836,Z2836⟩⟩,⟨⟨(R Z595 u92 92),Z4240,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1487,Z4981,Z1487,Z1487⟩,⟨Z2248,(R Z5871 u127 127),Z2248,Z2248⟩,⟨(R u57 Z3020 57),Z7200,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,Z7508,(R u65 Z69 65)⟩,⟨Z800,Z4428,Z800,Z800⟩,⟨Z1805,Z5341,Z1805,Z1805⟩,⟨(R Z2503 u128 128),Z6793,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z3756,Z7728,(R u71 Z331 71)⟩,⟨Z1044,Z4664,Z1044,Z1044⟩,⟨Z1966,(R (R (R Z5450 u27 27) u91 91) u100 100),Z1966,Z1966⟩,⟨(R u20 Z2686 20),Z6880,(R u20 Z2686 20),(R u20 Z2686 20)⟩⟩,⟨⟨Z487,Z4030,Z487,Z487⟩,⟨(R u20 Z1200 20),Z4864,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2160,(R Z5689 u100 100),Z2160,Z2160⟩,⟨(R Z2875 u127 127),Z7003,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z652,Z4276,Z652,Z652⟩,⟨Z1553,(R (R Z5193 u27 27) u91 91),Z1553,Z1553⟩,⟨Z2271,Z6653,Z2271,Z2271⟩,⟨(R (R Z3121 u92 92) u122 122),Z7284,(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3589,Z7576,(R (R Z190 u84 84) u100 100)⟩,⟨(R u65 Z843 65),(R Z4478 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,Z5366,Z1829,Z1829⟩,⟨(R u114 Z2593 114),Z6812,(R u114 Z2593 114),(R u114 Z2593 114)⟩⟩,⟨⟨(R u71 Z363 71),Z3808,Z7813,(R u71 Z363 71)⟩,⟨Z1077,Z4734,Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R (R Z5470 u27 27) u91 91),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2757,Z6897,Z2757,Z2757⟩⟩,⟨⟨Z541,Z4079,Z541,Z541⟩,⟨(R u57 Z1242 57),(R Z4925 u100 100),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2198,(R Z5716 u127 127),Z2198,Z2198⟩,⟨Z2916,Z7056,Z2916,Z2916⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4318 u27 27) u91 91),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u28 Z1611 28),(R (R Z5219 u27 27) u91 91),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u109 Z2336 109),Z6726,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3323,Z7329,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3390,Z7394,(R u65 Z21 65)⟩,⟨(R u71 Z742 71),(R (R Z4357 u27 27) u91 91),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),Z5258,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2423 u45 45),Z6751,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨Z286,Z3651,Z7619,Z286⟩,⟨(R (R Z964 u84 84) u91 91),Z4544,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u109 Z1902 109),(R Z5414 u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨Z2643,Z6837,Z2643,Z2643⟩⟩,⟨⟨(R u65 Z428 65),Z3873,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1127 u94 94),(R (R Z4803 u27 27) u91 91),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2048,(R (R (R Z5505 u27 27) u91 91) u127 127),Z2048,Z2048⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6933,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u28 Z566 28),Z4203,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 (R u20 Z1411 20) 28),(R (R Z4959 u27 27) u91 91),(R u28 (R u20 Z1411 20) 28),(R u28 (R u20 Z1411 20) 28)⟩,⟨Z2236,(R Z5788 u127 127),Z2236,Z2236⟩,⟨(R u121 Z2955 121),Z7114,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3454,Z7484,(R u1 Z39 1)⟩,⟨Z784,Z4387,Z784,Z784⟩,⟨(R u114 Z1758 114),(R (R Z5314 u27 27) u91 91),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6774,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),Z3696,Z7668,(R u71 Z318 71)⟩,⟨(R u20 Z982 20),Z4594,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1950 u46 46),(R (R Z5434 u27 27) u91 91),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2664,Z6866,Z2664,Z2664⟩⟩,⟨⟨Z473,Z3976,Z473,Z473⟩,⟨(R u71 Z1165 71),(R Z4842 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2093 57),(R Z5661 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2850,Z6969,Z2850,Z2850⟩⟩,⟨⟨Z599,(R Z4252 u127 127),Z599,Z599⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5000 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2252,Z6147,Z2252,Z2252⟩,⟨(R u57 Z3032 57),Z7225,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3527,Z7517,(R u7 (R u1 Z99 1) 7)⟩,⟨Z804,Z4444,Z804,Z804⟩,⟨(R Z1816 u100 100),Z5348,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2507,Z6799,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z335 7),Z3760,Z7778,(R u7 Z335 7)⟩,⟨Z1053,Z4696,Z1053,Z1053⟩,⟨Z1973,(R (R Z5454 u27 27) u91 91),Z1973,Z1973⟩,⟨(R u114 Z2703 114),Z6884,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨Z491,Z4055,Z491,Z491⟩,⟨Z1217,Z4874,Z1217,Z1217⟩,⟨Z2173,(R Z5699 u100 100),Z2173,Z2173⟩,⟨Z2879,Z7017,Z2879,Z2879⟩⟩,⟨⟨Z663,Z4296,Z663,Z663⟩,⟨(R Z1574 u27 27),Z5203,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2278,Z6695,Z2278,Z2278⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7295,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩⟩,⟨⟨⟨Z194,Z3595,Z7583,Z194⟩,⟨(R u65 Z851 65),(R Z4496 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1833,Z5371,Z1833,Z1833⟩,⟨(R u114 Z2602 114),Z6816,(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u71 Z367 71),Z3825,Z7822,(R u71 Z367 71)⟩,⟨Z1097,Z4741,Z1097,Z1097⟩,⟨(R u71 Z2010 71),(R (R Z5476 u27 27) u91 91),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2766 u125 125),Z6909,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z546,Z4088,Z546,Z546⟩,⟨(R u121 Z1279 121),Z4935,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2213,Z5734,Z2213,Z2213⟩,⟨(R Z2925 u128 128),Z7062,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z4324 u27 27) u91 91) u100 100),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u28 Z1623 28),Z5225,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R (R u109 Z2345 109) u125 125),Z6731,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3335,Z7338,Z3335,Z3335⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3355,Z7348,(R u1 Z6 1)⟩,⟨(R u7 Z714 7),(R (R Z4332 u27 27) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1655 u92 92) u94 94) u128 128),(R Z5235 u100 100),(R (R (R Z1655 u92 92) u94 94) u128 128),(R (R (R Z1655 u92 92) u94 94) u128 128)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6737,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3615,Z7598,(R u71 (R u65 Z221 65) 71)⟩,⟨Z864,(R (R Z4510 u100 100) u127 127),Z864,Z864⟩,⟨Z1838,Z5380,Z1838,Z1838⟩,⟨(R (R u114 Z2611 114) u122 122),Z6824,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩⟩,⟨⟨Z387,Z3830,Z7829,Z387⟩,⟨Z1103,(R Z4772 u100 100),Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R (R Z5489 u27 27) u91 91),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2772,Z6919,Z2772,Z2772⟩⟩,⟨⟨(R u28 Z552 28),Z4108,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨Z1322,Z4942,Z1322,Z1322⟩,⟨Z2221,(R Z5749 u127 127),Z2221,Z2221⟩,⟨(R u57 Z2933 57),Z7070,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3425,Z7421,(R u65 Z26 65)⟩,⟨(R u71 Z751 71),(R (R Z4362 u27 27) u91 91),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1706,Z5272,Z1706,Z1706⟩,⟨Z2434,Z6759,Z2434,Z2434⟩⟩,⟨⟨Z294,Z3665,Z7625,Z294⟩,⟨(R u20 Z971 20),Z4555,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u109 Z1911 109),(R (R (R Z5419 u27 27) u91 91) u100 100),(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2648,Z6854,Z2648,Z2648⟩⟩,⟨⟨Z447,Z3878,Z447,Z447⟩,⟨(R u7 Z1137 7),(R (R Z4810 u27 27) u91 91),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2064,(R Z5523 u100 100),Z2064,Z2064⟩,⟨(R u126 Z2818 126),Z6940,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z579,Z4215,Z579,Z579⟩,⟨Z1447,(R (R (R Z4965 u27 27) u91 91) u127 127),Z1447,Z1447⟩,⟨Z2241,Z5812,Z2241,Z2241⟩,⟨(R u121 Z2963 121),Z7179,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3470,Z7494,(R u65 Z62 65)⟩,⟨Z791,Z4411,Z791,Z791⟩,⟨Z1787,(R (R Z5320 u27 27) u91 91),Z1787,Z1787⟩,⟨Z2487,Z6782,Z2487,Z2487⟩⟩,⟨⟨(R u71 Z324 71),Z3713,Z7707,(R u71 Z324 71)⟩,⟨(R u28 (R u20 Z987 20) 28),Z4611,(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨Z1955,(R (R Z5441 u27 27) u91 91),Z1955,Z1955⟩,⟨(R u20 Z2673 20),Z6872,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨Z480,Z3995,Z480,Z480⟩,⟨(R u71 Z1174 71),(R (R Z4848 u100 100) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5668 u100 100),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2857,Z6976,Z2857,Z2857⟩⟩,⟨⟨Z631,Z4259,Z631,Z631⟩,⟨(R u62 Z1510 62),(R Z5020 u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2257,Z6341,Z2257,Z2257⟩,⟨Z3071,Z7265,Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3550,Z7553,(R u71 (R u65 Z126 65) 71)⟩,⟨Z809,Z4463,Z809,Z809⟩,⟨Z1822,(R Z5356 u100 100),Z1822,Z1822⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6804,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u7 Z340 7),Z3784,Z7791,(R u7 Z340 7)⟩,⟨Z1067,Z4712,Z1067,Z1067⟩,⟨(R u7 Z1981 7),(R (R Z5461 u27 27) u91 91),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2740,Z6889,Z2740,Z2740⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4064 u27 27) u91 91),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R Z1229 u84 84),Z4898,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2185 u122 122),(R (R Z5704 u100 100) u127 127),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z2899 u64 64),Z7035,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z680,Z4306,Z680,Z680⟩,⟨(R (R Z1601 u91 91) u127 127),(R (R Z5209 u27 27) u91 91),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2289 u100 100),Z6717,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3231,Z7302,Z3231,Z3231⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3375,Z7367,(R u1 Z14 1)⟩,⟨(R u7 Z722 7),(R (R Z4343 u27 27) u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1663 1),(R Z5248 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2390 126),Z6743,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨Z247,Z3633,Z7608,Z247⟩,⟨(R u114 Z899 114),Z4519,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1871,Z5400,Z1871,Z1871⟩,⟨Z2620,Z6830,Z2620,Z2620⟩⟩,⟨⟨(R u1 Z401 1),Z3859,Z7838,(R u1 Z401 1)⟩,⟨Z1114,(R (R Z4784 u27 27) u91 91),Z1114,Z1114⟩,⟨Z2024,(R (R (R Z5493 u27 27) u91 91) u127 127),Z2024,Z2024⟩,⟨(R u62 Z2786 62),Z6924,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4119 u127 127),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R Z4951 u127 127),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2225,Z5759,Z2225,Z2225⟩,⟨(R u57 Z2938 57),Z7076,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3443,Z7454,(R u65 Z30 65)⟩,⟨Z771,(R (R (R Z4367 u27 27) u91 91) u127 127),Z771,Z771⟩,⟨(R Z1736 u50 50),Z5296,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2454,Z6763,Z2454,Z2454⟩⟩,⟨⟨Z298,Z3674,Z7630,Z298⟩,⟨(R u28 (R u20 Z975 20) 28),Z4572,(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨Z1925,(R (R Z5426 u27 27) u91 91),Z1925,Z1925⟩,⟨Z2656,Z6858,Z2656,Z2656⟩⟩,⟨⟨Z459,Z3882,Z459,Z459⟩,⟨(R u7 Z1145 7),Z4824,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2078 u100 100),(R Z5583 u127 127),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z2830,Z6955,Z2830,Z2830⟩⟩,⟨⟨Z587,Z4228,Z587,Z587⟩,⟨Z1472,Z4974,Z1472,Z1472⟩,⟨Z2245,(R Z5852 u127 127),Z2245,Z2245⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7194,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,Z7498,(R u65 Z66 65)⟩,⟨Z797,(R Z4420 u127 127),Z797,Z797⟩,⟨Z1791,(R (R Z5325 u27 27) u91 91),Z1791,Z1791⟩,⟨Z2495,Z6788,Z2495,Z2495⟩⟩,⟨⟨(R u71 Z328 71),Z3719,Z7716,(R u71 Z328 71)⟩,⟨Z1023,Z4659,Z1023,Z1023⟩,⟨Z1961,(R (R (R Z5445 u27 27) u91 91) u100 100),Z1961,Z1961⟩,⟨Z2683,Z6877,Z2683,Z2683⟩⟩,⟨⟨Z484,Z4014,Z484,Z484⟩,⟨(R u20 Z1195 20),(R Z4858 u127 127),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5676 u100 100),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z2872 u127 127),Z6986,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u109 Z641 109),(R Z4267 u100 100),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u62 Z1518 62),(R Z5050 u127 127),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2261,Z6525,Z2261,Z2261⟩,⟨(R (R Z3118 u122 122) u128 128),Z7278,(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z163,Z3581,Z7564,Z163⟩,⟨(R u1 Z823 1),(R Z4474 u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,(R Z5361 u100 100),Z1826,Z1826⟩,⟨(R u121 Z2550 121),Z6809,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3803,Z7804,(R u7 Z344 7)⟩,⟨Z1074,(R Z4720 u127 127),Z1074,Z1074⟩,⟨(R u7 Z1990 7),(R (R Z5466 u27 27) u91 91),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2745,Z6894,Z2745,Z2745⟩⟩,⟨⟨(R Z519 u27 27),Z4072,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1233 u84 84),(R (R Z4922 u27 27) u91 91),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2189,Z5710,Z2189,Z2189⟩,⟨Z2908,Z7048,Z2908,Z2908⟩⟩,⟨⟨Z691,(R (R Z4315 u27 27) u91 91),Z691,Z691⟩,⟨(R (R Z1605 u91 91) u127 127),(R (R Z5215 u27 27) u91 91),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R Z2294 u100 100),Z6723,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R Z3235 u64 64),Z7323,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3385,Z7384,(R u1 Z18 1)⟩,⟨(R u71 Z736 71),(R (R Z4352 u27 27) u91 91),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1692 65),(R Z5255 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2401,Z6747,Z2401,Z2401⟩⟩,⟨⟨Z268,Z3645,Z7614,Z268⟩,⟨(R u114 Z910 114),Z4539,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R Z1897 u45 45),Z5410,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2638,Z6834,Z2638,Z2638⟩⟩,⟨⟨(R u65 Z422 65),Z3863,Z7849,(R u65 Z422 65)⟩,⟨(R Z1123 u94 94),(R (R Z4800 u27 27) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2042,(R (R (R Z5502 u27 27) u91 91) u127 127),Z2042,Z2042⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6928,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u28 Z563 28),(R (R Z4196 u27 27) u91 91),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 (R u20 Z1408 20) 28),(R (R Z4955 u27 27) u91 91),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨Z2233,Z5781,Z2233,Z2233⟩,⟨(R u57 Z2945 57),Z7088,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3449,Z7477,(R u65 Z34 65)⟩,⟨Z779,Z4379,Z779,Z779⟩,⟨(R u114 Z1755 114),Z5310,(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2472,Z6767,Z2472,Z2472⟩⟩,⟨⟨(R u7 Z314 7),Z3689,Z7655,(R u7 Z314 7)⟩,⟨(R u28 (R u20 Z979 20) 28),Z4584,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R Z1945 u46 46),(R (R (R Z5431 u27 27) u91 91) u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2661,Z6862,Z2661,Z2661⟩⟩,⟨⟨Z469,Z3886,Z469,Z469⟩,⟨(R u71 Z1158 71),(R Z4838 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2082 u100 100),Z5648,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2839,Z6966,Z2839,Z2839⟩⟩,⟨⟨(R Z596 u92 92),Z4243,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R (R Z1495 u94 94) u125 125),Z4989,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2249,Z6017,Z2249,Z2249⟩,⟨(R u57 Z3021 57),Z7202,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3519,Z7513,(R u65 Z70 65)⟩,⟨Z801,Z4431,Z801,Z801⟩,⟨(R Z1813 u100 100),Z5342,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R Z2504 u128 128),Z6794,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z3757,Z7729,(R u71 Z332 71)⟩,⟨Z1046,Z4666,Z1046,Z1046⟩,⟨Z1968,(R (R (R Z5451 u27 27) u91 91) u100 100),Z1968,Z1968⟩,⟨(R u114 Z2693 114),Z6881,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z488,Z4035,Z488,Z488⟩,⟨Z1206,Z4866,Z1206,Z1206⟩,⟨(R Z2161 u46 46),(R Z5691 u100 100),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z2876 u127 127),Z7008,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z653,Z4279,Z653,Z653⟩,⟨Z1557,Z5197,Z1557,Z1557⟩,⟨Z2272,Z6673,Z2272,Z2272⟩,⟨(R (R (R Z3123 u92 92) u122 122) u128 128),Z7288,(R (R (R Z3123 u92 92) u122 122) u128 128),(R (R (R Z3123 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3591,Z7580,(R (R Z191 u84 84) u100 100)⟩,⟨(R u65 Z845 65),(R Z4480 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1830,Z5368,Z1830,Z1830⟩,⟨(R u114 Z2596 114),Z6813,(R u114 Z2596 114),(R u114 Z2596 114)⟩⟩,⟨⟨(R u71 Z364 71),Z3809,Z7818,(R u71 Z364 71)⟩,⟨Z1079,(R (R Z4736 u27 27) u91 91),Z1079,Z1079⟩,⟨(R u7 Z1996 7),(R (R Z5471 u27 27) u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2758,Z6898,Z2758,Z2758⟩⟩,⟨⟨(R Z543 u91 91),Z4083,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u121 Z1268 121),Z4927,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z5720,Z2207,Z2207⟩,⟨Z2917,Z7059,Z2917,Z2917⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4319 u27 27) u91 91),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u28 Z1612 28),(R (R Z5220 u27 27) u91 91),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u109 Z2339 109),Z6727,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3325,Z7334,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3413,Z7396,(R u65 Z22 65)⟩,⟨(R u71 Z745 71),(R (R Z4358 u27 27) u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),Z5263,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2426,Z6753,Z2426,Z2426⟩⟩,⟨⟨Z287,Z3653,Z7621,Z287⟩,⟨(R Z966 u84 84),Z4548,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1903,Z5415,Z1903,Z1903⟩,⟨Z2644,Z6838,Z2644,Z2644⟩⟩,⟨⟨(R u65 Z430 65),Z3874,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1128 u94 94),(R (R Z4804 u27 27) u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2052,(R (R Z5506 u27 27) u91 91),Z2052,Z2052⟩,⟨(R u126 Z2812 126),Z6934,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z573,Z4204,Z573,Z573⟩,⟨(R u28 (R u20 Z1412 20) 28),(R (R Z4961 u27 27) u91 91),(R u28 (R u20 Z1412 20) 28),(R u28 (R u20 Z1412 20) 28)⟩,⟨Z2237,Z5798,Z2237,Z2237⟩,⟨(R u121 Z2956 121),Z7156,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3455,Z7489,(R u1 Z40 1)⟩,⟨Z785,Z4396,Z785,Z785⟩,⟨(R Z1760 u100 100),(R (R (R Z5315 u27 27) u91 91) u100 100),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6775,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩⟩,⟨⟨(R u71 Z319 71),Z3707,Z7683,(R u71 Z319 71)⟩,⟨(R u20 Z983 20),Z4595,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1951,(R (R Z5436 u27 27) u91 91),Z1951,Z1951⟩,⟨Z2665,Z6867,Z2665,Z2665⟩⟩,⟨⟨Z476,Z3983,Z476,Z476⟩,⟨(R u71 Z1167 71),(R Z4844 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2112 121),(R (R Z5662 u100 100) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2851,Z6970,Z2851,Z2851⟩⟩,⟨⟨Z620,(R (R Z4253 u27 27) u91 91),Z620,Z620⟩,⟨(R Z1499 u125 125),(R (R Z5001 u100 100) u127 127),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2253,Z6149,Z2253,Z2253⟩,⟨(R u121 Z3046 121),Z7244,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3528,Z7518,(R u7 (R u1 Z100 1) 7)⟩,⟨Z805,Z4455,Z805,Z805⟩,⟨Z1817,Z5350,Z1817,Z1817⟩,⟨(R u57 Z2518 57),Z6800,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3761,Z7779,(R u7 Z336 7)⟩,⟨Z1054,Z4700,Z1054,Z1054⟩,⟨Z1974,(R (R Z5455 u27 27) u91 91),Z1974,Z1974⟩,⟨(R (R Z2717 u84 84) u100 100),Z6885,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨Z492,Z4056,Z492,Z492⟩,⟨Z1222,Z4885,Z1222,Z1222⟩,⟨Z2175,(R Z5700 u100 100),Z2175,Z2175⟩,⟨Z2881,Z7019,Z2881,Z2881⟩⟩,⟨⟨(R Z676 u46 46),Z4299,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1579 u27 27),Z5204,(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2280,Z6705,Z2280,Z2280⟩,⟨(R u62 Z3192 62),Z7298,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3596,Z7584,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z853 65),(R Z4499 u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1834,(R Z5372 u127 127),Z1834,Z1834⟩,⟨(R u114 Z2605 114),Z6817,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u71 Z368 71),Z3826,Z7823,(R u71 Z368 71)⟩,⟨Z1098,Z4747,Z1098,Z1098⟩,⟨(R u71 Z2012 71),(R (R Z5477 u27 27) u91 91),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z2767 u125 125),Z6911,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z547,Z4095,Z547,Z547⟩,⟨(R u121 Z1280 121),(R (R Z4937 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2216,Z5736,Z2216,Z2216⟩,⟨(R Z2926 u128 128),Z7063,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z705,(R (R Z4326 u27 27) u91 91),Z705,Z705⟩,⟨(R Z1630 u64 64),Z5230,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6732,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3337,Z7339,Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3359,Z7350,(R u1 Z7 1)⟩,⟨(R u7 Z716 7),(R (R Z4334 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5245,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6739,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3619,Z7601,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z875 20),(R (R Z4511 u100 100) u127 127),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1839,(R Z5381 u127 127),Z1839,Z1839⟩,⟨(R (R u114 Z2612 114) u122 122),Z6825,(R (R u114 Z2612 114) u122 122),(R (R u114 Z2612 114) u122 122)⟩⟩,⟨⟨(R u1 Z389 1),Z3831,Z7830,(R u1 Z389 1)⟩,⟨Z1105,Z4780,Z1105,Z1105⟩,⟨(R u71 Z2021 71),(R (R Z5490 u27 27) u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2774 62),Z6920,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z553,Z4111,Z553,Z553⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z4947,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2222,Z5750,Z2222,Z2222⟩,⟨(R u57 Z2935 57),Z7073,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3427,Z7425,(R u65 Z27 65)⟩,⟨Z758,(R (R Z4363 u27 27) u91 91),Z758,Z758⟩,⟨Z1712,Z5274,Z1712,Z1712⟩,⟨(R u109 Z2438 109),Z6760,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨Z295,Z3670,Z7626,Z295⟩,⟨(R u28 (R u20 Z972 20) 28),Z4556,(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u109 Z1914 109),(R (R Z5421 u27 27) u91 91),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨Z2649,Z6855,Z2649,Z2649⟩⟩,⟨⟨Z452,Z3879,Z452,Z452⟩,⟨(R u7 Z1139 7),(R (R Z4811 u27 27) u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2070,(R Z5530 u100 100),Z2070,Z2070⟩,⟨Z2825,Z6941,Z2825,Z2825⟩⟩,⟨⟨Z581,Z4216,Z581,Z581⟩,⟨Z1461,Z4966,Z1461,Z1461⟩,⟨Z2242,Z5847,Z2242,Z2242⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7183,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3471,Z7495,(R u65 Z63 65)⟩,⟨Z794,Z4412,Z794,Z794⟩,⟨Z1788,(R (R Z5322 u27 27) u91 91),Z1788,Z1788⟩,⟨Z2489,Z6784,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z325 71),Z3715,Z7708,(R u71 Z325 71)⟩,⟨(R u28 (R u20 Z988 20) 28),Z4612,(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨Z1956,(R (R (R Z5442 u27 27) u91 91) u127 127),Z1956,Z1956⟩,⟨Z2674,Z6874,Z2674,Z2674⟩⟩,⟨⟨Z481,Z3999,Z481,Z481⟩,⟨(R u71 Z1175 71),Z4852,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R Z5670 u100 100),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2858,Z6978,Z2858,Z2858⟩⟩,⟨⟨(R u109 Z632 109),Z4260,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u62 Z1513 62),Z5037,(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2258,Z6505,Z2258,Z2258⟩,⟨(R u28 Z3091 28),Z7266,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3564,Z7557,(R u71 (R u65 Z127 65) 71)⟩,⟨Z810,(R Z4467 u127 127),Z810,Z810⟩,⟨Z1823,(R Z5358 u100 100),Z1823,Z1823⟩,⟨(R u121 Z2544 121),Z6805,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z341 7),Z3787,Z7798,(R u7 Z341 7)⟩,⟨Z1070,Z4715,Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R (R Z5462 u27 27) u91 91),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2741,Z6890,Z2741,Z2741⟩⟩,⟨⟨Z515,Z4067,Z515,Z515⟩,⟨(R Z1230 u84 84),Z4899,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2186 u122 122),(R Z5705 u100 100),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z2900 u64 64),Z7038,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z683,(R Z4310 u127 127),Z683,Z683⟩,⟨(R (R Z1602 u91 91) u127 127),(R (R (R Z5210 u27 27) u91 91) u100 100),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2290 u100 100),Z6718,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R Z3232 u64 64),Z7303,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3376,Z7378,(R u1 Z15 1)⟩,⟨(R u7 Z723 7),(R (R Z4344 u27 27) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1666 1),(R Z5251 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2391 126),Z6744,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨Z262,Z3641,Z7611,Z262⟩,⟨Z907,Z4527,Z907,Z907⟩,⟨Z1874,Z5401,Z1874,Z1874⟩,⟨Z2623,Z6831,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z415 65),Z3860,Z7844,(R u65 Z415 65)⟩,⟨Z1115,(R Z4787 u100 100),Z1115,Z1115⟩,⟨Z2030,(R (R Z5499 u27 27) u91 91),Z2030,Z2030⟩,⟨(R u62 Z2787 62),Z6925,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4120 u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 (R u20 Z1405 20) 28),(R (R Z4952 u27 27) u91 91),(R u28 (R u20 Z1405 20) 28),(R u28 (R u20 Z1405 20) 28)⟩,⟨Z2226,Z5770,Z2226,Z2226⟩,⟨(R u57 Z2939 57),Z7077,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3445,Z7457,(R u65 Z31 65)⟩,⟨Z773,(R (R (R Z4368 u27 27) u91 91) u127 127),Z773,Z773⟩,⟨Z1743,Z5307,Z1743,Z1743⟩,⟨Z2459,Z6764,Z2459,Z2459⟩⟩,⟨⟨(R u7 Z304 7),Z3675,Z7631,(R u7 Z304 7)⟩,⟨(R u20 Z976 20),Z4575,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1928,(R (R Z5427 u27 27) u91 91),Z1928,Z1928⟩,⟨Z2658,Z6859,Z2658,Z2658⟩⟩,⟨⟨Z461,Z3883,Z461,Z461⟩,⟨(R u7 Z1146 7),(R Z4826 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2079 u100 100),Z5606,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z2833,Z6959,Z2833,Z2833⟩⟩,⟨⟨Z590,Z4236,Z590,Z590⟩,⟨Z1484,Z4975,Z1484,Z1484⟩,⟨Z2246,Z5869,Z2246,Z2246⟩,⟨Z3018,Z7197,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,Z7499,(R u65 Z67 65)⟩,⟨Z798,(R Z4423 u100 100),Z798,Z798⟩,⟨Z1802,(R (R (R Z5326 u27 27) u91 91) u127 127),Z1802,Z1802⟩,⟨Z2498,Z6789,Z2498,Z2498⟩⟩,⟨⟨(R u71 Z329 71),Z3722,Z7719,(R u71 Z329 71)⟩,⟨Z1028,Z4660,Z1028,Z1028⟩,⟨Z1963,(R (R (R Z5447 u27 27) u91 91) u100 100),Z1963,Z1963⟩,⟨(R u20 Z2684 20),Z6878,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨Z485,Z4022,Z485,Z485⟩,⟨Z1197,Z4859,Z1197,Z1197⟩,⟨(R Z2157 u46 46),(R Z5678 u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z2873 u127 127),Z6988,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u109 Z644 109),Z4271,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u62 Z1519 62),Z5052,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2262,Z6577,Z2262,Z2262⟩,⟨(R (R (R Z3119 u92 92) u122 122) u128 128),Z7281,(R (R (R Z3119 u92 92) u122 122) u128 128),(R (R (R Z3119 u92 92) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3583,Z7567,(R Z188 u84 84)⟩,⟨Z833,(R Z4475 u100 100),Z833,Z833⟩,⟨Z1827,(R (R Z5362 u100 100) u127 127),Z1827,Z1827⟩,⟨(R u121 Z2551 121),Z6810,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3805,Z7808,(R u71 Z361 71)⟩,⟨Z1075,(R Z4727 u127 127),Z1075,Z1075⟩,⟨(R u7 Z1992 7),(R (R Z5468 u27 27) u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2748,Z6895,Z2748,Z2748⟩⟩,⟨⟨Z526,(R Z4075 u100 100),Z526,Z526⟩,⟨(R Z1234 u84 84),Z4923,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2194,Z5712,Z2194,Z2194⟩,⟨Z2911,Z7049,Z2911,Z2911⟩⟩,⟨⟨Z693,(R (R Z4316 u27 27) u91 91),Z693,Z693⟩,⟨Z1606,(R (R Z5217 u27 27) u91 91),Z1606,Z1606⟩,⟨(R u109 Z2323 109),Z6724,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3319,Z7327,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3386,Z7388,(R u65 Z19 65)⟩,⟨(R u71 Z739 71),(R (R Z4355 u27 27) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1694 65),(R Z5256 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2407,Z6749,Z2407,Z2407⟩⟩,⟨⟨Z269,Z3647,Z7616,Z269⟩,⟨(R Z911 u84 84),Z4540,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u109 Z1899 109),Z5412,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2640,Z6835,Z2640,Z2640⟩⟩,⟨⟨(R u65 Z424 65),Z3866,Z7851,(R u65 Z424 65)⟩,⟨(R Z1124 u94 94),(R (R (R Z4801 u27 27) u91 91) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,(R (R Z5503 u27 27) u91 91),Z2044,Z2044⟩,⟨(R u126 Z2806 126),Z6929,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z564,Z4199,Z564,Z564⟩,⟨(R u28 (R u20 Z1409 20) 28),(R (R Z4956 u27 27) u91 91),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨Z2234,Z5783,Z2234,Z2234⟩,⟨(R u57 Z2946 57),Z7102,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,Z7479,(R u1 Z36 1)⟩,⟨Z780,Z4380,Z780,Z780⟩,⟨Z1756,(R Z5311 u127 127),Z1756,Z1756⟩,⟨(R (R Z2475 u46 46) u64 64),Z6772,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z3690,Z7657,(R u7 Z316 7)⟩,⟨(R u20 Z980 20),(R Z4587 u127 127),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1948 u46 46),(R (R Z5432 u27 27) u91 91),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2662,Z6864,Z2662,Z2662⟩⟩,⟨⟨Z470,(R (R Z3914 u27 27) u91 91),Z470,Z470⟩,⟨(R u71 Z1161 71),(R Z4839 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,(R Z5653 u100 100),Z2083,Z2083⟩,⟨Z2843,Z6967,Z2843,Z2843⟩⟩,⟨⟨(R Z597 u92 92),Z4244,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z4998 u100 100),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2250,Z6065,Z2250,Z2250⟩,⟨(R u57 Z3029 57),Z7220,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3524,Z7514,(R u65 Z71 65)⟩,⟨Z802,Z4435,Z802,Z802⟩,⟨(R Z1814 u100 100),Z5345,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2505 u128 128),Z6795,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z3758,Z7730,(R u71 Z333 71)⟩,⟨Z1049,Z4668,Z1049,Z1049⟩,⟨Z1971,(R (R (R Z5452 u27 27) u91 91) u100 100),Z1971,Z1971⟩,⟨(R u114 Z2694 114),Z6882,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z489,Z4038,Z489,Z489⟩,⟨Z1210,Z4869,Z1210,Z1210⟩,⟨(R Z2162 u46 46),(R (R Z5692 u100 100) u127 127),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z2877 u127 127),Z7011,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z654,Z4280,Z654,Z654⟩,⟨Z1568,Z5198,Z1568,Z1568⟩,⟨Z2274,Z6677,Z2274,Z2274⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7289,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3593,Z7581,(R (R Z192 u84 84) u100 100)⟩,⟨(R u65 Z847 65),(R Z4487 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,Z5369,Z1831,Z1831⟩,⟨(R u114 Z2598 114),Z6814,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u71 Z365 71),Z3823,Z7820,(R u71 Z365 71)⟩,⟨Z1082,Z4737,Z1082,Z1082⟩,⟨(R u7 Z1997 7),(R (R (R Z5472 u27 27) u91 91) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2761,Z6899,Z2761,Z2761⟩⟩,⟨⟨(R Z544 u91 91),Z4084,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u121 Z1270 121),Z4932,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z5721,Z2210,Z2210⟩,⟨Z2920,Z7060,Z2920,Z2920⟩⟩,⟨⟨(R Z702 u94 94),(R (R Z4320 u27 27) u91 91),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1614,(R (R (R Z5221 u27 27) u91 91) u127 127),Z1614,Z1614⟩,⟨(R (R u109 Z2342 109) u125 125),Z6729,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3326,Z7335,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3415,Z7398,(R u65 Z23 65)⟩,⟨(R u71 Z746 71),(R (R Z4359 u27 27) u91 91),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),Z5264,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u109 Z2428 109),Z6755,(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨Z288,Z3654,Z7622,Z288⟩,⟨(R (R Z967 u84 84) u91 91),(R Z4551 u127 127),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u109 Z1905 109),(R Z5416 u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2645,Z6849,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z431 65),Z3875,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1129,(R (R Z4806 u27 27) u91 91),Z1129,Z1129⟩,⟨Z2053,(R (R (R Z5507 u27 27) u91 91) u127 127),Z2053,Z2053⟩,⟨(R u126 Z2813 126),Z6937,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z574,(R Z4207 u100 100),Z574,Z574⟩,⟨(R u28 Z1413 28),(R (R Z4962 u27 27) u91 91),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2238,Z5800,Z2238,Z2238⟩,⟨(R u121 Z2957 121),Z7158,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3456,Z7490,(R u1 Z41 1)⟩,⟨Z787,Z4404,Z787,Z787⟩,⟨Z1765,(R (R Z5316 u27 27) u91 91),Z1765,Z1765⟩,⟨Z2481,Z6778,Z2481,Z2481⟩⟩,⟨⟨(R u71 Z320 71),Z3708,Z7698,(R u71 Z320 71)⟩,⟨(R u28 (R u20 Z984 20) 28),Z4596,(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨Z1952,(R (R Z5438 u27 27) u91 91),Z1952,Z1952⟩,⟨Z2666,Z6868,Z2666,Z2666⟩⟩,⟨⟨Z477,(R (R Z3990 u27 27) u91 91),Z477,Z477⟩,⟨(R u71 Z1169 71),(R Z4845 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5663 u100 100),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z2852,Z6971,Z2852,Z2852⟩⟩,⟨⟨(R Z621 u45 45),(R (R Z4254 u27 27) u91 91),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u62 Z1504 62),Z5010,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2254,Z6213,Z2254,Z2254⟩,⟨(R u121 Z3047 121),Z7258,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3531,Z7535,(R u7 (R u1 Z101 1) 7)⟩,⟨Z806,Z4456,Z806,Z806⟩,⟨Z1819,(R Z5351 u127 127),Z1819,Z1819⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6801,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u7 Z337 7),Z3762,Z7780,(R u7 Z337 7)⟩,⟨Z1056,Z4704,Z1056,Z1056⟩,⟨Z1975,(R (R Z5457 u27 27) u91 91),Z1975,Z1975⟩,⟨Z2719,Z6886,Z2719,Z2719⟩⟩,⟨⟨Z493,Z4059,Z493,Z493⟩,⟨Z1223,Z4886,Z1223,Z1223⟩,⟨Z2177,(R (R Z5701 u100 100) u127 127),Z2177,Z2177⟩,⟨Z2884,Z7021,Z2884,Z2884⟩⟩,⟨⟨(R Z677 u46 46),Z4300,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1581,Z5206,Z1581,Z1581⟩,⟨Z2281,Z6713,Z2281,Z2281⟩,⟨(R (R u62 (R Z3194 u46 46) 62) u64 64),Z7299,(R (R u62 (R Z3194 u46 46) 62) u64 64),(R (R u62 (R Z3194 u46 46) 62) u64 64)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3609,Z7585,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z854 65),(R Z4500 u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1835,Z5375,Z1835,Z1835⟩,⟨(R (R u114 Z2607 114) u122 122),Z6818,(R (R u114 Z2607 114) u122 122),(R (R u114 Z2607 114) u122 122)⟩⟩,⟨⟨(R u71 Z369 71),Z3827,Z7824,(R u71 Z369 71)⟩,⟨Z1100,Z4749,Z1100,Z1100⟩,⟨(R u71 Z2013 71),(R (R Z5478 u27 27) u91 91),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z2769 u125 125),Z6912,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z548,Z4096,Z548,Z548⟩,⟨Z1288,Z4939,Z1288,Z1288⟩,⟨Z2217,Z5743,Z2217,Z2217⟩,⟨(R Z2928 u128 128),Z7064,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4327 u27 27) u91 91),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1640,Z5231,Z1640,Z1640⟩,⟨(R (R u109 Z2347 109) u125 125),Z6733,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3351,Z7340,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32032 ok32032)
