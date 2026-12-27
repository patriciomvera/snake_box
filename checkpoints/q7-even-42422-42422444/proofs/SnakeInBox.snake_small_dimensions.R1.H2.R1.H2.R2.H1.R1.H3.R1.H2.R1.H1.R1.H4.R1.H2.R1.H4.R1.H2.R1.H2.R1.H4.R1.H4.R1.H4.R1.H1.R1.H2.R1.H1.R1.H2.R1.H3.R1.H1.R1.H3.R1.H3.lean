import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1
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
private def s26842 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112159514902604) (lf 90117) (lf 90117)) (node (lf 88859811120685952352403462) (lf 8855355988668131672116) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8781650092566125297862) (lf 1103496271069052996) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781943) (lf 8191210143922015158310) (lf 16577781943) (lf 16577781943))) (node (node (lf 614411) (lf 7527091322972686172188) (lf 614411) (lf 614411)) (node (lf 132503030833297) (lf 1080963973643976758) (lf 132503030833297) (lf 132503030833297)) (node (lf 9076770979996205891734) (lf 7010429357724455305228) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3457325)) (node (node (lf 12013723795) (lf 1080963973643681832) (lf 12013723795) (lf 12013723795)) (node (lf 105015911211163) (lf 112158642372680) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101313232) (lf 7231916391796985692180) (lf 15101313232) (lf 15101313232)) (lf 3260783)) (node (node (lf 86322065875085) (lf 8264952087519248678956) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 1103503963624030216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175177957) (lf 7969741122048971030554) (lf 16175177957) (lf 16175177957)) (lf 136348502523944))) (node (node (node (lf 1204359) (lf 1117010364392734806) (lf 1204359) (lf 1204359)) (node (lf 3288670217) (lf 1116991671688183860) (lf 3288670217) (lf 3288670217)) (node (lf 123709085556881) (lf 7010438362724686807048) (lf 123709085556881) (lf 123709085556881)) (node (lf 3482023) (lf 7674737340853250474026) (lf 3482023) (lf 3482023))) (node (node (lf 6346382602072256233604) (lf 1008892084880998428) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282388627) (lf 8265105217603160948794) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509781) (lf 7010456379322219577356) (lf 123709622509781) (lf 123709622509781)) (lf 3162431)) (node (node (lf 12147925125) (lf 1080969471201902632) (lf 12147925125) (lf 12147925125)) (node (lf 864796144299327646) (lf 1117015860944044104) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15369789605) (lf 792716001010778134) (lf 15369789605) (lf 15369789605)) (lf 3424633)) (node (node (lf 10671579287) (lf 7896161321232462676012) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 1103472078591655956) (lf 44535120453641) (lf 44535120453641)) (node (lf 131957436235982) (lf 972868784883023904) (lf 131957436235982) (lf 131957436235982)) (lf 1080962875676033076))) (node (node (node (lf 2483134469) (lf 123154631475296) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 9150422830154240180278) (lf 97318390292645) (lf 97318390292645)) (node (lf 1744981) (lf 7010510420318724866056) (lf 1744981) (lf 1744981)) (node (lf 3293455) (lf 8781541988576371720240) (lf 3293455) (lf 3293455))) (node (node (lf 1695883) (lf 810742494416699432) (lf 1695883) (lf 1695883)) (node (lf 3691307031) (lf 9150503900445091135552) (lf 3691307031) (lf 3691307031)) (node (lf 794709) (lf 7231916387398939181068) (lf 794709) (lf 794709)) (lf 3244363)) (node (node (lf 14429708439) (lf 1026932871938015272) (lf 14429708439) (lf 14429708439)) (node (lf 5033746499) (lf 9150548947436481200212) (lf 5033746499) (lf 5033746499)) (node (lf 16577781959) (lf 7010555464011580047382) (lf 16577781959) (lf 16577781959)) (lf 819740903416971292)) (node (node (lf 11476967587) (lf 819754094268170292) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921869) (lf 1103472078994309146) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 1071964470836232224) (lf 811059) (lf 811059)) (lf 1026920779659116598))) (node (node (node (lf 319495) (lf 1080949679992406044) (lf 319495) (lf 319495)) (node (lf 7449468971) (lf 1026920777310076982) (lf 7449468971) (lf 7449468971)) (node (lf 103367511432038939215151126) (lf 7305793433487435923464) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244321) (lf 8781587035567761784900) (lf 3244321) (lf 3244321))) (node (node (lf 9731940489) (lf 1008905279020367912) (lf 9731940489) (lf 9731940489)) (node (lf 3691421737) (lf 1116998268757950528) (lf 3691421737) (lf 3691421737)) (node (lf 123160269340878) (lf 8781587004781436207116) (lf 123160269340878) (lf 123160269340878)) (lf 3342681)) (node (node (lf 32437539397651) (lf 125351037190184) (lf 32437539397651) (lf 32437539397651)) (node (lf 97926681079912863791333380) (lf 9150612004428334268512) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16644882660) (lf 8191237156723686408214) (lf 16644882660) (lf 16644882660)) (lf 105562176487464)) (node (node (lf 125906229436579) (lf 8486367063997741006900) (lf 125906229436579) (lf 125906229436579)) (node (lf 5302214727) (lf 1103512761596231716) (lf 5302214727) (lf 5302214727)) (node (lf 2007253) (lf 7969849213937586257956) (lf 2007253) (lf 2007253)) (lf 1026926277485690944)))) (node (node (node (node (lf 155659) (lf 1008922874092453972) (lf 155659) (lf 155659)) (node (lf 1035927981061849222) (lf 8265096207105371308084) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 53331750395977) (lf 1103500669249847366) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130777) (lf 7969876236634862157862) (lf 16712130777) (lf 16712130777))) (node (node (lf 1663115) (lf 819740902544556060) (lf 1663115) (lf 1663115)) (node (lf 131953275011216) (lf 8486511180285328752694) (lf 131953275011216) (lf 131953275011216)) (node (lf 53332287348821) (lf 7674512144379207122956) (lf 53332287348821) (lf 53332287348821)) (lf 3260721)) (node (node (lf 7748434236364146507923) (lf 102259413696552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816283967642) (lf 1026937269984591944) (lf 102816283967642) (lf 102816283967642)) (node (lf 15504023779) (lf 8781442893991406600212) (lf 15504023779) (lf 15504023779)) (lf 3375473)) (node (node (lf 10537304204) (lf 819749695013699628) (lf 10537304204) (lf 10537304204)) (node (lf 98531217821735768159698950) (lf 134699569905676) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906676909) (lf 7969849208440028119066) (lf 15906676909) (lf 15906676909)) (lf 954857688062918700))) (node (node (node (lf 1335435) (lf 123154631229530) (lf 1335435) (lf 1335435)) (node (lf 10994520702001000833034) (lf 8855446060660679245876) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1080978823360118928) (lf 7969687068957837836296) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3260681) (lf 7231979457584931782704) (lf 3260681) (lf 3260681))) (node (node (lf 647185) (lf 85770363273244) (lf 647185) (lf 647185)) (node (lf 3557187621) (lf 918839882200711232) (lf 3557187621) (lf 3557187621)) (node (lf 15101272279) (lf 792710503452639244) (lf 15101272279) (lf 15101272279)) (lf 3350935)) (node (node (lf 117110136348821) (lf 116553870278696) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015844192414) (lf 954875277229064268) (lf 105015844192414) (lf 105015844192414)) (node (lf 1892455) (lf 936831191234117654) (lf 1892455) (lf 1892455)) (lf 3219847)) (node (node (lf 14966579351) (lf 9150539918246993887276) (lf 14966579351) (lf 14966579351)) (node (lf 48933166948361) (lf 1103496267847827476) (lf 48933166948361) (lf 48933166948361)) (node (lf 202317723713584) (lf 972874282441244704) (lf 202317723713584) (lf 202317723713584)) (lf 864791193073483830))) (node (node (node (lf 9463472261) (lf 136348502573176) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 7896071254737473241142) (lf 97318390243469) (lf 97318390243469)) (node (lf 117112149942421) (lf 7969741112153366380552) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227925) (lf 7305793463174249873470) (lf 3227925) (lf 3227925))) (node (node (lf 927828394321723526) (lf 954857684640038952) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 105015642841239) (lf 8412670166292385923136) (lf 105015642841239) (lf 105015642841239)) (node (lf 696349) (lf 8781442889593360089100) (lf 696349) (lf 696349)) (lf 3211601)) (node (node (lf 7896026205551422750854) (lf 116554273030184) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 15235326147) (lf 8412724220483030745172) (lf 15235326147) (lf 15235326147)) (node (lf 131407143526567) (lf 7969786155846221561878) (lf 131407143526567) (lf 131407143526567)) (lf 954848891969896476)) (node (node (lf 15235113123) (lf 8855256909476329340980) (lf 15235113123) (lf 15235113123)) (node (lf 112713566560397) (lf 134703328296992) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 1071965570347876384) (lf 2007267) (lf 2007267)) (lf 1116992772475125814))) (node (node (node (lf 1368199) (lf 6715425576528734748700) (lf 1368199) (lf 1368199)) (node (lf 1450033) (lf 100064014434358) (lf 1450033) (lf 1450033)) (node (lf 122610110881991) (lf 8191246156226359771144) (lf 122610110881991) (lf 122610110881991)) (node (lf 3309861) (lf 7969930297422576746566) (lf 3309861) (lf 3309861))) (node (node (lf 14026940553) (lf 1116991671687872552) (lf 14026940553) (lf 14026940553)) (node (lf 8120623145) (lf 8855446067257749012544) (lf 8120623145) (lf 8120623145)) (node (lf 1008928926440472734) (lf 7305586274501646270484) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3514795)) (node (node (lf 85232590957989897410068490) (lf 8456454184) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125908377247941) (lf 1103464381204840456) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040878251) (lf 8191246163922941165590) (lf 16040878251) (lf 16040878251)) (lf 9060286504)) (node (node (lf 810742502000967812) (lf 918833285130944564) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 7449731143) (lf 1103496269055787046) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 7674737337554715590692) (lf 8121147479) (lf 8121147479)) (lf 1116998270033264704)))) (node (node (node (node (lf 548883) (lf 1080980467862077524) (lf 548883) (lf 548883)) (node (lf 2751782949) (lf 954862085505450036) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192721) (lf 1103500669920936016) (lf 62128917192721) (lf 62128917192721)) (node (lf 69826438225983) (lf 8191246172719034187814) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 81000833945388945089052676) (lf 7527136358968959959068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959857203) (lf 1080963974583681078) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 675616912067182604) (lf 66526963769431) (lf 66526963769431)) (lf 3473717)) (node (node (lf 10537312403) (lf 105557948629032) (lf 10537312403) (lf 10537312403)) (node (lf 69823350956087) (lf 117653784674376) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007363) (lf 7674737328758622568468) (lf 15504007363) (lf 15504007363)) (lf 3482023)) (node (node (lf 4228128799) (lf 864785692495446060) (lf 4228128799) (lf 4228128799)) (node (lf 1035941177349128326) (lf 1103489670241091596) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 62129856897071) (lf 7969885237237047148570) (lf 62129856897071) (lf 62129856897071)) (lf 918833289358835764))) (node (node (node (lf 1597603) (lf 9329164378) (lf 1597603) (lf 1597603)) (node (lf 12550758563) (lf 1026919679543509044) (lf 12550758563) (lf 12550758563)) (node (lf 5839167571) (lf 972852292208558088) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 8781505959779352690736) (lf 3195149) (lf 3195149))) (node (node (lf 647199) (lf 8412670146501176623132) (lf 647199) (lf 647199)) (node (lf 134152566751396) (lf 1008911876090298432) (lf 134152566751396) (lf 134152566751396)) (node (lf 16711885013) (lf 936825693675978764) (lf 16711885013) (lf 16711885013)) (lf 3211591)) (node (node (lf 10256777031044682629126) (lf 125351037042728) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 35738356162593) (lf 9150539935839179931724) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400238163494748198) (lf 7674584207470803320854) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408255)) (node (node (lf 10625756950164884652048) (lf 9150593961442522431532) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 99739700883462732043010058) (lf 1103473178237517846) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194289) (lf 936853181466918944) (lf 16175194289) (lf 16175194289)) (lf 100060390408203))) (node (node (node (lf 10000375941) (lf 864776894657396764) (lf 10000375941) (lf 10000375941)) (node (lf 1062944631225090188) (lf 8855301946572114755638) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1098995421161226388) (lf 7231916385199915925512) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3277079) (lf 7969930293024530235454) (lf 3277079) (lf 3277079))) (node (node (lf 3288473613) (lf 94566456066088) (lf 3288473613) (lf 3288473613)) (node (lf 135802505322647) (lf 963875879414054976) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825498701915) (lf 7969876222341210996748) (lf 69825498701915) (lf 69825498701915)) (lf 3391829)) (node (node (lf 14563844233) (lf 1117009263874179112) (lf 14563844233) (lf 14563844233)) (node (lf 14161633475) (lf 1117010363385856086) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 7674701301061115166742) (lf 135805189808295) (lf 135805189808295)) (lf 1008892087498440732)) (node (node (lf 55528357437477) (lf 8264979113515059462196) (lf 55528357437477) (lf 55528357437477)) (node (lf 1062963875027697804) (lf 1103473179177041956) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 2023635) (lf 1071975465952673824) (lf 2023635) (lf 2023635)) (lf 105562176553024))) (node (node (node (lf 9740205138888510980100) (lf 7822230220953321111580) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446957) (lf 954863182601158710) (lf 62126769446957) (lf 62126769446957)) (node (lf 122609976631495) (lf 8781650052977196253192) (lf 122609976631495) (lf 122609976631495)) (node (lf 3260711) (lf 8781623065464292442182) (lf 3260711) (lf 3260711))) (node (node (lf 1543675923) (lf 100060390408232) (lf 1543675923) (lf 1543675923)) (node (lf 8120705065) (lf 1035933475868033088) (lf 8120705065) (lf 8120705065)) (node (lf 6510338081) (lf 855765297221861396) (lf 6510338081) (lf 6510338081)) (lf 3457381)) (node (node (lf 837756402579759242) (lf 123153758814248) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1026937276964839618) (lf 1103473177297993736) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 130857723248810) (lf 7969930271034297679894) (lf 130857723248810) (lf 130857723248810)) (lf 9328869416)) (node (node (lf 8412526040113556504708) (lf 1008905279020531764) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966989007) (lf 1103490771766001706) (lf 14966989007) (lf 14966989007)) (node (lf 8523800631) (lf 7231916401692590342182) (lf 8523800631) (lf 8523800631)) (lf 117656804573256)))) (node (node (node (node (lf 1138821) (lf 117657073041494) (lf 1138821) (lf 1138821)) (node (lf 2751782921) (lf 963869284760207412) (lf 2751782921) (lf 2751782921)) (node (lf 101553901350691461298454544) (lf 1103512765085892696) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3187075) (lf 8191327237512327004198) (lf 3187075) (lf 3187075))) (node (node (lf 112711552868493) (lf 9150449837458353291292) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148170915) (lf 8265006138411358617658) (lf 12148170915) (lf 12148170915)) (node (lf 66526426865737) (lf 7453160222693544607756) (lf 66526426865737) (lf 66526426865737)) (lf 3309881)) (node (node (lf 117110136283283) (lf 105559156588584) (lf 117110136283283) (lf 117110136283283)) (node (lf 96114251527134608588390430) (lf 136347495645256) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 195719848542276) (lf 7969930269934786052116) (lf 195719848542276) (lf 195719848542276)) (lf 3506547)) (node (node (lf 6375596059) (lf 954857684640268332) (lf 6375596059) (lf 6375596059)) (node (lf 44535120453701) (lf 1103500665357533196) (lf 44535120453701) (lf 44535120453701)) (node (lf 110621361578709332299202606) (lf 8191327230915257237530) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1008905281637974068))) (node (node (node (lf 1409359877) (lf 1080987064931844192) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131661) (lf 7084387493895012302902) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916691) (lf 7674584199774221926408) (lf 14295916691) (lf 14295916691)) (node (lf 3162383) (lf 7453376415266868084784) (lf 3162383) (lf 3162383))) (node (node (lf 1187975) (lf 1080949679992815644) (lf 1187975) (lf 1187975)) (node (lf 1499191) (lf 1116998268757803072) (lf 1499191) (lf 1499191)) (node (lf 794715) (lf 7010510422517748121612) (lf 794715) (lf 794715)) (lf 3342663)) (node (node (lf 10671546515) (lf 8456306728) (lf 10671546515) (lf 10671546515)) (node (lf 1581232) (lf 8412724216084984234060) (lf 1581232) (lf 1581232)) (node (lf 15504007335) (lf 7969741119849947774998) (lf 15504007335) (lf 15504007335)) (lf 9060286475)) (node (node (lf 2617548835) (lf 819754093060210740) (lf 2617548835) (lf 2617548835)) (node (lf 13758980291) (lf 1103490770423824406) (lf 13758980291) (lf 13758980291)) (node (lf 16174948529) (lf 891820483057057824) (lf 16174948529) (lf 16174948529)) (lf 963870385144250422))) (node (node (node (lf 13221666949) (lf 963856087935942684) (lf 13221666949) (lf 13221666949)) (node (lf 4228259887) (lf 954863182198407222) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 8781442887394336833544) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277083) (lf 8781623061066245931070) (lf 3277083) (lf 3277083))) (node (node (lf 5435957257) (lf 918833285130780712) (lf 5435957257) (lf 5435957257)) (node (lf 1107989974220161174) (lf 1008911876090445888) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 105784551419033653416149022) (lf 8781541968785162420236) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424599)) (node (node (lf 14496743560) (lf 1080981565829988392) (lf 14496743560) (lf 14496743560)) (node (lf 55530505183301) (lf 1080987063388209242) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712081639) (lf 7305793441184017317910) (lf 16712081639) (lf 16712081639)) (lf 85770967695388)) (node (node (lf 88253503491431971867082756) (lf 7896071253637961613364) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5436465227) (lf 1103492970386636836) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 7969741127546529169444) (lf 1728691) (lf 1728691)) (lf 1008911876090232839))) (node (node (node (lf 79174032212100) (lf 9150395794262824747036) (lf 79174032212100) (lf 79174032212100)) (node (lf 91882494649641645491191824) (lf 963870384271835190) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 135804653068439) (lf 6051198665889813790732) (lf 135804653068439) (lf 135804653068439)) (node (lf 3195179) (lf 8781650092559614853200) (lf 3195179) (lf 3195179))) (node (node (lf 10403094675) (lf 100061598367784) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 963882476215304264) (lf 1531963) (lf 1531963)) (node (lf 6510223393) (lf 1071938082556870676) (lf 6510223393) (lf 6510223393)) (lf 3424615)) (node (node (lf 18143888236565) (lf 131949851967528) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276964839556) (lf 1103490769484300296) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1974509) (lf 8781623039076013375510) (lf 1974509) (lf 1974509)) (lf 126452897726504)) (node (node (lf 88858040197222780681601030) (lf 98964502806580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040714443) (lf 1103500668712976446) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 8191147093527231856678) (lf 16712130791) (lf 16712130791)) (lf 126452897726536))))) (node (node (node (node (node (lf 155653) (lf 963886877550231636) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 9150503893848021368884) (lf 127005875298467) (lf 127005875298467)) (node (lf 1712209) (lf 1103500669115629636) (lf 1712209) (lf 1712209)) (node (lf 16577650871) (lf 8781505954281794551846) (lf 16577650871) (lf 16577650871))) (node (node (lf 1155211) (lf 7822239228152575868956) (lf 1155211) (lf 1155211)) (node (lf 132504104607889) (lf 1116992771199811638) (lf 132504104607889) (lf 132504104607889)) (node (lf 9076798002144061472918) (lf 7231790286609372577804) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3178801)) (node (node (lf 14161207443) (lf 1116992771199516712) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454634) (lf 963886874261880904) (lf 104466155454634) (lf 104466155454634)) (node (lf 123709958062288) (lf 7305703368091958116372) (lf 123709958062288) (lf 123709958062288)) (lf 3285391)) (node (node (lf 86321998758028) (lf 9150395803058917769260) (lf 86321998758028) (lf 86321998758028)) (node (lf 98531217785703672605851654) (lf 1103512759717183496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175177933) (lf 8191102050933888303130) (lf 16175177933) (lf 16175177933)) (lf 9060728872))) (node (node (node (lf 1335431) (lf 117656804900950) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 98964502954036) (lf 1400875) (lf 1400875)) (node (lf 132506252353681) (lf 7231799291609604079624) (lf 132506252353681) (lf 132506252353681)) (node (lf 3178761) (lf 7969885246033140170794) (lf 3178761) (lf 3178761))) (node (node (lf 7526974222789667537028) (lf 1026906483658915868) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12550824099) (lf 8412724206189379584058) (lf 12550824099) (lf 12550824099)) (node (lf 136903762043093) (lf 7674539165976971395084) (lf 136903762043093) (lf 136903762043093)) (lf 3244351)) (node (node (lf 14295408773) (lf 1116998268757737512) (lf 14295408773) (lf 14295408773)) (node (lf 105565935583414) (lf 1117018059967332424) (lf 105565935583414) (lf 105565935583414)) (node (lf 15906676901) (lf 855766396733489174) (lf 15906676901) (lf 15906676901)) (lf 3449251)) (node (node (lf 12819095707) (lf 954857685043019820) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964745) (lf 1103489670777962516) (lf 48933166964745) (lf 48933166964745)) (node (lf 1974385) (lf 855780690384781344) (lf 1974385) (lf 1974385)) (lf 1080962874132037643))) (node (node (node (lf 4630618117) (lf 1035953267681312868) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 864791188845625398) (lf 97318390292621) (lf 97318390292621)) (node (lf 48933972254741) (lf 7231871349203642138632) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326223) (lf 7969930285327948841008) (lf 3326223) (lf 3326223))) (node (node (lf 1302663) (lf 819749693805658152) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 7896161332227578953792) (lf 34638307581975) (lf 34638307581975)) (node (lf 794701) (lf 7305703363693911605260) (lf 794701) (lf 794701)) (lf 3293515)) (node (node (lf 14429905047) (lf 1080976068271767592) (lf 14429905047) (lf 14429905047)) (node (lf 13356277955) (lf 1008922871206723668) (lf 13356277955) (lf 13356277955)) (node (lf 16577781927) (lf 7231916392896497319958) (lf 16577781927) (lf 16577781927)) (lf 837755301926486044)) (node (node (lf 11476983971) (lf 8264961099116549947444) (lf 11476983971) (lf 11476983971)) (node (lf 42336231399437) (lf 1103489671180615706) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 936857579513495584) (lf 679987) (lf 679987)) (lf 1035927978913873974))) (node (node (node (lf 581639) (lf 1116978477548240924) (lf 581639) (lf 581639)) (node (lf 4228243495) (lf 1035927976699035702) (lf 4228243495) (lf 4228243495)) (node (lf 122610110882003) (lf 7674728314962298044424) (lf 122610110882003) (lf 122610110882003)) (node (lf 3277089) (lf 8191327254005001420868) (lf 3277089) (lf 3277089))) (node (node (lf 11879456909) (lf 1026919677798285352) (lf 11879456909) (lf 11879456909)) (node (lf 8120623157) (lf 105561572720704) (lf 8120623157) (lf 8120623157)) (node (lf 1008928926440472734) (lf 8781623033578455236620) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277151)) (node (node (lf 50031738724379) (lf 126450683035688) (lf 50031738724379) (lf 50031738724379)) (node (lf 117111747289283) (lf 9150666047623862812768) (lf 117111747289283) (lf 117111747289283)) (node (lf 16644964582) (lf 8781532967083465801750) (lf 16644964582) (lf 16644964582)) (lf 105557411561483)) (node (node (lf 99517413499013) (lf 8855301945472603127860) (lf 99517413499013) (lf 99517413499013)) (node (lf 6375989323) (lf 1103486373450989606) (lf 6375989323) (lf 6375989323)) (node (lf 2007221) (lf 7305793448880598712356) (lf 2007221) (lf 2007221)) (lf 1035933476472012864)))) (node (node (node (node (lf 286731) (lf 1026937272333533268) (lf 286731) (lf 286731)) (node (lf 126456052375686) (lf 8412670159695316156468) (lf 126456052375686) (lf 126456052375686)) (node (lf 62127843418185) (lf 1103512763877933126) (lf 62127843418185) (lf 62127843418185)) (node (lf 136905708437720) (lf 8191237165519779430438) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1155085) (lf 7084387479601361141788) (lf 1155085) (lf 1155085)) (node (lf 131954281685136) (lf 9150593966940080570422) (lf 131954281685136) (lf 131954281685136)) (node (lf 48934106603593) (lf 7969660049559096819724) (lf 48934106603593) (lf 48934106603593)) (lf 3309873)) (node (node (lf 1220629) (lf 963872580610506792) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1035944469373550664) (lf 1564735) (lf 1564735)) (node (lf 1876195) (lf 7305793440084505690132) (lf 1876195) (lf 1876195)) (lf 3408241)) (node (node (lf 1302559) (lf 7822239236948668891180) (lf 1302559) (lf 1302559)) (node (lf 127008023044291) (lf 1103472078054785036) (lf 127008023044291) (lf 127008023044291)) (node (lf 15906480301) (lf 7969876230037792391194) (lf 15906480301) (lf 15906480301)) (lf 819754097288069172))) (node (node (node (lf 1597579) (lf 136348502523994) (lf 1597579) (lf 1597579)) (node (lf 10994520702000933650442) (lf 9150593965840568942644) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1080987069898670224) (lf 882780298318970888) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3293449) (lf 7305766433879904206896) (lf 3293449) (lf 3293449))) (node (node (lf 253963) (lf 9150503880653881835548) (lf 253963) (lf 253963)) (node (lf 3557072917) (lf 954868679756546112) (lf 3557072917) (lf 3557072917)) (node (lf 16711885015) (lf 855760899175350284) (lf 16711885015) (lf 16711885015)) (lf 3178821)) (node (node (lf 7822230220957683957892) (lf 117653516124200) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1581121) (lf 8265096220299510841420) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 972859988789952534) (lf 61029808136231) (lf 61029808136231)) (lf 3416479)) (node (node (lf 14966841503) (lf 1008900880974168108) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852041) (lf 1103500665894404116) (lf 48933703852041) (lf 48933703852041)) (node (lf 202317723467824) (lf 1071953475719790624) (lf 202317723467824) (lf 202317723467824)) (lf 864791193341919286))) (node (node (node (lf 10000343173) (lf 774704900767809564) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 864791190053584950) (lf 130304007577765) (lf 130304007577765)) (node (lf 1098997070630109380) (lf 8191102041038283653128) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162391) (lf 7969876249829001691198) (lf 3162391) (lf 3162391))) (node (node (lf 1187857) (lf 94564040146984) (lf 1187857) (lf 1187857)) (node (lf 100617327796375) (lf 8486457142587358347328) (lf 100617327796375) (lf 100617327796375)) (node (lf 630813) (lf 7969849200743446724620) (lf 630813) (lf 630813)) (lf 3244369)) (node (node (lf 10134659209) (lf 1008922871206674472) (lf 10134659209) (lf 10134659209)) (node (lf 13624729795) (lf 8855446078252865290324) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 8781442895090918227990) (lf 127008828350631) (lf 127008828350631)) (lf 954848892238331932)) (node (node (lf 1351717) (lf 9150404814656219037748) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 134704133701664) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007251) (lf 972891874627551264) (lf 2007251) (lf 2007251)) (lf 100064618856502))) (node (node (node (lf 1630343) (lf 7084360458003596869660) (lf 1630343) (lf 1630343)) (node (lf 62126769446959) (lf 7822338321638029361206) (lf 62126769446959) (lf 62126769446959)) (node (lf 122610110881943) (lf 8781541966586139164680) (lf 122610110881943) (lf 122610110881943)) (node (lf 3162407) (lf 8191291226307494019142) (lf 3162407) (lf 3162407))) (node (node (lf 14027202705) (lf 98964502642728) (lf 14027202705) (lf 14027202705)) (node (lf 4362510377) (lf 9150593972437638709312) (lf 4362510377) (lf 4362510377)) (node (lf 122609909481630) (lf 7674521155976508391444) (lf 122609909481630) (lf 122609909481630)) (lf 3375461)) (node (node (lf 102814874558611) (lf 1026943867054456872) (lf 102814874558611) (lf 102814874558611)) (node (lf 117111747289221) (lf 1103466580228128776) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040681643) (lf 8781541974282720559126) (lf 16040681643) (lf 16040681643)) (lf 9328721960)) (node (node (lf 1026919682631049378) (lf 954862082686779444) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 7449862223) (lf 1103503965637296166) (lf 7449862223) (lf 7449862223)) (node (lf 8121147447) (lf 7969885242734605287460) (lf 8121147447) (lf 8121147447)) (lf 105562176995392)))) (node (node (node (node (lf 548899) (lf 1117009264881107028) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 963869282344288308) (lf 22542605918217) (lf 22542605918217)) (node (lf 101553310987325458780586000) (lf 1103503968455868496) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1720444884563640414) (lf 8781541983078813581350) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 81000834017446539126980612) (lf 7822284264148849655836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959873587) (lf 1116992771602710582) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882121) (lf 6493929530858903093260) (lf 66526426882121) (lf 66526426882121)) (lf 3424567)) (node (node (lf 12147925139) (lf 918839882200645672) (lf 12147925139) (lf 12147925139)) (node (lf 69823216705591) (lf 1008923970718318664) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859779) (lf 7969885233938512265236) (lf 1859779) (lf 1859779)) (lf 3359091)) (node (node (lf 6375612447) (lf 8265006130714777223212) (lf 6375612447) (lf 6375612447)) (node (lf 1035945575395639430) (lf 1103490769752735756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 69826572574767) (lf 8191246166121964421146) (lf 69826572574767) (lf 69826572574767)) (lf 954862086109429812))) (node (node (node (lf 7158066364012550996100) (lf 1026943869403299936) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 9150666023434607001652) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5839151123) (lf 6125057697579801018376) (lf 5839151123) (lf 5839151123)) (node (lf 3244301) (lf 7305793455477668479024) (lf 3244301) (lf 3244301))) (node (node (lf 647215) (lf 9150539909450900865052) (lf 647215) (lf 647215)) (node (lf 134152566751380) (lf 1026926274868215872) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711950553) (lf 972854491231813644) (lf 16711950553) (lf 16711950553)) (lf 3227975)) (node (node (lf 10256777044238822162438) (lf 126450682888232) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4362477601) (lf 1008918473160212556) (lf 4362477601) (lf 4362477601)) (node (lf 13208400242012120989734) (lf 6494001593950499291158) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3441023)) (node (node (lf 10625756967207516225552) (lf 9150611975841031946284) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12175202411205714526218) (lf 1103478675795738646) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 132507191877809) (lf 972881979022753824) (lf 132507191877809) (lf 132507191877809)) (lf 918834388870463542))) (node (node (node (lf 11074117765) (lf 85766739132444) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693858444) (lf 9150449851752004452406) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098997070629994644) (lf 7305703361494888349704) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3293463) (lf 8191291221909447508030) (lf 3293463) (lf 3293463))) (node (node (lf 5435957261) (lf 819754091852234792) (lf 5435957261) (lf 5435957261)) (node (lf 135801968320663) (lf 8265105220901695832128) (lf 135801968320663) (lf 135801968320663)) (node (lf 69825498701911) (lf 8781532961585907662860) (lf 69825498701911) (lf 69825498701911)) (lf 3473749)) (node (node (lf 10067542152) (lf 116556688949288) (lf 10067542152) (lf 10067542152)) (node (lf 15235375299) (lf 9150593984532266614870) (lf 15235375299) (lf 15235375299)) (node (lf 9076870067985174806694) (lf 7969849206241004863510) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1008892087766876188)) (node (node (lf 55528894308389) (lf 864790089333997620) (lf 55528894308389) (lf 55528894308389)) (node (lf 1062962225558880396) (lf 1103475378200330276) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2023603) (lf 6494001601647080685604) (lf 2023603) (lf 2023603)) (lf 954868683179196480))) (node (node (node (lf 79791760605864921497911300) (lf 810733700873879580) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62126769446953) (lf 8265096208204882935862) (lf 62126769446953) (lf 62126769446953)) (node (lf 118211661586583) (lf 5534689831825006821388) (lf 118211661586583) (lf 118211661586583)) (node (lf 3309863) (lf 8781650087062056714310) (lf 3309863) (lf 3309863))) (node (node (lf 1812111379) (lf 918834384642424872) (lf 1812111379) (lf 1812111379)) (node (lf 1405189058732671028) (lf 9150666030031676768320) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 53332690018385) (lf 882786895388737556) (lf 53332690018385) (lf 53332690018385)) (lf 3506533)) (node (node (lf 837755303000948874) (lf 1117018059967332392) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 1026932878448541828) (lf 1103475376321282056) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 130857723052202) (lf 8191291199919214952470) (lf 130857723052202) (lf 130857723052202)) (lf 123154362794024)) (node (node (lf 1026919682631049348) (lf 1035926877187407924) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16040730831) (lf 1103500667370799146) (lf 16040730831) (lf 16040730831)) (node (lf 7986798679) (lf 7305703377987562766374) (lf 7986798679) (lf 7986798679)) (lf 123154362794056)))) (node (node (node (node (lf 1204357) (lf 1008923973335646294) (lf 1204357) (lf 1204357)) (node (lf 3288670245) (lf 1008905279020679220) (lf 3288670245) (lf 3288670245)) (node (lf 123709085573325) (lf 5460866824533992112136) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195139) (lf 8781623047872106397734) (lf 3195139) (lf 3195139))) (node (node (lf 95118293049477) (lf 864776898818342940) (lf 95118293049477) (lf 95118293049477)) (node (lf 12148170899) (lf 9150449853951027707962) (lf 12148170899) (lf 12148170899)) (node (lf 66526963769417) (lf 7674521151578461880332) (lf 66526963769417) (lf 66526963769417)) (lf 3359035)) (node (node (lf 10537312389) (lf 1008911876090232872) (lf 10537312389) (lf 10537312389)) (node (lf 106115691405495) (lf 8456454216) (lf 106115691405495) (lf 106115691405495)) (node (lf 195719848542244) (lf 8781587009179482718228) (lf 195719848542244) (lf 195719848542244)) (lf 3252619)) (node (node (lf 4228112407) (lf 963864884029227052) (lf 4228112407) (lf 4228112407)) (node (lf 48933166964805) (lf 1103503963892465676) (lf 48933166964805) (lf 48933166964805)) (node (lf 13503584176538181550126) (lf 936838887815544864) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1026919680147488820))) (node (node (node (lf 2483101701) (lf 1117015861950873696) (lf 2483101701) (lf 2483101701)) (node (lf 24741897609229) (lf 837769591081353270) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134467) (lf 7969732104954111623176) (lf 14430134467) (lf 14430134467)) (node (lf 3211535) (lf 7674737344151785357360) (lf 3211535) (lf 3211535))) (node (node (lf 1302673) (lf 1116978477548650524) (lf 1302673) (lf 1302673)) (node (lf 3691405351) (lf 105561572573248) (lf 3691405351) (lf 3691405351)) (node (lf 745557) (lf 7969741114352389636108) (lf 745557) (lf 745557)) (lf 3457353)) (node (node (lf 12282159251) (lf 954875276826345512) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 9150593979034708475980) (lf 1597507) (lf 1597507)) (node (lf 16577847527) (lf 8191102048734865047574) (lf 16577847527) (lf 16577847527)) (lf 85770966990876)) (node (node (lf 2885984291) (lf 7527091336166825705524) (lf 2885984291) (lf 2885984291)) (node (lf 927853687049044106) (lf 1103496267982045206) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1085498367919390896) (lf 936856480001851424) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 100064886997046))) (node (node (node (lf 13221798021) (lf 85767947091996) (lf 13221798021) (lf 13221798021)) (node (lf 7449485359) (lf 963870381587365942) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 7231979435594699227144) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326235) (lf 7674737355146901635140) (lf 3326235) (lf 3326235))) (node (node (lf 3288604689) (lf 954862082686615592) (lf 3288604689) (lf 3288604689)) (node (lf 1107986125593821334) (lf 1026926274868363328) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 105785658228184424664121374) (lf 7674755338759085572108) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3473751)) (node (node (lf 14496727176) (lf 1117010363385823272) (lf 14496727176) (lf 14496727176)) (node (lf 55531042054213) (lf 1117015860944044122) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081637) (lf 7453367393773962166294) (lf 16712081637) (lf 16712081637)) (lf 85771236130844)) (node (node (lf 88255274378863047984037892) (lf 864790090541957172) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436465223) (lf 1103496268921569316) (lf 5436465223) (lf 5436465223)) (node (lf 1108019663920054450) (lf 8191102056431446442020) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 1008911878707740736))) (node (node (node (lf 106507) (lf 6863008536317934354460) (lf 106507) (lf 106507)) (node (lf 91882494649641645491159056) (lf 1008906378532306998) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 135804116066455) (lf 6124985642184786214924) (lf 135804116066455) (lf 135804116066455)) (node (lf 3244331) (lf 8781650096957661364312) (lf 3244331) (lf 3244331))) (node (node (lf 12013707411) (lf 1008906378532012072) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 112156226453576) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287299617) (lf 7010510426915794632724) (lf 53332287299617) (lf 53332287299617)) (lf 3457383)) (node (node (lf 18143888236557) (lf 136347898544168) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 1103492968507588616) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 855768595756744730) (lf 1941733) (lf 1941733)) (lf 126453166161960)) (node (node (lf 88859811084653856798556166) (lf 7822338320538517733428) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972615) (lf 1103512763341062206) (lf 14966972615) (lf 14966972615)) (node (lf 16712130775) (lf 8781442903887011250214) (lf 16712130775) (lf 16712130775)) (lf 131948912115719))))) (node (node (node (node (node (lf 286725) (lf 116557561413716) (lf 286725) (lf 286725)) (node (lf 100066766635142) (lf 7896161325630509187124) (lf 100066766635142) (lf 100066766635142)) (node (lf 53331750412361) (lf 1103512763743715396) (lf 53331750412361) (lf 53331750412361)) (node (lf 2039929) (lf 7305793449980110340134) (lf 2039929) (lf 2039929))) (node (node (lf 1269899) (lf 819740900128636956) (lf 1269899) (lf 1269899)) (node (lf 105564995944592) (lf 100064014581814) (lf 105564995944592) (lf 105564995944592)) (node (lf 9076798001593970114710) (lf 7305577262904345001996) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3211569)) (node (node (lf 12013756563) (lf 100064014286888) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454618) (lf 116554273030216) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101264080) (lf 7674638249566820237332) (lf 15101264080) (lf 15101264080)) (lf 3309935)) (node (node (lf 10537353364) (lf 810742499382820908) (lf 10537353364) (lf 10537353364)) (node (lf 98531217821732469624815622) (lf 1103463281961631756) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175177901) (lf 7305676349792728727578) (lf 16175177901) (lf 16175177901)) (lf 819749699509993516))) (node (node (node (lf 1597575) (lf 117656200593419) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 8412724202890844700724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1080987069898670284) (lf 8191029983444245594120) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3211529) (lf 8781541985277836836906) (lf 3211529) (lf 3211529))) (node (node (lf 7527046280383705464964) (lf 1035913683047874588) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12550824083) (lf 9150593969139103825978) (lf 12550824083) (lf 12550824083)) (node (lf 14564384981) (lf 8191048000041778364428) (lf 14564384981) (lf 14564384981)) (lf 3277119)) (node (node (lf 14295670933) (lf 105561572507688) (lf 14295670933) (lf 14295670933)) (node (lf 105565935583390) (lf 126452293746760) (lf 105565935583390) (lf 105565935583390)) (node (lf 15369543845) (lf 882787994900365334) (lf 15369543845) (lf 15369543845)) (lf 3473785)) (node (node (lf 14966579355) (lf 8265096202707324796972) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852101) (lf 1103490770289606676) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856716849) (lf 882802288551657504) (lf 62129856716849) (lf 62129856716849)) (lf 1116991672695062580))) (node (node (node (lf 2483200005) (lf 1117018061242564708) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577771) (lf 7527136373262611120182) (lf 130304007577771) (lf 130304007577771)) (node (lf 5704818709) (lf 7305658325498614562824) (lf 5704818709) (lf 5704818709)) (node (lf 3178773) (lf 8781587024572645507120) (lf 3178773) (lf 3178773))) (node (node (lf 1695879) (lf 864785690750451752) (lf 1695879) (lf 1695879)) (node (lf 93696104730988573316399126) (lf 954868680159297600) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 794653) (lf 7674638245168773726220) (lf 794653) (lf 794653)) (lf 3342667)) (node (node (lf 100615985488019) (lf 1117004865827602472) (lf 100615985488019) (lf 100615985488019)) (node (lf 13624713411) (lf 1026937269984641108) (lf 13624713411) (lf 13624713411)) (node (lf 15503777959) (lf 7305703369191469744150) (lf 15503777959) (lf 15503777959)) (lf 864776899690758172)) (node (node (lf 12013854883) (lf 8412535051706494795828) (lf 12013854883) (lf 12013854883)) (node (lf 44535388872717) (lf 134701180551200) (lf 44535388872717) (lf 44535388872717)) (node (lf 1666396739890462770) (lf 972886377069330464) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1080963975187660854))) (node (node (node (lf 1122439) (lf 6641602571436743295004) (lf 1122439) (lf 1122439)) (node (lf 7449468967) (lf 1080963973643829302) (lf 7449468967) (lf 7449468967)) (node (lf 119311441748167) (lf 8191237149027105013768) (lf 119311441748167) (lf 119311441748167)) (node (lf 3293473) (lf 8781623064364780814404) (lf 3293473) (lf 3293473))) (node (node (lf 14026940557) (lf 1035926877187244072) (lf 14026940557) (lf 14026940557)) (node (lf 4362526761) (lf 8412724209487914467392) (lf 4362526761) (lf 4362526761)) (node (lf 123160269340830) (lf 6493929535256949604372) (lf 123160269340830) (lf 123160269340830)) (lf 3318163)) (node (node (lf 50031738740763) (lf 131948912263208) (lf 50031738740763) (lf 50031738740763)) (node (lf 125907840311491) (lf 1103458883646619656) (lf 125907840311491) (lf 125907840311491)) (node (lf 16644964580) (lf 7674737329858134196246) (lf 16644964580) (lf 16644964580)) (lf 105562444922920)) (node (node (lf 125906229502117) (lf 9150449850652492824628) (lf 125906229502117) (lf 125906229502117)) (node (lf 7449731147) (lf 1103489671985922086) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 7674728330355460833316) (lf 2023543) (lf 2023543)) (lf 1080969472745799744)))) (node (node (node (node (lf 548875) (lf 1026937272601968724) (lf 548875) (lf 548875)) (node (lf 1035927981061849222) (lf 8855392017465150701620) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 62128917192781) (lf 1103496271471706186) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007277) (lf 7674737338654227218470) (lf 2007277) (lf 2007277))) (node (node (lf 42334217805837) (lf 837755301054070812) (lf 42334217805837) (lf 42334217805837)) (node (lf 1466419) (lf 1008906380545622070) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 8191020978444014092300) (lf 66526426882133) (lf 66526426882133)) (lf 3375413)) (node (node (lf 46732801187861) (lf 1008908577555300392) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738356244535) (lf 1117009263874179144) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 8191237155624174780436) (lf 15369789603) (lf 15369789603)) (lf 3441009)) (node (node (lf 2214846491) (lf 819749696221659180) (lf 2214846491) (lf 2214846491)) (node (lf 127008023109831) (lf 1103473177566429196) (lf 127008023109831) (lf 127008023109831)) (node (lf 1957999) (lf 8781532969282489057306) (lf 1957999) (lf 1957999)) (lf 864790093561856052))) (node (node (node (lf 1335443) (lf 136348770959450) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 1008905281033994292) (lf 11611234467) (lf 11611234467)) (node (lf 1080987069898653840) (lf 891787497707929608) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3326217) (lf 7674701315354766327856) (lf 3326217) (lf 3326217))) (node (node (lf 385035) (lf 954848888949997596) (lf 385035) (lf 385035)) (node (lf 1387137825643986964) (lf 963875879145504832) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 136904298930389) (lf 882782497342226444) (lf 136904298930389) (lf 136904298930389)) (lf 3293509)) (node (node (lf 1237015) (lf 6040387624) (lf 1237015) (lf 1237015)) (node (lf 4362592305) (lf 8412670172889455689804) (lf 4362592305) (lf 4362592305)) (node (lf 13208400242012121219142) (lf 1071939182068498454) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3359103)) (node (node (lf 53328528777233) (lf 1080958476085837868) (lf 53328528777233) (lf 53328528777233)) (node (lf 12101460473106039095364) (lf 134700240994326) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16175194349) (lf 882809985133166624) (lf 16175194349) (lf 16175194349)) (lf 100060390408199))) (node (node (node (lf 11074084997) (lf 810733698323644444) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 8265006136212335362102) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1098997070630109332) (lf 7969759126551875895304) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3211543) (lf 7674737351848366751806) (lf 3211543) (lf 3211543))) (node (node (lf 1140957193) (lf 1008900880973791272) (lf 1140957193) (lf 1140957193)) (node (lf 105015642742935) (lf 8855392024062220468288) (lf 105015642742935) (lf 105015642742935)) (node (lf 1826911) (lf 7305793435686459179020) (lf 1826911) (lf 1826911)) (lf 3342673)) (node (node (lf 14563860629) (lf 1026937269984591912) (lf 14563860629) (lf 14563860629)) (node (lf 14161600707) (lf 9150593983432754987092) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941383) (lf 7231979443291280621590) (lf 135805726941383) (lf 135805726941383)) (lf 963856091493089308)) (node (node (lf 55528894275619) (lf 819754096684089396) (lf 55528894275619) (lf 55528894275619)) (node (lf 1062963875027697860) (lf 134704670638112) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007219) (lf 999913472794427424) (lf 2007219) (lf 2007219)) (lf 100064887291958))) (node (node (node (lf 1122313) (lf 810733699665920028) (lf 1122313) (lf 1122313)) (node (lf 35737416605737) (lf 918834385582129206) (lf 35737416605737) (lf 35737416605737)) (node (lf 135804250415303) (lf 8191291192222633558024) (lf 135804250415303) (lf 135804250415303)) (node (lf 3211559) (lf 8781587036667273412678) (lf 3211559) (lf 3211559))) (node (node (lf 936845489248239752) (lf 837769590141796392) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8120705077) (lf 9150611986836148224064) (lf 8120705077) (lf 8120705077)) (node (lf 1843297) (lf 8781325800401094754324) (lf 1843297) (lf 1843297)) (lf 3391845)) (node (node (lf 6862900449933387776138) (lf 1080987063388209192) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 125907840311429) (lf 134699301470216) (lf 125907840311429) (lf 125907840311429)) (node (lf 15235375275) (lf 7674755344256643710998) (lf 15235375275) (lf 15235375275)) (lf 116557292929064)) (node (node (lf 1026915284114751620) (lf 963869282075738164) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448523) (lf 1103512761730449446) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 8191291207615796346916) (lf 8523800679) (lf 8523800679)) (lf 112155286896647)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116557293273172) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 8265105214304626065460) (lf 3288670247) (lf 3288670247)) (node (lf 101553901283135817486237712) (lf 1103512764549021776) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1720444884563640382) (lf 7969930279830390702118) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 95118293082253) (lf 864776896402423836) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282405043) (lf 864793387868880954) (lf 12282405043) (lf 12282405043)) (node (lf 53332287332425) (lf 7231799293808627335180) (lf 53332287332425) (lf 53332287332425)) (lf 3227961)) (node (node (lf 14295408787) (lf 954868679756480552) (lf 14295408787) (lf 14295408787)) (node (lf 69823216705567) (lf 1117010363385823304) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859747) (lf 8781541973183208931348) (lf 1859747) (lf 1859747)) (lf 3391859)) (node (node (lf 2080595991) (lf 9150449846254446313516) (lf 2080595991) (lf 2080595991)) (node (lf 1035945575865442438) (lf 1103492968776024076) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 13503521126143398363182) (lf 8781541976481743814682) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 963869285364187188))) (node (node (node (lf 1089541) (lf 1026943869671735392) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1080962875072053300) (lf 1417261) (lf 1417261)) (node (lf 14430150867) (lf 6493992579054663139336) (lf 14430150867) (lf 14430150867)) (node (lf 3293453) (lf 7674728336952530599984) (lf 3293453) (lf 3293453))) (node (node (lf 81605370723245044590002182) (lf 1008892084881145884) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1098977826827436180) (lf 1035933474257174592) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1117015867454570708) (lf 999876089398689804) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3260743)) (node (node (lf 10256777044239291965446) (lf 131948912115752) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953567408) (lf 1080976068271882316) (lf 12953567408) (lf 12953567408)) (node (lf 16040911075) (lf 7010510428015306260502) (lf 16040911075) (lf 16040911075)) (lf 3473791)) (node (node (lf 10625756967207516209168) (lf 9150666019036560490540) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12175256455500821782538) (lf 1103486372377247766) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16175177937) (lf 999903577189629984) (lf 16175177937) (lf 16175177937)) (lf 954863185621057590))) (node (node (node (lf 13221601413) (lf 918820090991149084) (lf 13221601413) (lf 13221601413)) (node (lf 3288719403) (lf 864791192469504054) (lf 3288719403) (lf 3288719403)) (node (lf 1761367) (lf 7674638242969750470664) (lf 1761367) (lf 1761367)) (node (lf 3326231) (lf 8781587032269226901566) (lf 3326231) (lf 3326231))) (node (node (lf 2214731785) (lf 864790088797028392) (lf 2214731785) (lf 2214731785)) (node (lf 855784546461073558) (lf 8855401031261475225664) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690001951) (lf 7674737324360576057356) (lf 53332690001951) (lf 53332690001951)) (lf 3490133)) (node (node (lf 14496743572) (lf 1008923970718318632) (lf 14496743572) (lf 14496743572)) (node (lf 1613893) (lf 1080981566769725526) (lf 1613893) (lf 1613893)) (node (lf 16175128805) (lf 8191210135125922136086) (lf 16175128805) (lf 16175128805)) (lf 1116978478555529244)) (node (node (lf 55528894341157) (lf 7527136372163099492404) (lf 55528894341157) (lf 55528894341157)) (node (lf 1062963875027648652) (lf 1103489671851704356) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1859795) (lf 7305658340891777351716) (lf 1859795) (lf 1859795)) (lf 963875882433953856))) (node (node (node (lf 9740205152082650513412) (lf 8264952078723155656732) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 91880723694654925561987088) (lf 9150539923744552026166) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 135804653068487) (lf 5682263784414951669772) (lf 135804653068487) (lf 135804653068487)) (node (lf 3326247) (lf 8191327260602071187536) (lf 3326247) (lf 3326247))) (node (node (lf 1812127763) (lf 954863182198259752) (lf 1812127763) (lf 1812127763)) (node (lf 1405189058061565992) (lf 1080969472141819968) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 53332690018337) (lf 891794094777696276) (lf 53332690018337) (lf 53332690018337)) (lf 3359079)) (node (node (lf 837756402512576650) (lf 125352782102568) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1026937276495052932) (lf 1103486371437723656) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 129757540335786) (lf 8781587010278994346006) (lf 129757540335786) (lf 129757540335786)) (lf 125353386082344)) (node (node (lf 56628540153895) (lf 1080962874132201524) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893198023) (lf 1103512761998884906) (lf 13893198023) (lf 13893198023)) (node (lf 7986798647) (lf 7674638259462424887334) (lf 7986798647) (lf 7986798647)) (lf 123151745351691)))) (node (node (node (node (lf 1335429) (lf 1008923970718318603) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 1026919677798596660) (lf 26940786647049) (lf 26940786647049)) (node (lf 132506252353743) (lf 6124994647185017716744) (lf 132506252353743) (lf 132506252353743)) (node (lf 3318163) (lf 7305703380186586021930) (lf 3318163) (lf 3318163))) (node (node (lf 112710479093893) (lf 954848888547246108) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550856883) (lf 1008908577555415098) (lf 12550856883) (lf 12550856883)) (node (lf 12691792317210438565960) (lf 7969669056758351577100) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3391803)) (node (node (lf 12147990677) (lf 1026926274868150312) (lf 12147990677) (lf 12147990677)) (node (lf 106115691405471) (lf 1026943867054456904) (lf 106115691405471) (lf 106115691405471)) (node (lf 1603336999258325028) (lf 8781623037976501747732) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375481)) (node (node (lf 6375596055) (lf 1008900880974020652) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 1103512759985618956) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194343) (lf 999889283538255904) (lf 16175194343) (lf 16175194343)) (lf 1026919680415924276))) (node (node (node (lf 4630585349) (lf 1117015862219309152) (lf 4630585349) (lf 4630585349)) (node (lf 1351106279510458404) (lf 837769592289312822) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14430134419) (lf 8191093033839028895752) (lf 14430134419) (lf 14430134419)) (node (lf 3244303) (lf 7969885249331675054128) (lf 3244303) (lf 3244303))) (node (node (lf 1695889) (lf 8855446047466539712540) (lf 1695889) (lf 1695889)) (node (lf 4228309031) (lf 7822338327135587500096) (lf 4228309031) (lf 4228309031)) (node (lf 745549) (lf 7305676342096147333132) (lf 745549) (lf 745549)) (lf 3162443)) (node (node (lf 14429642899) (lf 112156226453544) (lf 14429642899) (lf 14429642899)) (node (lf 4765294659) (lf 9150611993433217990732) (lf 4765294659) (lf 4765294659)) (node (lf 16040911047) (lf 8781397859094644441110) (lf 16040911047) (lf 16040911047)) (lf 810733704162213916)) (node (node (lf 2886000675) (lf 7822239241346715402292) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 1103512760656707606) (lf 1679437) (lf 1679437)) (node (lf 974947) (lf 972885277557686304) (lf 974947) (lf 974947)) (lf 1008906381149601846))) (node (node (node (lf 73735) (lf 1008892084880736284) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 100061598515254) (lf 3154468903) (lf 3154468903)) (node (lf 52232641372183) (lf 7305766411889671651336) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178785) (lf 8781541999571487998020) (lf 3178785) (lf 3178785))) (node (node (lf 5436088337) (lf 963869282075574312) (lf 5436088337) (lf 5436088337)) (node (lf 1107989974220062870) (lf 1035933474257322048) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 105785658228184424395685918) (lf 7969930265536739541004) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3490135)) (node (node (lf 1269787) (lf 117656200593448) (lf 1269787) (lf 1269787)) (node (lf 55531042086981) (lf 1117018059967332442) (lf 55531042086981) (lf 55531042086981)) (node (lf 136355549855972) (lf 7674728322658879438870) (lf 136355549855972) (lf 136355549855972)) (lf 98965375057960)) (node (node (lf 99517413499043) (lf 8265006135112823734324) (lf 99517413499043) (lf 99517413499043)) (node (lf 6376005711) (lf 1103500666968145956) (lf 6376005711) (lf 6376005711)) (node (lf 2040053) (lf 7674638258362913259556) (lf 2040053) (lf 2040053)) (lf 1008911876090232843))) (node (node (node (lf 221195) (lf 7084369465202851627036) (lf 221195) (lf 221195)) (node (lf 106114751766673) (lf 1026920777310224438) (lf 106114751766673) (lf 106114751766673)) (node (lf 8191327264458147414166) (lf 6272559594774731063308) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3309867)) (node (node (lf 14161191059) (lf 1026920777309929512) (lf 14161191059) (lf 14161191059)) (node (lf 1414164371814629402) (lf 1080976068271767624) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 123710025179345) (lf 7305676346494193844244) (lf 123710025179345) (lf 123710025179345)) (lf 3162479)) (node (node (lf 15944730714125) (lf 7084360466799689891884) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687899719) (lf 1103496267042521096) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941709) (lf 891797393312579610) (lf 1941709) (lf 1941709)) (lf 131950455947304)) (node (node (lf 88859811120682653817520134) (lf 918833286070501428) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714439) (lf 1103490773510832196) (lf 16040714439) (lf 16040714439)) (node (lf 16712130743) (lf 7305766428382346068006) (lf 16712130743) (lf 16712130743)) (lf 131950455947336))))) (node (node (node (node (node (lf 548869) (lf 1008922873824018516) (lf 548869) (lf 548869)) (node (lf 126455045701766) (lf 954862083089530932) (lf 126455045701766) (lf 126455045701766)) (node (lf 62128917192783) (lf 1103496271203270726) (lf 62128917192783) (lf 62128917192783)) (node (lf 206716307161176) (lf 7674728331454972461094) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1400971) (lf 9150404801462079504412) (lf 1400971) (lf 1400971)) (node (lf 131954281685164) (lf 8412724203990356328502) (lf 131954281685164) (lf 131954281685164)) (node (lf 1777753) (lf 7453151215494289850380) (lf 1777753) (lf 1777753)) (lf 3244337)) (node (node (lf 14161240211) (lf 864793387331960872) (lf 14161240211) (lf 14161240211)) (node (lf 104466155389082) (lf 1008922871206674504) (lf 104466155389082) (lf 104466155389082)) (node (lf 6913040483) (lf 7969786154746709934100) (lf 6913040483) (lf 6913040483)) (lf 3342703)) (node (node (lf 10537353356) (lf 7084369473998944649260) (lf 10537353356) (lf 10537353356)) (node (lf 98531217821735768226848774) (lf 1103466580496564236) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15906676941) (lf 7305703371390492999706) (lf 15906676941) (lf 15906676941)) (lf 864785695515344940))) (node (node (node (lf 1204363) (lf 117657073336406) (lf 1204363) (lf 1204363)) (node (lf 10994466657705893576714) (lf 8486511179185817124916) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1008921229322190992) (lf 8781325793804024987656) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3227913) (lf 8781587021274110623786) (lf 3227913) (lf 3227913))) (node (node (lf 385041) (lf 1116978477548503068) (lf 385041) (lf 385041)) (node (lf 1482805) (lf 1116994970625966138) (lf 1482805) (lf 1482805)) (node (lf 136904298930391) (lf 8781343810401557757964) (lf 136904298930391) (lf 136904298930391)) (lf 3309887)) (node (node (lf 99516339626117) (lf 112155286896680) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565935550622) (lf 1117024657037197384) (lf 105565935550622) (lf 105565935550622)) (node (lf 9003074083391570215076) (lf 891795194289324054) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3187075)) (node (node (lf 12819095703) (lf 8412670155297269645356) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 1103492969312894996) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317723713616) (lf 891809487940616224) (lf 202317723713616) (lf 202317723713616)) (lf 98965107228724))) (node (node (node (lf 4630814725) (lf 1117024657037197323) (lf 4630814725) (lf 4630814725)) (node (lf 130303739125925) (lf 7822284278442500816950) (lf 130303739125925) (lf 130303739125925)) (node (lf 12544182333624451366932) (lf 7674593206973476683784) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3195157) (lf 8781623053369664536624) (lf 3195157) (lf 3195157))) (node (node (lf 1695903) (lf 94562832187432) (lf 1695903) (lf 1695903)) (node (lf 105015642841255) (lf 8265096213702441074752) (lf 105015642841255) (lf 105015642841255)) (node (lf 696397) (lf 7969786150348663422988) (lf 696397) (lf 696397)) (lf 3178833)) (node (node (lf 118209782145171) (lf 963886874261880872) (lf 118209782145171) (lf 118209782145171)) (node (lf 14161584323) (lf 1117009263874228308) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 7674638250666331865110) (lf 131407143526599) (lf 131407143526599)) (lf 918820095219302428)) (node (node (lf 15235080355) (lf 8486322028001467220020) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082885) (lf 134701985955872) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023669) (lf 999907975236206624) (lf 2023669) (lf 2023669)) (lf 1116992772206690358))) (node (node (node (lf 1237127) (lf 8412490002516081475612) (lf 1237127) (lf 1237127)) (node (lf 7449600047) (lf 1116992771199664182) (lf 7449600047) (lf 7449600047)) (node (lf 119311441748119) (lf 7674737322161552801800) (lf 119311441748119) (lf 119311441748119)) (node (lf 3195173) (lf 7674755370644922777670) (lf 3195173) (lf 3195173))) (node (node (lf 11879456905) (lf 1080962874132037672) (lf 11879456905) (lf 11879456905)) (node (lf 8120705079) (lf 8486511185782886891584) (lf 8120705079) (lf 8120705079)) (node (lf 123160269275294) (lf 7231799298206673846292) (lf 123160269275294) (lf 123160269275294)) (lf 3342687)) (node (node (lf 85232590831888008332066826) (lf 136347495645224) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 125908377182403) (lf 1103463281693196296) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040878283) (lf 7969885235038023893014) (lf 16040878283) (lf 16040878283)) (lf 4832165895)) (node (node (lf 125906229436549) (lf 864790092957876276) (lf 125906229436549) (lf 125906229436549)) (node (lf 6375989319) (lf 1103492970520854566) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 8191237164420267802660) (lf 8523817079) (lf 8523817079)) (lf 1116998269764829248)))) (node (node (node (node (lf 286739) (lf 1035944471588290644) (lf 286739) (lf 286739)) (node (lf 26940786663461) (lf 9150539922645040398388) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192777) (lf 1103500669518282826) (lf 62128917192777) (lf 62128917192777)) (node (lf 1999084) (lf 7969885243834116915238) (lf 1999084) (lf 1999084))) (node (node (lf 80999653353768227677749252) (lf 864776895194464284) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3691421747) (lf 9150611981338590085174) (lf 3691421747) (lf 3691421747)) (node (lf 53332287348809) (lf 8781316788803793485836) (lf 53332287348809) (lf 53332287348809)) (lf 3391797)) (node (node (lf 10182836931262867980292) (lf 102263037575208) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 69823350956091) (lf 116556688949320) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892579) (lf 8781532965983954173972) (lf 1892579) (lf 1892579)) (lf 3457393)) (node (node (lf 2214846487) (lf 864785691287486508) (lf 2214846487) (lf 2214846487)) (node (lf 963883583311200390) (lf 1103475376589717516) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 69826572574823) (lf 7674737332057157451802) (lf 69826572574823) (lf 69826572574823)) (lf 864790093830291508))) (node (node (node (lf 1597587) (lf 9060728922) (lf 1597587) (lf 1597587)) (node (lf 12550774955) (lf 9150611980239078457396) (lf 12550774955) (lf 12550774955)) (node (lf 1728595) (lf 936823494652723208) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 7969849220534656024624) (lf 3178765) (lf 3178765))) (node (node (lf 385055) (lf 8265096193911231774748) (lf 385055) (lf 385055)) (node (lf 99517816152213) (lf 105559156654144) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101272277) (lf 891789696731185164) (lf 15101272277) (lf 15101272277)) (lf 3162439)) (node (node (lf 10256632915856606773254) (lf 123151745351720) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592289) (lf 8855392030659290234956) (lf 4362592289) (lf 4362592289)) (node (lf 13208400242012121219110) (lf 7231862349700968775702) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3383707)) (node (node (lf 10625612834976808796176) (lf 8412724198492798189612) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1663051) (lf 1103472078725873686) (lf 1663051) (lf 1663051)) (node (lf 16175194321) (lf 891817184522125344) (lf 16175194321) (lf 16175194321)) (lf 100064618414134))) (node (node (node (lf 13221568645) (lf 819740897712603164) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693907596) (lf 8412580088802280210486) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9002984002601856041108) (lf 7010555456314998652936) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3227927) (lf 7969885257028256448574) (lf 3227927) (lf 3227927))) (node (node (lf 2214731789) (lf 1116987273641295912) (lf 2214731789) (lf 2214731789)) (node (lf 135802505322663) (lf 9150539929242110165056) (lf 135802505322663) (lf 135802505322663)) (node (lf 53332690034775) (lf 7674728317161321299980) (lf 53332690034775) (lf 53332690034775)) (lf 3375445)) (node (node (lf 14563860617) (lf 1080980466318344232) (lf 14563860617) (lf 14563860617)) (node (lf 15235342531) (lf 9150611997831264501844) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 7305766419586253045782) (lf 131407143297191) (lf 131407143297191)) (lf 85771235835932)) (node (node (lf 29140078370853) (lf 7084387492795500675124) (lf 29140078370853) (lf 29140078370853)) (node (lf 936861435992506508) (lf 134705073340448) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2023651) (lf 1071971067906097184) (lf 2023651) (lf 2023651)) (lf 102263910252602))) (node (node (node (lf 9740061023700435124228) (lf 7527082315773431414812) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695672361) (lf 8265060179407863906358) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311441649815) (lf 8191327221019652587528) (lf 119311441649815) (lf 119311441649815)) (node (lf 3227943) (lf 8191327255104513048646) (lf 3227943) (lf 3227943))) (node (node (lf 1204243) (lf 864791188308672552) (lf 1204243) (lf 1204243)) (node (lf 8120606761) (lf 8855473088855513284672) (lf 8120606761) (lf 8120606761)) (node (lf 6510338129) (lf 7010456383720266088468) (lf 6510338129) (lf 6510338129)) (lf 3424613)) (node (node (lf 711654513434574986) (lf 1117015860944044072) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182341) (lf 1103472077786349576) (lf 125908377182341) (lf 125908377182341)) (node (lf 130857723248842) (lf 8781559988681230073878) (lf 130857723248842) (lf 130857723248842)) (lf 117656804573224)) (node (node (lf 1026919682161262724) (lf 98962086887476) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14027448519) (lf 1103489672254357546) (lf 14027448519) (lf 14027448519)) (node (lf 8523800663) (lf 7010555472807673069606) (lf 8523800663) (lf 8523800663)) (lf 116557292929096)))) (node (node (node (node (lf 1106053) (lf 117656804606038) (lf 1106053) (lf 1106053)) (node (lf 26940786663433) (lf 9150548929844295155764) (lf 26940786663433) (lf 26940786663433)) (node (lf 101553901350691461298487312) (lf 1103503968992739416) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1720444884563509310) (lf 8191291208715307974694) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 112710479126669) (lf 8486367050803601473564) (lf 112710479126669) (lf 112710479126669)) (node (lf 12550840499) (lf 7896071256936496496698) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769429) (lf 7305586270103599759372) (lf 66526963769429) (lf 66526963769429)) (lf 3277113)) (node (node (lf 99516339626131) (lf 963875879145439272) (lf 99516339626131) (lf 99516339626131)) (node (lf 96111964126363120197550110) (lf 123151745499208) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 7674755343157132083220) (lf 1876069) (lf 1876069)) (lf 3424627)) (node (node (lf 4228112411) (lf 864785694911365164) (lf 4228112411) (lf 4228112411)) (node (lf 8486466157489704943750) (lf 1103496267310956556) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13503584177088541343790) (lf 7969930273233320935450) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 98965106933812))) (node (node (node (lf 872488965) (lf 1035951068658057312) (lf 872488965) (lf 872488965)) (node (lf 26941055131685) (lf 1116991672091082804) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916739) (lf 7305649318299359805448) (lf 14295916739) (lf 14295916739)) (node (lf 3326221) (lf 7969876242132420296752) (lf 3326221) (lf 3326221))) (node (node (lf 1187979) (lf 1026906483659063324) (lf 1187979) (lf 1187979)) (node (lf 134152566636692) (lf 1080969471201968192) (lf 134152566636692) (lf 134152566636692)) (node (lf 52232909840411) (lf 1071933684510359564) (lf 52232909840411) (lf 52232909840411)) (lf 3293511)) (node (node (lf 84023517546408279781031942) (lf 136347495497768) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1581246) (lf 1117004865827717196) (lf 1581246) (lf 1581246)) (node (lf 15504007367) (lf 7305658333195195957270) (lf 15504007367) (lf 15504007367)) (lf 3506559)) (node (node (lf 1335331) (lf 7084369478396991160372) (lf 1335331) (lf 1335331)) (node (lf 12175256455500754599946) (lf 1103489670912180246) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16175177905) (lf 1071961172301299744) (lf 16175177905) (lf 16175177905)) (lf 963870384875814966))) (node (node (node (lf 11074183301) (lf 954848888546983964) (lf 11074183301) (lf 11074183301)) (node (lf 3288719399) (lf 918834384642572342) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 7969786148149640167432) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195163) (lf 8191327250706466537534) (lf 3195163) (lf 3195163))) (node (node (lf 3288473609) (lf 98960878764072) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974220161190) (lf 9150548936441364922432) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 69825364451415) (lf 7969885229540465754124) (lf 69825364451415) (lf 69825364451415)) (lf 3359063)) (node (node (lf 118757323341960) (lf 1035945568885194792) (lf 118757323341960) (lf 118757323341960)) (node (lf 46734412161093) (lf 1026943867054456922) (lf 46734412161093) (lf 46734412161093)) (node (lf 16711999717) (lf 8781505945485701529622) (lf 16711999717) (lf 16711999717)) (lf 1116978478823964700)) (node (node (lf 55528894275589) (lf 7822284277342989189172) (lf 55528894275589) (lf 55528894275589)) (node (lf 1695823) (lf 1103490771363348516) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 7674593222366639472676) (lf 1859763) (lf 1859763)) (lf 105562445135936))) (node (node (node (lf 9740205152083120300038) (lf 8412526031313100505116) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 91882494582086001678942224) (lf 9150548930943806783542) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976533143) (lf 666609712812425228) (lf 122609976533143) (lf 122609976533143)) (node (lf 3162411) (lf 8781623070961850581072) (lf 3162411) (lf 3162411))) (node (node (lf 10134659219) (lf 963870381587218472) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058732671016) (lf 1116998269160849472) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 53332689952801) (lf 936830091722489876) (lf 53332689952801) (lf 53332689952801)) (lf 3408231)) (node (node (lf 1286173) (lf 1117024657037197352) (lf 1286173) (lf 1286173)) (node (lf 8412670172895966150788) (lf 1103489669972656136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130857051963562) (lf 8191327228716233981974) (lf 130857051963562) (lf 130857051963562)) (lf 125353654517800)) (node (node (lf 56628540203047) (lf 1116991671688036404) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966972619) (lf 1103500667773452336) (lf 14966972619) (lf 14966972619)) (node (lf 7986667575) (lf 7969786164642314584102) (lf 7986667575) (lf 7986667575)) (lf 125353654517832)))) (node (node (node (node (lf 1597573) (lf 1008923973604081750) (lf 1597573) (lf 1597573)) (node (lf 2751766537) (lf 1080962874132348980) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353741) (lf 6493929528659879837704) (lf 132506252353741) (lf 132506252353741)) (node (lf 3350935) (lf 7969849217236121141290) (lf 3350935) (lf 3350935))) (node (node (lf 112711552966797) (lf 85767947354140) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388643) (lf 102263037689914) (lf 12282388643) (lf 12282388643)) (node (lf 12691900407449987498056) (lf 8781325796003048243212) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3440955)) (node (node (lf 14295474325) (lf 1035933474257109032) (lf 14295474325) (lf 14295474325)) (node (lf 106115691372703) (lf 1035951066443415624) (lf 106115691372703) (lf 106115691372703)) (node (lf 195719848296484) (lf 8191048005539336503318) (lf 195719848296484) (lf 195719848296484)) (lf 3408249)) (node (node (lf 6375858207) (lf 1116987273641525292) (lf 6375858207) (lf 6375858207)) (node (lf 48933703852103) (lf 134700106776596) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040911055) (lf 855775192826560544) (lf 16040911055) (lf 16040911055)) (lf 1035926879402246196))) (node (node (node (lf 1409392645) (lf 123154363039840) (lf 1409392645) (lf 1409392645)) (node (lf 1351106279510409228) (lf 8264979114614571089974) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 963886882651390098) (lf 6494001586253917896712) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 3260687) (lf 8191246178216592326704) (lf 3260687) (lf 3260687))) (node (node (lf 1302667) (lf 9150593952646429409308) (lf 1302667) (lf 1302667)) (node (lf 4228309015) (lf 918839883140268096) (lf 4228309015) (lf 4228309015)) (node (lf 745501) (lf 7010555458514021908492) (lf 745501) (lf 745501)) (lf 3195211)) (node (node (lf 12282224791) (lf 1008918473160097832) (lf 12282224791) (lf 12282224791)) (node (lf 5033730115) (lf 8265105231896812109908) (lf 5033730115) (lf 5033730115)) (node (lf 16040911015) (lf 7305676347593705472022) (lf 16040911015) (lf 16040911015)) (lf 819740903148535836)) (node (node (lf 11208532131) (lf 7896026217641687826484) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921925) (lf 134700509429786) (lf 44535388921925) (lf 44535388921925)) (node (lf 811091) (lf 999906875724562464) (lf 811091) (lf 811091)) (lf 1008906381418037302))) (node (node (node (lf 188423) (lf 1026906483658653724) (lf 188423) (lf 188423)) (node (lf 4228243499) (lf 1008906378532159542) (lf 4228243499) (lf 4228243499)) (node (lf 103367511432038939215151174) (lf 7969849198544423469064) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211553) (lf 8191291225207982391364) (lf 3211553) (lf 3211553))) (node (node (lf 5436219409) (lf 98962086723624) (lf 5436219409) (lf 5436219409)) (node (lf 4362526773) (lf 1080969471202115648) (lf 4362526773) (lf 4362526773)) (node (lf 123710025162959) (lf 8191291194421656813580) (lf 123710025162959) (lf 123710025162959)) (lf 3277145)) (node (node (lf 32437673631771) (lf 123151745499176) (lf 32437673631771) (lf 32437673631771)) (node (lf 97926090784102505085681668) (lf 1117024657037197402) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16108011748) (lf 7969876227838769135638) (lf 16108011748) (lf 16108011748)) (lf 100064618266664)) (node (node (lf 125905692565667) (lf 8412580087702768582708) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449747535) (lf 1103503965503078436) (lf 7449747535) (lf 7449747535)) (node (lf 2007269) (lf 8191147092427720228900) (lf 2007269) (lf 2007269)) (lf 1026926277217255488))) (node (node (node (lf 352267) (lf 819740898920677404) (lf 352267) (lf 352267)) (node (lf 132504104607917) (lf 1035927976699183158) (lf 132504104607917) (lf 132504104607917)) (node (lf 9076798002144061571222) (lf 6493920523659648335884) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3391789)) (node (node (lf 10403111059) (lf 1035927976698888232) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276699) (lf 1117004865827602504) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101313240) (lf 7010555462912068419604) (lf 15101313240) (lf 15101313240)) (lf 3244399)) (node (node (lf 18143888187405) (lf 7822230229749414133804) (lf 18143888187405) (lf 18143888187405)) (node (lf 56630687883331) (lf 1103500665089097736) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941677) (lf 936833390257373210) (lf 1941677) (lf 1941677)) (lf 131948911853579)) (node (node (lf 88859811120685952419553286) (lf 8265060178308352278580) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040845519) (lf 1103492972534120516) (lf 16040845519) (lf 16040845519)) (node (lf 16577781975) (lf 7969849215037097885734) (lf 16577781975) (lf 16577781975)) (lf 136348770959432))))))
set_option maxRecDepth 524288 in
private def p26842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1784229444f8bc2113a225c5e1089511462f084508567178c15942b78bc60ada741c0851d0505be042816e82db02140b64173810a05ca1c9c06b07250e560358394871f01ac1c74eaf8bc63aba755c34b1d553efe0748f26841b01a41064fbd85f20c827ddc5870c1d3d7e7af806e9f73144c0194fb78afa183a340c7110d013ed612c80db066209d27aac19700c20b0c7aa439780d60e5a7b6c2171ed91a9e37286a68ce70b0433946c58d521b12097c0f1025d3ece01783769f6302140d28fa29d4701347514faf80d214fc1054fad87fe3e327d5c1bf03d93e6e2dc80e7066e0a2a33cc679045518fe0308f9a816b18fc05a4fa981ce3e9e011801d00f13e960758f389f4703ac445c3f1019119ae335809290f721ec188888a9f43169420a4f778d5e188a30ec05d010218747be4f518e2a1bda359cf51036518f61a083b68c7302d431e871b0d6618e4393862307423ddc7bf407780ba01da78dcf1b01693bd612e8ef49f3f03ac7ce46bf8e521afa7cec08701913e6e15e82009f3308647cbc05d016a18e4393862300e600140f94f95850203227c8c05d1f213c7605a8f1d02613e4e05a86390c7a1c9c38d86230d663e46038800707013e3e25485049f1b01a40644f8b80ba3dda7c4c4ed08313e1e1f884ea9f0b0b0c3394f83817a0a2a7c0c03701253df61ec805d06823df27bfc05d1efb0e841c14f7b8d8e10527bcc08901913dde00380708c87190c05a4f7580ba04c274ec4f71d393dce31386ca9ee318e405a4f6f8b7210aa0f9c1f303f51c5639587150b893db606b867291db0c3c4764f6b80ba084c01d806e9ed3189c3434eef9dde01da7b3c0d5042e095c3394f29866209ea77fc4f7083119ce02e8f290dca19cc0fc800f000a3bfa794c05d0c56194c7944f1b9e3607fa7b2c61106311a9638186a49ec716e41444f01816a3c040d94f61846a0a12783c015016a3c1c30d467d8dca19f235cc6a90d7119ae33580b48c7718ec05a4e9d816a106474e86389ebf3d140d74f5d837e07a27acc05d019a3d627adc0bb05093d6604780711eaf189c3194f5581ea04ba112c2fb04493d4e03f82248d3b1cac34e4f518c9e19827a7c1a306493a86032804b1d413d3636686a90c6d3d2e071824905093cf604180e304923cf2390c7230e41190632080b48e6f1b7437487368da31cac3684f4985220bf230bc5ef09a6185a76dc1a306511cb6397872d1db53d1e1f980c88c3f038430f4679816a3c1c33c46778e4e19da337c71b0cdd3d1633086278e36189a7a1c05f016a3c7409b4f418d0609ea34dc72f0d3518c639486309e7f3a143754f3d80a60282796c07f00c206f479682270cda3cee39486789e730fbc0644f1b9e3619ba789c0611e5919ae31c87270c5d187e04180490141187635c80b50c3e190a30cc66b0ce6186430e86230d6e3c4a79bc63d01693c4e78980729e6b0cf4799c0b5070618f4798c71b0d653cbe33986e50d6d3cb60de81fa9e570d0422e83889e33017c78c4f2980de000c0974f27809a3a7a78bcf1701693c9607a8f189e4702241f680c89e433c7405a4f199e3202d2327c71b0c9d3c7e06d83331de53c763278f1b8e3618f278cc63f1d6604ba78bc6411e2b09e4345c61d0d153c4e00383828c971c9c3254f1180de3bbe05a8eef0c45196638186589df73bec3354f0f832a04ba786c33304e93c2e393866a8caf1ca432b46af8e4e1aba784c0b50cae3c1e394863a9e0b06bc781c0b51e033bbc32e4171810a05c2328c6510e0619c277fc12f00de3bf63258efb8e4e188a323c1af021e197c39486469df3017c0974ef78c3a19ca0f9c673016a187432041eb83d600740f94175810a05d277ac1bd03f105d607f81749de709d4778c0b50d063bbe39386389ddb01a40df8204885b10b430a470f80d206fc10346218c421c3a775c4cd0a013ba62f386151d0f3a1c3034ee7803e00c40f44ee5809e3a52305c08502e9128e2f084a30c153b8e0e281c70bb53b862588ec29dbf17843074edd82860b6a76dc5e70c2d1a3e395868e9db3047476ac5e31da93b5e2f9837d08bd3b5614a82b29da717f47614ed18bf61774255860a9d9f014c0f64ecd8be2185a765c11d0bba0a5c1594ec9823e0612763c5e1086a129408f844c9d8b178414b812505653b0e2ee860a8e2f1c5c2e24ec18d9e1b5e39786d69d7f0a0c06445ad8b5a183a75ec5c90c1d3aee309842d8b4e1cb43978708884b109405e842c9d7311dc238810889070d2c24142b18bc60ac275bc66b0e4e1a0a350c7270d413ad635a8eb38e061942758c3910a6e15042ed4eaf852e0ac2756c0c1018a00ca755c06b07ea0e3a754c3ff01913a9e1f8842a9d4b15942af85f90c153a8e0328ea181ce01e274fc06500f13a7639386c69d37044c0ee8032890702241fa83ba88fb120c2e8847c878f02241a283c69d330fbc272c06b06860e42270c4e5018e138274bc3ef08553a5603280e900f10f1e1e383ed07753a4e1f7838e9d23079c0f080329d1f070c1194e8d8e3e1bb639586ec9d17162c3074e898bb217440d081a305b13a1e38e8e858e5e1cb2741c10702dd10e621b843900653a0613885aa841b070c1064e7f9cfe12442498ab09cff2ab424d8ad29493292417382f111f6124447b4a499cfe0ba45248491149939fe48b8491123539f617382f11201) (q (ReplayFast.packedGroup 6 0x16fe0e182068b7b253449d83591251117e2de85bf08bd43760a18435089611fc24083fb09c9436e03f82550c8143662958386a1af03d478e50d581020f8c37e41d9842606e40ec50d382420ada868c4f309b9433e86784f309f636fa867ce6309ee36f2866c1a3060205b2865c5ed0c2943261fe8394a18f09040e082328e5b1cb438e50c587820efc64150c38c421c92814d029070143061d08386a17f153c104408f9eae023a85ec57d0ae142ee07880f518e942e6082860a9e3b017c78e50b780b600ca85ac511216718042ed409984fa162c04c824ea16309540dd8237044d42be05e90ad9f4e081a855c5a504f542a60d080ff0291429e23483fb072942261fa90889e43063c7908134a14b068c1808320a1470c6c14e8302a143027c0c4509f86723fdc282509d80963a7a84dc2bf1a714266283851aa12f14bc84ac6f50dd5424e25984fea1230474159508f824a0aca846c5d30565422e2bc860ea1130d2c1c850878a0a13fc19c90859fee0cda841c5890c1d42062ee9044a0ff177483ec57b0c1d41ee22585d11d850de62ee8fb686e30dc400f837887930f241bc40e581ca029283cc5d70a4d41de2fd8ec2a0eb0a5c18450738af64132838c297056541be0a1906d8c061212835c29520bd41a630182d8a0cf10d422650658bce181a831c295056941861b48526a0bf180c0a182d8a0bb178c307505b8a1615ba82cc6030286129423f50578bc6411282ac5df1f75414e08f844ca0a309fc19c504f845e15c2826c5df0c1d412e1178302a0930a5c181504782520ada822c57f0c1d3b6e1808edaa087018435b8f311dee3cdc00581faa08302041f286fc9ea33d44297503f835e043c047417182e2347a81ec6310d613dde1c18f7700e532fe12d8267197d395672282591ca940ee02f845d0e463ad409b5039807e017c0679035025e40de325862ea06b05fc04750338bc6177c0f750318a1e15ba817c0d10786010c049502d81a20f0c021866aa05700f41ce838320533ddc0385027834203fc0b65025811e043c0d8502381ce40860278e9ea03f066c1618ef8a03b0524235815aa03707ac0f6829905653f8e0698043078a024a7dcc57b1fc5153628a8fb88a8f151c2a685da869f0d3c1a685da8cf301fc12f82fb0cf140661618f550ca207e280bc2191de940561f78390a02710d4225501183723dac77d81f8a01f0ff41c8500d852a0ac2022c0f30089402e1fd8396a0130f7437e50078b6e183a7efc0671fbd40162be8574a0070b0477c500180323a7a7d2c25d037a01fc0308f370c8219bc33e8fa49fff16c42d04ffd8b620a227fdc24b0c1d3fe618e80c89fef06ac7d14ea983563aa27fac50f0ae93fce19e83809fe3160c3074fef81ee05227f6c52907213fae0d88091021f18c432f4045808a0aac0874fe986920dd27f3c3ff0b413f961a1838e9fbb0fec7ee4fe38a1615d2324c08f021e19243194fe18af215d27b9cf7308253f7e0d380c89fbb11dc1ca4fdb85f20ca27ecc3fb071d3f5e29485a09fab0b047874fd3878a02427e8c4fb03613f3e2da860e9f9b0d0c234838e9f9700c41b94fc78dfa190c31186b91f8d3f261d580769f8f01cc00383809f8b177430746458c9619127e1c45d026d3dee37e8f7a9f7b0ef420a4fa583f208ac15c8fbc9f03189c0394f7f87fa13927bac33d07053dc616086dd9dea194478745c58dba17127b3c0e11d3d3d6617c832b06413cbe31380769e5b189c03743cb81ca0f2c0524f2b86860dd21a4c349068e176a794c06f1dfa3c3a78dcef70c5601ba77fc5230c1d0b7610a81f885ab0b542e982dc9d633cbc1c1466b80f619aa0f9c06103e53a6e0308f1a8e5f01ac758461d87c2187230cc0630c311cae0908e9a844b01fc112472987ba3bfa393c2591e5118f6040863c8e470f8c795471b80f63d62097c18f025d01e603580788e3301ac7d24717831e3dd2389c18f1ecd1c461ed8f7e8e0f01ec7c0470584ba3cb2039c05d00e501be02e806e80eb017403a407180ba01c20fcc06103f1024e03d8092844f01fc113416780fa059a0b4c07d02d10e1603183848707018c1c1408f80f6023a1d9c08107650e0603183808713018c1c4438780c60e1a0fec06103f90806030820083f701840fd41ff80c207fa09bc05f026d04c602f81308267017c099413580be04d21d8c08107610ed604083b4812301ec048422b80fe08aa1dbc081076d08a603f82288e071c8c38b46f98e461be236cc7230db11a4e39186928ddf1c8c377467f8e5619fa34ac71b0d29192638d86488dfb1c9c7b846e98e4e1bf235ec7270d791b7637486dc8dab1ba436a46fb8e221bea35dc7110d751bc638886f08c371cbc30d46f58e5e1bd2354c6a90e0d1b9e35486e68dc31aa437046cd8d521b32372c6e50e091a6637286988cd31b9433446e38e061b8a36fc7030dbd1a5e38186968cc71c0c33140158e520052333c7290ccd171638c85c48c371c4c2e240158c3600527afc0d500ba3d7a7e0c2fb032e097c18b4ef580c23bd2787c0f500be3c3a251c5fb09453a4e0358e929d2f03a474b43bb81120eea052c08301490ad62f182b4840b01a4102420980d20822103c069040d082e034820a8467021c1194e8f810e3a3a226c5e108990e4603583908293019c0a440a38106028a050c0830141149e2ef852688a7) (ReplayFast.packedGroup 6 0x42c22f86d30de2156426088108de33194085845f0da61bc4260880a8de33194085845f0da61ebc63282f70956042c03a845f0da6009400b837500d6019401184c1101e200c408837d20a21db40f6878903a2378c1d38c368da70bdc24387f3100e20cc41c84ab06b61564367c81b106e10c476b8ec1088d117e03a82f718ca042c2438c6f0fe6201c41984ab06b6206c21884470da61b3c37886d70a32117c1d08c2498df103c3d74c6d898220e2634c2191c093196033806502a5309606280c300d601a40328025002e13a46348c4b18ca0dd42ab855b0a4a168461e8c71042214ac3bc47f180ea0314061806b00ca0e642748c688f5f13043f743ada10607ba17bc3ad00ea01ac034806700ca0bdc6378d771c3239bc16083a11da61eba1d6c06b00ce0eb43b982f708fa1dbc24787688d3317f487c43ad80ea01ac034806705ee11f41d68c251c221a6469d43ad80ce01ac23e8065043231a41d6839f0fe1319e19e902a98c71e340e987de984b01ac0348065073e0eac62248439086122424a87f090871fcc245881a8ebf1ef441b81f50ee50eb6035806700ca31bc612845b18d101d603a806b00d2019c03282f708fa0eb46378c25189631a4160845b1da61eda1d6c075075a3b0a34cc45b0fe10eb603a82f700ce01ac23e85f90bfa0eb43b787690ebe1de41be90fc875b031405c80690432088470b8f6f1bf10bde06280c320ee13a209bc2010ca204da03ac4ab00ea0314061806b00d2019427482f7075a385c6258e110b7237e411090f4875b01d406180c509d20bdc2ad8529090e1a643dc85b909620eb234cc06b00ca31b4735821921e90bde29480c5017201ac034842b0b42385c735852b1cf101d63048605018a030c05c806b00d2019c0328025002e12c425584e91c16210c2158c6d1c2e39ac631821905aa0b6c633829d06ea0c9472f832b007a0e7417b869900e9210e0128017004615642ad87790f861fe4407884306ea43e41ad81ef0f3e074c6f34e0b818a02e40348067004a005c7c0842b0ab2156c3fc880f10860dd41ad8e0b058235827c0c06900ce3e0287fc4b121e143f6035806900ce35a41608e10a1f7090414250798b12079483c82b0a1f301a4033829505b543de26087b4a1eb1dbc1be876898b30df436dc35b1c091aee03486bb0442087c6e946bb80d2019461f821b18650eb6012801706ea019487a83ad101e210c3bc835b042a086462843ad80ca0eb4295837d0ede085410c8c58875b43dc3b7876d0eea10c41ad8ed7075a1aec36d50f780d6019410a821918a543d603580650ed21fe410a821918b214ac62950f18fde13043f94ff58982200a2e2c5f30b8a3b5a7d9c7731f2313043b64c678aae1de2631c065004a005c3d787b70f6a3e44633837d0f86155c3af87c106ea08641ad8c6298cf01ac0328c6704321d7a7c8c7af00d601a40328025002e3834623837d073a1f0c703855706e93e0670b82c11ae51ee606280b90f713c1681982509d5b00741024e018c521ad41d08f909b330cb410a827a9b27095c0f94d838c3207ea6aac33d07360e0268fc1b9195709940fd4ca59f021b2a420c01f004a00ac0188439089d20f6756839090631514387482d848a209e2bc8288903f0d141dd481983220cbc78248099dc60812361c3b30b2a1b943614805896e05a23e7c25d04011f360c3818901f2182a3dfc069040e00a406447bb886e0dca3c2c187030a0144052475780363eca3a9c089010e3fd23a1c083010e16240f28250811b023487087cf0e851d2e36b84608e8b355c15e8d3c811b02343a587448e9b0b04701474b8f66030404480870b9e17e487747458e8a058e41690e1097e1d5a046c745011a20f425c882c811b43843a581630f0a02346bd875309461eec3a647538f7e43c43a947bf8e96058c3c2808d1af63b443ddc0c1017e021440c84e30f7d1d2e0b187bb1da21d2a3ddced110311d6e20585a68e97207c268882682e305c464d83bf192905c61e083c31ab9058e8708455011a35ec06080bf0052021427181710bf20824194874b0f761f241898cab02c61d6a3e4cd55058238023a5c74b1052134c418474b899e135c42041719d8612c43c28455018202fc271808d1af602140b8874b1012201426787bf82c61eee68f82c11b051ee62d7842a8f0b00a41024171898213243a9408d811a1eec25c87be811b1d143e48d7b018202fc015808521c21d043dd8163094e1ee404684ad1d8617e41cb87cd09d6135c0b88d9908b6364a046c4a721c21d0404687848f6712cc76144a7894e41da046c7cd02c6030405f8083010a1ee427584d7194a023487687b2a1e73a1430a50ed8112021c7dc8083005600642be90eca1e313043a550ef8aea15dc2bc85a0a1d3160c87450ed86ea0f4a400c4cb097e2002678c083010e09fc67850eb8942419a874c0890106107c1e850df806e01ba6bdc74521c2009c05f8d7b029114d629a85da9af73b443ab84bf105933c62c2824e995720c418987ba9943328486f8cf102fa32aa650cca11af51a6634c862aa1cf0adc3ebcea306711d1605f8329066e1f5c8708745097e1d023a2c4bf0e891f5e3dd82e70fad1d161738744a1cb36246d9817b1995438e01b80711eae1c1a870c083010a061a677c083010a060a3e7c4bf0f9d3286677817f1941437e0bc817b1901))) (q (ReplayFast.packedGroup 6 0x2cda2e0c5c105592d765ae84b916c145c68b88aea8143014407180a0a34f46945ad84bf117d469625c84c5117527fe4ff84bd1435468e17888dc90eb468c43a84bf1435468e25c84c510e5468617182ef11f93a367468606a33f07544655087895e421a8cec4c50ea9466e57584c5113146660918032a32f465c4ff84cb10e9465e26184c510dd46562ee829d0bfa176a457ca71097229ca456c8ad097212fc45748ad968613144564ac7958a12e45634abd897a2af28c9cb4709722d328c8ca07097a27ea826c5831f8916062c0904ca31f07540e988c4916b132445a518d840a154a45ac4bb098222d28c5c4bb2315271647182e91389462e26389fca313130425d8b5aa30f2b841758966a30b0bc446f4b338976131c2608b32a3070bc4475518185da24728bfc5fb0bb523460e988d08c370a3c2fa861aa2fb07d41be8df2a2f713145045179893627aa8bbc4c110e945d620f8500a2e73afc19c516386160c0a8a5c4cb13f545168a28a0f22c62b3a8a2d14b228945c616f8a8aa2df0bbc48d516185da45828b6c2e911a945ae1758944a2d30bbc489516785e223628b2c29d2169458e16f8a74a2c30bac4b7515f91d20b944e5515d85d6218a8adc5f90aa5456617182ef1201455e83284d10e5929e630390650bd217ac53c5125818e0c9a88dd11b224a1f9c17187a8a2ab2bcc1758976a2a73b4450a515185e2236a8a7c2ef1231453617682ef1249452e17682e3148d45260ae8186a28f17c41888614a28b275c17389bca27b44f44ee5143842214ba89cd139140d3ba62c78ee8a283068489fc0ff02dd44f617389c2a27712e451046138bda163c30951398972282289bc0eb051544d617582df12092c0e248849b160544ce01982a5226310f42ed512f827a1212896c8e122570ba44e1512981be3dea893d0ff02b1449617682df0f8d448e0968460a197163c8654f2180be3c82890c495092e229a88fce9f02a52c5624a849709122c52390c7210c0d305e40982e30f692f3e60b84f309f62f3a88ec5eb1399446e3c687a505ce1e2a60bcbcd09ee305a88cc495092e27da88bc9b905ce27da361c3e50d8540960679024a03b06a480e4679832e19e2616c0cf18593c163068f048a5b17b42964e0181b238026ccc2591b3119ce10c8672a157037c85550d187ba43423f8c4a50fe13c3606d8f0ca077067481d501984c640627b6c2571ed9187606c861c900b066440241d98076076286cc3e921b13f4e0698fd29ec703ac7b15035807e40d2112c25f04491ca606e87288e4f036c393472387c218f238dc0630e4500de01b871aa12f016c84b43b187b20ec2433c1a510cd44560d2816e985f00fc617511381ce0a22097c05f025d01e607380788e0f0334383505b8af6416a888c1a51eed175629c85d49ecf01247b3510f8a56360a7e6c3fb1f9944361348338a217074484c5109805a006c0f74f939f2600040069028a20f0b0487e51058da607f278dcf1b03fd3bf677e8070a207176416d4f5d809a3d72880c297060943fe7f7815a9f6b08dc7da4d838da6360a87ec1b9042207e287ac1ab09cd1f3e0de87cea1e3015c09550dd81ce0a2a86bc35d06b6249a047c037011d425e1208525207f07040f6502b81a60f7c3354e878bce3a1c309501186863a4a1d8c33f077e0ec27f5c30906513ece29e900e9f03098c15e8e9a811f0334047806e9eef041c3054f6f81aa01ba433c3f709cd21962be8513077215ba425c84b1ede21940e988669edf073c0e888769097212c42f81d510993c4e14287c305150d4e044806705a60b2c77185db06a600ca76bc1a7064d3b060df82089cbf141c84c858f212d17562e785c90baa3b8c10346678cce19b270cc01f071d200e70c88070922200a70cc497091a206a655c52b195530b601f8c2c8f8306e43e04e1789fa138a708c18f01b63c72705c17f1bf3033c81f4de79d6a0e2223ec06700d611f406280c309cd35de0ce8c7188ba04c2617c17f019e0242616c17f1fd530ae6158c2f073230b2637c2c30e2531b60dc81f88a5b163c2964c698b1e0c448654c6381ae085c12b86fd1e3a188c001806e98c3301c612c3a717f920460de81f2901f0974789480b842640423f8c60321b91f6e1cd8c528f87161430747c1841e364a3d7c18f03651e866dc83a11b751e7e35a8f311d663cdc00481308f3717542e784808de315942b185090a4d1b6e05c85b70aca162414445198a0e14622e2c00d0711117e16182631e410bde0ca90d6851b075428f40758de20bdc22f807500d6009400b80230db612c42558fb3051a1f6c3d487d30faa103c34c87e50ab615641ba87df03de318c3f1835b06fa378a146c2f70db612ac25886f100ea01ac0348065004a005c175828d0f7a1ed43db840f0f8a15642ad87c30f820dd41be835b18d23182146c2f7095612c43788609090e01d403480670d320b6c3cc87930f2a0a3420784310f42156c2ac879b0f3e141c2e246db85ee12c4378845f05ee01d40358069004a005c7d982e50fb61f4c20784ab0fca1f542ac855b0fc60dd43ef837d03ea1b6a3c4c2e50ed11bc687f82f68da7004c0028f7688bf0bdc258845e8d9f0ef41bb445fa1e2117c2ad855718ca042c17b807509561b4c3678807081e2042367c2f7090e01d4636840f0d9d1b4e17b807509560e9c3f8445f98ca) (q (ReplayFast.packedGroup 6 0xb6c3de82e10f3212c48488751900e13243a84c2780ea20fc035806900ce20dc2c78c271a7a384c22e8ed11035309e03a84cd00d601a403380650ebe08642fe82db184e31ac2ec845d20da206a827c57f209d49c63138070a4af3b540f74e5f8bda397a855c25b21553db61608f6c916b15e492b48ad916a22b2830c58720c140d60679034a4df17f43d9445f80c2117a3cfc05f0f3d3ac62958eb1195540a61d3803d00e13806338862900de00140fd47179c020e8475987170022000c81442f780fa0bda226c4af089949b625784fe8e5b1cb48324ecd89a23b32935c5711d1e154a934c08301120f4a90cc9b12261038607080a4a27b486471783331b652af655e8abf098e2b126f1cde32279499e2eb85cf05b1471e09f83249d2300fc0c88df899df3a448e34af7823e33ba549ca9315ed4996019816b060d498e2858526a397180c8e5524382520adc15985d92485498693082f105da130c46c5261898645a208bc1e7022d243e93082f1121d49864e982ef1221497e911925f098e45ae8b58a02a4bf131c5605169a2d2275292ed1871441496e0f481bf23dd453e8a789daa45748ac41750b5852a42d2249c493091a12645564abd89762af292cc367086e114292bc59d0ae1495604280870611491e0449246a4a704740c4525183560c12927c4c112a5493618782fca49702f41424fd380863f4a924c1a30c15491e1a28032a48b0bbc49441318262002437e52438a4a1142920c351077548fe0948451247b1764159523b823e46fe25784529d2346fc24d8e90a40702ec901523987f60e42553c45d05ed2a4e553830d152548de3058184920b0bc41738904a46b315471a839d1c753a4652c8a5f092e299a08bce9122c2045a520c6011362176a51bca41146d28ee1878a3aa45f48bc567523385d624da918c911121f0bb446b4907920a243c186892491db241c47688eea45f1304575522da03a054a915c4c122a12a6e54d89d905de245a8a8cb3f22a2275a914c2db244f040c2ed522581760c9208bc117056544c63019130a427125c4cc516185320a6c01949b1853e45824d4c069236d0f2e02a83ca933f267c4d884951351468e0d48158a2c30a84019442787e2109a8a6cc5308ba307a483c3110626241a631c06118c52a6e17691a2946f2a6c1898a52905f458490944cf907e20bc267882292f728dc8a6897b05d62bda911d183159d48860a182d4a43f047415b521d8bb20b5a90dd06f0969471e8e38a74a4330cb41978da89f27018c7c9518392a20bac5074a4186220c3c52046938d261cca07ec0fb01fa176a51bd183146d44d647591351249485e4e682e911d5485607c8186a2df0bbc4905161a2c245bc57552139456238417889dc8cf306f433c51b780ce030c19282d4a2bf0c4c4e74903936e240c8af49b7a36e26da908c5df2089483e20f850489272aac2498ac29847357461183a11ab12d562f385e916a9483605d8326a41707540e988cea3ff174c7614a1f8976287a1aec35d23fd482651092078976283a902d10d0b51480e05e84eaa40312cc28251ff86b62bfa20dc4210836032250eca7d05c628728feca15092627c28fdc36308a147e602d837323ef00c40f647378e6e11823a5c74b0e3925fe260897ea3eb246417388f8a3e7245417388f4952328d41718a90a3e323ac1718904a3df180c76e5171a2e228aa8f6c58307a547ae25d8a7aa3d3088c11e48d183aa23425abc4bb16ad43ce175896a935743cc38449a5935612ec4d251e7927e12f44af51e5813a06228f1c5d923bd467e0e9919ea3c3130450848d191a226124d1c4b90982268a8efc11f09621132584c4c11611477626091dca3b713048ed51dd89722d128edc4b9140d139e1fb84e288ff11fc24083fb09cd246e16f891aa3b302f427451d785e223ca8eac27104de24528e9d0c30b55474614b9090a39f09c41378918a39b09bc2d451cb8876176a504ca090976286a8b6c4d30c25232e13988caa2730c9c1824b3384e209bc48d4b2996662ca25a1d18b22712ca65a184c309722ca25a1cb2b097a2d0a859c5df0a1242ca4dbc9b705ce45b24dbc8d305e226da8e4c2ef125d471e545849514cd447630390652239471653a82e112a1470e17782e311e9470617188faa2f312e44a55119a23227dc5158495141d44668e0911922f147064f88499141146fe539849914bd2b6626084bb15b146f68db890392060b7c1708922a36f0bb417782e311dd2cfe17682ef12292c56032806702b12c0e59f8b15160646da8dcc2a506052cfe59f91bd23712d360c290a902a92cfe59f8b4d09262c1a8dec48d09322c4a8ddc06700ca055a8dccb2109162d4a8dbcb41091e2c328dac11f235312c48d4844ca36312444f64a139426288c2678a189427134c2688a12a2bf457c4f249ffa36227fa8d9c0e30511460e8c189e6a363130c25c89fc860f0c1418380870549394e0428087060d36d68d88e5309f636d28d8c4f509e636c272bcdb31ca213dc72b42a585460a940194e81881e3a02481c90305d6294a792c05f1e4946be08f81889bd309c42d44de3a2e20b8c1768a4c9a630ff41c74c379a5e34c41d38399186d34c6698845d1bd134be6f1845d1a5d46b620785ed0b1e134c75d51ab86360cda8d4c5d11dc12d6e0ea81d311992cee5ad84bd09722cea5adcb5b0986) (ReplayFast.packedGroup 6 0x6d42f189d9066e0c2c2f192af899a1cb450c521b8a02486a5e3c32f065a2f1a956c4f7032606ca917c5e1245d3d5e7ab870693bb275c26089dca4ab177c2e385cd0bba18342f189030ac2159476e853f0b75470e1d08bd697c717742f084b4976b470c5f182c1176947162d8856496b72d6c5dc8bb701b2319a8e1c2bf057a2ec289fc5530ac144ae2ee85e10bc644ac8e28a0ea25717848e185e10bc644864de82e911b54466177912a9767173401480870032020c92a8f0501192d6e5dd85b9176528160dc821303f925462ee85e3120506d6243810b036a056a45fc8e1144a07444c048a196b626bc0e7896a888709240f541b58216110c0da484b8bba17842f1894716820bbc502449985de23d20dac48702aa17742f085e3227e06d45819119028633bc17082e312a1110e243810b08863d9c0c484990a0a3b945e48443090e042c2ef85dd0c1a178c7b3824f0aca062424c85051dca16e45ea884b172112662ee85e10bc644640869121117e1264450484b82fe094c425424f8bc6177c02681ef038207ac3068f671d46093a955c5b90ac92286583810d11414aa6311806ea27f17742f085e3228a050c89f8b408d571abc35552a78bba178445d84bb116544fe2f084930bc644fc1768499140944fe2f085e309260bb44f65139a27e44e2952c5df0bc23caa951c0c9034a0612950c4bb163135ee2e692551af54a7e7b3815a9de3037c778529d8afe143c2b8529b845e08c40f652998aa6202416385da838b3bb410281c505614a5e2348eaaa52b03f40194fcb803a3f2a6f2c40b1bc94a4e14c82b0a5230e9c71b528f86d2112a90cd21900654a361ff83f7206149460d292509ed349dc10e8f688e6f10d43018143090117be21885ef0c2e134c244873681c30124070528b80a60392944c245050d416621a9058a1d743ac2508059089522d628788b49d77163c2f68ebaa50f107c1e652858b3a40c290ec5d124394a0e0df82cd0409443e1f4910e970f0fbc1ca417982f22efc0bf8b8682f305f40bc8b88a50303a4749802b019106d60da83389d630fa47585085990631ec64283e903723ac619e839b1d6123a64b988e903aa233a617c1cf03a228ba0dac0670a0a13fc842850501d24002087c0cf02fe30bc08781b4a4ef00ec93b527f807601c293ec2171c0149ee1d18df6903f0fdc40f52798a7e081a7b4cf6904e949de10e806ea4eb02ec0638428a4e70b3419a51b787be0fa466a4ef184b63bc4855519d81ce0ce2359c18f0d663be2779c07f04aa08dc7794837858220da7e8c2e505c2277272bc0dd1fa136d66da8e56a26b070c10250f987ea0d2c1cb50f783d63eac85ac29500ae0aca84ad043070640de006801303e53e0e7c185a0904715ec411501787d6166a4eac9d5148a0bb44dd49d585ce0b8c4ea44338286056200ac43300293fd61ec84149f87016c0f84113a2c200cc08982b29f43178c85a4f45824a0ada79fc5d305613ba61ad84991d1b3a3428f4e138872112a6fec31f06691bee37d87349a7b432c79f90989a7744d469d82e105d6295269dc9e705ca273269ac0df1f4134be2a284e498d707a4838823298b30b0480b4c3787ce3552445c0e900ca06ac4454c2787c20d041c041c9846607242b7484981fe445241fc19d1f8520e66179037025d109e07484fd084d208e28585709043019c0328848903713043a8480781ae01ca3d3c06900ce20823acc75918c91e56262873a8eb31e5440d8b15018a030c27487510eb21e9c26988070f4e121c269872c900f01a403388069043309c8db47598ea2208441f811f098a1d62410c2e3104243dc08f87f29043134c24388388f2b206c58a87951046121c034806705c61edc16a830b099e1cb240dc81b10421d4458a84b11fe920ee269807490371d44632881b00ea1304409811f2339206e58a875109a6206c258883a984f0a7416d47eb8ea21f9c03a85fb0faa134c3f548399072210a424c11f02a5210e034806705a91d2626084c50e9120fe3a8883b8982205241cc30b0e59201e185880705aa1e2a41bc2bf1bf920ce06a81af1e8a01c2267c4cf0ea1205e035806900ce355c69a852b1a9d133e26784d309a2205a40dc84909a62082403c06900ce200e15f82bd1a751fce262873e8f7b1d4426087928f731334396479980d2019c2eb85cf05b51dce84a85308ebf054c09284b48ea31dcc3a8883b00d601a440187bd05c21e6476887f310361ee42e985f9211e20dc3af880706fa210c3048e0e8f731d4441d88031da2206c3dc87f300d601a401280171dc215642ad880706ea20dc3af8c591065200e3a8883b00ea13343dc806b00d2019c012801700461a642ad8ed30bfa1e640f7883305b6074c3f985d920da12c440d880706ea0d6c697475185de0ba43cc87bd052a3b6484787508f7320fc3cc8839100601ac0338065004a005c01182ef107601d42fc85571da23b8441981ef1036074c3dc87f306ea30da611c60121f120fe40188390a7620fc419806b00d2019c0328025002e43e43de82e9107601d47688ee10f721fcc1ba881b100e0d6c61182c108ba381241fc8391006155c41d853b05d243e43de4839900603142d04803907201a40338c2710760bbc17487990f7a0a5484782d523de43e4401830b107e18047748836984f01ac0348067184e456c2fc85d71d86)))) (q (q (ReplayFast.packedGroup 6 0x17842f18071006e18940bb817f0c6243c47f18ba88c9700f45e28bcb1e960e9c5c4813982723f8a1c6c5df0bc60a042c28f951f3a020c3a98250827349c431940a3871a00b42e385cd027203dc13f85e30bba240c16d82070a520ae407c80a30bbe4424017801b0bc2168c2dc85450c9600ec10f83b106ea1af41d38f8e8d7b2f0c7948bb68c97177c2f08baf17822f6c5eb8f0f07b60e84633865517aa1b347de87568763178c10f923117790e3605180d901aa16e45e54139814601b41c6813902a50e362f185dd04fe2dc42f185df2212028c5e78021004e3e547828f07005e006c2d1838d17b60f5c2ef85c70bba17842e5837517aa0e9c814862d0d9a105420c83bf09da2f6425a83f707ea12121c6c5cd0b96042413f80ef0bbe028c5e78021004e3e547828f071af600bc00d802d0bc21614606837507ae177c2ee82690b6215845ad838d0c4649fc7b5902907422f942a28bfc871b17742ef85610a520f5c32586bd0dd228145d88bed07ea0fec1c68545079a2f9c5f58be5077e0ec41d38af909ae2c025f6c5290b92171c2d1918d05723be4057819d033616643968bbd074230925dec5df0bba178c591893703a627da5d8c529180a2fb4633854518152816785864b0426407c5028d1f101e0ae45fd90a517e92d6e2948bbd176e2d6c81485450c462ec478582131a3d30360518bcf0042009c7ca8f051e0e00bc00d8bbb2002188c1eb805d0bbe17742f08375180216c42b08c150a52319c60383f507f615146068c1317d2067413290d4a003028c017801b0bbe17742f0927f1ed62fa41ba85610a8a30047c7c39d180d3c1e06c80d517953c1601080270b8e17742f085cb0e323e8c20e912f09692f3e051806d04fe2f3a6bdc0a304fe35ea76ec5dd0bc210745814d7b890e01b45e7c5e30bba2dc40ab4ba789f620ba051c01b05023a7c0514b418b8e17342ee85e316812dee2ee85e318222f3c4174b778b8e173416d4b718276240a051c0a30b722df2051c27f0036254409d8b690572178c2ef910916de03bc01785dd0bc22db405183750ac216c40c78ef916ee14a45c1865307323bdc5bc854516e209940dc820081472db406e827f12a20ae414080ef0b462dec07b80f902222da45b581951df219543668ba71702044405180f701ba008401385c70b9a17742f1841507ae03240d582d91205028e017801b0bbe17841de837701462ddc1e28b6496f72db406e85df04fe0a0400d802f0042009c2f085850b4635ec2d88b8307be3b743648415077a0ddc5bb83bf078a2dec5b283f72546028a76ecb670b9208d4318903516ca090c2b84d7b96da100c2808b8109ee17742f1882e974f0f74017801b0bbe17843948415077a028c1bb8b89078a2f22020cba5170a2e845d48ba707b6010406983c101263d3420a4bf78b7e1c3c1284bc78062007c7824b518572240a5a0c2db12052cfe02a92a490073c743cf801107011f2640187c895af0c240d1830294ef175c2b48fea9477143c8ad4a178982131442b4829862228ea400c8d5231e24723aec2ed0eb91d1e41484bd0e8d1d3e400874e92df161c4b74829898a12fc40090e9105125be1b492688ea7006401481ee82c315fc3a9415f82be0584783495b816e4002485c0c10112021c877485982f606c2425c087010a41d2390c5851f891a7e08f90a08a1b021c0448fb883bf14340ef906089233abc83880572535110e24881b4821b285c1558a77021a25bc425424f8aa63aac2b7410d94ee285c4ad82ef05da0b8c15581b5021a093c22184bb15a1110e19b830b036a285c155895b05c60bbc53b810d049e042c47b885906360614485895d02ba3d242f387210d3d093e0858f8f049e213c22188fa94ef285c4ad82ef05da042c2f08339167e245c0868a77031221424adc5dd178e256c19c8ad71f1e48ba53bc5dd0bc63b74481495b942e0aac2ee85e112b62d044b7c24f2255256e50b810d055606d408585dd16a2256c7c7896f05c2221c2218a8a92df3e3c2ee886312de110e0c48443178a2f745ed84f717be3d9c82f44438bbe178c221495b92b60b8453b4b51942e0aac12785dd09762d42127c2b90216050c0a980e7049e3a7c7b38bc517b62ebc0278b8b17aa0f1441c4bc7942e042c2ee82eb178e35ec0868bf70312256c76ec1431d9b3d9c0a94d7b8bba17842f1918297ef17744314bc7942e0b7c19585dd0bc2178c53b91451f1e13045454a178bba178c5e38a170bc617747c78a2b0bc217742f184c1141d2f1e0da8d7b1d9a178c19c89d9178e17842ee8bf706663b745e64bf78bc2178c19c89d9178e17745fb8edd896a4abc2804ecd9af60ce492a4d7b9af60cac17882e70216177c2ee85e10bc62374481915111c6050c0a980e71ece3a7c46b8285009e0d6c11a8bb7179240e45c84d7b836a17742f18d7b25623b3476e8902a0df21bc26388709d9b0cdc28085e306163b74837912d223a1c747428ecd22ae2732766c2e91d9a23aa837c8df05d2270276ec5df0b8e17342ee85cb1dba41bc2a28560a56314042f189d9142a0cdc1858a1914261cb26bdc10b256235ec0ad905f88d6054a6bdc5cd0bba178c6bd833720be240a6bdc0e700ca172430692b7028635ec95a8fdea56f039c085860d0bc605542548f671d3e062402783d5232d4ad675483f70add4ace121861ea563) (q (ReplayFast.packedGroup 6 0x31d403e8e9b03e60b040dc8c7318f23f7c120924a90231d5c63e83011e9d1d5e03f88108e9701843a587530e0e01fc03e832b057231f48528c748763062c0c9818f191a0ec463947539c02198c33981af18e605dc38382bd19021d2c03f807d18fa31d407f90cc8e971bf40f98623000a3dba383c1ff1d363c2c00092a88dd3083c10b8c79183611b47df8c8888db08542d280df07d21ba423686ff8a560fa4798866f0706004c65546e98d9e306c132852b073e322c0a78c7718e60ccc16090ab1d6e07fa367c0df04ca085c35ec3a1221d192e2be84288c8b0f841ed8c871912022444546259eda31ca2f7cf8518e5172e63a8189109114ee5c2860e8a6b0f6c29a86ff0dd23cc436383831a6a0cf41de881f190514d612d85a507b6165223ac18d18ed1196006825b0b4a037c1ed80630c863dec366846488db1b2c69a8465898610621dfc3bf1836053c645839f073632241e1cee519050efe0d383a30742322c64483b188d60e361f88e1685573a8c140c21118f109fe295833d07d20e22124c53b0a6906d677285650b121bc204ac095031105e623684650bb5043623884751dc5028e51b8a92808b11ec2ed40418082345c1e18c8880830f141df8c86807303646528752806f00dc020803916d901062ee85e304fe240c02080390bba178c13f80450146192c5cf81b51799028e35e80458572010401c80a30b8e17342c2814f175a0b6c16c82ab1ece2f145cf8251031243345df81791e1e191402240418502427201cc5dd0bc609fc5a8810d0082054c13f8037008204345b485b916fa254412480690146171c2e682810b0a0b641c6854517ee081c01c803107ae0e421c6c5c70b9a043413f80370082254416c8b690b722df4124806901460a045bc83db0072092413f89510b0a2fdc2dc85ef00d2172c0d5928d071900e60c780dd0bc2178c0418243007206045b9817716d601fc07a8f0f1e32193c1308661170606c475484f7170101062f7815104fe17742f1890304920aac13f85ef021a16e424380690146171c2e685dd0bc60a042c282350b460b641858e9f003a012402782070a8a0ec43128251031243342e584cd03560e341fb804102f24a9c396897a80832e8c1cc80408b9717742f085cb24350aae0268442821b16e42f78249006e09fc11a814f025a121c4a8814d059a2d9c5ba832f021a06441558b6f1e96110c5b280351c150aae5ba85dd0bc2178c15589d713ca10c42f485b1170625ec308874b20c917be2dc8505049201a413f86cf0e0e254416685ee8e0f17742f08cef02862c0a2f7c5050bde09fc2d1895117f230445bd813f032203741c683d707f60ffc1fb8c092046306460780631806099c04083bf07323dea367c5ef0d7b0a0484e81548bdf17bc0ac44438bbe178c0df81ee836b06d441742498bbe17242e385cd0bba0a0413f824900ce110c4a8813f02860e3406085ef05ae2f8c20e850107f63aa489f45ef80ce09fc01b8951027e0e340a185dd0bc62dfc3258edd174e2df2221c24900ce17742f1827f0296053c32584431756240c417813f028613ec1c68edd1751110e124827f029e192c09685c70b9a17742f18903105e0b5c18584430b720432221c5dd0bc2178c22185ef22a1110e2ee85e3088617be2f7897a888717742f085e3244506d62ee85e10bc606d422184892445192e033850509fe10740d4838c8c4b2e4c5dc90391749120e0c7845b02690f261ed84fb073e10621e0c01f07210ec65cb8ba920722eea1bbc0f11e31092613f8b40806f192c01b413987d61bf2095d18111c500de095803704fe0ec2095c0370076177c2ee85e1046a16e42d885610a5204e45cb8c15019a04ac5f48545180e0e746008371077a1c1c319862706ed04ae066812a827317742ef85610b6200dc06c83a10272092401d8377843e01ba124c3a1074e177c2f082350c4a18c438383bd07820dc45ff848317f904e62948b9d172615145c6812b84263dac77d8d1e80ab3e2c388403980a204aa01bc27f006e03540668bc51e962e2201bc5df0bba16142dc8139006e16c42b0803904922f545ed8b3f238500e602e85df0bc208d401c8bd517b62f841b883ab07420ef41e88bdd17ae4a5c2a28f2b17be2f441328b8b006a40ac0c98bc4807317241208570806f04e42dc85df0bc209fc11a803717b630047a5824100b62e5c5e386cf21c500de09c80a30bc2178c11a8055079200e45e48b91006e05dc0bf90f1174500e61208bc70bbe178411a805b06ee0ef401c90e3171100e62ef85e300b607bc0df81b7004617841208bc706ee0ef405182350d7a43c48718b8f171a2e1412e803900e2188c33b82268d7b177c2f08bc706ee0ef411a8177030e00dc5c686bd0d96189c394c21900ed1af62d18729082a2e6c1eb81a507190f262f085e3178a2f545c5803702ee05fc5d080590255015609c85df0bc209245ea8055079204e41248bd500aa028c2ef85e10bc6168c5ec86bd00e200e45d0812b013e0dc235ec3d90bbe178431686cd082a0ef41b841398272192e12185850b9216c42b84139846a09fc2dc864b007a0d542c285a307aa04e45cb8b8b074e09045e380710c5a1b343948b9b0d7a0ffc3a983bb17291d4e1df8ff48d7b17242b841398146177c2ee823502720e9c2b08bdb048222d209cc03d0d7a04e45ed46bd807a) (ReplayFast.packedGroup 6 0x31fc6468085191e039c754438d97fe0f0c6408c77031e204463d888b0ce23acc09a8ef908aa11741c690ba911706e465590fd03fa323c12b83f3175e31fa408c0e918ee063c4ad8ee51d3e222c641801d191a0cf4103845d0a5220425ffc3c3190231dc0c782110436256c63d8c7f2046039c40f8e9f1906191415c801d067a081c29482851912222c646845d1023379c09a42858baa0b3c5c282c70bb6408c641833d057219140738c7712b6063c0328b6b0732321c1c186b51d6604d477c881108ba42ec86e8285191a06941fb8f9487870f0c644806318ee063c1ed80dd17fa31ec15f832f180a3034327866117fd303663b818f00c604d477c845d001242ec64680b5010a069412c826718fe323c0738fac980b31dc06e818f0cc62ffe27c81b297fb0afc0dc821104c607e45fdc6710cde3acc79b8bf980123be21e1c2bf18ee063c1268c7b0372084413181f9203219c463a8eb3026a115422e838d991a06941c6424d849a0f0a5fac1b3098a06ba126c0e918ee0cbc18581cb031e04b41aa881f20c6499c7cd8c7f066a0964126857b0a4d093663f821b11aa1d8c0e58063100224740ea824d1e3e16fc1f4853f191d2fb615f8c7297d743f463c4be9a112321a5f3ce9f0032032209bc19b00be0b0c0058f371e8619bc00782008017002400581368f8301fc0de87c11b2631e410b8be59e4e306a5f1c5a522512f7e0c7819117a331cc1668c80979f0b340a48101244d06ee0dd825d042607ea5e6c0eb19120f641ed83dd07be321c6428c8d191e0d2c23b8d309793039c60d8c7701d632240658bc918f62f345e58206979b032c0738c1b18ee2f2463d8bcf190a2f341034bcf98ee039c60d818f00fe01740758c89019602f405d83a10e2e117493f8455191a188c31686fd0d9a09846478fe70b463e242744bcd806202f41c84bcb970a0f641ed83dd190e3214646810d21f12f260c7825d0ce52f1e12a82371ed23d647a94a9388aa11745494bc5832631da2a4cb85005a04142a485db226217fc1044549805a15241034bc38a7e08325e0c3dd1d392efe0d584ea977b0e944934bbb88aa09945dd8fbf220e31e25ddc6711d660b0409a428181d23c9c1404bb9809a0a02098c6cb0d8e193c0984bb79e4e3a7c63c801f1762084463d4bb18a8a42bc1c84baf8a523ffa5d6c06501ce0322419c3a10746322427e8c8a82db01f4056800118ea0c5c41982f902ee05b25d5c0cb017201dc93f8071043231e401a8c7b037e491a26ac06d02a62e740a180eb1912032c05e8ba91fca32147be83a10d7218b403b927f00e2086463c803518f6149426a4ba981d6322463b80cb017a02ec64190c520520e9c31686cd082613b427b84e319192e9e0c882590df92e9663f822100da03b40ad80cb1ede49dc01a800518f20ec42928d9318f606fc92b820497430b346408b9d027604fc03382b901120fe406480cb18ee2e845d1c56b18f92e86197819100fe097c05a88190d4a05dc7e0831718ea0be40b64b9f80fe097c79b4b9d9706056c5c18c1b015202cc1eb814305722e7464483db07b20f7c6428c87191e3f9487c8c830a52153c8148c7b0c46086478581fe973b2e0c60d80a901660f5c0a1813f173632141f38e1719192e6e15c8b851fca2e1c1c78c830a5218041a7803d059631ec10c8f1a9707053c5c14b9584ae097463f8f9f18f92e361f98e1697072e345c18c88971b050c5c64b8f9d56321a5c6c3db07b20f7c6428c87191e14f487c4b8397062e2e074815a97072e0c0ad4b8983f23bec03b4b83828604fc03383d7250232141f08b819ef2321a5bfd11518e92df61a490b696f701a45c2927700de31e401a81bf007a00cc1a48c8296d7018c1ec808101ba2dac1cc839f1906322c027902318fe2da45b886fd0cba1a0c5a8840f066609ec13c8215043608d463d8c790a4a3eaa5b8c18f029e31ca5b5c0dd00c60f640408b7118fe2da45b58f3716f3063c0c68c7318ea06248a04b75859a31ea5b8d023218a0d041ec8b7107061ac435f83b296e3100c1d79023079e431407385291e4e3a7c4938c79003a08441038c7a96d73cc46138b6b16832d046464b6b96d20f641a08f31070614a461384550cde01945b58191031e06346408c7318ea021485482b9059a31ec29590fd042a07e477a8c8f18f206dc63e8fe71d520134635830120a248925b5cb6907b23cc4613845501ba018c04086fd0cba2dac63c8f2716a202ec05e8b6d89da138a5b5cb6900c602041ec80dd0dfa1a0c1a08f31070614a4199821b1de209ec64785a31fcd2d9e04083991906408c63f8b6918ee03741ed806303261bf45b34b6984aa095c12d8c7d18f6323c0e1927896cf31dc27b81930732320c8118c7f01ba2d6a5b2c25707b6018c06f83ff07f23234643808118ee064c27b86fd16b719745a8c33303652d0622e845718e62c060a78c8a95f331fc10e80df04b616942df8277046e31f2232c46508312a4e0a48c72946f3e9c05e80310a8a0e42502cc7300be31f43228e9f0196039c63b8c7f0666063c10d8ef28c8b0f9c3228c8c92a335541e148b59f1a212663d82ab210914d606c807289ab06fc92b446587420fa43888f7d070e119464384d50a6a323240fcead1d3d204615c831f063631dc7bb818f21763be23a5c75718fa021c3a58c1b06560ccc63f80e71022))) (q (q (ReplayFast.packedGroup 6 0x16cc0a28c7b000601f4000800918ea06840d18c7319023bf480f400398ee04e464485b3093a32140a28c7b018e000c647853d09ca320c370826304ba320463e81ab0ad63234814804109ee3dca370c139191216cc22f814518f6062c7cc4003827232242d9845f093a32140a28c7b00c2062c06382651e6e3e5c3138213205201c463c8c83006a000c1a18525071e3cac22a90671e3a11bc63945b381ba31da22fc52918ee127464281391912051463d80c707220e54844834308aa321c1e78081218a0504639845f1902068c0d58c75191a12dc57d449d828a31ec24e8c73034e32041318139191231dc06e85b318360e841ed8aa70a561b846474aa78432360a370c139191212746398c7701ba068463a807d0316051463d8061034e320413181a9191a16cc60d83a11782168c0638fd68b671274639814f0b651b761cc8ff28b6704e4644849d18e631dc0d48c8d09ee322c281839f08ae0504589449d827232241ed814518f6062c63b80dd093a117464681ab034a320463a90bb04c60b0c652449d8272322463b80dd07b6127464081a318ea0bdc0a28c7b04ae31fc24e8c810272322463b83db01ba1c5c60d814518f63a8c63c821105821b7224ec139191231dc1ed80dd0e2e306c24e8c8b01763c9c1e18c78893b31dc22d813919120e7c1ed80dd09f616cc32a86cd0dc2104c263849c8b67051463d84830b66382a328cea318f104e663b814518f62e143288c7f04ae036c09c4651817616e41448e8b24e904e60a28c7b0ca232343938bfd00fa002463a81a1034631cc6408aa7058604e2328c651035231ca328c1a518ea06ac640814518f60b0c7aa81398ca204e2393c3e70e4e321209cc14518f604e460d8fbf17d52ff609c8c1b1f7e31e40a28c7b00c2062c05a86411d663bdc6318bfd18e5318e0a28c7b034e320415e90fc97fb04e460d8fbf18f2051463d806103162a9c85d81a317fa3202553c14518f6062c8014139828a31ec09c8c81034e068c6398c75154e3acc7ea4aa7827232040d58c8d034631dc06a8aa7190a1c9c63a807d028a31ec030818b0c523dac63c8c6301691c9e1f583e3191e1c9c6434c63828a31ec12e82571d392a9e09c8c81034631d403e8c7701aa06ac64681a718e642ec0a28c7b03160f9c22e8d7718c62a9c7598c7f04ba18a463e8f6b1d1e31e209cc14518f6062c06380bb04c63ab463981a1035231d46468c7700fa035409c8c7f0b720cbc6c9865d036613b42154d93828a31ec030818b21aa1bf464383eb07ce323c642872786963eca09ccead18e631dc06a81a118ea01f40d48c8d028a31ec0c580c70176085c1988d93036613b4215814518f6098c030818b0b4616bc3938c8f02721a0a6c9cead18e631dc06a81a118ea01f40d48c8d028a31ec13180610316197433186fd1c020f9c2948d9319093ab60a28c7b04c6062c63b80d50ce53a7663e8c7f1d1f09047b14e0b858632026c9c3e317d131c606380bb085530de06d8c7690230ccc63b45b38316069c0d181ab18e642ec6388c8c849b095411b8f0c844b320c74c8c8481af035c19682591ed20c5c11a823718fa0be47474145849a051460d813f186d05160a2824d18ee035402e81a9191a068463a81a7190220440c580bb00de188c31586270cee1a2c6c98205226a06dc0df8c7d18f23ed45cf822518fe0fac1ee82350512323c2d98c889b2704fc1264145849a030c05f8b85007600f463c8c83037e081c1028601059605145be424d9b2630dc7058c8f18e602ec51b8c85049a14a48564a37946e38662a282069c1749e405d801d1d3e364a6bdc03b18f133be06380bb1c323a7a61bc0bb103d20460c580bb102231cc0d381a91902323463b8e0b19de082c0a78c8b1af613d464783eb0c2240842a28c83186e3212677c811027e31ca408ccef1022382a70bc6550d720e1a677c205003a02ec74f8e0a9023385c294853f0a8a323c642824d87d202ec8108c83057231dc6778c891f7e31e4408824d190133be1f4833d01ba0e64677838319021ad40d181ab1d6642ec41f8c8c9c2f02ec8564e0b9836281460d805d031602ec294853f0a8a150c6478c8507d2304c63981a7034206a46408c75191a31dc133861100fa0354633863b0c82320c79d86e50b32168c7058205226a06dc63e8225046a09bc1448c7e9c17030c05f8b850406087c165814516fa31e26f3ceb50269364e6098c729af704fc7d74c3788ae30dc26e86e30d69345e22e838699df062c13383e9184a117464681a518ea42ec652c07d1e3130963cf8f2100fe003463e83890a5216fa60cc24105113056898838e982704b40a94c119fca320a607c1f30dfa00149544c0d87fa0e5a602c1a702911a9612a826118fe323c07583f31f190c6616683191f36322218cd02319060b4c1658b850baa176c63b82cd19020cbc5ef82b901ba1a942a2831907323212352cfa9040d0c6629485450a7e3214647806307b60cf413383830d6a3cc43528f3706320c5c03e861105f231d48888c8c940b1c3c445c21f18f1036606c92ac8e970f0c640852907b61b7463d812d040e16fc00e8a048dbb31dc032874b0a56323c5b58c870dba039c63f8257066643f460286708dbb0fe404480c9034631d436e8ba28e9706e463b80dd031e01940fe86711d66301409a8ef90e960ccc22e90bb04ca) (ReplayFast.packedGroup 6 0xbc5c2826704be323c63e854f0ad205e68988c0c828b0be437382b904fa02bc07782cd18e605e460d8ef90c9a195c0a283fd07f6323c6468261100a31f41808c74828b09f40178027028a323c2a7839083e3008401380e91e7105e6373827d059a0a840178027000605e464486a507de31f41808109087a0e3a0bcc0af0dce09f41668c73057203bc77c8eb30c5241c416782a1075e00bc0bc8c8f0a9e403a0bcc27d003600b42c6826120b631f4117817903e235ea373c27d005a196e2a2820889b30e845b38c1a854b13ac646427d98f6097463e8263190209f4180802f004e008400d82a517760994647802d170a15a426c8c8d177e10f489984790211136663d825d18fa0994647856b190e098c640827d060231d417c802118ee2e9c64480b3015e03bc01784f7096e201432d86c50dce0edc26c834108aa34c4642427d98f6095c63f8003004e2eec1318c810042032412e8c7d005a08cc13e83249777008463d8ba71912097463e82631902099464780a701de000c5c283ff191a2eec194832505720a8463b832b0ad213dc91482d10d6631ca5ddc265191e0fe464383fd190a0d041ff8c8d04ba31f41318c81016603bc17c830118ea12dc402865b0d8a0eda5d3c265191e000c1f98b948d4b1a9412e8c7a838f071c0e1803107220fd42bb4b7583262f025b8c05f00c22dd46394b4187be0fa41f28c89190a321c0448718940b13140d941798b662e148148c83069201c41d083ab190a322c2ea854502f20e4a403c3df04ce3cda391cfc919151b8610b8806871b0ff40018bad003201e2140cc7b0372321465586750cde3bdc35c8281168231ec64281b9195619c4759866f07d209940308c7705fe32242d9838d1916053c5b88c731e6e0b045fc438d8b6631ec64281b9195619d43668c77210a0f242d2902318fd0a061f482650a56018463b827f07120e1c641800d009e0a0464682ff191216cc1cf864116e2322a140cc7703263cdc0658e9e836b03ac001806512b63d1c647902319063efc63c81b518f606e4140871919090a0617f8c8d05023ac46558c8b0cea053c35c8c7308ba09fa0dac00300ca03ac4ad8f47191e0bfc64683eb1d3e007c7df8c790b72444c2a1881f176206d415c8319190a3b0c1c68c728c732e7c63e461d81aa01c202acbc5074216cc1f4806304c201fc37e862300aa18742958c7b0e1e31e401d8a0500e5187603f826107d2018c2d9863880ab018c2d986430d721bf431183a10a52015218ac5b300c6408c63b8c8303260e6479a40d9865616cc63b81931e060362114c289046a16342ea83db06f62e141fb845f190e3df435886b71e761afc37286e10a862e9c63e82610e4618742cd822905f20c540b28c8118ea444494c4ba787ee321c7be86b90c5a0e842d9824124fe31e2370c5bf040e127663e81b7044f0984113445f8b66000c294845f18360e8424e8c7b0e1e16fc3df8207051231e463e83ff036e08d401d8c8f04c2089c33d8627043e01ca24ec5290a5611c67f38c8e88bf000c63b895b16d6321c213c3f717590d361a68405843631e21a6c70f042a31ea17fc0e907e201940018be6849b0934161cf9d18f907f63cf8380826f019400183fb026e0d0c1a5804103fa0b0c0aa4041803e01e463f8b6918ee036c1a58c8701020d0c641834d005e000c5c28c89079e01041ec82ff191613ec1d284130fda1b1c37e8ba7031e06346408c7318ea3f7423b814922ca492217fcb6918ee036c8538b710a7a15146478c7b0b4a018437e8333042a3d02161c477250107f627e842723da3a5a09bd239026e062e2a28c7a828b000c12d81fc826f0fec1c7847718e611c422a92390a52000c5c281451912062c2d9853d0e5e323c13282f7026e31d464082ff217107f65d68c7e8317051464483df027105161fd838f08ee02b409ccfb3191d02b663b8c73031e2eea001c18b028a31ec09c8c890b66000c63b81fd191a06a40d581a518e6320463a90bb04c60b0c03e8f19080a02b20fec139191231dc27b83dd0b66051463d8061031607f463981a70342320463a826300fa02d43318bea83fb04e464483dd08be306c63b85b3093a32140a28c7b018e07f40d18c8104c60b0c3708529072a422422a8c8701023c820fec14518f6117c60d8bfd04ae31fc7518c79037231d409c8c8918ee13dc1ee849d190a062c06382c11faa084432986551dee1b9c0fe8529072a422422a8c87096e13625fecc7500fa42ec09c8c8907ba16cc0a28c7b03160b0478c445f800604e464485b3093a32140a28c7b018e0eac1d38c8b190613947f28fcd0a5214f422a846f191a323c639872704ca04dc17b8c81034631d2001c1391912000c1ec8c8707ba323424e8c8508be4a5c645445f828a31ec09c8c8900060f7464681ab190206a463982c318ee069485d85b309f602b619786b2800704e464485b308be31dc0018c1b015a32040d38c730356323427b81a3217631d40a28c7b05823f54359865306663bdc63f8ea318f206e410881fc815b04e464485b308be000c60d80ad18ee051463d80610316098c05a86630dc231cc0d48c8d09ee2fae19781b28dc3051463d8139191216cc131849d190a04dc22a8cee815b04e464485b3093a32140a28c7b018e020403e80ad190e31d41a581a1034631cc640813708aa0e3a001c1391912)) (q (ReplayFast.packedGroup 6 0x11663b8045191e0f1c07f8c75031a03540548c85005e3fb40a28c7b014e009c010800301aa032406580a9190a051c64380db020604040178b850eae31f42b685db08f615041cb40a9808a323c06d80270042000c06a80c9019602a4640814518f6018407f8c7500fa029c077852b07d231dc0c680b50c820aac74d904303e619643728c8d0572004c1c4859b09ae3f6c0b44147808a323c1f280270042000c06a80c9019602a4640814518f6018407f8c7500fa040405380ef032e32140d681471d720ca464682f903323c2440241ad832e32140228c8f07ca036c01380210006035406480cb015232040a28c7b01fe31d405380ef005e0e5c29482490549065e0228c8f028a31ec2958306808b036c01380210006035406480cb015232040a28c7b00c203fc63a807d02060404053802f170a065c643833f05a201142ed856914ee31f415c8147037a3bd4336866f1e761afc79b822b02ca06b2168c0d5067e16842d18b85000603fc0808103015232040cb8c8701b6009c01080c9019631d405380ef05a20ca419382f906563afc63f827b0d0a195c4028c8d08f22efa19fcb85000603fc0808103015232040cb8c870a52151c1838c84832f159c2b581970bb50c1e06d80270042000c06a80c9019602a4640814518f603fc63a80a701de0f841248c8d08ea0aae1df90948493018403e81991d3602d415c865906520be440241ad8a1e0edc60683411909036e06a8103020200bc5c280db0e5e321206dc027000603540a28c7b035a323c3748c7f175a036a0d6c101020603545c2814518f609242d085b1042a31fa0cbc2d11fd5036e10c8c1a81ab065c0a28c7b01fe16cc0b38c89191e0fbc64281ad01b6306c06a8c7681b731d42d98c8907da321c1f88c8d096e323c63b80db18fe06d463d85b319120fbc642852b12c506b63748c7f04320aac60d419781fe31d423a83d7017a051463d806101fe31d403e80a70c823cdc3218ef70dca3cc43628197191e06b41fa83f707da32146468c890a560c1c009833d1956320c3748c7f0b2a168c811828b01b2306a183c3d707061c441cf8b01183506b607f8c7500fa029c1eb814518f6018432186c5032e321c64783d700fa029c03086430d8a3cdc79886410dca416c0d684b7191a0fec1f88c85191214ac1a085950706102c1d941ad87ae00bc00d83b7076a0cfc1de83731905065e1eb83fd07fe0fe46428c8d060e321a054c14518f6018407f8c7500fa029c0cb80a902ce06b41eb83fd07fe0fe43218c85191a321c3628307896e18f20d6c0a9020604045c28249005e02a40d6816701fe31d40a28c7b0202040c013802100060324022806100062e141c985db0ad20c1a1c9c47909d506b6054816701fe31d403e80a7032e051463d8061005e040408180270042000c06480450c861b140d6865901de2e146468393190e12dc40282fb18fa15a42ed83b70682321423d8c0c872731d4030856b060f19e463e4045970a0c1c64683e707c632146438c0d0ace0112183c003170a0c1c64283db19120e4c1f08c868727168421185670bb611e4274430788ee30320d6c0a902ce03fc63a8197028a31ec030807d02060404053802f170a02d41838c8d035a0f6c1ec8c85190e11dc2a390f8835b00bc0808103015203fc63a819700fa029c0a28c7b00c2059c05a80270042000c1eb80c9060e3234344867119123e8c0748c7718fe306c198821704f6168c0d68c8507c2321c2d08529101e2e8a0d6cb8503590c1e5c283e7190a06b62a3900e82cf00840138003019616cc06483f3191102a607f8c75032e051463d80a701de00840138003191e0c1c06585b3019232241f783f1190a3234295861101521c0480b40a98b6632241f88c8d07da321c25b80a90cb21b8c0b384db035a31da183cc8f01fe31d40cb814518f6018403e80a7060e152432080b51e6e3bdc3718f31072611542a58c850a560e24009863e8a97115407f8c75032e00bc23b846f191a322c30890d1202a32221c9c0ff18ea01f40538197028a31ec03085490c821b94017854b191a153c29583931909153e30880a7202d152e0a28c7b00c203fc63a807d014e065c2a486411dee00bc8058c850a560af47c090fd0dd2086463c8c7f1d46306a2a4c10101fe0fac1f483e5191a32146438eb921f10c1e647814518f6018407f802f0a92173c2ff830707be0fa46448e9319090c1e2948c8f18ea065c185807d014e00bc00d8021005a1904372859b0c2232342a583f7251a15dc2bf83070465152e00184ea8a93040c0808b850a1e176a1e3c10101fe00bc1f583df07d232346448c851d723a4a0a2c13b028909f62a585510bb505160168204814f029c647827d0a7e09f40168206814f09f4016858d04ce098412d8c8118fa31fc0538205040e40c42bc857f25120c6c11940a784fa00b4102826118fa096c63f826719020514642827d016602bc05380ef005a0ae41668c73040e14a41e38c1b036a0a1464443c798ce3be46418eb3078e425c3148c8918f20e8493f414584fa2e140a28c8702f215246474179805e00b485f854f0ace0a840bc454984fa00b41028145190e0fd41308c7d0ada00bc5c282a11829051613e802d075e1b9c15086a519020b340a28549191e098463e82330afe17542b74549805e153c606843d0a920422352c2a104fa) (ReplayFast.packedGroup 6 0x20403185b307ae06fc0e18c7918fa09545e286410cfa42c20d6c19d033e2f420ccc19907fa071c70c419980de000c3df410d87f62e140cc8397021a081a0ccc031040d01be037820a832f4074646406f8e1e31e401d8c7701d6322402e80cb17be087c0378627040e16fc5e58c7d173e2f245e8418b836e2f1c63e41798076187463b4147842e30dc7974139868630dc20c85a50271036e641803d0756085c06d803917d10416639819b0bdd03561d183a9044902b60568c7a816b035463f85af07e6000c05a80b7017203a463b8c1b028e31ec082817918e6062c63e81970332064c646846b171906661108333186e0664641803d1ede3d7c31486631409066612b8c370572202c63c81c10442001402d92470066321c1a18c8507c23f5c383419798fe31dc60d8c7b02f231cc12b822100ba0ccc61b8005000640740a48c8d09561c9c0c987530a52158a0c5c0d518fe02d463b80e918360fcc2d7814718f605e4639810504ae088402e8333186e0014001807f03160ae480e8149191a12ac39381931de63c443a98c79007a14a464185250ab9062e06a8c7f04420ccc61b8ef50ce2198c1d88bf482f30b043894105971602d663f85af07e6000c05a91bb0192021c63e810518f6051e29f85a0820b085464585af07e6051c4088104828f3f5c4074105842a095c61b866f1e161a1c3118275046e31e47df8c1b00ee0ea41d18c83190a0d0c7d940b58b5e0fcc215842918fe000c27e8c8d18ee1c9c0c9814718f604142948179016a03220bcc06500ce059e3128c1a828f000c083c53f0f7d04161998c370006018412b82150f821d4c63e8c1b010e019406440d587e603ac2d78b851f6e10a205ac50d21da12b42ae40a7857216e4166913719020cac7b2404580ba08347608c7d18f201fc12f803b1e2100be3058c74804303ac7a3400b800a00a400c802b0112321c1f08c850a7a20f2002c003004e00840178005190a035463a800b07ae0f9c1f083db191a321c64483bb0836219a005c00b191a04146478179016a051c0228c73014e03bc63b818f1e3904160058c8d016a051c06a8c75000a32140228c73014e03bc01080270006041463f8fb1191231dc0c7871718362eb41fb8c8701023c72082c005190a041c63d852b0016323405a8147008a31cc05386e9020a04220a3c00b191a02d40228c73020a0114639810718f60b0422a804518e6029c0778f190016323401080270006020464383f724060322083c0d518ea041c017801b0042009c0168b85040a081c29c8a40820b063c63b40b58042009c00180cb0b6603241f88c88801700b40058c7b016a0ae410240b5801631ec05a804518e606740028c8508ba035463a8107020a029c077802d170a20fc32a86b9028e3d0c03f8081001a31f464383890a5208242b682cf0bb5051e0168146816b002c63d802d190202d40b38147828e14a410341679902001464280ef008a31cc05a883f0caa1ae40058c7b033a117406a8c75020a029c0168f43001a0e2429481790412323c8348611104904ce29485c4801704cc0028c8502ce323c295804518e6067422e80a701de051c0058f4282cf0114639819d000a321422e80a701de059c78e817980fe020463e856b190d051629586e90213410c81b838881ab03540a28c8f021231ec0228c73032a029c013800302ce05e45d68673183505e60a28c8f008a31cc0ca807d000a321402f80a707ae0fe41ff83f30c86321c6468c890d720d0422e84d9070103560228c73021231ec1608c7f021231ec0028c85008a31cc06a8c8102f2191460d871318ed05e663f80d5190230dc0a28c8f008a31cc0ca807d000a321405380ef1e86115422e8c8d07fe2efa06acc37021231ec06a8005190a01146398021004e000c1eb83db019232240748c1b18de31da0a2c005190a042463d852b008a31cc0a282c1028d05160228c73021231ec1608144828f0014642804518e603bc01080270006032c2d980c919120fc41f68c8d2076321a084c02d040e05740028c85008a0084013802d0006051c10282b90542042421e80d507ae0f9c06492031919051e2948005190a011463980ef0042009c0168003019616cc0648c8907e20fb41028c8d190e0ae481d4145800a32141f480d5808a31cc03e819501de029c78c400581aa00140c54133808a0b046394005808a31cc160800481b7168c2d2847081ab001415c804518e600b41048071858231ea002c00507f632340228c7307ae06741f78c890b6603bc05383f5190e020478c400580060014644807103e2306a038c07118fe30dc01783910a520e3c05381331d6649f40c54071800a322401380030e31001601783910a520e3c05385b3028a32342348c8b026e306c06d8133075631fc3298eb301aa3bdc3148c7b00e2001410040db805e0e3c0a28c8d08d2322c05381330ca63acc77b83ab0c52036c0a38c7a828b16cc01783910a520e3c21e8455008a31cc05380ef170a06741ee8f4300fa002c63a8c7b020a09f206dcc37205234bc64140d5804e000c5c280db0e322d0406a8c8880e705140394147842e1b840a2c00503f104ce0228c7301de115409940db808a31cc05380ef005e00840138003170a03240658c77031e3c6403e8c75020a041c39740d587b2323c0bc8c86816b01145f640a987f60fd464684b7190d))))) (q (q (q (ReplayFast.packedGroup 6 0x31ec09b8c791d1e1c1463e407980f2188c33b86a10d5e06cc38d80a718e504de68f8667026d06ce10291350939029e0d680a7059a099c6404079802201e460d4137846a347c0dc866d03b63cec28b8565044e3f141228c7c80f33dbc63b4071874214d2020c041170a3c4a020c04118f614a403885b10b72323c64482650a5632140018b410022306c02e806121120fec6438c8d01020362038c289008231ec0388c89046a14a40088c1b0abe145c03c8c850a560e84647813718f209042d083f91f7104de10981b9007614d40ed80ad8cd218aa03cc529008231ec0388c890006422403083fb00f20ff46474079991a321c1ec80810022306c02e826501b101860358061019101c62948003016a323c2958c8507de1c64030c02b07210106294870f0b7e010464485b9051209442c4855e808314a42df8c7d0006018464787bf008232140088c1b0baa0154646845f07ee3f82030cffd0afe2fda020c0110332306a00ecbcf1901004600e8c890b6631dc0308c73031e017c03c8c7f16d202b46478011190a14f47d990890082321c64690d509ee2d6a008c06118e60014008845d191a01c403e8c7503124452038c07918fe2da40308c7300be31dc0c7801d191216cc1ed86fd0cba004422e8c8d08aa02b46478b6b190e0fe40018b6d16a1004663b806118e6007464485b300f231fc5b483db031e1e7c09b8e111e42004415c83890a52082c0384137803a322463b80ad191e2dac1248c8682630f6c0c7839f08b604dc0068802815b01e463f8b69003a32242d98c7700c231cc0c7805f07be16940568c850366322c1e4845b026106ce642801d191207cc63d86e900e607c209bc39f03f902b600e8c8907be01e463f8b690b6631dc0308c73031e017c1998137191a13dc10086650cba1a2c37e90ab00fe002410a8c7d0d6631ec15c913480f331dc4ad801d191216cc0308c73031e017c0738079191e0f7c7518e9f18f2007c0aa80ad190a2ec463d82c104ca2fec87e40ad803a32240308c7306f607cc5ff828080f300746448c7700060e3411b8c8516d6321a00ec06102aa018463982ff191a007463f8079190a117405a81b50b72158c6478fbf18f212ac5ff895d12ae163c4ac401d803a02d4647806101d23a7c00f8e93176202b200ecb69186e02d4647806118e631dc17f8c8d07d6063c6428e9508ba0074027879f190609fc19e8c7b071214a461282b9041101865808061191203a417f8c8d036e3efc63c8c7700ca000c27a81b307de01e463f821b04021994345824c80f30fbc0da83c100f106ce63b81b300c2322417f8c8d09ea02d464783eb036e11546428e95009e320c6aa839b0d6a198c36f8201093e31fc30281b50b72158a100cc3716a106de63b819305fe3232030cc7716f206cc001806118fe408c073895b036e08dc1008c8f191a11ac1fb8477191622d432841b7836631dc6438b6b190a11bc0db8c8a840313340308c7f2046320c4ad8201080606cc0018237191e097c23780790696322c2818bb1074a24bc5dc8c7a84bf0f74266806118fe408c64182010b66100c0d98455190a0e6419e83810d6a3cc437186cb09ba10642c78593062a053c28187f4846f0fe45d641b3829e322c11b81b3190a3224100839f04be323428184571625097e00181b3191208dc6428c7716d6321c12f806118fe0224213425f98ee064c0c685cb191906ce11b8c85000a000c0a48b83029e322c63b82ff191a064c27a845704be31fc61b833303661984798895084bf02d46478fbf18f2408c18c8848846f000c0a78c8b18ee019409b8eab191a064c0db8c8907de4a020dbcc870806018463f902301ce320c1e790c5176e2ef2030c20116d209a463b85b30806001400181b7190a0ccc0a7813703663234281865d07ba01847558149190e43545b883350fb1018663b8b85066606cc32e8b6904d2050c23d8473046e1bf4030880918f508de03f807d0fba31f463a8edb066906de0db839f160106de63b833307b6018c1008b690b6606dc0068f00840331dc27d8b00836f31dc1998b6b190e001411b8c8300ca013c92381b707b62da4001825f1e6219bc1c0845502920ae40a7820105ba31ea12fc5b30cc206ca11bc14f073231dc5b58c8707b6018c5b485b3191613ec1998237036631ec330865d042a1bfc37e8c8f049301fc5d1423798ee2dac6438399040107f60c7845b03f9080663b833304d202240328005170a080410d8c79037e013401983511dda0d4c0aa4201867224420f9cc7716d6321c1bd814f18e607cc798820118fe08dc64182250a5242bc1a681f0846f0194002804f2042491c05e81bf080a07c2112c3db07323dd2100c3db2046039c751881f190631e415c8399067a2ffc3a5838283e7053c6398c7716d6321c044800303e631fc5d680e71d46207c8578c790a520f0c1428c8083e7198463b814f18e6063c1ed80630b66001412d833316a23cdc0d784f700fa05dc5bf8c8c83e3321463b8b6b190e02242d2825b00ca0f6c03185b3000607c4345814f18e6063c19986410efe45cc3b14073990a31ec0398c7903722d946478cab0cde1a1c0f8cc77066642aa039c25700c616cc1eb80bd000a000c2368c8f07f20ffc6438c8d01020d0426c8bc50c821bf479b8ef70c463cc41c08a93057201cc5f241c3991e0fe464383ff191a) (q (ReplayFast.packedGroup 6 0xd4642800718f600e461b8011183611bc23b8c8b191a0eac2799089028e321c365841302724312020c04118fa021c0058035190a01ac01c800718f6095c0088c1b186e017400180551e6e020464383f5019101560208c7d010e00d4642806b0006032433780111836017401c8c370016001c63d8257006a32141fa8c87010218ec32b821707f6323486a8683005e32241fe8c8f0b4a09ec195804118fa000c02a8c81064e0c9415c82f9060207e463a800f015205a202ac039000e31ec12b8c370022306c02e8035190a0fd464383fb191a4354341802f19120ff464785a51b3101060178c89001600d46428039000e31ec12b80111836085c61b805d000601fc0de875721b63cdc294867d0dca189c01e8c830686403c64785a51de208ac2cb832b061e3e94640403d807a0e9c29a402f816a00d46428011183600e40038c7b042e30dc01785291d32320c01e80411e5a1b02020c035190a0fbc017852907220cec0208c8700162e141d983bd1f9e10a2017c041190e323c01a8c8507de000c03580551f3a31f40038c7b037a002c01c82570022306c10b8005101e19b433a8f3b0d7e1aa4115859505f2168c21483bd076a059401740558082321c04080550072001c63d8257186e010464380810022306c02e800b006a321410b85291d32320c01e8f1080ab002c01c800718f6095c0088c1b042e30dc02e8c0e8083000c01a8c8500d63c8a005c04100163222020c055191a00e40038c7b04ae30dc0088c1b042e01e40828c81006a321403583df07b2323c64380891d51002e0018035190a01ac0058c8f07ca0102005c055191a00e40038c7b04ae30dc0088c1b042e01e40828c81006a3214035800b1d51015601a8c8500d6000c02a4079806a3214035800500062e740a48477191a01561ee83e3191201067918c86806b001400180350162010402a8455173a0522039cbc5191900d60038c7b006a32240308011183600e410b825700e630dc6c183a319160ec463b4073800e31ec01a8c8900c200e412b80111836085c61b80050006010402a845502920ae438340618a56018202ac04100ce01cc1f08055190d01ce01a8c890072001c63d8257186e0514030c0b5191d015601a8c8900063c8a020c039000e31ec0088166806b0dec01c800718f6095c0088c1b042e30dc00186cf00e60e841ed8c8f1b0614a401a8c7d010e03240338c7300c21ce40204035800e31ec0088c1b0072085c12b83db186e0e846c185290d9e323c1bd8073037a00d4640805500c231cc7ef8085011231d46438341028e19ec360822b02ca0eda030cb85033a32342d68fe680ab001c63d807f07b6004460d83a10072095c10b8c37008301747774035800e31ec0de801118360e8401c800718f6095c10b8c371712001c15e8c7a800f01a401c80111836000c0038c891e46321c0208c85044200d2020c007191201a400183ef019200ac2a29014806b001c644806900060ebc01a8c8d07e23e74064804107e2004460d842b10661daa020c0b50b6a15ca01ac007191200e405a8c8f178a096c1a083e1010230dc0088c1b00ba00140018f370c823cc435380350e360e246398a93059a0ae4640832d1ec900d612d8c370022306c02e90410c4614a4387927718f1001e01c80111836010464280550a5214fc647825b0b4a01841108c370022306c0388035000e00f401d8711190631e435b8525037e1a2c0f6823504ed01862d283db0022306c1d08c370c4618b435786cd08c901560208c85007209a40088c1b00061c3c63c803b043a01c4315868b15f2081c0e187be808300e461b8011183601742a28831021a31e4646803b043a0f740208c8f038e096c10481ad2112321c0408f108083151400183fd00c100e60088c1b18fe015401c8c7b0a8a066201cc0111836086463f805500d60104001813718f200e463e880f0cda3cec03c8b81026e31e401c8c7d18fe0104407866d1e7601e402a806b00060ebc064877b0a6e14f42bb4079837a097403f8079191231fc02a8011183601741eb83fb07fa3234647822701b23d8201cc079191231fc02a806b0022306c0018f9d1832425c1fa85a31906321c01e83a7007104de03c8c8918fe015403580410022306c00181370c463c2c0dd8d1f18fa323c1fe8f9c826f004460d85b31ed501e663f85b900aa0fbc5c2813680ab2e1402a80790b7204de14481079d1610a203cc055190a01040018c8900f2321c0838c7d010e3e3463d801118363df435c862d074216cc3944107844601e46438c8519120154001813718f617540838576826f01040088c1b1efa1adc77b8219101d01e66448055000602247c68c7b190a010403c8c8f17460f6c0088c1b074216cc12e8aa6814f2e7c33787ce80f3004460d82650432004460d85b30d7901560088c1b00aa01e414485b720ba087c10c8c7918f607ac2aa870e80f3004460d853b0496222a02ac041190a004460d8b8500f2322402a8ffd07f2321c7be86b90c5a01c401d8ffb18f101566428011183601e46448b85191e029c64383f7191a015463e882d0c1d029e1eb8c850082004460d807919120e842d986d30c32323c6558c7b170a0ebc2009007045101e602080c50182004460d8003016a16e47d183ed191e0a246468c8700f200f401d8c8318f214941258fc50ac901e611a85b900f2) (ReplayFast.packedGroup 6 0x457444c4229881a16aa10ec829153d085e7728432842712fc46f420d94aa0ba4492420790f60806100889b062621f2066c0cd21bd0806187830d111107fe8aa8a3283fb25cc57682eb145d07ee8b482ed22cd067e0808c04822b04548cc418d831a067a0fcc3e71a2d04c606e813083e70f7c69a41f187b61b720edc2432365071e073881e838701347d541bd8b064a1a0ddc4a50e6d06de2bc9284836b10d48754175834205d20d9c2a711a106b65888b1b09a62c5a0d2ceab20220f420cfc0cf10b106662e89102832f09ac2c885a88317100c2d541838bee0df428381f50a6105e62c7842c807b10bc891803c82db3a9c1f880bb09d105a635c822482cf022c8a44165a13e0cda0a3c11f02b505162579052827317e47614137895e1412037c06f022504ce28386130df614b2086c291055904168ff82b081db03840a940db81b6041407684891da2266a082c0db24260412084c57b24c501760a18ee700ba26c492d410589da267a076c99901b71254276849b133e123c76889a081b33b5480681211f55035e0ea86ed0d1e170428d40b582e2356a058c0b1016a250206ac34f071d02d62de80b106ae24c2058d0d70b7902ae1f3845d071102a61868313157501460c380510309029e07c816e810b378c8b840799572299c16f89f680ef00c41194073881a169a038c36b08a101be85a900c80c312bc092815a80bb015c026815680ab0a548f740458992227a020c1a509cd00f62e885d905b100e621a928e806b1294833402fa1520c1200ec1ab09d1004e2bf822f0ae90046019843923f500368c491928017175c2e782d6800f068c0c1400581ba4022001c5a107f215d2000c00118e6004460940018016050c000800b000e004460d800318f601bc2ff80128007002c008800d00061abc003800118ee03ac644800b08aa032c0088c1b000a0e841ed90d9184e323c643856b18fa09747c98193032d004e00186af000e00040758c89001611540088c1b170a01bc294880908e632145e690c0801b056c2378c848007001c000800b0022306c5c2800318f601bc2ff800d1916119c7718205000e00040758c8918ee002c0068c8b08d6323427b800318f6197406582cd17be2fac640400d8016001c0088c1b0002000c63d806f0bfe188c0758c89019602e405b8005170a0eac0bc902918f2320c77681bf05962df2001c6230022306c10c8007000203ac644800b0196004460d8fc9191611bc64283a100ed00060058001190a11bc6458c7f000631ec12b80111836085c00380cb00260eac644800d01aa198c2948e008027004460d8c7f000631ec0a38661001b002c0008c8508ee32342378c8b18fe31dc0c984f50401000663f800318f6095c0088c1b042e002c22a80010c461abc785800d003a01840fd80130709007600880ed000d0036000862318fe000c63d8257001611540088c1b07420e8c6448c8b00c211ac0068c8c8003004460d8c7f000631ec10b800b08aa001c0658001191a11ac64583a300ed000612b80111836085c1f38bc5000e032c0088c1b00ba04240308c8907423f1c00080708007002c5c2814300063214239847b1dc6196a001c00b028631fc00380cb0022306c001862324ee3bb463c40038016050c63f8455003a3234001825b04aa323c5e18c7c8007004460d8c7f044219dc00380cb000600bc640800d0a521c3c1068209031631e2006c3e70d5e001c0658011183601741c4800d178a1bf2017c3e70d5e001c0658011183601740cf86fd0266011200ec011000a4072005c007019602e405b8011183600140018b8502922e740058c85003a31fc0178c7b059a0b4c1658c8104422dec31186a1006a31e40df8b7d1906319c294870e806b0ae40088c1b01ae2f7c63b402f803a002c6428007002200bc03080ec805f007463f82570022306c10b800b190a00140018149173a0ae400380cb18ce07fc3838c831e1602ac3118ba518ed00760058c85000a000c0a48b9d0572001c0658011183603ac64483a1003a32041668c7b043201dc3118f0b220a001c05e852b175e323a00ec00718ee03ac644800b190a00140018149173a0ae40658011183601740c8801d18f6098c4058c79005e14a42958c8f0b6200d46418ba92052321c313856b0c7100d6292855e805f001c06580111836098c4058c7918ee064402e8c671906425c0538c7c803b001c63b8191001632140088c1b01d632241d08005000605245ce82b9019601740378529065e319c26a8c83190e2eac5d086230c4e323c350816d100d002e002800302922e7400380bd0022306c7f2800b01da2ea45c7400b800a000c0a48007019602f405c801118362e140758b9b18fe3a4c5c38b9504b21444300801d18f5001e01a8c850082001c1fd8072800f00d464280111836001c63d800b18e6000c0358f9d18fa00bc3118f0b18b1002e0058035190a01ac01c800718f6004460d8217000a000c0a482b9005e188c7858ef5058500be005802f191200d46428011183600e40038c7b042e00f4608400b805e322401a8c8500d6004460d8039000e31ec10b8c3700063e7463e800b0a52203c785862300aa11bc3914055800600d4642806b008231cc0ca8c75010a0322005c041005e322401a8c850022306c01c800718f6002c639819d191a11a464584e501b5002e0178c890016))) (q (q (ReplayFast.packedGroup 6 0x331c7218e2f1a0e0f7c03d8264815f3a8c0578d45029e38f2057c70f037e081429c8f67015e08d47ae8207054e3b64059814b029e45046898cd71c4603446c840b3992e08e469f40af80de013474f80e901963d9c0578d671ad6349c64b8d6502a21694674903506663c5431a40af9d463d9c941814b029e44f46898cd71c9e37140bf8e9080df1c3c0df82050a720ae47518f6700de09541038235015e02cc14e9283029e393c12c8e3c816702cc12d8cd91ce2372481c81511a2902ce71e8da71986054415240af9d4601bc12a804d1d3e1c3c03280b7037e081429c8207048e03a405e80bb1ece110c243827b025a0cc4057855703ca15bc04484eb0a0602cc133825b1c5502ce73683151ce502be0df8443090e04b41988255046a02cc05785390c0214a415c81ef02320a5476c82cd0bb63a0c27582ad1cda39741d281f0855b121c281825b0682361c71c8e331c7e0e9425b81ac84f701bc026870f037e0814751827b0aae495c0a5829d9ad6096c6a2427b890e3a8c0378255009a3a7c3878065016e06fc1028539040e091c30080e9017a02ec221856f011209dc1658d6b04ce353a13bc4870bb60b741c64089837e0134102870f0c02110c94182c7011205520e1c487016e0a742ed82dd08722c0c901850280df1c3c29c806f0386208c103c04d037e08147ae829503861c3c300844318d6022482d406f816602bc032804d1d3e1c3c05b81bf040a14a415c80e91d463d9c11a8393048e0ab413d827704b201bc09a82071ba2054492b8cf90a4a03c46e081691df1081e7b3804d1d3e03a40df8205057208d409a870f0a7218042948443040e054472c82c7072d081e15c92570a4a081c81c812f19a605a60b48654840f00046878207044904d673b8dcf19c2054481c8d1a80df02cc05782b908b604d432a86b9070e35541c4839f1cc20cec292806f03dd09de7228dab07220e7c13b427b855a013474f870f037e08141c980af0c0214a415c80e91d46110c12d82d908b609ec1cf839b1c6a149408c42d984b60ab4026870f037e08141c98247046a14e430082b91d463d9c2218347058e0ebc1cb82d8875f013474f81bf0e1e08141c985390c02110c94c824701d202f47b3815124ae14941ea92410add0d1e12d8267197e368c717903902a233fa156c235015e3a8c156826704b60d1c1d79283029e38ba1d7c04d1d3e1c3c03280b7037e081429c86011d463d9c2218d491a8234846498151058e4a6492b8ce505ba10e42ab803f02fe12d42769024868f0ab412d8267009a1c3c0df82050726091c11a85390c023a8c2218487068e35041638155072f02242b7434784b6099c057804d1d3e03a47518f672506052c65f8e2d1b4633fc27d803f02fe4092156c065009a3a7c38780b7037e081429c860101d23a8c22182ad1a9639146d592830296053c1659273028638c492b8e470bb60cbc2ab839f068d0ab6032804d1d3e1c3c05b81bf040a08d405980af0a7218040748ea31ece110c12c83af072e0ab4941814b059649cc0a18e551b6e495c2ed839f0666155c1a3c43909262ae2156c397009a3a7c38780b7037e081429c86010a5203a40658f67088635d464f8d57073e0b1c94c81550492022419d83471ade02d4156902f1ac50ebe0a781511a5a327c676803f02fe0ccc6fc43979af24a0c72c4393a53a1c3a1c8ce47199236ac0a890391a110e36275843904d7140c581425584aa39041308e1c84ab095412d8e2483e307c407a8f0f04d6193472e8cd90c623f8a0f8cd951b1a07c46534385832a4a6213dc27b026907e60ce845d1bce07e21c1c18f033636c21c0c07d1e49022604485db06a209221bdc34f06a604c473283c519c50d4e72e83c519b10d3e6e083c5196d065674480a681bb0f7c02f807d032a03d40798f1901ba369a1a0c3411cb50d3605f884b06490d2e19986b28683017c71d8cd51cce370c12d83e5031e40b219fc3df04b616942cc43318c0612043cd85d905b90c6673485a51c790c5622c84f3142a2d4c1778954860f09b413989b481273d3404943018872114217fc33d05ad0b768e5921885b3331c6d490391a0d0a161428daa83e3116c0f842d780c60fa479942d18c020b42169c115089d0b4614a82d8859f05dc88a42cd811205c403742c5858a2a3c47e82f1149d0b16162897305ca2bb2162c2e905ce2472161c2c3058a21f41748898858b0b9417888868587213c43182e710a105c61a88fa0816b05c405a8c99078a35b2156c6330c6e3cc436683830826359c27d8d268557063c77c42a5a072340a150c22b10f10a468b58ac084d709ac77c418d9c7a369c6c38cc309f60632142c1311c810a0634982c484ff09fc22d83311c7509fe6a8845b1c9909c64bb88cf04e2248a13ec3df0b4a106213dc3e91c2d09de241826b88b6385a132c17f1031098e10f8f6e84bf17f4770401380260fe4827425d8986132c42e4251956e2c9c17689f4845b15fc28a822d0ae107c60f88207a07a3f8a083c5b901d63ff41f981068403081c100888c849b28b426b8a14849301940259294848b07440e989848487013480d40f387be2f8a068c03f01a208e4079417d834e0cdc7ad40f381e605f43244237852a3b542ed84491fd1046602d81bf03de01a40439135052a3b545be81191fd108ce075842a80ff01fc03d8cbc8457) (ReplayFast.packedGroup 6 0xb2c13b4041800a00040268f67037e081474f870f0c0214e405a80e9032201046ac92831c9101061d283c507aa2bf2007c001090e01340df82051d3e019405b80bd0176110c0a583311a4e064c2758d68800b01ec0008487009a06fc1028ea31d3e1c3c3008539016a01bc15c80cb0886017c09680051b92369c6dc83df0b4a0e941e28043082a3dec06e86c9033635f43188daf01224a640bb819502a9001602f807b0002121c0268f67037e08147518e9f0e1e180429c80b500de0ae40658443031e13ec055800f06f60a1472e8d15008603f4199834b0f5e03d432f865d1b2a18c40028091059e39ca007cf67009a3a7c06581bf040a0ae40378ea30e1e180429c80b50156000427d818f025a017c03d83df1e320e0437e864101de003c317865d0d8e19f472b87af02ee01046858d03074a09f2020c04d037e0814751870f0c0214e405a8041040e08d47f183331c6501060008487009a06fc1028e9f0e1e180403280b70a7202d40208e1321e101060008487009a1c3c0df82050a7218047518f6708860b441c28d85031a08e4113400180de013474f870f0a7203a40658ea31ece022402f8041010200040a88cd71c7a3714738807b031e0ccc18c83df1e2e08d411c82071c4500060408041011201347b381bf040a3a8c74f870f0a7201bc15c80e90196495c2ab8555015e32bc66c8cc30002063c8db85a501e204bc78c88470efe194c03f82f10d16081c11a8278815f0204020808900de013474f870f00ca02dc0df82050a720ae4065844300f602bc67a8dc901e20f7c78c819b033a36bc08c8dc6815f0204020808900be01347b381bf040a3a8c74f870f0c0214e405a806f0572032c0c780ab1a2a342c68183df078a010c33582350472081c67e40ab831e01ec07888391e320f7c1a94081808202240268e9f0e1e06fc1028539057203a47518f671c7633547348dc302a2344481c82350472081c7104041809a3a7c38781bf040a110c7b38ea3019603a415c86010a7201bc05a8089015e0344294810f198a333c6588ce100020cf40c783e9066603c409783811e321acc32a8ca3010213b435c8cdb071202ac22a804119bd043e0268e9f0e1e019405b81bf040a110c7b38ea3019603a415c86010a7201bc05a8089015e034492b855700f6043c67b8dcf01e20fa478c819d0706373408cc2c705ba480a087c07b037e013410282b91d3e03a40658ea3031e043c7228d0507d20dda087c07b025a05540df804d040a0ae474f80e9019602dc7b38065021e0fa409a82350472081c713410f831e017c79086fd08aa197419987af09da0c0425a40d180be05447218e771b96337407e83e90666063c03d86fd07023c8432e8d9708ba06bc1678e74816b110c0df8525046e07ba057c08900de013474f870f037e081429482b901963a8c7b380af021e02d41cc822503f21ad435b8f311d66198c37286cb01a205446718cb3066607cc0c784cb035d034629482b924ae00042ab855501e204bc77c8cb70336169419f872d164d02d608781bf1ece01341028ea31d3e032c387852900de022405783db057202f405d8cd119a632b405a81510b4a155c2aa80d1108e1dfc1778ed50f45043e0df8f67009a08147518e9f01961c3c294806f011202bc1ed80b70a72180415c80bd0176110c03d80b3021e05440688cf301e23c640cd819d1b5a36fc94c8463240503461ed805f031e3c8437e8f1908aa117432e80f101a23432087c3db025a017c15c8065066236f40c78f210dfa117432e8e6301a313a427683330f5d02d6044812d00de013474f870f037e081429c86010572032c22181ef24ae3b641688151070a36f46c5818f070102ce11280d10d62145c3188fab046a3f8a057c04d015e05447238da9198e38dc0c7807b07320bfa057c2b924ae145c0578001195233040b4812e815f0f6c03d80d11b4a34040c78376811301bc0268e9f0e1e06fc102852901d23a8c7b380af016602246908c931a8e35240a8925719ca14940bf8d431fa640f41124089809a3a7c38781bf040a01bc05780b30a5203a47b3808902a2495c28b8525016a35d464f8d6301a30f140218399067a08943558360816b01940268e9f0e1e02dc0df820500de02bc044815124ae148c2ab85250166018c29c860101d2032c05e8f6708860fa40688d29193633ac03d817f066620646a882c725320b7421c84b509da0f5408792410169034605783e9009a3a7c38781bf040a01bc044815124ae14942aa85570166018c0658ea31ece169406882d1066a09441cc8c9500f6349464a8d4d04ca339a068c065009a3a7c38780b7037e08140a892570a4614942aa806f015e02cc29c860101d202f47b38443253210e41ea9241016a2cbc25d8b34811302cc031804d1d3e1c3c29c81bf040a180407480cb017a02ec05b8f670886019464e8d791ae234ac03d83e90b4a0554124833301a20b1c0448349079e02d46af8399155245cc57e40d185a2354c0f48191046a3c5a059c063009a3a7c38781bf040a03a406580bd01763a8c7b392830296053c9398143227a495c292855509d6140c05981f1048e046466e80d119c5091e2818d1d01a234620f8c5031b9603446e8411980f6018c0bf81191cf6396473b83dd10310466281806307d2034440c8e5081a3169455b8ae90732433a059ce471b52)) (q (ReplayFast.packedGroup 6 0x2bc3aa806700ca054c09280d081eb126c24b87ee81db079412940c58afa4172034c8210f2a1d42012c1250eb1008e19c8024802f005c011806901da40cc307852301ea1592034c0690db64172034c0690f4a0b843e386db021d02e62548b1480d304d417482ef00d202bc06282e905de01a405c900c80d300943c580690c1e0ce42bf8118826b04d4035813b0eb20ba40928ed50f6d04ee252847c826b01ac3a884550eb20ba441081251daa1fca07ac017004603f404981ec8173009405c8017004603d482e413186520cda097c21f0432376a07ac339049603d414440fd802e008c07e81e8823302e4413410f80d2183a07ec017004640cc1d6406980d2019c5bb40ed81da086435d40f58b0207b2077c39d1b8502462598b1480d712bc58a406180d601a4033819920d9009601280ef01ea0b9c04880610f6a02bc264873e815f019c032811d02a501860308b15012212bc25280ae81eb009403080ef0f8e0b943c040ef804a018404889a901ea3b6476280ee81eb0bc476c8ec501e71cec264876c81df1d54068c4c91025031639f84c90f69024658a8061223601ac04880c50eb206ec3de40c5895e1e4c25d87968123009403082ed012212bc061c813097620aa048c061004a0bb4035875903760032030c061004a030c19380f501221564062831101dd0316068878905ca1de41be8ed10edd024607a802501e602443fe80c5228e1cd431085a904e61da2062c06b00d216342c78a3b0ff10246061832701ea0094079831101a217c406282e5012217e41d0877d01fa163421640d180d601a403380d081fb01ac034850f0aa50316062855e81e703d40778024818b03d40618327004a03142ad855701e61684077831100d20b943bc858f0e9a205a07ac7cb162a12ac25987b710761d42079c7c505ca1df2077c2e50f05034641b8d4e812301a4033806518820b046104061818601a403382d503321e648ca8324804b00943c6876105de0b843f387a924de3b443ac40258fa202443f280c5017201ac034806700ca1d8414580d1004a01843d482e90fce12ac25987d50ea210ac03a840f229a085462340618d32308c2b14025812202e414587610fa20314035806900ca009400b8219044237cc35d83a1073a37d46f8842b0a4a01841ba40d1812202e414587610fa201ac03480d10432088493d8df281a3034404880b905161d843e887e500d60194076852503ca1e1c1378c510fb6315a076c0650d76084406ec2151869034604880cb8aca02d609c855e81670afc3a240938b0a4172048c091012602cc3d4409381261e9a059c2e90ec102be03380650ebe0562049c5c721150246061806b00d2019c3f387d10122129c3ea80930bf217f419387e30f520df4055c8371a9e0af469b40938fce1ecc048c7d10fce01ac0348067004a005c3f580751d8613342ad85590fbe1f8c3b084b10fa60dd41ad80910f521a640cc84850eb10246035806903ea38141be84ab0fa9022643f82e310d901fe252875880df022403f908f053617640378125056e114402d803324b2406a044d08f0ba63b8409282b703ca0206828856480ff423c2e98ee1024a3b54762808d0e8633c42b2407b830a062485480ec80df0a648474063914222fa02fc9f505c62992026ca13049a286a021c1c5120501065b184b916bd003e58c84b91641000651b870f0a7e0002004c00913a624441778ab8801300241769232801327dc17888d6800b024c20b4001837e01341028e9f0e1e180429480e9019602f405d80b71d463d9c22180650a7201bc05a8001090e010c198800500c600241cf800f0082017c6a18d25192a169403d8b7509d6358202fc39f044a02cc7988c9319221b2c27d827c8083327c0598d62801f0f6c1cf82b90262116c0fc83871e621b2c0208413001e0d3a020c48709da138c65a80b3219d003e13e84131b4a0f146544009816e121c19886010a520ae406580bd017600246948dbb1962373c22d833d073601ec1f481f905ae0bdc6e683831afe138c94c926f03864442004c0b7090e0cc415c80cb017a02ec00780090a0a138a004c4870a06002422b83e7162620741cd8f211ab9003e15c84ed09ea138c004cd731cf2337c22d83e900f63c82002c065009a06fc22182051d3e02dc000848700860cc407480bd017600146e1800909da13d42718e6a8013013474f80e9000a39b403280b7037e081400080430886121c19880bd017600241f584eb1cd500260268e9f0e1e06fc1028001008603a40028d651b86063c7b38cd500f6017c03785390c020ae40658ea308863c8437e8f19070219740788d8f03621ebc6888177070a09fa002c04d1d3e1c3c0df82050002010c7b38ea30c0214e405a806f057203a40658005192e32bc66c8cc3199a017c0c784fb236e0e9413e86cb0d8e193c37e8009055500160268e9f0e1e06fc102800100863a8c3008539016a01bc07480051ab20e941e28d271ad6003c03d84fb0082169407987fb0fda160c2dd4043890e01340df82051d3e1c3c3008539016a03a405e80bb016e01940a5813b0286495c019855709d6210413540419a8a38cc0a583c5185a340a007c005009a06fc1028ea30e1e003c92b85570aaa148c0218191008216946a292831c55010e000804d1d3e1c3c03280b7037e081429c860101d202f405d84431a4e) (ReplayFast.packedGroup 6 0x408c129435d90de12f443941df89762252044c96f03be0224947435389922452155c4af0556114a0d1c1a3061105160c4809b2142051425787bb08a50d3e2c386f08697047c2578b4c83f3490c0fc43499d5e41240e591e8868f064c158434186ce064a0fcd047025207e491f433fa31e20040e8897c866321f42658a448593262c25d898c84c70b3444084bd1109001e3028006828f12bc0a341af8076098a0cfc2c9033d057e21b91fa80fb01f40af41279ca606ba08bc117024d0c9625f89fc86333aac1e64315824a48f4226430d915e13048f54301a3ba2d2216ec2e905b90bfe924833685ef48540c44205840a252c261893a85bb45644e442d9866e0b5e89381a702b10b5683784c92295089e18888d2830306840c08152809301241138b3885a70b4c53784c714e50b4e26184c114d5049e15882b7024e064a168c87d0992291a106c90504190b3e18e9048854b0a9416782d105c621c2168c4cb05c627ea167c4c9098e0b8c43742a5854a29ac2658882854b1324263888085470a9426482a2855b0ab450b894a80f7131445440679d8e047c03d4035894a10d4033811500690b3626584bf14d90b2e257920e858f0b8c478426584ca1412156c4c909822172070c0e10311015e4d189a480a7014c02b818880cb01948bd88708557056c772850482770cdc27f813b0a090a9649d84cb10ad0a8e263885481db1624076429d81760a22142c96d04ff13044a7427d82320454226427b8c0a48aa13cc31f066d09de44b84c515cd09ae260892882af013c0ab4039894a00e2133c5e1023e12bc22985050f8609961e5818884ab131445240318062007c0f64249968a12fc458424780360292113c4c71691089651282ef12d5081e0aa815900963a52102c4c1098e24fa0dad19f11bd06c605d91d8835b178408c81b082e725d41778a3081cb214c25f892c811310dc08c811506d6114a03fc1b506e6404a03ccfdf02b10196264917680bf03e40b94051899212ec45b404989861304596404582160432008c2951daa04d41584007808a017c02280e500f20144003807f0022022402484c504920892024c5e102ee12bc30780b70182192c282401180ca047c76390e10312061485481ad02d6054c0aa804901c2121c008872d054608c48b1407f808a081404484c900fd0816022807900a2019413b82e313d613044f8418b89822962032c5e702ca0ce419b848704d20c2c303872d0e4a1334310818b0a0101160288065008903960038051040a039417182e911ad081675785e31ff60ce20d1cad7014d01e6534825500a20194454806f040d01968e8800680a301e4028800700ca223c762820480cb0b9c003805103463b1403c4051800e01e40329070800f001c1138007001e091c0288564848f001c133420789922c3a003c00704b6081c1718247008b01bc0224207800e081a12dc25b05ce0ba4488420589922aaa0d1c87f0992296207ec4a12025001e07e800703460b8c174806f11ad068e00380fd00de039647882ef1371001e2b280fd01ca0b8c17488d720a20cdc08e9091056e0ca4102800681cb159407e827700a30cdc82883290356068c2809175030e0144072420585323b3a07ec56500f2019490f85e321220a6c14c826b01fa2bdc91f805b00220994173820481fb019403c921f0bc6424414d826b01fa019403c921f0bc6424414d826b04ef29642608a5e84d706243e18ff1251603849168500835b06b426884d71625099e5338ab905ca24da132ca570986297a12dca4305e223c203fc07f14b1095617189f882cb438405cc16509fd011602280b881fb0b9c07e8aaa843b167c06440a9843a290c10e80a91529087610e830d105229a2128c11f03120614070817502a5093626288a2848f091c436424985c627c2123c4bf13dd089e11388a6847304948314237824a3b52113c4bf1631089643f84c514bd081e43f84bf14b9043e7a282b303c607742ec91fb022501e603c810f14860b8c4e942059552130c55841f980b6406a0f9c1a3030907c60a2811f095e13fc8888184802f005c19841e9802e0b320e1c01705a501be00b806e822b005c08a405d802e01720b2c01702c9004600b80108363005c52041af802e46e2089c0170225067600b9264822f005c08b4195802e3fe20c9c01722c1064600b89b0831b005c8b94177802e421a0b4c0171d5104ee00b8ff6826b005c39540c9802e0322019c0170065046600b8438821f0bb488b40fd89822ac2010c0170a02008419c40f5a48a27aa079d1c913e103562638afe81a3130458e40c38bc60a5406a40b9913a12fc58240af8a1e49aa048c5bb006e3fc2022c4bb008901fe17189ea80eb1784845406b961a0d745914069802e1532033c363089501960328ab914860b8c08e89d280cb019408e911680cb0a9c176807880c30e747034017802e3b4404884cf00e900962d590c30c0d008e19e835e802f005c033806500461d440128153023e3e42012c02300c2005c034802501e501a60118061002e019c0328069096a055a011c01700fe0184632810b162a121c03580230ede1db436d87690bd210c4303871f0da203cc22380af1d7a0d541ad80fd0a4e1dd2030c0b902761d4403f881b01861e4c07a8c171086018418587b91029030e09d8751015e1d2203fc0c301a22c54257807e81a3)))) (q (q (ReplayFast.packedGroup 6 0x85472f412787ce0b8c8904091883e15f42ce8090813308c409340138b1643b430785cd0b9208bc82580130132065216ac373098a0efa166c2cd097212fc45e42cd96b2131445c425d859a097416a82e706c10b568eb8a44859b18141c3825d811a0b5412e82e311020b8c16642d584ba27548cb825d137617ac3c880fd039605dc4fd8ee913d1097612e82ed04ba0b9c265886884bb132c12e42a59f963f0a12ec2d505c60a94177825d0e8205dc43e42d590d20ba439e886b05aa05dc12e40fd866203f41af4331a01a0cc203fc07f03750cc607e833101fa0f041e58912878303f4302838789960b0a131c5070dde1be48a19098842f0f5c17782e311e503f607e821704c50a8e8f882ef242d098e07e83c0842f40341c340fd84c60a8c09b926d07e203f427580bf02ed03f6257821701f90a8e1f482ef0545108e1f78338883704fc27543e984c6403416a43c5878a0fa220cd1a113890f1617782e307890fa689084c707af0fa446c4263811a098a1abc50707ad0a462ee8356814f144c0534021a1c200820fdc1fb0521105e2c7875a882b131443b4413837615148f7438387e20e0a205c60524c220ba202d18b05da2af21c2c3850a09034e73f82ed01a5100620082f10eb910063c782ef0ec90d7e1af82ed0649070e21a84a503850ffe8b789e287fb45442468a9a86cf0d9c2254247848e1f321f7c14307de12a47508158870f465c177838687f349b47c3813687eb10d42528603028611fa1f9c15101c10fbe254814302a90fb626089bc87cf12644de42dd85ba0f9a1f5d119238223821f4c2e91375084e109884c87cf240417188e687cb287c50643e3a0ca2a42131c26305c60c92069d1fd093646c2002c0d300090f867ab80cc868b0d1482d4341a43e0d021eed24b0b750d06806808d0c0a0d02198c2e905e20cc2057c579015d0d06158834107b70b0c26483d9a3e60bc41748a46860f233426088c884e30c1c13842db85b6053476a43cf846e22b2015c33303be0bc41254027804e00ac21f424f8a1e093a183c30715e60c1c1e7437786ee479a1ebc5f503ea1dcc88543d1929213044af43cf84de26521e5c2e711e50f262b89135049d0f1e4b584c510bd08261048ec125250f1647a84c711e50f0e0f282b087830e1c1748262868314341a08108877f12e442d438786e60dde25c84c312790cce1bb84bf09922522077c351066603ba1a8d23506a20e1a1ddc1250491064e2648ace80d7064c035424b8496132c25e88ba8773141c29743278afa3b7a077cc2b0f420e9c077430386062b5c19343afa1123dfc2b7439187fe13aa194c3af07220ca21d7ce4918b60e8c725436fa346449a1a0c36f06810e461d4839b18b90e0e93a84ea86b3348c1608d9e86af10ec8bf4343817a168214dc0c7224d064e0c9829b169d09261c18b47097e22ca0efc1df04910a6e1ab835b1679064e1ac835b166101de14b819300ee0a6a194cc5f073a393a14dc5d7014e064a125c8ab097e2cda0bcc5ed02f1029e1dc9004811b0e44046909104960abc14b829b011a029c0a98141246d092e90f808c82770d641ad8b2a811b02341d780a7095210ca046c3390652092c19c808d075e029c254813a80ff128407e834300fd0ca61d780a7066e12a40ac814106510ede1c68232875f01bc45643ad9dfe15921ccc399043e08646eb439998720844623417d873208540be439987320eb41d483ab1c690eb662a83a518a10e661db8c56871b02f4144438980b60eba1c0d089201e416a1a8c3a7074238ca0cfc19f0812103c4a1419f92da102c49f40a7814e439c0cf40a7823a029a194d00d1d5e0ca20cfc0a7023a067a057c59d015d0c262bc859d049d0b3e89a8faf10450236425808c83d3018410a838918a648d41cc8c5083b331141cd8c4282fb05f462383a91c0d05f61d583a51885029e1c885e32116029c0be8564814f029c8068eaf21020e02056c0ad03b104d61088c4a814f05f409a9071052e124416780a70611000e001857082fb15ec82e41358672431c09a83510aca158c7dc81e103ca07a40be435182720e3209ad0c7026a15942b18fb903c207940f48380826b431c2f18609033e0e34157850f0aae176c09a83ad070104d6287857f02c204d41a8857480b301641ba43b7a522390a0cfc19f066d0ed629283ae87670ecc10a821918ad0ece62482211bed0b5e16b8c48872f0e5c16082bd1aa50e5e84d8dfe87231f5c1cb406180c20e421d8c1e50ac90ebe8fb8374875b3b5414a90f7029a0b6a16bce09073a383a0bec2d702fa0cd21cfc52320b9035606a8b0c872f0adc025919d1d3d05f60ac817d224d0e4e110821f0432374a1c8c391188d092e125905c8723310c1cc8c44833f0acc0cf8152871b157c2918fc487130864030c061074e0e84702406180c238321c3cc510732314a1c2c3f109fd0e0e26484bb11750e0619c8337053a0ca21aec7470e9d0c961ae84cb06490d7e1af8abf097e22421bdc37b10e612ec438437b899212fc503437790b612ec42b4249912612fc5624145823e0512028c05104910dce42e84bf12bd0dae19685a886973b1c1a543638626432a087c125021d0a663a1829883bf13240ef429983ca0a621b0c2e912250d7e26584bd11290a662c382b10bae0a6c14c852706ca0db40194301860247745ab42539ece) (q (ReplayFast.packedGroup 6 0x3860088300808b004407585570bfa46ac7708559027e3b440938339066e09a41c683b7061613a406480e3022228940318aa3135e06240708044822307ac08884c10262282c0e789a6822312e44b040eb8bfa0044088855b01d504462fe85dd1dc2157c7dd8b2881d73b8418040d981d604bc09a406586ca0db40c8401180ca3b6406c801107763b54032c0d90022058c00880d900ca044428b81330aca099c9044133802203640328517022221e42658a030aca0b2c2648a0e80cb044403280d902ba00440998267244612ec8c3415d80220364032822b097e461a09dc4cb03f50276264922280cb027406c905100c9027608891ab01b2004428b81eb241604ec19c833704f207c402b85010aca168c141818d02d20fdc3e68247037a02741de858306ea183c2b081c906762f645f08bd30a520984361413b8222108c00880d9022204ec124413f853a37f209dc4af026e081c09f83f88223044406c813b105e004489d413b8222036441780110275055e46782eb1329044609980d9002204440068075a0a201d209dc4b9230d04ce06c8064822300448d380d9a4de036412f85dd1d162ca2085c5ed0b1e098c38685a90436065206cc10b0a2e17f476182950bfa036416d410b8216044412f81330bba051c7f8820482673b4409d81470a2e07ac099413b8276051e03f82eb02d504ee143851703d60c1c26082851252254c4a391d5081e134c6ee816d1bbd04ce2708287119a25c44aa895f12da2ccc26b8dde822b1304555410d898a2182085c5fd0bba3b4c2438ee1024e0ce419b91ab022a401c18582690a2e02340f58ed1071a08cc144801d01c604c40998189030e042c0ae813b06b626744f88a9d01c2043209dc51f0dd61bcc34d86d5088e170c21882fd154104ce28b8b4b160e0de41b8813b1bca2caa098c13109e213bc6cd41319b3a13e46f64115811a04462fe8ee10a2e018c26081150221049e2fe8ee11159045628b806303a2074c4bf411191b6075446440eb825e30f206ec0eb0726037461940eb8436084410f8c3e81c31a4434686810d3608fc0b38f4880571c2c398802a81af26ac6f4408389a604ca019ceab034a0f4a015c58f06d6432a014c13f02b10046015801900520044302851703da00cc87080fd21d21592019c517002200ac00c802903da4034041803321c200aa041c02b010646bc28b80110056006401481ed201a015201ac05701c100ae015808d006a145c06b80e9845e04dc9368001095e0fc420d820681c33bac39640d7806a015616a82ef10e900d60158011006a05dc19c8165066e0fbc243830b063e015c28084cd0e5a015202bc0eb01921074144405580aa284450c88eb13f20d6c2f482451d19015617781b31272254c4ae835b00a900d601a848700ae0264177816a81330f4425c84bb1295015e08f929f235d00d60088099006a419438f805702d61bb4177828d01ae0f442229178806b026401a82ef249e25c204cc02b002201d68d7809104a201d418d90a303b60cd2048c11f030a46bc04f815f1ece054c0ba831b013101562f48e8c805700ac00885170122036402a40918056145c0009151012212ec8a740918056145c000915105da0bc425d88de80ff2b645634035a3c228b2000c0010fe200d414f820323dd0006763807f000203f2015c02b01c23b640ef80e100563b6404840e1846e00ae0158a9b07fa00448a885e90c0e1c7c37680e901c2147c1ad890e81d300442f482f10c0e1c7c3769151121e0d6c25d81b50a3d02be0db8eab015d038628b833e81a70bb417888e71d022302015c3270055025610e90bc805702540698ed90055034e04a8abd080a0bb48c840958022145c04a84af01a608e409291f908a5034e04a80110a2e026c07e809b095e0a9422584530bb210dc08a81bf038248740cc81a3238d026e08f80e1028d025611b840a81230bc4199402b8c0a00aa027cf671d3e013c1ea4071843e0f82034cf671e4e03a41ea403d86aa3a32000d05903760fec25290f5244200042194011812a05840348095007a00440b881b6807b181428b8081007a18140389151012a01a404884c703f501c628b85e1211618142b2403d807a3b641e7403d80d2026c3028517007a01c40a184a503761584209838b053e06440e1811502ad00f6034803d00e3414413d403d80d2026c30280950222414454d882f01a625ec2f4860709a63a1c38e872d0b1a1b5c185803d0a1e08b443281ad022a01c2088d0510815026e6788400812b145c302856080d31814032c5170ac900ce15682ef00c900860468013818a008401990e102ee004c1e2403380420314019811f1d8e46bc76480952152026c88f403380d22d0c01980698042031434f8126804303140108067078900ce17182d2804300840628ec7023e06148548ecd235d00860628127066e05941858487004245d43dc82a28043049c0628165066e438404f84a90262044418e806900660e440104131824e03140b284a9090e0ce41348337026207cc0d5810b0a02100c11883e30e3e06741f24231a3a629e20b5d1db141104460b581110309049e1f584c1024d067617180d70591008e01182750d161ab2019c865217a08c4019409f82364792009c09f030e0bdc00982fe813302640ce42478f0a091c30540c584ba0c9c12e80c5045f0dec1778332832b) (ReplayFast.packedGroup 6 0x244203ec58f0be23a1437a807d219502762c785f10e063d4439982bd219501f615e83b8808f000416f82eb11e1009e00089d313720b9446b40098002002453480010012096c53388f1008e297c04a802714c2042c03e813914c501f6000807c804f0004004804704b6299c013800114be23c404a858920f20a640f28253084a295c2ab82090181009e000800914860254478827304b6299c4c480270aae298a03ec4b10315009e000858f0bda009a023c0010012290c04a88f104e6096c53384b30f6629a42f285f90abe298c04e858f1312009e06b802b0616009c41440098002096c04a80a905ca24dc004892f09661ecc49c85e50bf20c442af8933013a163c06b88c6801302a4172893901520b9406189330bea0254188858f18d21cd4310800901ae01cc4638299124d002605482e5018624cc04a8c690e6a188439986f90e621a74376858f062217d43b38001126200242838519039605e41dc85a9032e14b419e80471d5e487c20380df057606e4484885300fa4932061c00104b602a417289370bf23b0c05fc4b104d502a6000825b012a244455c80a915662aec0858ab50bf21ecc55880bf1d8502be6f78219189d02a6000891104b62ae404a80af156202a44c7858920f20a640f28aa9084a155c1048253018310341cc40bf89620452054c00104b62ae455d85f10aae2ad42c78abb122209bc00091cd0e161c2433f8e850c2a0c2c1a480a8815f000412d8ab909663b0c2e99091111e132418a8aaa813b0794082409b896602d204ac00114ca025455b808d13ea0b8449a4095812a0b7c4fa4095811a24d455b800105ca2992044c1e506810206495808113da00041708a5a81030004495808d155a0b9452d4075935a09b44b2406580ea0004032407585de00041634069800226e2032ca67126e0b844fb405d800226da02bc0011205015646e82df11ed012612b820f18d901162c08053207d010692884ea804f19fc1a44019950612e454584bb097e29d41a58886802314f486440038b7e000a005c8ed120d0026498893511e224444998939062234f2000c00100120104005834d20d5002e00080090082002c9378011008a0a5400c8049004e42ca024c00900023b64005926f0ac643a41ae4019808200240008011001649bc0228239024a12bc29284528017004400080410016011428680008017002c30080410002002414a85e3018202dc00c8011046e1564145842b1d3e030c2ab80190fc23fa407787f68017000406080bf001201041a680b70f7e002c48540458eee1f84178884480830234004c0010a1a0004008879d0eee0bbc42285fd0f66097c41a84c1101900060008009073e4032004c0010012004476c812500a100d65c3839521920f72004ced50003002493780350002015425d802880030044004926f006a010400084af011200a425e81fa808304ac0fe403580024844000800924de0202004d073002200240008011008a012401a84c10081012600885dd1d160122022c04504be01d42b24009825603ac0fe825f0982002202ad151244500a6014925c808b22b412f8055234d01061128b60806b04d45a7400982222532000c01100120004839812a8053453c1769184802f12bc13e811906cd000683980010012004400b81730052059419c833704f2121c1858034805307ac07e82cb045d005e0048001002204fc00b816506720cdc243830b006a05ca00bc00901d20002004c0090082000493780170136497a00bc00124de01040578009002e047c1b491be802f488c25d925c80130104057800124de0a8402280090952017409d85550286177c1a7836d00ca47bc1018545002d002602280af0aaa0104000926f054204ec0208001015e49bc09781ff04e20a1c02285090542161c0048057069e072c034809d080610842d5870b0cfe132411e9223044612bc0148094813b0c641a8405786d20272022c041000249bc2b182a102760a8490784af01390106057800100820ce413c91ab00ae14040228581071a13aa022c4df0f9a038c06440418002011402040af8002038421180d30c0200040708045235602bc2b240e1802249bc0fe40d3808a1582048c4c9113101169378000808305dc1244001808a00040048001008203cc02080010972130426180f5000201540488afa808300040228b21098204cc58640018022049c020800101a6160411240d392da0bbc51440018082034c0708581002200042608135929a0bbc50540d38082126c093813520ca1c94310815701a60ffa0abc041024e038409f83f502ad04d64bc82ef1469038609a858101c20044020815d025704ac17882ef13bd057609a8075078e0bbc20a41358082049c09a815789820a141778a0c826b049c020849b16aa181c392862101a60ffc261813514020bbc4a1413581220b32020c011008a049c020858116b904c61ca8e6e824f0114093813105de04d4417805502d602444ff4135824e04c417782f1097201540b589ff0122453a098c045026220bc0068133808a469c0488b3a8263011400684b9008a469459d8a210122461a097c1571305049e022812f024e20ba097c5a3008a004425c84c10986259c24d812722a207ec0958039153617a430387250c42034c48c412781320ddc04882d48223282c1758ac8808b011412f8147013103ae51290f315c9))) (q (q (ReplayFast.packedGroup 6 0x9fa022c04512ee46a40604045808a02fc0338977018204a48f182b28183018c006406780ce023449040bf90c212fc4b240ad8002292203fc00100fd01760008d3a809303ec024401380260172054c0010419028600091bc813b121c0be405b80b60ed2031c06512ee018c4908067800239f2031c06300cb3b44259926f0a0a13fc1b78e95040e006c0d4814880c70234022897680c312cc0b24015802a01848da80e480c3003403080e5002a49bc90084b300c6424c259926f030e3d9c1b7406380c242a410340619da2005600a808d00ca235a001c003013228ac000802100c22892001d081000501869088003814202a4001850b0abd000e47089f100c202b4031857b014202a40018061015a018c2bd80a902120ebc4c080a1145209bc51380671456027410f8ed1142a0df46f990231889027603082110159018605080a9144e07ac77383810e1e02fc1db8ea3013a149403040bf815207ac773838113020284514826f144e019c5158001138607d46f9837d22a502b605080a9017e02b42af8001059d02fe00080a1076e02a410580bf204604242af40bf814202a4513855f0af6149c1d780010732270c0fa8dd5074230ca056c981014228a413780a9144e374c04ec1f5013902a60338a2b0bf2023a050c0011386019c515898111c215645138ed1142a27c41be83570ab62892033c8750c0a00040428a25001a00e4033409f80020faa042c0010042021204ec0011385026604b800111f6246c470409780023f4452682eb138501f6000807d01322a9203ec90d012e2a6404689d101063b4c03e40978002025a04cc90d05d228fa04bca3f05ca2432047cec3010712c4006407d85c228fa036c2e11441005600a893680bf0b9400c40538bba178c02b4047823a487c029901a808b000416e400b823a011c02180450106002c6ff806d18be052c04b83971aa6213c02f8d8921ca3dc49598e1e80db011c041806d227a2144092835280db01b40238043008a020c0058dff054e36cc04c807d0c0a0b0c0ac902721c901fe302807e80fb020c022800b008e0a9c0218dff1b66026466580cd0c521a5c03e839705e901f600580471996409c872807d011e41dc11a8f5b1fdd026679e80a11bc208d405681ae812f011c021814b227a0e5c47740838086027404b8043008e02740418099008a04741d98201013e312410f8dd91e7a056465d902702f6360204fc211057a086451c8c3b218e313417d8c29204e056204ec099008e010c0a58397023a04941684099808e44f475080470086020c19780979b42086461840839bfe086462f407d808e0b0c05190e4808b011c8248eaf20e2440407c807d21f6090405d8287008a05ba03ec04700fa38bc0218df7057a0a5c89e8ec521220b4203ec04700fa085489e9071008e440407c8297008623bc1cb81a1212205ba03ed071008e440417c82a7008637fc196825900fa18140418047008637fc1cb8d3903360c5c351869505e5020e0d090771fdd01f68388047008601f44918a530766052c1cb407d9d8a0a5c84883da808f01f41919071052e4244041814b034e011c87f408380fa0c8c757920d1e4e056203ed20d00ae01f4025d0771d3e006c0258c0502a90206472891f05be23fa03eced702b1010e03e804280ff0314162407d8272082a024c2af21e100360068048802700040098418801b02340b5807d001a0b8c000830c80fb0de4594407b80020f62039c2df11b5012603f809900020b941864047828244e200cc0010031009e00082c480470a5c18140158002096a007c8e9001e30bc9058982801f25cc61789b2800f00040118007002a2bfc3ff802709862c840bb80d4800f00540009055000e009c3ff92a1161a05dc00740398072027c08f91af030a025c854911e804741cc0034015804e02340008095002a26e401185f90272121c4fc85f11da23b843d9808113d627c421884d3221a011c38687090db23a1423082bf0c2d011e11485a913d21634287857d0791008e013808d000200544dc85dd012a27cc46b855f1da2020401189f1096627e42c792050b1e07d42fa870d0e121be474285332196184c22b830b099a0b3c19a8503020e386a011c027002a3b440408095011a27cc4fc858f22da1cd4310807306f227a200ac0151da2020200ac015027212cc2588023098202a2011c00114be0b844974015812a00541708023008e12cc4974047802a0b8405f4023812a00541708ec30ba201240118939126645b42c787350c4201cc493928f04d5008e04a804900462c940238b0b236a0952023c4ed008d008e0248027012a00540118b09236a0932011c32b0a0e008c03e86eb0c3610c458791b500f501f628c8355098241ec58740238a0e17dc170828f09a645b42c7807d0106027475d87330dd61c24218840d08221be428c90990b520ee40ea81d703ee008a024c095002a11540248ec30ba20b842af928f125e04dc1c1926c8093025400a82e11252025400a82e1097624b200ac5dd00021eb43d88a6314d2163c0248735002a188453088f1239a420c4c440498c2645b4266909314bd00562c785070be61cc439987350dda1be431090990a5a14bc2d482a9039a075c1bf80490e2a005433640a9800229641708928808f034421880010982297c58f828f0a0e0272013c009004e00040238a4305c2) (ReplayFast.packedGroup 6 0x2e00d800b029a00bc2f180251d49006e005802f007e009414382b70062038400d80010092056c25584b30292001c1c480c718e20e3c0f4404d81b6264a024c00b005e090c15b400b804a0a1c017800b056e00bc0128287001600fc15985d30f6600fc00d8025050e155c2928ed1004a001c00081490176031c6388f27072a07a2005c025007e001c2ab802f01c2006c00b8001029604840a6811d0016037402485250a420784034809d107a0a445c3403f805e023400b82e9005e012c1728acf007e0474048403f805e41c401f8175030900fe01782b7004a0ec400b82e505d222640179071204e0004051803f0c3e3282025c315002e0ba4037805e805f01342e9812d004a005c17280d7000202142fd802f0095013600480d7002e01fc00182e50982275c00b82e901ae0b9477089e4805b005c17280d713ce01fc0018025000e278c17489e513c246b476889d88037005c06b80f7020200b415a80ff025a009417283050036012c042401b81fe0404182801701ae03dc01682b5027a006c172807f0006138402680d91d2a053c6da800922be279a03fc7b3010900b607b80ff0206040400d802d025a40cc18282b303de01fc29085da80ff005c06b802505ca0064025c5e50c1217e402589e313c2279c4e781f500b70d8c1498313050100fe0128287002e0ba400080a304e202ba00ed125003900e60c780f1019e05fc01f8646804b00940468039004a016c09282ab002e0ba402fc2e515d61fa42618ac1021e07e48cd405b8072005c17482e5013e2b3a01cc0650072182401280010ba617ec159800b00be03842ac801705ca0824158805b1e4e052c05e920d03620e543e480ab08ae2b0c24a8ad280b7009401c85d3056200042ac82090c1217ec02f80e1002e01fc044839500d2024c02d408980020a6a03fc001064648348928079004501a606082bd0651017e00b82e5004a038455584c7209a2aa201cc02501c20322012c01701ae160417482e50012277c4f289d30bba156476889e113b20df41ab87c312f900660048056802f009400c82f1002e000401c8a42804b0094014c0e1017d009600b80d700d1005e0128065002e034402b4017804a00a400c82f100be005c08e9091031206147b381812171005e04680010f5601fc1a081e703c2005c168405f811a00048e88ec505a100a60328025804a00a4070800c805300a406a8096805300a4012c0390032000401082f1004a29442c080268073023406840258002017c06f8025011a023c0508019098600342628217007221a2012c0df00be000402b801901520bc404485e7149a261c207849b04de009206fc05f0002035c014800d01c2155c4e68097138e46b425189be80bf000402f808d0026035c4e5806d01bd017e02f80270042006206fc0df0005038677081252119017e000800d00be2a345438ee1021617e454440df80020fb206bc0a101aa00ac15380650131028606b80a080bf12e402f40d7854e0022036c4b100950026004806d0096034417082e901ae12fc43c40d781a201b4170816501a5035625c800881a30344036800102ca012c00480d5097e221a06ac16500020bbc25f886881a301b402580d0813f12ec004406d810601b404f82e101a3002425c808e813f01b417782e10012000404f406d8012000406984af01a20ba403640d180120344069c0090972000a068c4af240d027e25784bb14e9023e000809f151501b625d89bc8013017c1748009011a00ac036405f800200240158a8305de02344e0402b8106012a004c00101aa292c178805f001229f40158a7b01a61eca015c00101aa292c178805f05d6270404785d305660494015408f89da023a015c4c114e1002600080d514960bc402f80090bf2037a004c0d50002292c17589c105e2017c068800903ca2634015855b150100ae00080d5149609b417589c1010e17b42c780d700560c2c187867f069228f2004c0d50002292c17589c1010e0bc402f8eaf147a0c3c2ad8a810012021c2f680012196163c39a80d70c42263420b829914d9035617280d505c2276c79f80e081ab0ba41728ae101aa037a070c2e905ca2b8406fc7b3011d035617282e113b6021c1748ae10002174c2fd85f91d82034406a8adb0786156c55781f515a22b7c143858f015a45f40088dfa81ab0ba41728ae1155e17e406885070bf6174c0e580d305ca0b8456889db03061bdc376851d05660d6c0928ac481a7021c2fc80d10216174c00085dd1502292c17589c1212222142658ff114d9020e259808281a3000456e82e514fd033600088f8816f02dc14540c98f66003203ac07515bd030e00082ef05c623e2056d1cf11962642043c96900022a1404382e11445021e4b4808d05ca2b8a03cc08700f1021619b805680db00040368a82807b12cc02540298106012a010c00d0002008405485e7018a3b1c0149047247e02b40e5803c805300043028021010a181425c802881830b5c0ec83a90746381205fc0650019012e83b8ed3066e0b6419c80e7009502562ab808d050e025402284ab017e03041be82e515a903062ab808d0182011205fc045011a02fc0fa80c185ca2bba05fc08d1be6086c1108dd5188a3c9c0a78151017602ac838832080cf019c10a8219183d019e60e82211a65018e83f807b159d0116031896d021a0114031896d023e)) (q (ReplayFast.packedGroup 6 0x6a01ac023006900de0119124800f41dc00340338ab2001a018c02311dd00560118014805b008c48940278aae001a012c02311890046011822711a9003e001800100a900360038023001a00b401080270022009400780988023000c010801105be084a008c00300020044427402fa402001a006c00708824804006402780060004013402d800e020c011802d00060004477801b1c2a0b0415e8d711dae3942016c0071da2008c0108015003e141404c402b8106001a014c02300420172013c07311e9008e011800d007a001a011c06d000d0086014800680270194003400b91c623f416f891c800f004c2be8007097a002a004c37d0011007e2478008803700040214019881e0022005c003128a000400540178812002200ac003122d001600287c280270014307400b800a41f400a800b002601ea00ac015018a047c00a8021018a12bc91d814504c900560058605004d004e25d8006802312fc003400f8972001a005c08d0025001e0038023001600448da8016801700340088061002d001e00580150022155c00780870002002c1958011002e000c00c89610ee20c442ad8117003e487c76590910062079419185d3003601dc3d98006801f00ac007400b803200ac007800306560ae401b8323005a00bc00d82870066021c1888517002e07e4005403780223b2c00b403386f20042017c005208900b600887210a2e00ac00b8003008e237a015c2df003100968ef85d909623b1c0f89093070a0102008c011004a000c061808d11bd0096001800123ea004200bc0030002009400b88df12320b7c47c4025800200ac012824b000a3eda012c017004a270417788f8804b009400b82e320aa0c92012c0c5002e2872011c0031231005e00b801101c2000c199401b815a01d200cc0030199005e0468001000647d200ac00312c100460018966801f000c46f400b86e202c471440078012067c2128e2c800b014c19c80050bbe17748e240058bbe17742b080150b8e183412785df0bba159401b80050002071a002c5df0bc607ac00285dd0015001600a80051d5617243068010800b001c00480150bbe17742f085e30032005c6038c6107560dc460483bd0aca12d42d180370b6213b40f58c0b17ae003c1ef803b0009005e00c80070012177c2ee85e10bc60e841ce8c010aca0dc401b83bd03d6003c0388bda800f177c2f1823503d6001c11a80090bbe17742f080190036039c8118f67002e2e445cb806b074a03f41f98b98803708d40038019001e177c2ee85e30017002c5b7400f801200542ef85e10c1a003c5cb83a1074e2e4c5c8803306e1003e2ef85dd0bc6003c00485df0bba178c1d083a70756006c0058bd68037038c00a85dd0bc218347558b3f079a300c05284b5003e3f6428040078036177c2ee85650ac200542e38001226a001a008c0110add006e045801b0046177c2f083710bba029c02c81890491008e00085df0bc20dc4053805903120314028401b81160054306801b004a00cc0168022804b00542e4860d004a008c7558574805b006c045860d004a00641ea402580120e6c1ce82350bbe17742f0806b01fa009411d8bdd07e62dba012cbf307e62dca011cbd704762fc200dcbd504762fba00cc5df0bba4aaa00ac053002a00045d9400f8026003c5ed40178c1a013a00ac5e1001a12a405c400b8026003a004c0030029001e28783088007001c00180010389001e06b80d30006000400c87b30a86082a001c0070012000a003c08d0007002c003800300020c8c00b82e905ca3b148e880230922155c04880628017001c001800106463abc2f18eff004a157a003c01705d20b9406b89e5000e002c06b8025002e0b944f180030002278490689e72042042c4ef8f270211002e06b801705ca0ba44f28083002e0b9406b800b13c200944f180030002449490689e700f21684085882313bd002e06b801705ca0ba44f280078bf21ecc77081468007000c19b801705ca0ba4003889900ae012c0c94007804a0cdc005801705ca035c00384b101c205540ac89e313ce048c74f801b0aae27841a181f50b1e02cc701401b896202d2003c025000e026c0064007804a001c19b800b002e0b9406b85570036275c01686090bf60e5c24589d88037155c0128007066e002c00b82e5000200c400d8f6700ca03b40178ae915ea2b3424a839709562b5404a84d3214e1f22017c025066e155c018801b1ece03b400b82e500722bc40fa802e8073009419b85570062006c003800b002e0b9401f803880630a1c05b8f8300620d1483c403f8242155c7b3815100ca3a7c1cb80e7068603b4026826f007e07d42c78dfa807f2b2c24a8ae68073000c19b800b002e0b940a981551ece0194255827720e2005c2f88025000e0cdc00582e501ae07d401f831300b60d6467d8039197100fe03e91ad152d00be19b800b004a005c1728287132e09bc69982bf1bdd000e0058017176a0cdc01782e501ae000c0ac8153096212cc08e89dc80070094003800b002e2ed419b802f05ca035c7b3800302aa12ac25884b3007e3c9c90f89dc8007047c08e811b02a2275c74a839724021254001403f83621f2492989e713b2134c001402f804a015c1d6921e8037002c00b806705820afc00d400b805e02340179057001500c6018834703ba044a018c1e321a5006e62082211bdd) (ReplayFast.packedGroup 3 0x56002c00c80070002001401480210026003c013800900062e1c01c801f09a6006c00e8e4f1c1e0af40188f632279002e00c800d000a001c01480210002000c0078023004e002401780150072160400f84d3002e07ac005801d004a160c01a8deb1c9e0754008402580060092002c005003248442af4027800600ea012c02d0006236416f88f28017000c00540238002009446082df1185007601b801d0261005600180148033009c01980ca802b011400c8038801f003c00a400b8046002a01dc02301010076011801c8073008c04c401b8046))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26842 : (runProg 6 (evenMask 217) (s26842,get4 s26842 0) p26842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1.H3 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h46 h64 h76 h80 h84 h87 h94 h100 h109 h116 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u30 := (R u62 (R u46 Z3193 46) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26842 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4524 u109 109),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z943,Z5370,Z943,Z943⟩,⟨Z2024,Z6610,Z2024,Z2024⟩,⟨(R u121 Z3059 121),Z7602,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4955,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1224,(R Z5485 u109 109),Z1224,Z1224⟩,⟨Z2239,Z6892,Z2239,Z2239⟩,Z3531⟩,⟨⟨(R u65 Z427 65),(R Z5099 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1487,(R (R Z5662 u100 100) u127 127),Z1487,Z1487⟩,⟨(R (R (R Z2504 u80 80) u110 110) u128 128),Z7120,(R (R (R Z2504 u80 80) u110 110) u128 128),(R (R (R Z2504 u80 80) u110 110) u128 128)⟩,Z3822⟩,⟨⟨Z683,Z5201,Z683,Z683⟩,⟨Z1787,Z6018,Z1787,Z1787⟩,⟨(R u126 Z2809 126),Z7328,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4614,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z987 28),(R Z5395 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2071,Z6755,Z2071,Z2071⟩,⟨Z3335,Z7668,Z3335,Z3335⟩⟩,⟨⟨Z294,(R Z4995 u100 100),Z294,Z294⟩,⟨(R u121 Z1277 121),Z5552,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2269,Z6923,Z2269,Z2269⟩,Z3606⟩,⟨⟨(R u76 Z480 76),(R Z5124 u84 84),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R Z1600 u87 87),(R Z5691 u100 100),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R u116 Z2590 116),(R Z7191 u80 80),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3860⟩,⟨⟨(R u71 Z742 71),Z5268,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,Z6114,Z1825,Z1825⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z7419 u80 80),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,Z4302⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4672 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,Z5429,Z1103,Z1103⟩,⟨Z2136,Z6809,Z2136,Z2136⟩,⟨Z3388,Z7717,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z326 71),(R Z5057 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u28 Z1349 28),Z5606,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u62 (R u46 Z2360 46) 62),Z6984,(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,Z3665⟩,⟨⟨(R u76 Z526 76),(R Z5142 u84 84),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u1 Z1672 1),Z5759,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2647 116),Z7239,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4064⟩,⟨⟨(R u65 Z843 65),(R Z5319 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1928,Z6238,Z1928,Z1928⟩,⟨(R u57 Z2946 57),(R Z7467 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4346⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4918 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5448 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2212,Z6856,Z2212,Z2212⟩,⟨Z3471,Z7811,Z3471,Z3471⟩⟩,⟨⟨(R u71 Z361 71),(R Z5081 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1396 28),(R Z5630 u109 109),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2448 u109 109) u127 127),Z7030,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3732⟩,⟨⟨Z605,(R (R Z5166 u84 84) u109 109),Z605,Z605⟩,⟨Z1735,Z5841,Z1735,Z1735⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7269,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,(R Z4138 u84 84)⟩,⟨⟨Z899,Z5347,Z899,Z899⟩,⟨(R u7 Z1990 7),Z6398,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7535,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4448⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4564,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z967 u84 84),Z5375,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2041,Z6638,Z2041,Z2041⟩,⟨(R u116 Z3105 116),Z7608,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4965 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5489,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2243,Z6896,Z2243,Z2243⟩,Z3548⟩,⟨⟨Z436,(R (R Z5103 u84 84) u100 100),Z436,Z436⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5666 u100 100),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),Z7127,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3826⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5210 u100 100),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨Z1791,(R Z6042 u80 80),Z1791,Z1791⟩,⟨(R u126 Z2816 126),Z7366,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4214⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4624 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1047 u53 53),Z5400,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z2079 u100 100),Z6775,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3355,Z7697,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5001 u100 100) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1290 28),(R Z5587 u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u76 Z2275 76),(R Z6935 u80 80),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3613⟩,⟨⟨Z485,(R (R Z5128 u84 84) u100 100),Z485,Z485⟩,⟨(R (R Z1605 u87 87) u127 127),(R Z5709 u109 109),(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,⟨Z2613,(R Z7197 u80 80),Z2613,Z2613⟩,Z3868⟩,⟨⟨(R u71 Z749 71),Z5275,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1833,Z6150,Z1833,Z1833⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7440 u80 80),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4318⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4730 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,Z5434,Z1114,Z1114⟩,⟨Z2171,Z6814,Z2171,Z2171⟩,⟨Z3415,Z7769,Z3415,Z3415⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5063 u84 84),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1379,Z5611,Z1379,Z1379⟩,⟨(R u62 (R u46 Z2367 46) 62),Z6991,(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,Z3690⟩,⟨⟨Z545,(R (R Z5149 u84 84) u109 109),Z545,Z545⟩,⟨(R u65 Z1695 65),Z5768,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2652,Z7244,Z2652,Z2652⟩,Z4082⟩,⟨⟨(R u65 Z856 65),Z5324,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1957,(R Z6318 u80 80),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z7473 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4937,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1182,(R (R Z5453 u100 100) u127 127),Z1182,Z1182⟩,⟨Z2220,Z6866,Z2220,Z2220⟩,⟨Z3495,Z7823,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z367 71),(R Z5086 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1403 28),Z5635,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R Z2452 u127 127),Z7046,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3763⟩,⟨⟨Z625,(R (R (R Z5171 u84 84) u109 109) u127 127),Z625,Z625⟩,⟨Z1755,Z5962,Z1755,Z1755⟩,⟨(R u117 Z2758 117),Z7275,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R Z911 u84 84),(R Z5352 u100 100),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u7 Z1996 7),Z6430,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3021 57),Z7547,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4464⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4578,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u28 Z972 28),(R Z5381 u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2050,Z6674,Z2050,Z2050⟩,⟨Z3231,Z7615,Z3231,Z3231⟩⟩,⟨⟨Z269,Z4980,Z269,Z269⟩,⟨(R u57 Z1242 57),(R Z5507 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R Z6902 u80 80),Z2248,Z2248⟩,Z3568⟩,⟨⟨(R u76 Z467 76),(R (R Z5115 u84 84) u100 100),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1560,(R (R Z5672 u100 100) u109 109),Z1560,Z1560⟩,⟨(R u121 Z2547 121),Z7153,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3830⟩,⟨⟨(R u7 Z713 7),(R Z5239 u109 109),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1814 u100 100),Z6070,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2832,Z7379,Z2832,Z2832⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4648 u109 109) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 Z1067 117),(R Z5407 u127 127),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u57 Z2086 57),(R Z6789 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3373,Z7704,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z315 7),Z5015,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5591 u100 100),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u76 Z2284 76),(R Z6941 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3644⟩,⟨⟨(R Z515 u12 12),(R (R Z5132 u84 84) u100 100),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1614,Z5715,Z1614,Z1614⟩,⟨(R Z2637 u52 52),Z7210,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3882⟩,⟨⟨(R Z780 u12 12),Z5296,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1893,Z6182,Z1893,Z1893⟩,⟨(R u116 Z2911 116),(R Z7456 u80 80),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R Z4323 u100 100)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4908 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1127 u94 94),Z5440,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2187 u110 110),Z6831,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3427,Z7787,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5072 u84 84) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1386,(R Z5617 u109 109),Z1386,Z1386⟩,⟨Z2404,Z7012,Z2404,Z2404⟩,Z3708⟩,⟨⟨(R u76 Z587 76),(R Z5155 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1703 65),(R Z5794 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z7260,Z2659,Z2659⟩,Z4094⟩,⟨⟨Z877,Z5333,Z877,Z877⟩,⟨(R Z1974 u110 110),Z6350,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u121 Z2956 121),(R Z7485 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4942,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1197,(R Z5465 u109 109),Z1197,Z1197⟩,⟨Z2226,Z6882,Z2226,Z2226⟩,⟨Z3503,Z7829,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5090 u84 84) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u28 Z1412 28),(R Z5646 u127 127),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u46 Z2458 46),(R Z7073 u80 80),(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3780⟩,⟨⟨(R Z649 u109 109),(R (R Z5177 u84 84) u127 127),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R Z1759 u100 100),Z5978,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R u117 Z2767 117) u125 125),Z7283,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R (R Z4160 u84 84) u109 109)⟩,⟨⟨Z915,(R Z5356 u100 100),Z915,Z915⟩,⟨(R u71 Z2012 71),Z6466,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3031 57),Z7580,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4478 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4592 u109 109),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u28 Z978 28),(R Z5389 u127 127),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2055,Z6698,Z2055,Z2055⟩,⟨Z3318,Z7627,Z3318,Z3318⟩⟩,⟨⟨Z289,Z4989,Z289,Z289⟩,⟨(R u121 Z1270 121),Z5514,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2256,Z6911,Z2256,Z2256⟩,Z3586⟩,⟨⟨Z476,(R (R Z5119 u84 84) u109 109),Z476,Z476⟩,⟨Z1578,(R (R Z5685 u100 100) u109 109),Z1578,Z1578⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7163,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3840⟩,⟨⟨(R u7 Z720 7),(R Z5248 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1819,Z6086,Z1819,Z1819⟩,⟨Z2850,Z7392,Z2850,Z2850⟩,Z4286⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4662,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1079,Z5418,Z1079,Z1079⟩,⟨(R u121 Z2119 121),Z6801,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3382,Z7712,Z3382,Z3382⟩⟩,⟨⟨(R u71 Z319 71),(R Z5033 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1341,(R Z5596 u100 100),Z1341,Z1341⟩,⟨(R u62 (R u46 Z2351 46) 62),Z6962,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3651⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5137 u84 84) u100 100) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z5732,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2643 116),Z7223,(R u116 Z2643 116),(R u116 Z2643 116)⟩,(R Z3927 u100 100)⟩,⟨⟨(R u1 Z814 1),(R Z5315 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1903 117),Z6206,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2923 116),(R Z7461 u80 80),(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4336⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4912 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1137 7),(R Z5444 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,Z6838,Z2196,Z2196⟩,⟨Z3446,Z7793,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z341 7),(R Z5077 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1390 u92 92),(R Z5625 u109 109),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2423,Z7021,Z2423,Z2423⟩,Z3719⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z5162 u84 84),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨Z1724,(R Z5820 u109 109),Z1724,Z1724⟩,⟨(R u116 Z2697 116),Z7265,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z4118 u127 127)⟩,⟨⟨Z885,Z5343,Z885,Z885⟩,⟨(R u7 Z1981 7),Z6378,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z7497,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4441⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4950,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1206,(R Z5480 u127 127),Z1206,Z1206⟩,⟨Z2234,Z6887,Z2234,Z2234⟩,⟨Z3519,Z7847,Z3519,Z3519⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z5094 u84 84) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z5654 u100 100),Z1447,Z1447⟩,⟨(R u46 Z2469 46),(R Z7081 u80 80),(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3787⟩,⟨⟨Z653,(R (R Z5191 u84 84) u127 127),Z653,Z653⟩,⟨(R Z1764 u100 100),Z6002,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7289,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,(R Z4170 u84 84)⟩,⟨⟨Z938,(R (R Z5362 u100 100) u127 127),Z938,Z938⟩,⟨(R u71 Z2019 71),Z6586,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),Z7585,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4494 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4554,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,Z5371,Z958,Z958⟩,⟨Z2030,Z6614,Z2030,Z2030⟩,⟨(R u121 Z3060 121),Z7604,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4956,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1228,(R Z5486 u109 109),Z1228,Z1228⟩,⟨Z2240,Z6893,Z2240,Z2240⟩,Z3545⟩,⟨⟨(R u65 Z428 65),(R Z5100 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5663 u100 100),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7121,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3823⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5206,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1788,Z6026,Z1788,Z1788⟩,⟨(R u126 Z2812 126),Z7329,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4186 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4618 u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,(R (R Z5396 u109 109) u127 127),Z1023,Z1023⟩,⟨Z2076,Z6756,Z2076,Z2076⟩,⟨Z3351,Z7669,Z3351,Z3351⟩⟩,⟨⟨Z295,(R Z4996 u100 100),Z295,Z295⟩,⟨(R u121 Z1279 121),Z5566,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2271,Z6927,Z2271,Z2271⟩,Z3609⟩,⟨⟨(R u76 Z481 76),(R Z5125 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1601 u87 87) u127 127),(R Z5696 u100 100),(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,⟨(R u116 Z2599 116),(R Z7193 u80 80),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3861⟩,⟨⟨(R u71 Z745 71),(R Z5269 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1827,Z6138,Z1827,Z1827⟩,⟨Z2878,(R Z7435 u80 80),Z2878,Z2878⟩,Z4303⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4674,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R Z5431 u100 100),Z1105,Z1105⟩,⟨Z2151,Z6810,Z2151,Z2151⟩,⟨Z3390,Z7723,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z327 71),(R Z5058 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,Z5608,Z1358,Z1358⟩,⟨(R u62 (R u46 Z2362 46) 62),Z6985,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3668⟩,⟨⟨(R u76 Z529 76),(R Z5145 u84 84),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1689 65),(R Z5761 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2648 116),Z7240,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z4068⟩,⟨⟨(R u65 Z849 65),Z5320,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1931,Z6262,Z1931,Z1931⟩,⟨(R u57 Z2947 57),(R Z7469 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4350⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4919 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5449 u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2216,Z6858,Z2216,Z2216⟩,⟨Z3472,Z7812,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z363 71),(R Z5082 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1398 28),(R (R Z5631 u109 109) u127 127),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R Z2449 u109 109),Z7033,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3754⟩,⟨⟨Z609,(R (R Z5167 u84 84) u109 109),Z609,Z609⟩,⟨Z1743,Z5850,Z1743,Z1743⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z7271,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,(R Z4139 u84 84)⟩,⟨⟨Z907,Z5349,Z907,Z907⟩,⟨(R u7 Z1992 7),Z6414,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7539,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4566,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z968 u84 84) u87 87),Z5376,(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2042,Z6650,Z2042,Z2042⟩,⟨(R (R Z3120 u92 92) u128 128),Z7609,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨Z247,Z4966,Z247,Z247⟩,⟨(R (R Z1233 u84 84) u87 87),Z5492,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2244,Z6897,Z2244,Z2244⟩,Z3550⟩,⟨⟨Z440,(R Z5106 u84 84),Z440,Z440⟩,⟨Z1553,(R Z5667 u100 100),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7145,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3827⟩,⟨⟨Z705,Z5212,Z705,Z705⟩,⟨Z1805,Z6046,Z1805,Z1805⟩,⟨(R u126 Z2818 126),Z7373,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4254⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4642 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1049 u53 53),Z5401,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z2081 u100 100),(R Z6785 u80 80),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3357,Z7698,Z3357,Z3357⟩⟩,⟨⟨(R u7 Z308 7),Z5010,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z1302 28),(R Z5588 u100 100),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u76 Z2278 76),(R Z6937 u80 80),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3632⟩,⟨⟨Z491,(R (R Z5129 u84 84) u100 100),Z491,Z491⟩,⟨Z1606,Z5710,Z1606,Z1606⟩,⟨Z2632,(R Z7198 u80 80),Z2632,Z2632⟩,Z3875⟩,⟨⟨(R u71 Z751 71),(R Z5285 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1836,Z6154,Z1836,Z1836⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7443 u80 80),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4320⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4904 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1115,(R Z5435 u109 109),Z1115,Z1115⟩,⟨(R Z2183 u110 110),Z6815,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3422,Z7772,Z3422,Z3422⟩⟩,⟨⟨Z334,(R (R Z5065 u84 84) u109 109),Z334,Z334⟩,⟨Z1381,Z5612,Z1381,Z1381⟩,⟨(R u62 (R u46 Z2368 46) 62),Z7005,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3691⟩,⟨⟨(R u76 Z574 76),(R Z5150 u84 84),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u65 Z1698 65),Z5771,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z7247,Z2655,Z2655⟩,Z4084⟩,⟨⟨Z864,Z5325,Z864,Z864⟩,⟨Z1963,(R Z6330 u80 80),Z1963,Z1963⟩,⟨(R u121 Z2952 121),(R Z7479 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4939,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1191,Z5454,Z1191,Z1191⟩,⟨Z2222,Z6868,Z2222,Z2222⟩,⟨Z3498,Z7824,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z5087 u84 84) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1405 28),Z5636,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2453 u109 109) u127 127),Z7048,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3775⟩,⟨⟨Z631,(R Z5172 u84 84),Z631,Z631⟩,⟨Z1756,Z5966,Z1756,Z1756⟩,⟨(R u117 Z2761 117),Z7277,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R Z912 u84 84),(R Z5353 u100 100),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u7 Z1997 7),Z6438,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3022 57),Z7548,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4582,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,(R Z5382 u109 109),Z973,Z973⟩,⟨Z2052,Z6678,Z2052,Z2052⟩,⟨(R (R Z3232 u61 61) u64 64),Z7617,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z270,Z4981,Z270,Z270⟩,⟨(R u57 Z1248 57),(R Z5508 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2250,Z6906,Z2250,Z2250⟩,Z3575⟩,⟨⟨(R u76 Z469 76),(R Z5116 u84 84),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1566,(R Z5673 u100 100),Z1566,Z1566⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7154,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3833⟩,⟨⟨(R u7 Z714 7),Z5240,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1815 u100 100),Z6074,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2834,Z7380,Z2834,Z2834⟩,Z4274⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4650,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u87 87),Z5415,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u57 Z2099 57),Z6793,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3375,Z7705,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z316 7),Z5019,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5592 u100 100),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u76 Z2287 76),(R Z6942 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3645⟩,⟨⟨(R Z517 u12 12),(R (R Z5133 u84 84) u100 100),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u28 Z1623 28),(R Z5725 u109 109),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R Z2638 u52 52),Z7216,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3883⟩,⟨⟨(R Z783 u12 12),Z5301,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1894 u53 53),Z6190,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2914,(R Z7457 u80 80),Z2914,Z2914⟩,Z4328⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4909 u84 84) u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1128 u94 94),Z5441,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2188 u110 110),Z6832,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3428,Z7788,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z338 7),(R Z5073 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1387,Z5618,Z1387,Z1387⟩,⟨Z2407,Z7015,Z2407,Z2407⟩,Z3712⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),(R (R Z5156 u84 84) u127 127),(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R u65 Z1704 65),Z5800,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2665,Z7261,Z2665,Z2665⟩,Z4096⟩,⟨⟨Z879,(R Z5340 u100 100),Z879,Z879⟩,⟨(R Z1975 u110 110),Z6354,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2957 121),Z7490,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4430⟩⟩,⟨⟨⟨Z164,(R Z4944 u109 109),Z164,Z164⟩,⟨Z1200,Z5466,Z1200,Z1200⟩,⟨Z2230,Z6884,Z2230,Z2230⟩,⟨Z3505,Z7831,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z392 1),(R Z5091 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5650,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨Z2459,(R Z7074 u80 80),Z2459,Z2459⟩,Z3782⟩,⟨⟨(R Z650 u109 109),(R Z5181 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R Z1761 u100 100),Z5982,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7284,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R Z4162 u84 84)⟩,⟨⟨(R Z916 u84 84),(R Z5358 u100 100),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u71 Z2013 71),Z6478,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3032 57),Z7581,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4486 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4594,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z981 28),(R Z5390 u109 109),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2058,Z6713,Z2058,Z2058⟩,⟨Z3319,Z7629,Z3319,Z3319⟩⟩,⟨⟨Z290,(R Z4990 u127 127),Z290,Z290⟩,⟨(R u121 Z1271 121),Z5519,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2259,Z6912,Z2259,Z2259⟩,Z3589⟩,⟨⟨(R u76 Z477 76),(R Z5120 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1580,(R (R (R Z5686 u100 100) u109 109) u127 127),Z1580,Z1580⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7166,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3854⟩,⟨⟨(R u7 Z722 7),(R Z5249 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1820,Z6090,Z1820,Z1820⟩,⟨(R Z2851 u53 53),(R Z7406 u80 80),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4290⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4666,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1082,(R Z5419 u100 100),Z1082,Z1082⟩,⟨(R u121 Z2123 121),Z6802,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3384,Z7713,Z3384,Z3384⟩⟩,⟨⟨(R u71 Z320 71),(R Z5034 u109 109),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 Z1343 28),(R (R Z5597 u100 100) u127 127),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),Z6967,(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,Z3656⟩,⟨⟨(R u76 Z522 76),(R Z5138 u84 84),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1659,Z5736,Z1659,Z1659⟩,⟨(R u116 Z2644 116),Z7224,(R u116 Z2644 116),(R u116 Z2644 116)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u1 Z817 1),Z5316,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1919 u109 109),Z6214,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R Z2928 u128 128),(R Z7463 u80 80),(R Z2928 u128 128),(R Z2928 u128 128)⟩,(R Z4340 u109 109)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4913 u84 84) u109 109),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1139 7),(R Z5445 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z6848,Z2198,Z2198⟩,⟨Z3449,Z7798,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z342 7),(R Z5078 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1391 u92 92),(R Z5626 u109 109),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2425,Z7022,Z2425,Z2425⟩,Z3721⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),(R Z5163 u84 84),(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨Z1726,(R Z5821 u109 109),Z1726,Z1726⟩,⟨(R u116 Z2703 116),Z7266,(R u116 Z2703 116),(R u116 Z2703 116)⟩,(R Z4120 u127 127)⟩,⟨⟨Z887,(R Z5344 u109 109),Z887,Z887⟩,⟨(R u7 Z1984 7),Z6382,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7498,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4442⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4952,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1207,(R Z5481 u109 109),Z1207,Z1207⟩,⟨Z2235,Z6888,Z2235,Z2235⟩,⟨Z3521,Z7850,Z3521,Z3521⟩⟩,⟨⟨(R u65 Z421 65),(R Z5095 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,(R (R Z5655 u100 100) u109 109),Z1461,Z1461⟩,⟨Z2472,Z7098,Z2472,Z2472⟩,Z3789⟩,⟨⟨Z654,(R (R Z5192 u84 84) u127 127),Z654,Z654⟩,⟨Z1765,Z6006,Z1765,Z1765⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z7298 u80 80),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R Z4172 u84 84)⟩,⟨⟨Z940,Z5363,Z940,Z940⟩,⟨(R u71 Z2021 71),Z6598,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z3047 121),Z7587,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4501 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4560 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z964 u84 84) u87 87),Z5373,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2035,Z6626,Z2035,Z2035⟩,⟨Z3071,Z7605,Z3071,Z3071⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4958 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1229 u84 84) u87 87),(R (R Z5487 u109 109) u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2241,Z6894,Z2241,Z2241⟩,Z3546⟩,⟨⟨(R u65 Z430 65),(R (R Z5101 u84 84) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5664 u100 100) u109 109),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2506 u80 80) u110 110) u128 128),Z7123,(R (R (R Z2506 u80 80) u110 110) u128 128),(R (R (R Z2506 u80 80) u110 110) u128 128)⟩,Z3824⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R Z5207 u127 127),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1789,Z6030,Z1789,Z1789⟩,⟨(R u126 Z2813 126),Z7336,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4619 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,Z5397,Z1044,Z1044⟩,⟨(R Z2077 u100 100),Z6761,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3352,Z7672,Z3352,Z3352⟩⟩,⟨⟨Z296,(R Z4997 u100 100),Z296,Z296⟩,⟨(R u121 Z1280 121),Z5570,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2272 76),Z6929,(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3610⟩,⟨⟨(R u76 Z482 76),(R (R Z5126 u84 84) u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1603 u87 87) u127 127),(R (R Z5701 u100 100) u127 127),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨(R u116 Z2602 116),(R Z7194 u80 80),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3862⟩,⟨⟨(R u71 Z746 71),Z5270,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1829,Z6142,Z1829,Z1829⟩,⟨Z2888,(R Z7436 u80 80),Z2888,Z2888⟩,Z4306⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4688,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1106,Z5432,Z1106,Z1106⟩,⟨(R u46 Z2154 46),Z6811,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3412,Z7726,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z329 71),(R Z5060 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1367,(R Z5609 u109 109),Z1367,Z1367⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6987,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3670⟩,⟨⟨Z531,(R Z5146 u84 84),Z531,Z531⟩,⟨(R u65 Z1692 65),(R Z5762 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2649 116),Z7241,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z4072⟩,⟨⟨(R u65 Z851 65),Z5321,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1937,(R Z6294 u80 80),Z1937,Z1937⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7470 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4358⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4921,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5451 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2217,Z6860,Z2217,Z2217⟩,⟨Z3473,Z7814,Z3473,Z3473⟩⟩,⟨⟨(R u71 Z364 71),(R Z5083 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1399 28),Z5632,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R Z2450 u109 109) u127 127),Z7042,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3756⟩,⟨⟨Z615,(R (R Z5169 u84 84) u109 109),Z615,Z615⟩,⟨Z1744,Z5954,Z1744,Z1744⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z7273,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,(R Z4140 u84 84)⟩,⟨⟨Z908,Z5350,Z908,Z908⟩,⟨(R u7 Z1993 7),Z6418,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z7541,Z3018,Z3018⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4568,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z969 u87 87),Z5379,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2044,Z6654,Z2044,Z2044⟩,⟨(R u126 Z3204 126),Z7613,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z267,(R Z4978 u127 127),Z267,Z267⟩,⟨Z1235,(R Z5493 u127 127),Z1235,Z1235⟩,⟨Z2245,Z6898,Z2245,Z2245⟩,Z3563⟩,⟨⟨Z459,(R Z5108 u84 84),Z459,Z459⟩,⟨Z1554,(R Z5670 u100 100),Z1554,Z1554⟩,⟨(R u121 Z2542 121),Z7149,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3828⟩,⟨⟨(R u7 Z707 7),(R Z5214 u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1808,Z6050,Z1808,Z1808⟩,⟨Z2825,Z7376,Z2825,Z2825⟩,Z4262⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4644 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),(R Z5402 u127 127),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z2082 u100 100),(R Z6786 u80 80),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3359,Z7700,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z309 7),(R Z5013 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5589 u100 100),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2280,(R Z6938 u80 80),Z2280,Z2280⟩,Z3639⟩,⟨⟨Z493,(R (R (R Z5130 u84 84) u100 100) u109 109),Z493,Z493⟩,⟨(R u28 Z1611 28),Z5711,(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R Z2634 u52 52),(R Z7201 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3880⟩,⟨⟨Z773,(R Z5289 u109 109),Z773,Z773⟩,⟨(R Z1839 u52 52),(R Z6174 u80 80),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u116 Z2905 116),(R Z7453 u80 80),(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R Z4321 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4905 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1123 u94 94),Z5436,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2185 u110 110),Z6825,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3424,Z7777,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z335 7),(R Z5066 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1384,Z5614,Z1384,Z1384⟩,⟨Z2401,Z7009,Z2401,Z2401⟩,Z3696⟩,⟨⟨(R u76 Z576 76),(R Z5151 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1700 65),Z5772,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2656,Z7257,Z2656,Z2656⟩,Z4088⟩,⟨⟨Z873,(R Z5326 u127 127),Z873,Z873⟩,⟨(R Z1971 u110 110),(R Z6334 u80 80),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u121 Z2953 121),(R Z7480 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4368 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z4940 u100 100),Z141,Z141⟩,⟨Z1193,(R Z5456 u109 109),Z1193,Z1193⟩,⟨Z2223,Z6875,Z2223,Z2223⟩,⟨Z3500,Z7826,Z3500,Z3500⟩⟩,⟨⟨(R Z386 u80 80),(R Z5088 u84 84),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u28 Z1407 28),Z5641,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2454,Z7052,Z2454,Z2454⟩,Z3776⟩,⟨⟨Z646,(R Z5175 u84 84),Z646,Z646⟩,⟨Z1757,(R Z5970 u80 80),Z1757,Z1757⟩,⟨(R u117 Z2764 117),Z7278,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z4150 u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z5354 u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2007 71),Z6446,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3029 57),Z7558,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4469 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4586 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u28 Z975 28),Z5383,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2053,Z6686,Z2053,Z2053⟩,⟨(R (R Z3233 u61 61) u64 64),Z7623,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z287,(R Z4983 u109 109),Z287,Z287⟩,⟨(R u121 Z1265 121),(R Z5509 u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2253,Z6909,Z2253,Z2253⟩,Z3583⟩,⟨⟨(R u76 Z470 76),(R Z5117 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1569,(R Z5678 u100 100),Z1569,Z1569⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7157,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3835⟩,⟨⟨(R u7 Z716 7),Z5245,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1816 u100 100),Z6078,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R Z2848 u53 53),Z7382,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4278⟩⟩,⟨⟨⟨Z35,Z4652,Z35,Z35⟩,⟨Z1076,(R Z5416 u127 127),Z1076,Z1076⟩,⟨(R u121 Z2112 121),Z6795,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3378,Z7707,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z317 7),(R Z5029 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1339 u94 94),(R Z5593 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R Z2289 u100 100),(R Z6943 u80 80),(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3647⟩,⟨⟨(R Z518 u12 12),(R (R Z5135 u84 84) u100 100),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5729 u109 109),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨(R u116 Z2640 116),Z7218,(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3884⟩,⟨⟨(R Z784 u12 12),Z5310,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R Z1895 u53 53),Z6198,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u116 Z2916 116),(R Z7458 u80 80),(R u116 Z2916 116),(R u116 Z2916 116)⟩,Z4330⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4910 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1132 7),(R Z5442 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2189,Z6834,Z2189,Z2189⟩,⟨Z3430,Z7790,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z339 7),(R Z5075 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1388 u92 92),Z5622,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2408,Z7017,Z2408,Z2408⟩,Z3713⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z5158 u84 84),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨Z1712,(R Z5815 u127 127),Z1712,Z1712⟩,⟨(R u116 Z2693 116),Z7262,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z4114⟩,⟨⟨Z882,Z5341,Z882,Z882⟩,⟨(R Z1976 u110 110),Z6370,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u121 Z2961 121),Z7494,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4434⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4945,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1203,Z5471,Z1203,Z1203⟩,⟨Z2232,Z6885,Z2232,Z2232⟩,⟨Z3506,Z7843,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z398 1),(R Z5092 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5651 u127 127),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2461,(R Z7075 u80 80),Z2461,Z2461⟩,Z3784⟩,⟨⟨(R Z651 u109 109),(R (R Z5182 u84 84) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1762 u100 100),Z5994,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7286,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4166 u84 84)⟩,⟨⟨Z926,(R Z5360 u100 100),Z926,Z926⟩,⟨(R u71 Z2016 71),Z6490,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3033 57),Z7583,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4487 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4595,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R Z5391 u109 109),Z982,Z982⟩,⟨Z2064,Z6751,Z2064,Z2064⟩,⟨Z3326,Z7636,Z3326,Z3326⟩⟩,⟨⟨Z291,(R Z4992 u100 100),Z291,Z291⟩,⟨(R u121 Z1274 121),(R Z5525 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2264 u12 12),Z6913,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3591⟩,⟨⟨(R u76 Z478 76),(R Z5121 u84 84),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1582,(R Z5687 u100 100),Z1582,Z1582⟩,⟨(R (R Z2584 u52 52) u58 58),Z7169,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3858⟩,⟨⟨(R u7 Z723 7),(R Z5251 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,Z6098,Z1822,Z1822⟩,⟨(R u117 Z2852 117),(R Z7408 u80 80),(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4292⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4668,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5423 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2125 121),Z6803,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3385,Z7714,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z322 71),Z5039,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z1346 28),Z5598,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),Z6975,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,Z3661⟩,⟨⟨(R u76 Z523 76),(R (R Z5140 u84 84) u109 109),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u1 Z1663 1),Z5741,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2645 116),Z7226,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4060⟩,⟨⟨(R u1 Z823 1),Z5317,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,Z6230,Z1924,Z1924⟩,⟨(R u57 Z2939 57),(R Z7464 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4342⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4914 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5446 u100 100) u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2207,Z6849,Z2207,Z2207⟩,⟨Z3469,Z7802,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z343 7),(R Z5079 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1392 u92 92),(R Z5627 u109 109),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2426,Z7027,Z2426,Z2426⟩,Z3722⟩,⟨⟨Z599,(R (R Z5164 u84 84) u127 127),Z599,Z599⟩,⟨Z1729,(R Z5826 u109 109),Z1729,Z1729⟩,⟨(R u116 (R Z2713 u100 100) 116),Z7267,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩,(R Z4128 u84 84)⟩,⟨⟨Z895,Z5345,Z895,Z895⟩,⟨(R u7 Z1986 7),Z6386,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7517,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4443⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4953,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1222,(R Z5482 u109 109),Z1222,Z1222⟩,⟨Z2237,Z6889,Z2237,Z2237⟩,Z3524⟩,⟨⟨(R u65 Z422 65),(R Z5096 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5660 u100 100),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2485,Z7111,Z2485,Z2485⟩,Z3818⟩,⟨⟨Z657,Z5195,Z657,Z657⟩,⟨Z1773,Z6010,Z1773,Z1773⟩,⟨(R u126 (R u117 Z2806 117) 126),(R Z7300 u80 80),(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R Z4178 u84 84)⟩,⟨⟨Z941,(R Z5365 u109 109),Z941,Z941⟩,⟨(R u71 Z2022 71),Z6602,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3048 121),Z7598,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4502 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4562,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z966 u84 84) u87 87),(R Z5374 u109 109),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2038,Z6634,Z2038,Z2038⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7607,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4964,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5488,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2242,Z6895,Z2242,Z2242⟩,Z3547⟩,⟨⟨(R u65 Z431 65),(R Z5102 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5665 u100 100),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u57 Z2509 57),Z7124,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3825⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z5209,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨Z1790,Z6038,Z1790,Z1790⟩,⟨(R u126 Z2815 126),Z7346,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4620 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1046 u53 53),Z5398,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z2078 u100 100),Z6763,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3353,Z7681,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z305 7),(R Z5000 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1288,(R Z5586 u127 127),Z1288,Z1288⟩,⟨Z2274,Z6931,Z2274,Z2274⟩,Z3611⟩,⟨⟨Z483,(R (R Z5127 u84 84) u100 100),Z483,Z483⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5705 u100 100),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2611,(R Z7195 u80 80),Z2611,Z2611⟩,Z3866⟩,⟨⟨(R u71 Z748 71),Z5271,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,Z6146,Z1831,Z1831⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7437 u80 80),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4723,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1109,Z5433,Z1109,Z1109⟩,⟨(R Z2160 u58 58),Z6813,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3413,Z7729,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5061 u84 84) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1378,Z5610,Z1378,Z1378⟩,⟨(R u62 (R u46 Z2365 46) 62),Z6988,(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,Z3689⟩,⟨⟨Z535,(R Z5148 u84 84),Z535,Z535⟩,⟨(R u65 Z1694 65),(R Z5766 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,Z7243,Z2651,Z2651⟩,Z4080⟩,⟨⟨(R u65 Z853 65),Z5322,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1951,(R Z6306 u80 80),Z1951,Z1951⟩,⟨(R u121 Z2949 121),(R Z7471 u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4362⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4931,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1149 7),(R Z5452 u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2219,Z6864,Z2219,Z2219⟩,⟨Z3489,Z7818,Z3489,Z3489⟩⟩,⟨⟨(R u71 Z366 71),(R Z5085 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1401 28),Z5633,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2451 u109 109) u127 127),Z7045,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3757⟩,⟨⟨Z621,(R (R Z5170 u84 84) u109 109),Z621,Z621⟩,⟨Z1746,Z5958,Z1746,Z1746⟩,⟨(R u117 Z2757 117),Z7274,(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R (R Z4141 u84 84) u100 100)⟩,⟨⟨Z910,(R Z5351 u127 127),Z910,Z910⟩,⟨(R u7 Z1995 7),Z6426,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),Z7543,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4570,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z971,Z5380,Z971,Z971⟩,⟨Z2047,Z6658,Z2047,Z2047⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),Z7614,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z268,(R Z4979 u100 100),Z268,Z268⟩,⟨(R u57 Z1239 57),Z5497,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2247,Z6900,Z2247,Z2247⟩,Z3564⟩,⟨⟨(R Z461 u12 12),(R (R Z5114 u84 84) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1557,(R (R Z5671 u100 100) u127 127),Z1557,Z1557⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7151,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3829⟩,⟨⟨(R u7 Z710 7),(R Z5235 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1813 u100 100),Z6054,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2830,Z7378,Z2830,Z2830⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4646 u109 109) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u117 Z1058 117),Z5406,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2083,(R Z6788 u80 80),Z2083,Z2083⟩,⟨Z3372,Z7701,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z314 7),Z5014,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1322,(R (R Z5590 u100 100) u109 109),Z1322,Z1322⟩,⟨(R u76 Z2281 76),(R Z6939 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3642⟩,⟨⟨(R Z514 u12 12),(R (R Z5131 u84 84) u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1612 28),Z5714,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R Z2635 u52 52),Z7207,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3881⟩,⟨⟨(R Z779 u12 12),Z5292,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1871,Z6178,Z1871,Z1871⟩,⟨(R u116 Z2910 116),(R Z7454 u80 80),(R u116 Z2910 116),(R u116 Z2910 116)⟩,(R Z4322 u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4906 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1126 u94 94),Z5437,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2186,Z6830,Z2186,Z2186⟩,⟨Z3425,Z7778,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z336 7),(R Z5071 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1385,Z5615,Z1385,Z1385⟩,⟨Z2402,Z7011,Z2402,Z2402⟩,Z3707⟩,⟨⟨(R u76 Z581 76),(R Z5154 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1701 65),Z5777,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z7258,Z2658,Z2658⟩,(R Z4092 u109 109)⟩,⟨⟨Z875,Z5327,Z875,Z875⟩,⟨(R Z1972 u110 110),(R Z6338 u80 80),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u121 Z2955 121),(R Z7482 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4392 u109 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4941,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1195,Z5457,Z1195,Z1195⟩,⟨Z2224,Z6878,Z2224,Z2224⟩,⟨Z3501,Z7827,Z3501,Z3501⟩⟩,⟨⟨Z387,(R Z5089 u84 84),Z387,Z387⟩,⟨(R u28 Z1409 28),Z5644,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u46 Z2456 46),Z7059,(R u46 Z2456 46),(R u46 Z2456 46)⟩,Z3778⟩,⟨⟨(R Z647 u109 109),(R Z5176 u84 84),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1758,Z5974,Z1758,Z1758⟩,⟨(R (R u117 Z2766 117) u125 125),Z7282,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z4154 u84 84)⟩,⟨⟨(R Z914 u84 84),(R (R Z5355 u100 100) u109 109),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u71 Z2010 71),Z6462,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3030 57),Z7579,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4474 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4590 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z976,Z5388,Z976,Z976⟩,⟨Z2054,Z6690,Z2054,Z2054⟩,⟨(R (R Z3234 u61 61) u64 64),Z7624,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z288,Z4986,Z288,Z288⟩,⟨(R u121 Z1268 121),Z5512,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2254,Z6910,Z2254,Z2254⟩,Z3585⟩,⟨⟨Z472,(R Z5118 u84 84),Z472,Z472⟩,⟨Z1574,(R (R Z5680 u100 100) u109 109),Z1574,Z1574⟩,⟨Z2560,Z7158,Z2560,Z2560⟩,Z3837⟩,⟨⟨(R u7 Z719 7),(R Z5246 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1817,Z6082,Z1817,Z1817⟩,⟨(R Z2849 u53 53),Z7388,(R Z2849 u53 53),(R Z2849 u53 53)⟩,(R Z4282 u109 109)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4654,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1077,(R Z5417 u127 127),Z1077,Z1077⟩,⟨(R u121 Z2117 121),Z6799,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3380,Z7708,Z3380,Z3380⟩⟩,⟨⟨(R u71 Z318 71),(R Z5030 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5595 u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2310,(R Z6945 u80 80),Z2310,Z2310⟩,Z3649⟩,⟨⟨Z519,(R (R Z5136 u84 84) u100 100),Z519,Z519⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5730 u109 109),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R u116 Z2642 116),Z7220,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3885⟩,⟨⟨Z811,Z5314,Z811,Z811⟩,⟨(R Z1897 u53 53),Z6202,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 Z2917 116),(R Z7460 u80 80),(R u116 Z2917 116),(R u116 Z2917 116)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4911 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1135 7),(R Z5443 u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,Z6835,Z2194,Z2194⟩,⟨Z3443,Z7791,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5076 u84 84) u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1389 u92 92),Z5623,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2413,Z7018,Z2413,Z2413⟩,Z3716⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z5160 u84 84),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1723,(R Z5817 u109 109),Z1723,Z1723⟩,⟨(R u116 Z2694 116),Z7264,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z4116⟩,⟨⟨Z884,Z5342,Z884,Z884⟩,⟨Z1977,Z6374,Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z7496,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4440 u109 109)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4946,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1205,Z5479,Z1205,Z1205⟩,⟨Z2233,(R Z6886 u80 80),Z2233,Z2233⟩,⟨Z3517,Z7845,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z415 65),(R Z5093 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5652 u127 127),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2463,(R Z7077 u80 80),Z2463,Z2463⟩,Z3786⟩,⟨⟨Z652,(R Z5190 u84 84),Z652,Z652⟩,⟨Z1763,Z5998,Z1763,Z1763⟩,⟨(R (R u117 Z2771 117) u125 125),Z7287,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4168 u84 84)⟩,⟨⟨Z935,(R Z5361 u100 100),Z935,Z935⟩,⟨(R u71 Z2018 71),Z6518,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3034 57),Z7584,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4492 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4596,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z984 28),(R Z5394 u109 109),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2070,Z6753,Z2070,Z2070⟩,⟨Z3328,Z7656,Z3328,Z3328⟩⟩,⟨⟨Z293,(R (R Z4994 u100 100) u109 109),Z293,Z293⟩,⟨(R u121 Z1276 121),(R (R Z5531 u100 100) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2267 u12 12),Z6916,(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3593⟩,⟨⟨(R u76 Z479 76),(R Z5122 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1585,(R Z5688 u100 100),Z1585,Z1585⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7185,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3859⟩,⟨⟨(R u7 Z725 7),(R Z5256 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1823,(R Z6110 u80 80),Z1823,Z1823⟩,⟨(R u117 Z2863 117),(R Z7414 u80 80),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4294⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4670 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5424,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R Z2131 u109 109),Z6807,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨Z3386,Z7715,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z324 71),Z5040,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 Z1347 28),(R Z5600 u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6983,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,Z3663⟩,⟨⟨(R u76 Z525 76),(R Z5141 u84 84),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u1 Z1666 1),Z5754,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2646 116),Z7231,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4062⟩,⟨⟨(R u65 Z840 65),Z5318,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1925,(R Z6234 u80 80),Z1925,Z1925⟩,⟨(R u57 Z2945 57),(R Z7465 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4915 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5447 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2210,Z6852,Z2210,Z2210⟩,⟨Z3470,Z7809,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5080 u84 84) u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1395 28),(R Z5629 u109 109),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2432,Z7028,Z2432,Z2432⟩,Z3729⟩,⟨⟨Z602,(R (R Z5165 u84 84) u109 109),Z602,Z602⟩,⟨Z1734,(R Z5835 u109 109),Z1734,Z1734⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z7268,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,(R Z4130 u84 84)⟩,⟨⟨Z897,Z5346,Z897,Z897⟩,⟨(R u7 Z1987 7),Z6390,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7519,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4446⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4954 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1223,(R Z5483 u109 109),Z1223,Z1223⟩,⟨Z2238,Z6890,Z2238,Z2238⟩,Z3528⟩,⟨⟨(R u65 Z424 65),(R Z5097 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1485,(R Z5661 u100 100),Z1485,Z1485⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z7119,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,Z3821⟩,⟨⟨Z663,Z5198,Z663,Z663⟩,⟨Z1779,Z6014,Z1779,Z1779⟩,⟨(R u126 (R u117 Z2807 117) 126),(R Z7302 u80 80),(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R Z4179 u84 84)⟩,⟨⟨Z942,Z5366,Z942,Z942⟩,⟨(R u71 Z2023 71),Z6606,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3058 121),Z7601,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4508 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26842 ok26842)
