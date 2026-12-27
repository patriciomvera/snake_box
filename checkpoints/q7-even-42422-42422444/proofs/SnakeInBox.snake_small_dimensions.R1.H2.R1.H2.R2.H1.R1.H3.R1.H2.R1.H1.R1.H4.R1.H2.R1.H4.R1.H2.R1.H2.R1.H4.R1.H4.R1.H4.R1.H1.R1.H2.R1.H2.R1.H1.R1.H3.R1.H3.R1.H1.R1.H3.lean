import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
private def s38098 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391797) (lf 90117) (lf 90117)) (node (lf 2214846487) (lf 9371765736944066543656) (lf 2214846487) (lf 2214846487)) (node (lf 1417373) (lf 6494001586253917896712) (lf 1417373) (lf 1417373)) (node (lf 1558297154224209946) (lf 7969930285327948841008) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 106507) (lf 3408231) (lf 106507) (lf 106507)) (node (lf 8412526040113556504708) (lf 7822257255745224917044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 118211393151171) (lf 765688909446594572) (lf 118211393151171) (lf 118211393151171)) (lf 15369789603)) (node (node (lf 10134659219) (lf 6198808653873847435288) (lf 10134659219) (lf 10134659219)) (node (lf 837765199746654370) (lf 1008918473160097864) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114362968211596) (lf 936830093333495828) (lf 114362968211596) (lf 114362968211596)) (lf 16175161575)) (node (node (lf 2214797335) (lf 8634103130781108699160) (lf 2214797335) (lf 2214797335)) (node (lf 12550840499) (lf 9372026973210245202010) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 7231979448788838760480) (lf 117112149942421) (lf 117112149942421)) (lf 140204243140798))) (node (node (node (lf 1335431) (lf 3162439) (lf 1335431) (lf 1335431)) (node (lf 6509830169) (lf 123156577386536) (lf 6509830169) (lf 6509830169)) (node (lf 139650796044462) (lf 7305793433487435923464) (lf 139650796044462) (lf 139650796044462)) (node (lf 69825364451415) (lf 972881980096708670) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 112711552966797) (lf 3449251) (lf 112711552966797) (lf 112711552966797)) (node (lf 6715398561535624495238) (lf 9371927873127721943092) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 48933166964745) (lf 8191327223218675843084) (lf 48933166964745) (lf 48933166964745)) (lf 15369781412)) (node (node (lf 46731190542357) (lf 7895981166252251250712) (lf 46731190542357) (lf 46731190542357)) (node (lf 95119232770189) (lf 16107044936) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695943) (lf 7305703369191469744150) (lf 1695943) (lf 1695943)) (lf 1144046262452797646)) (node (node (lf 88520954929289) (lf 8855211860285916020764) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148056213) (lf 9372026978707803340900) (lf 12148056213) (lf 12148056213)) (node (lf 103367511432038939215052822) (lf 8191327234213792120864) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3326217))) (node (node (node (lf 10000343173) (lf 3391829) (lf 10000343173) (lf 10000343173)) (node (lf 12013838499) (lf 1053936877918814252) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 5682263784414951669772) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612367) (lf 999907975907491910) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1187975) (lf 10201653272) (lf 1187975) (lf 1187975)) (node (lf 26940786647049) (lf 102266795671606) (lf 26940786647049) (lf 26940786647049)) (node (lf 99739700883462732043010058) (lf 7674539170375017906196) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 135805189808295)) (node (node (lf 117110136316053) (lf 7822239225953552613400) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819243183) (lf 117661971955796) (lf 12819243183) (lf 12819243183)) (node (lf 123709085556881) (lf 6272613645666841002010) (lf 123709085556881) (lf 123709085556881)) (lf 974899)) (node (node (lf 50031738724379) (lf 10469572636) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974220161174) (lf 630578721601978376) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 135804116066455) (lf 8191291207615796346916) (lf 135804116066455) (lf 135804116066455)) (lf 3293463))) (node (node (node (lf 1368199) (lf 3539291) (lf 1368199) (lf 1368199)) (node (lf 95119098552483) (lf 8412724198492798189612) (lf 95119098552483) (lf 95119098552483)) (node (lf 117111747289221) (lf 6493947545257412608012) (lf 117111747289221) (lf 117111747289221)) (lf 123710025113761)) (node (node (lf 5436219409) (lf 14228185172) (lf 5436219409) (lf 5436219409)) (node (lf 92919873962120) (lf 131953610063926) (lf 92919873962120) (lf 92919873962120)) (node (lf 1679437) (lf 765693307493105684) (lf 1679437) (lf 1679437)) (lf 58830516477995)) (node (node (lf 84023517546408279848181766) (lf 116558433779736) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030849709) (lf 123159664394326) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698602707) (lf 882790196339834906) (lf 14698602707) (lf 14698602707)) (lf 7986667575)) (node (node (lf 15944730714125) (lf 125354795368476) (lf 15944730714125) (lf 15944730714125)) (node (lf 1414164371814629402) (lf 5903651732698609958920) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 48933972287513) (lf 7969849217236121141290) (lf 48933972287513) (lf 48933972287513)) (lf 3195173)))) (node (node (node (node (lf 155659) (lf 3359035) (lf 155659) (lf 155659)) (node (lf 4228112411) (lf 954855485617012776) (lf 4228112411) (lf 4228112411)) (node (lf 4228341807) (lf 6494019600652427411464) (lf 4228341807) (lf 4228341807)) (node (lf 122610245001371) (lf 7674728344649111994430) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 1155085) (lf 3309929) (lf 1155085) (lf 1155085)) (node (lf 88859811084653856798556166) (lf 1026919677798449204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035941177349128326) (lf 7969786150348663422988) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 15772442819)) (node (node (lf 10403111059) (lf 702645109585575960) (lf 10403111059) (lf 10403111059)) (node (lf 1053944579064422562) (lf 14227767368) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6376005711) (lf 6493947550754970746902) (lf 6376005711) (lf 6376005711)) (lf 17114734823)) (node (node (lf 5972893719) (lf 126454038577176) (lf 5972893719) (lf 5972893719)) (node (lf 12282388643) (lf 8855464099248444571744) (lf 12282388643) (lf 12282388643)) (node (lf 972894631594852500) (lf 7305793446681575456800) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227907))) (node (node (node (lf 1597603) (lf 3293511) (lf 1597603) (lf 1597603)) (node (lf 123705863938193) (lf 131952670539816) (lf 123705863938193) (lf 123705863938193)) (node (lf 516129) (lf 882780300735184904) (lf 516129) (lf 516129)) (node (lf 105784551419033653416149022) (lf 891820485338775620) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 918828892453732493) (lf 3359103) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1384489) (lf 8634103146174271488052) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 7305586274501646270484) (lf 44535120437257) (lf 44535120437257)) (lf 1892455)) (node (node (lf 46732801122309) (lf 8855211858086892765208) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879686285) (lf 117661435084876) (lf 11879686285) (lf 11879686285)) (node (lf 62127843418185) (lf 7231979443291280621590) (lf 62127843418185) (lf 62127843418185)) (lf 1144046262184165550)) (node (node (lf 119307817394325) (lf 8412526031313100505116) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228309015) (lf 139653412798566) (lf 4228309015) (lf 4228309015)) (node (lf 122610110881991) (lf 7010510435711887654948) (lf 122610110881991) (lf 122610110881991)) (lf 3162383))) (node (node (node (lf 11074117765) (lf 3539285) (lf 11074117765) (lf 11074117765)) (node (lf 15235080355) (lf 8412634126500250615852) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 6272559594774731063308) (lf 15235375299) (lf 15235375299)) (node (lf 1144037465621446862) (lf 999913473465630800) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 1695879) (lf 11275395112) (lf 1695879) (lf 1695879)) (node (lf 57727112224777) (lf 8412670160794827784246) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416455883) (lf 7010483405318030360596) (lf 120410416455883) (lf 120410416455883)) (lf 57731273498665)) (node (node (lf 7822122132367603810436) (lf 102264782405656) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1433771) (lf 8855464092651374805076) (lf 1433771) (lf 1433771)) (node (lf 1008921229322190992) (lf 7305631313796454940698) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023651)) (node (node (lf 102814874558611) (lf 8412670146501176623132) (lf 102814874558611) (lf 102814874558611)) (node (lf 450613) (lf 6124985639985762959368) (lf 450613) (lf 450613)) (node (lf 9076770979996205891734) (lf 7969786164642314584102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3277083))) (node (node (node (lf 79790579942186610048679940) (lf 3318163) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125906229436579) (lf 8855464070661142249516) (lf 125906229436579) (lf 125906229436579)) (node (lf 954875284410613892) (lf 7969687071156861091852) (lf 954875284410613892) (lf 954875284410613892)) (lf 123709957996704)) (node (node (lf 14026940557) (lf 14630838362) (lf 14026940557) (lf 14026940557)) (node (lf 58827831877675) (lf 8412670162993851039802) (lf 58827831877675) (lf 58827831877675)) (node (lf 42336231399437) (lf 792714905257377812) (lf 42336231399437) (lf 42336231399437)) (lf 129207851638955)) (node (node (lf 118209782161559) (lf 8412679151501408124952) (lf 118209782161559) (lf 118209782161559)) (node (lf 132503030833297) (lf 128657222615126) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 8191327230915257237530) (lf 14698569875) (lf 14698569875)) (lf 16577781975)) (node (node (lf 1279038238836817932) (lf 131951865233436) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12819325083) (lf 6493974564656153624584) (lf 12819325083) (lf 12819325083)) (node (lf 119311441764505) (lf 7969903260431649685546) (lf 119311441764505) (lf 119311441764505)) (lf 3227943)))) (node (node (node (node (lf 548883) (lf 3506491) (lf 548883) (lf 548883)) (node (lf 6375858207) (lf 8412634124301227360296) (lf 6375858207) (lf 6375858207)) (node (lf 8523341871) (lf 7969786148149640167432) (lf 8523341871) (lf 8523341871)) (node (lf 122060489179290) (lf 7969885257028256448574) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 81000834017446539126980612) (lf 3482023) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 100616656707747) (lf 112162266251316) (lf 100616656707747) (lf 100616656707747)) (node (lf 44535120453701) (lf 7969849200743446724620) (lf 44535120453701) (lf 44535120453701)) (lf 6778806341)) (node (node (lf 14161240211) (lf 8855139800492854706200) (lf 14161240211) (lf 14161240211)) (node (lf 3288703019) (lf 14630469704) (lf 3288703019) (lf 3288703019)) (node (lf 14027448523) (lf 7010483406417541988374) (lf 14027448523) (lf 14027448523)) (lf 17114734767)) (node (node (lf 5972893717) (lf 139648178307096) (lf 5972893717) (lf 5972893717)) (node (lf 6863008549520194945170) (lf 128657893703776) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775721031) (lf 7674737335355692335136) (lf 52232775721031) (lf 52232775721031)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 3162443) (lf 1409359877) (lf 1409359877)) (node (lf 123156108116112) (lf 100067101294636) (lf 123156108116112) (lf 123156108116112)) (node (lf 1597507) (lf 891787499989942280) (lf 1597507) (lf 1597507)) (node (lf 123710025195735) (lf 8191327254005001420868) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 647185) (lf 3473791) (lf 647185) (lf 647185)) (node (lf 57727112241189) (lf 126455917625396) (lf 57727112241189) (lf 57727112241189)) (node (lf 57730333810761) (lf 5903651739295679725588) (lf 57730333810761) (lf 57730333810761)) (lf 13208337187768711561254)) (node (node (lf 99516071190675) (lf 7822230218754297856024) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719403) (lf 8855464088253328293964) (lf 3288719403) (lf 3288719403)) (node (lf 62127843385361) (lf 855766399552307222) (lf 62127843385361) (lf 62127843385361)) (lf 7584161841)) (node (node (lf 7969714099905612644488) (lf 6863008536317934354460) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 105015642841239) (lf 5460866824533992112136) (lf 105015642841239) (lf 105015642841239)) (node (lf 119311441649815) (lf 7305703376888051138596) (lf 119311441649815) (lf 119311441649815)) (lf 3293455))) (node (node (node (lf 13221798021) (lf 3473751) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 8412670155297269645356) (lf 1351717) (lf 1351717)) (node (lf 55530505183301) (lf 7305577262904345001996) (lf 55530505183301) (lf 55530505183301)) (lf 53332689952801)) (node (node (lf 1140957193) (lf 12080701492) (lf 1140957193) (lf 1140957193)) (node (lf 7046766601) (lf 8412724203990356328502) (lf 7046766601) (lf 7046766601)) (node (lf 129207314784459) (lf 7969714097152671875092) (lf 129207314784459) (lf 129207314784459)) (lf 62129454227529)) (node (node (lf 7822230220957885309060) (lf 1080947480969412632) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1450033) (lf 128657088397396) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 6494019610548032061466) (lf 1728595) (lf 1728595)) (lf 1859763)) (node (node (lf 102265051635858) (lf 119857237147676) (lf 102265051635858) (lf 102265051635858)) (node (lf 434201) (lf 7969660047360073564168) (lf 434201) (lf 434201)) (node (lf 53332287348821) (lf 855775195645329446) (lf 53332287348821) (lf 53332287348821)) (lf 3391773))) (node (node (node (lf 92918464454789) (lf 3440993) (lf 92918464454789) (lf 92918464454789)) (node (lf 125906229469349) (lf 8855491092258906521644) (lf 125906229469349) (lf 125906229469349)) (node (lf 1026937276964839556) (lf 7305631306099873546252) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 6913040483)) (node (node (lf 11879587985) (lf 15301640199) (lf 11879587985) (lf 11879587985)) (node (lf 96218878664867) (lf 123157785346106) (lf 96218878664867) (lf 96218878664867)) (node (lf 114912724082885) (lf 855765300040679444) (lf 114912724082885) (lf 114912724082885)) (lf 876621)) (node (node (lf 7896026202252887867526) (lf 119856968712216) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1080961229026328720) (lf 8412724223781565628506) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972254741) (lf 7969741125347505913888) (lf 48933972254741) (lf 48933972254741)) (lf 2089087)) (node (node (lf 10805813403) (lf 8412490009113151242280) (lf 10805813403) (lf 10805813403)) (node (lf 105015911276699) (lf 7674566185375712411656) (lf 105015911276699) (lf 105015911276699)) (node (lf 1008925627905638552) (lf 8191210149419573297200) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3408193) (lf 1204357) (lf 1204357)) (node (lf 2214830105) (lf 116559507521576) (lf 2214830105) (lf 2214830105)) (node (lf 140200551866551) (lf 7674701293364533772296) (lf 140200551866551) (lf 140200551866551)) (node (lf 69825498701915) (lf 7969930293024530235454) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 112710479126669) (lf 3473779) (lf 112710479126669) (lf 112710479126669)) (node (lf 127005875314855) (lf 116560312827956) (lf 127005875314855) (lf 127005875314855)) (node (lf 48933703852103) (lf 882782499758440460) (lf 48933703852103) (lf 48933703852103)) (lf 6778560549)) (node (node (lf 29139004465171) (lf 92369177608216) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318390292645) (lf 1144039658134208584) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 7010501420816051503126) (lf 13893198023) (lf 13893198023)) (lf 17114685647)) (node (node (lf 5972893705) (lf 92369446043676) (lf 5972893705) (lf 5972893705)) (node (lf 3557072917) (lf 126459138850916) (lf 3557072917) (lf 3557072917)) (node (lf 52232641372183) (lf 7969903254934091546656) (lf 52232641372183) (lf 52232641372183)) (lf 3211529))) (node (node (node (lf 2483134469) (lf 3211601) (lf 2483134469) (lf 2483134469)) (node (lf 2885984291) (lf 102266124582956) (lf 2885984291) (lf 2885984291)) (node (lf 13356277955) (lf 8191327221019652587528) (lf 13356277955) (lf 13356277955)) (node (lf 140202833862871) (lf 8191291226307494019142) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 385055) (lf 702645113813434392) (lf 385055) (lf 385055)) (node (lf 2751782921) (lf 139650057355316) (lf 2751782921) (lf 2751782921)) (node (lf 99135754527527676485877828) (lf 7010456383720266088468) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 127008828350631)) (node (node (lf 86321931657349) (lf 8486313005409049673752) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228243499) (lf 8855491109851092566092) (lf 4228243499) (lf 4228243499)) (node (lf 123709085573325) (lf 936831192845123606) (lf 123709085573325) (lf 123709085573325)) (lf 16174948529)) (node (node (lf 972865490711117960) (lf 7822257242551085383708) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 135802505322647) (lf 6124949611188743929864) (lf 135802505322647) (lf 135802505322647)) (node (lf 118211661586583) (lf 882795693897973796) (lf 118211661586583) (lf 118211661586583)) (lf 3162391))) (node (node (node (lf 319495) (lf 3391835) (lf 319495) (lf 319495)) (node (lf 55528894341157) (lf 117659287601196) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 8191020978444014092300) (lf 117111747289283) (lf 117111747289283)) (lf 1585320401457250336)) (node (node (lf 3288473609) (lf 12214919222) (lf 3288473609) (lf 3288473609)) (node (lf 97318121808009) (lf 125356540198966) (lf 97318121808009) (lf 97318121808009)) (node (lf 1053955576194228418) (lf 6494001592850987663380) (lf 1053955576194228418) (lf 1053955576194228418)) (lf 108807456308923179341512744)) (node (node (lf 47832447000599) (lf 8043735262827291246616) (lf 47832447000599) (lf 47832447000599)) (node (lf 7583703085) (lf 8855419057754612645974) (lf 7583703085) (lf 7583703085)) (node (lf 14430150867) (lf 792718203792261146) (lf 14430150867) (lf 14430150867)) (lf 8523800679)) (node (node (lf 119859250946194) (lf 123155772080156) (lf 119859250946194) (lf 119859250946194)) (node (lf 34638576115755) (lf 7674521149379438624776) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332287348761) (lf 7305703380186586021930) (lf 53332287348761) (lf 53332287348761)) (lf 3178785))) (node (node (node (lf 684626317392527492) (lf 3391845) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 6641602578041397330052) (lf 139649520484396) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98531217785703672605851654) (lf 738667311682322444) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 6913024035)) (node (node (lf 1204243) (lf 16107044871) (lf 1204243) (lf 1204243)) (node (lf 129205167038635) (lf 126456320278586) (lf 129205167038635) (lf 129205167038635)) (node (lf 114362968260804) (lf 891794097059708948) (lf 114362968260804) (lf 114362968260804)) (lf 925741)) (node (node (lf 18143619768341) (lf 8634085116382599184408) (lf 18143619768341) (lf 18143619768341)) (node (lf 3691421747) (lf 125358956118106) (lf 3691421747) (lf 3691421747)) (node (lf 1531270608053633044) (lf 7674638256163890004000) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 210015244501054)) (node (node (lf 10805813389) (lf 98967321215016) (lf 10805813389) (lf 10805813389)) (node (lf 1532077) (lf 6272631650169745866760) (lf 1532077) (lf 1532077)) (node (lf 1794139) (lf 882802290967740464) (lf 1794139) (lf 1794139)) (lf 3309867))))) (node (node (node (node (node (lf 155653) (lf 3424565) (lf 155653) (lf 155653)) (node (lf 4228128799) (lf 102265856147496) (lf 4228128799) (lf 4228128799)) (node (lf 102266662387868) (lf 7010510420318724866056) (lf 102266662387868) (lf 102266662387868)) (node (lf 1558295504352788506) (lf 8191327243009885143088) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 221195) (lf 3424615) (lf 221195) (lf 221195)) (node (lf 8412526040113757855876) (lf 8412553066105004310580) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486173379) (lf 7010555458514021908492) (lf 127007486173379) (lf 127007486173379)) (lf 15772475619)) (node (node (lf 10403094675) (lf 6346382606463792283672) (lf 10403094675) (lf 10403094675)) (node (lf 1053937981860438178) (lf 1053954470104891464) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1695823) (lf 8191327227616722354196) (lf 1695823) (lf 1695823)) (lf 17114734827)) (node (node (lf 48930482233367) (lf 8855464059666025971736) (lf 48930482233367) (lf 48930482233367)) (node (lf 12148170915) (lf 139652607492186) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 7969849211738563002400) (lf 119311307415701) (lf 119311307415701)) (lf 3162371))) (node (node (node (lf 1597575) (lf 3211591) (lf 1597575) (lf 1597575)) (node (lf 87046200935750735069642768) (lf 125355600674856) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 139650796011694) (lf 7674728314962298044424) (lf 139650796011694) (lf 139650796011694)) (node (lf 69825364451407) (lf 999903577860980798) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 774704907479523460) (lf 3187075) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8486285992611741450374) (lf 8412724202890844700724) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 57729259986953) (lf 972854492306014220) (lf 57729259986953) (lf 57729259986953)) (lf 125909249589412)) (node (node (lf 46732801155093) (lf 8043555118842196099096) (lf 46732801155093) (lf 46732801155093)) (node (lf 11611234445) (lf 17046683720) (lf 11611234445) (lf 11611234445)) (node (lf 1827023) (lf 7674638250666331865110) (lf 1827023) (lf 1827023)) (lf 1144046262452797614)) (node (node (lf 119307817394327) (lf 94568469331996) (lf 119307817394327) (lf 119307817394327)) (node (lf 99517749035156) (lf 139653278580836) (lf 99517749035156) (lf 99517749035156)) (node (lf 122610110882003) (lf 972865487422292000) (lf 122610110882003) (lf 122610110882003)) (lf 3178765))) (node (node (node (lf 11074084997) (lf 3424597) (lf 11074084997) (lf 11074084997)) (node (lf 15235063971) (lf 1080958476085690412) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 5903624713299868942348) (lf 14161600707) (lf 14161600707)) (node (lf 1008928926708973774) (lf 8191327257303536304202) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1433745) (lf 810733703893778460) (lf 1433745) (lf 1433745)) (node (lf 57727649128485) (lf 12214403126) (lf 57727649128485) (lf 57727649128485)) (node (lf 99740291179273090748661770) (lf 7969687075554907602964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 1108012517094375590)) (node (node (lf 117108525670533) (lf 100065759117336) (lf 117108525670533) (lf 117108525670533)) (node (lf 1450159) (lf 119860995244116) (lf 1450159) (lf 1450159)) (node (lf 132505178579089) (lf 6493974574551758274586) (lf 132505178579089) (lf 132505178579089)) (lf 811091)) (node (node (lf 50031738740763) (lf 8633995046589074866204) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107986125593821334) (lf 5534689829625983565832) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 9076798002144061571270) (lf 8191327236412815376420) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3326231))) (node (node (node (lf 1630343) (lf 3162463) (lf 1630343) (lf 1630343)) (node (lf 99517145063587) (lf 8855446056262632734764) (lf 99517145063587) (lf 99517145063587)) (node (lf 125907840311429) (lf 7010456379322219577356) (lf 125907840311429) (lf 125907840311429)) (lf 123709622460577)) (node (node (lf 9731940489) (lf 981902375571374166) (lf 9731940489) (lf 9731940489)) (node (lf 96768366002312) (lf 139650191573046) (lf 96768366002312) (lf 96768366002312)) (node (lf 44535388921925) (lf 7305703368091958116372) (lf 44535388921925) (lf 44535388921925)) (lf 15772442827)) (node (node (lf 84023517546408279781031942) (lf 9371900836136794882072) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030849705) (lf 125358687682646) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134467) (lf 7969885237237047148570) (lf 14430134467) (lf 14430134467)) (lf 17114783975)) (node (node (lf 18143888187405) (lf 9371972895929856196636) (lf 18143888187405) (lf 18143888187405)) (node (lf 1414164371814563866) (lf 6493947543058389352456) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 53332287234073) (lf 855777394668585002) (lf 53332287234073) (lf 53332287234073)) (lf 3227941)))) (node (node (node (node (lf 286731) (lf 3391803) (lf 286731) (lf 286731)) (node (lf 6375596059) (lf 1026913080728682536) (lf 6375596059) (lf 6375596059)) (node (lf 4228341791) (lf 7231916385199915925512) (lf 4228341791) (lf 4228341791)) (node (lf 120410684874907) (lf 7969876249829001691198) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 42334217805837) (lf 3342697) (lf 42334217805837) (lf 42334217805837)) (node (lf 88859811120682653817520134) (lf 12080185396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035945575395639430) (lf 792710507210866700) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 15772442787)) (node (node (lf 12013723795) (lf 8412417942723020161048) (lf 12013723795) (lf 12013723795)) (node (lf 1417261) (lf 1026938369496236104) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 7010456384819777716246) (lf 5302214727) (lf 5302214727)) (lf 16175128783)) (node (node (lf 18143619751945) (lf 8855491081263790243864) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282388627) (lf 125359358771296) (lf 12282388627) (lf 12282388627)) (node (lf 117112082825364) (lf 7674728328156437577760) (lf 117112082825364) (lf 117112082825364)) (lf 3252619))) (node (node (node (lf 873787397950718084) (lf 3342663) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 123705863905425) (lf 139649252048936) (lf 123705863905425) (lf 123705863905425)) (node (lf 4228259873) (lf 7674737322161552801800) (lf 4228259873) (lf 4228259873)) (node (lf 105785658228184424664121374) (lf 7969903274725300846660) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 918828892453707908) (lf 3383707) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26940786663461) (lf 8855464075059188760628) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 7674521155976508391444) (lf 57730333745221) (lf 57730333745221)) (lf 57731273252903)) (node (node (lf 83417800140907063963435012) (lf 94568200896536) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11611185293) (lf 119860458373196) (lf 11611185293) (lf 11611185293)) (node (lf 62128917192781) (lf 7305766419586253045782) (lf 62128917192781) (lf 62128917192781)) (lf 1144042963649282222)) (node (node (lf 119307280490633) (lf 8486313007608072929308) (lf 119307280490633) (lf 119307280490633)) (node (lf 3691307031) (lf 131957099724906) (lf 3691307031) (lf 3691307031)) (node (lf 135804653084887) (lf 747687705076613156) (lf 135804653084887) (lf 135804653084887)) (lf 3211535))) (node (node (node (lf 13221601413) (lf 3359063) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 8633995055385167888428) (lf 12013887651) (lf 12013887651)) (node (lf 8338874188302428700867) (lf 6493920523659648335884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1144036915530088654) (lf 999917871512141912) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1695919) (lf 11543830572) (lf 1695919) (lf 1695919)) (node (lf 3288670217) (lf 116560447045686) (lf 3288670217) (lf 3288670217)) (node (lf 129206509478091) (lf 7231844334202947633172) (lf 129206509478091) (lf 129206509478091)) (lf 62129454243913)) (node (node (lf 7822230220957885309074) (lf 9371783742546483036184) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12819226791) (lf 125358553464916) (lf 12819226791) (lf 12819226791)) (node (lf 1080978823360118928) (lf 7969714100451206758426) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2023635)) (node (node (lf 120407060603027) (lf 8486457122796149047324) (lf 120407060603027) (lf 120407060603027)) (node (lf 450601) (lf 6493920521460625080328) (lf 450601) (lf 450601)) (node (lf 9076798002144061472918) (lf 792724800862027814) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3293467))) (node (node (node (lf 79791760533807327459983364) (lf 3342687) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119098552453) (lf 125355869110316) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026932878448541828) (lf 6125039685380314759180) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1013431976446263456)) (node (node (lf 10805715081) (lf 1144034161180262490) (lf 10805715081) (lf 10805715081)) (node (lf 90067113590792198824411146) (lf 116560715481146) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5167996941) (lf 7231979442191768993812) (lf 5167996941) (lf 5167996941)) (lf 129207784521898)) (node (node (lf 118209782145171) (lf 117657945423896) (lf 118209782145171) (lf 118209782145171)) (node (lf 132503030800529) (lf 131955757547606) (lf 132503030800529) (lf 132503030800529)) (node (lf 8043744303020015894674) (lf 972862188887408666) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 16577781943)) (node (node (lf 1279039888305586188) (lf 139648446742556) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12550824107) (lf 7010483398720960593928) (lf 12550824107) (lf 12550824107)) (node (lf 123709622509721) (lf 8191327239711350259754) (lf 123709622509721) (lf 123709622509721)) (lf 3260711)))) (node (node (node (node (lf 548899) (lf 3522875) (lf 548899) (lf 548899)) (node (lf 1318945) (lf 8855355982071061905448) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 792708308187611144) (lf 69823216705591) (lf 69823216705591)) (node (lf 120410617757850) (lf 8191246185913173721150) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 81000834017453136398098442) (lf 3359091) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 127004935774371) (lf 8043735278220454035508) (lf 127004935774371) (lf 127004935774371)) (node (lf 48933166964805) (lf 8191210129628363997196) (lf 48933166964805) (lf 48933166964805)) (lf 6778806309)) (node (node (lf 7748434236364146507923) (lf 85772107743256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 24741897609229) (lf 15033172040) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448519) (lf 7969714098252183502870) (lf 14027448519) (lf 14027448519)) (lf 17114685671)) (node (node (lf 2214797321) (lf 6346436651858344083484) (lf 2214797321) (lf 2214797321)) (node (lf 1482805) (lf 131956428636256) (lf 1482805) (lf 1482805)) (node (lf 48934106488855) (lf 7969885240535582031904) (lf 48934106488855) (lf 48934106488855)) (lf 3482023))) (node (node (node (lf 2483101701) (lf 3195211) (lf 2483101701) (lf 2483101701)) (node (lf 123156108083344) (lf 9371765739143089799212) (lf 123156108083344) (lf 123156108083344)) (node (lf 4765294659) (lf 7969930263337716285448) (lf 4765294659) (lf 4765294659)) (node (lf 123710025195727) (lf 972885278631592004) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 253963) (lf 3506559) (lf 253963) (lf 253963)) (node (lf 3288670247) (lf 8855491096656953032756) (lf 3288670247) (lf 3288670247)) (node (lf 48933703852041) (lf 6051225691885624573972) (lf 48933703852041) (lf 48933703852041)) (lf 13208400238713586106406)) (node (node (lf 117108257235091) (lf 8043591147639215128600) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719399) (lf 125358016593996) (lf 3288719399) (lf 3288719399)) (node (lf 101553310987325458780586000) (lf 882787997316579350) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7583965233)) (node (node (lf 972865490711134356) (lf 8412535038512355262492) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 100617327796375) (lf 5682227753418909384712) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804250415255) (lf 8191147092427720228900) (lf 135804250415255) (lf 135804250415255)) (lf 3326223))) (node (node (node (lf 7231862348606289805445) (lf 3490135) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 29140078370853) (lf 8634031084182186917932) (lf 29140078370853) (lf 29140078370853)) (node (lf 55531042054213) (lf 7453151215494289850380) (lf 55531042054213) (lf 55531042054213)) (lf 53332287299617)) (node (node (lf 2214731789) (lf 1144013270459334708) (lf 2214731789) (lf 2214731789)) (node (lf 97318121824421) (lf 8634085132875273601078) (lf 97318121824421) (lf 97318121824421)) (node (lf 129207314800843) (lf 720657311219318804) (lf 129207314800843) (lf 129207314800843)) (lf 62129454227497)) (node (node (lf 1237015) (lf 10201137176) (lf 1237015) (lf 1237015)) (node (lf 3288719405) (lf 131955623329876) (lf 3288719405) (lf 3288719405)) (node (lf 5839167571) (lf 7453250302382673575962) (lf 5839167571) (lf 5839167571)) (lf 1728691)) (node (node (lf 119857237680274) (lf 8412724189696705167388) (lf 119857237680274) (lf 119857237680274)) (node (lf 3557105689) (lf 666607518621007880) (lf 3557105689) (lf 3557105689)) (node (lf 48934106603593) (lf 882796793409601574) (lf 48934106603593) (lf 48934106603593)) (lf 3440925))) (node (node (node (lf 92919001325701) (lf 3490145) (lf 92919001325701) (lf 92919001325701)) (node (lf 125905424130181) (lf 128654404042796) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 7969714092754625363980) (lf 1630279) (lf 1630279)) (lf 7181475939)) (node (node (lf 14027071633) (lf 15301927012) (lf 14027071633) (lf 14027071633)) (node (lf 129204361732267) (lf 8855464078357723643962) (lf 129204361732267) (lf 129204361732267)) (node (lf 114912724082829) (lf 7969876226739257507860) (lf 114912724082829) (lf 114912724082829)) (lf 876589)) (node (node (lf 963870386017198214) (lf 9371927857734559154200) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1080961229026295952) (lf 8855446081551400173658) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1531272257522516036) (lf 747685506053357600) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 210015244697694)) (node (node (lf 10537361557) (lf 8633850937998068514856) (lf 10537361557) (lf 10537361557)) (node (lf 105015911211163) (lf 7969714090555602108424) (lf 105015911211163) (lf 105015911211163)) (node (lf 119311374647448) (lf 855780693203468336) (lf 119311374647448) (lf 119311374647448)) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 53328528777241) (lf 8486466136592473571368) (lf 53328528777241) (lf 53328528777241)) (node (lf 140200551833775) (lf 7969849198544423469064) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332690001999) (lf 8191291221909447508030) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 112711552868493) (lf 3506547) (lf 112711552868493) (lf 112711552868493)) (node (lf 100617059360931) (lf 9371900851529957670964) (lf 100617059360931) (lf 100617059360931)) (node (lf 57729796874311) (lf 7969885229540465754124) (lf 57729796874311) (lf 57729796874311)) (lf 13134550210374361710628)) (node (node (lf 46731190509587) (lf 6715389545532692463640) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879686315) (lf 15435874376) (lf 11879686315) (lf 11879686315)) (node (lf 14966972619) (lf 7969732112650693017622) (lf 14966972619) (lf 14966972619)) (lf 17114685615)) (node (node (lf 88520954929301) (lf 7527046286976412385308) (lf 88520954929301) (lf 88520954929301)) (node (lf 1387137825643986964) (lf 8855491123045232099428) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 103367511432038939215151174) (lf 909815092638990368) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3227913))) (node (node (node (lf 2483200005) (lf 3244369) (lf 2483200005) (lf 2483200005)) (node (lf 2886000675) (lf 9371783753541599313964) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 972852293282758664) (lf 13624713411) (lf 13624713411)) (node (lf 140202833862863) (lf 936857581124190278) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 647199) (lf 756688302966505483) (lf 647199) (lf 647199)) (node (lf 7046766631) (lf 8043618185729653817398) (lf 7046766631) (lf 7046766631)) (node (lf 99135754527523827993837576) (lf 7231817312605183361044) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 16577781959)) (node (node (lf 117108525703317) (lf 98966247473176) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243495) (lf 128656551526476) (lf 4228243495) (lf 4228243495)) (node (lf 132505178595533) (lf 8191327228716233981974) (lf 132505178595533) (lf 132505178595533)) (lf 16174940336)) (node (node (lf 1269787) (lf 102265050841116) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 6272523563778688778248) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804653068487) (lf 7969885242734605287460) (lf 135804653068487) (lf 135804653068487)) (lf 3211543))) (node (node (node (lf 581639) (lf 3440987) (lf 581639) (lf 581639)) (node (lf 88253503491431971867082756) (lf 8412697176895033917484) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311491) (lf 666609717644263436) (lf 125907840311491) (lf 125907840311491)) (lf 1585320401054597152)) (node (node (lf 5435957257) (lf 12483354682) (lf 5435957257) (lf 5435957257)) (node (lf 792726454291169416) (lf 9371972910223507357750) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1053962173398221003) (lf 7969741118750436147220) (lf 1053962173398221003) (lf 1053962173398221003)) (lf 13282128667113555558440)) (node (node (lf 84022336846697872777953286) (lf 8265096191712208519192) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7583703081) (lf 119861129461846) (lf 7583703081) (lf 7583703081)) (node (lf 14698586323) (lf 7231979445490303877146) (lf 14698586323) (lf 14698586323)) (lf 8523800663)) (node (node (lf 1286173) (lf 8486529180390187106332) (lf 1286173) (lf 1286173)) (node (lf 34638576115739) (lf 7969669054559328321544) (lf 34638576115739) (lf 34638576115739)) (node (lf 48934106505241) (lf 792726999885283370) (lf 48934106505241) (lf 48934106505241)) (lf 3211553))) (node (node (node (lf 756683911430455428) (lf 3424613) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8412526040113757855906) (lf 8264961099116549947444) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 98531217821732469624815622) (lf 6494001588452941152268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 15504023779)) (node (node (lf 1543675923) (lf 16107233392) (lf 1543675923) (lf 1543675923)) (node (lf 102816082649251) (lf 128655343566906) (lf 102816082649251) (lf 102816082649251)) (node (lf 936861435992506508) (lf 7674755343157132083220) (lf 936861435992506508) (lf 936861435992506508)) (lf 827469)) (node (node (lf 13745439023113) (lf 123155503644696) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959857203) (lf 126458467762266) (lf 3959857203) (lf 3959857203)) (node (lf 1531272257522401300) (lf 7969786161343779700768) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 17114783967)) (node (node (lf 10537312397) (lf 6863008542915004121128) (lf 10537312397) (lf 10537312397)) (node (lf 1532061) (lf 6493992579054663139336) (lf 1532061) (lf 1532061)) (node (lf 52232909840411) (lf 7674737344151785357360) (lf 52232909840411) (lf 52232909840411)) (lf 3178801))))) (node (node (node (node (node (lf 286725) (lf 3506485) (lf 286725) (lf 286725)) (node (lf 6375612447) (lf 9371783751342576058408) (lf 6375612447) (lf 6375612447)) (node (lf 1564735) (lf 7969741112153366380552) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 972874283515314224) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 352267) (lf 3457383) (lf 352267) (lf 352267)) (node (lf 1368103) (lf 102266661453876) (lf 1368103) (lf 1368103)) (node (lf 127008023044291) (lf 7305703363693911605260) (lf 127008023044291) (lf 127008023044291)) (lf 15504007363)) (node (node (lf 12013707411) (lf 6641530511643681980440) (lf 12013707411) (lf 12013707411)) (node (lf 1053944579064430763) (lf 13690830920) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 5436465227) (lf 972858890352525332) (lf 5436465227) (lf 5436465227)) (lf 16175161551)) (node (node (lf 1677910025) (lf 125354526933016) (lf 1677910025) (lf 1677910025)) (node (lf 12148170899) (lf 8486529217773582450784) (lf 12148170899) (lf 12148170899)) (node (lf 118761551708356) (lf 8191210140623480274976) (lf 118761551708356) (lf 118761551708356)) (lf 3187075))) (node (node (node (lf 1335443) (lf 3227975) (lf 1335443) (lf 1335443)) (node (lf 88521223381137) (lf 126455112319016) (lf 88521223381137) (lf 88521223381137)) (node (lf 1144019321196298414) (lf 7969876220142187741192) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 69825364418639) (lf 7674737355146901635140) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 918820095555379332) (lf 3219847) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8486322024707362447494) (lf 123157382692916) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 48933703852101) (lf 5903633724897170210836) (lf 48933703852101) (lf 48933703852101)) (lf 125909249589412)) (node (node (lf 29139004465157) (lf 8264916047727113371672) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879686309) (lf 8634031101774372962380) (lf 11879686309) (lf 11879686309)) (node (lf 1712209) (lf 7969786155846221561878) (lf 1712209) (lf 1712209)) (lf 1080992568866095278)) (node (node (lf 119307280507017) (lf 8043591149838238384156) (lf 119307280507017) (lf 119307280507017)) (node (lf 1499191) (lf 128658296356966) (lf 1499191) (lf 1499191)) (node (lf 119311441748167) (lf 999887085186564128) (lf 119311441748167) (lf 119311441748167)) (lf 3195149))) (node (node (node (lf 13221568645) (lf 3473749) (lf 13221568645) (lf 13221568645)) (node (lf 11476983971) (lf 11543314476) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 6051198665889813790732) (lf 15235342531) (lf 15235342531)) (node (lf 1144037465621479638) (lf 8191327260602071187536) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 1695889) (lf 954848891969896476) (lf 1695889) (lf 1695889)) (node (lf 2751766537) (lf 8412634131997808754742) (lf 2751766537) (lf 2751766537)) (node (lf 99740291233317385788735498) (lf 693635713455046676) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129454243941)) (node (node (lf 117110136283269) (lf 9371765728147973521432) (lf 117110136283269) (lf 117110136283269)) (node (lf 11745452199) (lf 123159530176596) (lf 11745452199) (lf 11745452199)) (node (lf 132506252353681) (lf 7010483408616565243930) (lf 132506252353681) (lf 132506252353681)) (lf 679987)) (node (node (lf 85231410240267290920763402) (lf 112160655638556) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1107989974220062870) (lf 5682263782215928414216) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8191327264458147414166) (lf 972867686445547556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3195163))) (node (node (node (lf 1122313) (lf 3244383) (lf 1122313) (lf 1122313)) (node (lf 125905424130211) (lf 123156845821996) (lf 125905424130211) (lf 125905424130211)) (node (lf 125908377182341) (lf 7231817308207136849932) (lf 125908377182341) (lf 125908377182341)) (lf 123709958062288)) (node (node (lf 10805715085) (lf 14362402902) (lf 10805715085) (lf 10805715085)) (node (lf 96768365985928) (lf 12482838586) (lf 96768365985928) (lf 96768365985928)) (node (lf 5436448843) (lf 7674638249566820237332) (lf 5436448843) (lf 5436448843)) (lf 15772442795)) (node (node (lf 100615582834835) (lf 8043744270026546003992) (lf 100615582834835) (lf 100615582834835)) (node (lf 97318390276241) (lf 9371972927815693402198) (lf 97318390276241) (lf 97318390276241)) (node (lf 14430134419) (lf 7969903251635556663322) (lf 14430134419) (lf 14430134419)) (lf 17114783959)) (node (node (lf 1279039888305635348) (lf 126454307012636) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1414162721943142426) (lf 7969687068957837836296) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12691792317210438467608) (lf 882798992432857130) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3162407)))) (node (node (node (node (lf 548875) (lf 3440955) (lf 548875) (lf 548875)) (node (lf 4228112407) (lf 11274879016) (lf 4228112407) (lf 4228112407)) (node (lf 8523341883) (lf 7305703361494888349704) (lf 8523341883) (lf 8523341883)) (node (lf 122060489244874) (lf 882809987549134910) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811120685952419553286) (lf 8265060178308352278580) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035945575865442438) (lf 7231979437793722482700) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 8634112179769926238370)) (node (node (lf 14161207443) (lf 8486204919017992585240) (lf 14161207443) (lf 14161207443)) (node (lf 26941055131685) (lf 1035945568885194824) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 7969687076654419230742) (lf 6375989323) (lf 6375989323)) (lf 16175128751)) (node (node (lf 2214797333) (lf 128653061865496) (lf 2214797333) (lf 2214797333)) (node (lf 12550824099) (lf 9371972933313251541088) (lf 12550824099) (lf 12550824099)) (node (lf 118761551593620) (lf 7969876233336327274528) (lf 118761551593620) (lf 118761551593620)) (lf 3260675))) (node (node (node (lf 1089541) (lf 3408201) (lf 1089541) (lf 1089541)) (node (lf 88521156264080) (lf 98967589650476) (lf 88521156264080) (lf 88521156264080)) (node (lf 401441) (lf 7969885227341442498568) (lf 401441) (lf 401441)) (node (lf 105785658228184424395685918) (lf 7969930296323065118788) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 253969) (lf 3408255) (lf 253969) (lf 253969)) (node (lf 2751782949) (lf 125356405981236) (lf 2751782949) (lf 2751782949)) (node (lf 48933166948361) (lf 7969669061156398088212) (lf 48933166948361) (lf 48933166948361)) (lf 13208400238713586335814)) (node (node (lf 83418980732527781374738436) (lf 9371720692151699734552) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 792728653582860428) (lf 123158993305676) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192777) (lf 7969849206241004863510) (lf 62128917192777) (lf 62128917192777)) (lf 1974385)) (node (node (lf 119307817394313) (lf 98966515908636) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638307581975) (lf 139653681234026) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610110881943) (lf 765702103586127908) (lf 122610110881943) (lf 122610110881943)) (lf 3244303))) (node (node (node (lf 11074183301) (lf 3408215) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 8855355984270085161004) (lf 15235113123) (lf 15235113123)) (node (lf 1613893) (lf 7010429357724455305228) (lf 1613893) (lf 1613893)) (lf 1843297)) (node (node (lf 113261375783046) (lf 819754097288069172) (lf 113261375783046) (lf 113261375783046)) (node (lf 7046832169) (lf 117659958689846) (lf 7046832169) (lf 7046832169)) (node (lf 120410282221763) (lf 7305631310497920057364) (lf 120410282221763) (lf 120410282221763)) (lf 62129454243881)) (node (node (lf 7822230218758660702340) (lf 918817891968155672) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1433767) (lf 9371972926716181774420) (lf 1433767) (lf 1433767)) (node (lf 1080987069898670224) (lf 7969732114849716273178) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2023603)) (node (node (lf 120409073885339) (lf 116558702215196) (lf 120409073885339) (lf 120409073885339)) (node (lf 450585) (lf 7010429355525432049672) (lf 450585) (lf 450585)) (node (lf 9076798001593970114710) (lf 7231979452087373643814) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326235))) (node (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 125905692598437) (lf 9371972904725949218860) (lf 125905692598437) (lf 125905692598437)) (node (lf 1026937276495052932) (lf 7010483400919983849484) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 123709555343520)) (node (node (lf 11879456905) (lf 15033491552) (lf 11879456905) (lf 11879456905)) (node (lf 90068884478223274941366282) (lf 117660227125306) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388872717) (lf 7969849205141493235732) (lf 44535388872717) (lf 44535388872717)) (lf 925803)) (node (node (lf 819738705199775878) (lf 9371909843336049639448) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 797232803100295312) (lf 9372026971011221946454) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1744981) (lf 7969732118148251156512) (lf 1744981) (lf 1744981)) (lf 16577650871)) (node (node (lf 88521223397525) (lf 774711499716657192) (lf 88521223397525) (lf 88521223397525)) (node (lf 12550758555) (lf 7231844327605877866504) (lf 12550758555) (lf 12550758555)) (node (lf 123709622493337) (lf 972870984980430890) (lf 123709622493337) (lf 123709622493337)) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309887) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 18144022470681) (lf 112161460944936) (lf 18144022470681) (lf 18144022470681)) (node (lf 96114251522628260181950494) (lf 7231979435594699227144) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1826911) (lf 891817186803892286) (lf 1826911) (lf 1826911))) (node (node (lf 112709673787525) (lf 3391859) (lf 112709673787525) (lf 112709673787525)) (node (lf 100617059377319) (lf 8412670159695316156468) (lf 100617059377319) (lf 100617059377319)) (node (lf 57729259987013) (lf 855760901994168332) (lf 57729259987013) (lf 57729259987013)) (lf 7047258181)) (node (node (lf 1220629) (lf 9371648634557661675544) (lf 1220629) (lf 1220629)) (node (lf 26941055082509) (lf 1080989262411497544) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 720658410730946582) (lf 14966989007) (lf 14966989007)) (lf 15772475599)) (node (node (lf 48930482233353) (lf 8264898035527627112476) (lf 48930482233353) (lf 48930482233353)) (node (lf 3557187621) (lf 9372026976508780085344) (lf 3557187621) (lf 3557187621)) (node (lf 52232641470535) (lf 8191246169420499304480) (lf 52232641470535) (lf 52232641470535)) (lf 3383707))) (node (node (node (lf 4630585349) (lf 3342667) (lf 4630585349) (lf 4630585349)) (node (lf 1335331) (lf 8412553061706957799468) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 8191291192222633558024) (lf 5033730115) (lf 5033730115)) (node (lf 140202833862875) (lf 999906876395864132) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 385035) (lf 3539327) (lf 385035) (lf 385035)) (node (lf 26940786663433) (lf 128654940913716) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874249) (lf 6125012668180596998164) (lf 57729796874249) (lf 57729796874249)) (lf 15504007367)) (node (node (lf 117108525670547) (lf 8264952076524132401176) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 9371972922318135263308) (lf 4228259887) (lf 4228259887)) (node (lf 101553901283135817486237712) (lf 8191246163922941165590) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 62129454063665)) (node (node (lf 972861642219094152) (lf 8633895967397272535068) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105015642742935) (lf 5903588682303826657288) (lf 105015642742935) (lf 105015642742935)) (node (lf 122609976631495) (lf 792723701350400036) (lf 122609976631495) (lf 122609976631495)) (lf 3178773))) (node (node (node (lf 73735) (lf 3277145) (lf 73735) (lf 73735)) (node (lf 55528357437477) (lf 8855392013067104190508) (lf 55528357437477) (lf 55528357437477)) (node (lf 55531042086981) (lf 7674512144379207122956) (lf 55531042086981) (lf 55531042086981)) (lf 1585320401457315920)) (node (node (lf 3288473613) (lf 1144013269854748683) (lf 3288473613) (lf 3288473613)) (node (lf 92919941079177) (lf 123157516910646) (lf 92919941079177) (lf 92919941079177)) (node (lf 129207314768067) (lf 7969732111551181389844) (lf 129207314768067) (lf 129207314768067)) (lf 57731139051561)) (node (node (lf 30238650343447) (lf 7822338305145354944536) (lf 30238650343447) (lf 30238650343447)) (node (lf 3288703017) (lf 139652204838996) (lf 3288703017) (lf 3288703017)) (node (lf 6107603027) (lf 7969759136447480545306) (lf 6107603027) (lf 6107603027)) (lf 135255098540210)) (node (node (lf 119859250954395) (lf 8486511165991677591580) (lf 119859250954395) (lf 119859250954395)) (node (lf 335897) (lf 5903633718300100444168) (lf 335897) (lf 335897)) (node (lf 48934106603545) (lf 8191246172719034187814) (lf 48934106603545) (lf 48934106603545)) (lf 3490077))) (node (node (node (lf 92919001391241) (lf 3514795) (lf 92919001391241) (lf 92919001391241)) (node (lf 125905692565637) (lf 131952938975276) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687899719) (lf 720652913172807692) (lf 56630687899719) (lf 56630687899719)) (lf 7181492323)) (node (node (lf 14027202705) (lf 15436144742) (lf 14027202705) (lf 14027202705)) (node (lf 102815948431523) (lf 125356808634426) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 7969885233938512265236) (lf 112713566560397) (lf 112713566560397)) (lf 925797)) (node (node (lf 963870385950048390) (lf 8412724187497681911832) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1080961228892078224) (lf 123159932829786) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1531272257522515988) (lf 7969759139746015428640) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 210015244697662)) (node (node (lf 10537361549) (lf 8855211866882985787432) (lf 10537361549) (lf 10537361549)) (node (lf 855786745484361882) (lf 720650714149552136) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123159866687640) (lf 7305793455477668479024) (lf 123159866687640) (lf 123159866687640)) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3547567) (lf 1597573) (lf 1597573)) (node (lf 2214830097) (lf 117659019165736) (lf 2214830097) (lf 2214830097)) (node (lf 105015844192430) (lf 8191210127429340741640) (lf 105015844192430) (lf 105015844192430)) (node (lf 69825498701911) (lf 936853183077679166) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 112710479093893) (lf 3539315) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005875298467) (lf 117659824472116) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453641) (lf 8191246158425383026700) (lf 44535120453641) (lf 44535120453641)) (lf 125909316706469)) (node (node (lf 46732801122323) (lf 6862963498122637312024) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318390292621) (lf 1080992560946430024) (lf 97318390292621) (lf 97318390292621)) (node (lf 1695947) (lf 8191102048734865047574) (lf 1695947) (lf 1695947)) (lf 17114652879)) (node (node (lf 84122774184073) (lf 8264916049926136627228) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170917) (lf 128658162139236) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038939215151126) (lf 7969930276531855818784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260681))) (node (node (node (lf 4630814725) (lf 3342673) (lf 4630814725) (lf 4630814725)) (node (lf 11208532131) (lf 918828887084433452) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 999873891047030792) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099727) (lf 8191327255104513048646) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 647215) (lf 810731504870522904) (lf 647215) (lf 647215)) (node (lf 57727112241161) (lf 8264979114614571089974) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 7305604288900155785236) (lf 1663051) (lf 1663051)) (lf 16577781927)) (node (node (lf 99516071190661) (lf 9371756720948718764056) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702699) (lf 131955086458956) (lf 11879702699) (lf 11879702699)) (node (lf 132506252353743) (lf 6051252716781923729434) (lf 132506252353743) (lf 132506252353743)) (lf 974947)) (node (node (lf 32437673631771) (lf 1008892084880998428) (lf 32437673631771) (lf 32437673631771)) (node (lf 855784546461073558) (lf 6493884492663606050824) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976533143) (lf 8191246171619522560036) (lf 122609976533143) (lf 122609976533143)) (lf 3227927))) (node (node (node (lf 1122439) (lf 3473755) (lf 1122439) (lf 1122439)) (node (lf 88255274378863047984037892) (lf 8855419034664868462636) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182403) (lf 7969669056758351577100) (lf 125908377182403) (lf 125908377182403)) (lf 123710025179345)) (node (node (lf 3288604689) (lf 126452897726536) (lf 3288604689) (lf 3288604689)) (node (lf 96768366002340) (lf 126456051843126) (lf 96768366002340) (lf 96768366002340)) (node (lf 1053962173263995074) (lf 747678908983590932) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 1925227)) (node (node (lf 84023517438318590189256710) (lf 8412670144302153367576) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 91882494582086001678942224) (lf 8412724221582542372950) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916739) (lf 7969849208440028119066) (lf 14295916739) (lf 14295916739)) (lf 8523800631)) (node (node (lf 18143888236565) (lf 8634103132980131954716) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 8191029983444245594120) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287332425) (lf 7231979454286396899370) (lf 53332287332425) (lf 53332287332425)) (lf 3244321))) (node (node (node (lf 756688309476966532) (lf 3457381) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 8412490009117514285188) (lf 8412535051706494795828) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217821735768226848774) (lf 7969741114352389636108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15772459235)) (node (node (lf 1812111379) (lf 16107044875) (lf 1812111379) (lf 1812111379)) (node (lf 129204361715875) (lf 131953878499386) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362968260748) (lf 7969903248337021779988) (lf 114362968260748) (lf 114362968260748)) (lf 827437)) (node (node (lf 1677910037) (lf 9371954879332323426328) (lf 1677910037) (lf 1677910037)) (node (lf 3959873587) (lf 128657491050586) (lf 3959873587) (lf 3959873587)) (node (lf 119311307530437) (lf 8191147090228696973344) (lf 119311307530437) (lf 119311307530437)) (lf 17114783935)) (node (node (lf 720662262378037388) (lf 819747495990444072) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1482925) (lf 8191093033839028895752) (lf 1482925) (lf 1482925)) (node (lf 1558297154224275530) (lf 7969885249331675054128) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3309873))))) (node (node (node (node (node (lf 548869) (lf 3522869) (lf 548869) (lf 548869)) (node (lf 2080595991) (lf 918826688061177896) (lf 2080595991) (lf 2080595991)) (node (lf 4228341815) (lf 747672311913824264) (lf 4228341815) (lf 4228341815)) (node (lf 122610245066907) (lf 7305793463174249873470) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 614411) (lf 3506535) (lf 614411) (lf 614411)) (node (lf 88858040197222780681601030) (lf 9371783757939645825076) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 963883583311200390) (lf 7674638245168773726220) (lf 963883583311200390) (lf 963883583311200390)) (lf 15504007331)) (node (node (lf 14161191059) (lf 6862891440528599253016) (lf 14161191059) (lf 14161191059)) (node (lf 1053944578930204834) (lf 1026937269984591944) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 5436465223) (lf 5903651740395191353366) (lf 5436465223) (lf 5436465223)) (lf 16175161519)) (node (node (lf 48929945346057) (lf 9371972893730832941080) (lf 48929945346057) (lf 48929945346057)) (node (lf 12550856883) (lf 8634103170363527299168) (lf 12550856883) (lf 12550856883)) (node (lf 118761551708308) (lf 855771897110446112) (lf 118761551708308) (lf 118761551708308)) (lf 3195139))) (node (node (node (lf 1597587) (lf 3260743) (lf 1597587) (lf 1597587)) (node (lf 123705863938201) (lf 128654135607336) (lf 123705863938201) (lf 123705863938201)) (node (lf 516145) (lf 8191237149027105013768) (lf 516145) (lf 516145)) (node (lf 69825364418591) (lf 7969885260326791331908) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 918828891648401540) (lf 3416479) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8486322024707295297670) (lf 8486529193584326639668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 7010438369321756573716) (lf 57729796874309) (lf 57729796874309)) (lf 15369535652)) (node (node (lf 46732801187861) (lf 8412490000317058220056) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318390243469) (lf 116561923440716) (lf 97318390243469) (lf 97318390243469)) (node (lf 53331750395977) (lf 792716004769005590) (lf 53331750395977) (lf 53331750395977)) (lf 1144046262452601006)) (node (node (lf 88520954912905) (lf 8264952078723155656732) (lf 88520954912905) (lf 88520954912905)) (node (lf 4228309031) (lf 131956831289446) (lf 4228309031) (lf 4228309031)) (node (lf 119311441748119) (lf 6494001601647080685604) (lf 119311441748119) (lf 119311441748119)) (lf 3244301))) (node (node (node (lf 10000375941) (lf 3490133) (lf 10000375941) (lf 10000375941)) (node (lf 12013854883) (lf 7822338316140471222316) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 6124985642184786214924) (lf 14161633475) (lf 14161633475)) (node (lf 1144037465621479630) (lf 972891875701358672) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 1433735) (lf 10470088732) (lf 1433735) (lf 1433735)) (node (lf 7046766629) (lf 112162400469046) (lf 7046766629) (lf 7046766629)) (node (lf 113813212455107) (lf 6125039689778361270292) (lf 113813212455107) (lf 113813212455107)) (lf 57731273498697)) (node (node (lf 6641530511650192507012) (lf 7822257240352062128152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12819226795) (lf 8486529211176512684116) (lf 12819226795) (lf 12819226795)) (node (lf 1080987069898670284) (lf 7231844337501482516506) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1666396739890462770)) (node (node (lf 85232590957989897410068490) (lf 8043735265026314502172) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9076653868811560468630) (lf 5903624711100845686792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798002144061571222) (lf 7305703377987562766374) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3244315))) (node (node (node (lf 40133852209157) (lf 3277151) (lf 40133852209157) (lf 40133852209157)) (node (lf 125905692565667) (lf 8634103141776224976940) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276964839618) (lf 7305604284502109274124) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 123709958062240)) (node (node (lf 11879456909) (lf 1144031962157006934) (lf 11879456909) (lf 11879456909)) (node (lf 1400875) (lf 112162668904506) (lf 1400875) (lf 1400875)) (node (lf 44535388921869) (lf 7969786154746709934100) (lf 44535388921869) (lf 44535388921869)) (lf 15772246187)) (node (node (lf 118207768879251) (lf 8265105198911463276568) (lf 118207768879251) (lf 118207768879251)) (node (lf 132503030833321) (lf 126458199326806) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569923) (lf 7969930273233320935450) (lf 14698569923) (lf 14698569923)) (lf 17114783927)) (node (node (lf 1279039888305635340) (lf 128653330300956) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12819325099) (lf 6125039683181291503624) (lf 12819325099) (lf 12819325099)) (node (lf 123709622509781) (lf 7969885246033140170794) (lf 123709622509781) (lf 123709622509781)) (lf 3211559)))) (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (node (lf 6375596055) (lf 7822338313941447966760) (lf 6375596055) (lf 6375596055)) (node (lf 8523341879) (lf 7674638242969750470664) (lf 8523341879) (lf 8523341879)) (node (lf 122060489244826) (lf 7674737351848366751806) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 81000833945388945089052676) (lf 3457393) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 88859811120685952352403462) (lf 8412634130898297126964) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8486466157489704943750) (lf 7305766414088694906892) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1876069)) (node (node (lf 12013756563) (lf 8633778871607937433624) (lf 12013756563) (lf 12013756563)) (node (lf 26941055131661) (lf 14362001480) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 8191048005539336503318) (lf 6375989319) (lf 6375989319)) (lf 17114734799)) (node (node (lf 1677893641) (lf 131951596797976) (lf 1677893641) (lf 1677893641)) (node (lf 12550824083) (lf 126458870415456) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 882793494874718240) (lf 1761367) (lf 1761367)) (lf 3293443))) (node (node (node (lf 872488965) (lf 3457353) (lf 872488965) (lf 872488965)) (node (lf 123156108116120) (lf 6863008545114027376684) (lf 123156108116120) (lf 123156108116120)) (node (lf 175926021586976) (lf 8191246156226359771144) (lf 175926021586976) (lf 175926021586976)) (node (lf 105785658223678075989245982) (lf 936856481612562500) (lf 105785658223678075989245982) (lf 105785658223678075989245982))) (node (node (lf 385041) (lf 3441023) (lf 385041) (lf 385041)) (node (lf 22542605918217) (lf 9371972909123995729972) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 675621314945531924) (lf 57729259970569) (lf 57729259970569)) (lf 13208400238713586335782)) (node (node (lf 86321931657363) (lf 6862999526919656341528) (lf 86321931657363) (lf 86321931657363)) (node (lf 1433647) (lf 8634103159368411021388) (lf 1433647) (lf 1433647)) (node (lf 53331750363153) (lf 8191210135125922136086) (lf 53331750363153) (lf 53331750363153)) (lf 7584161873)) (node (node (lf 720660063086346376) (lf 9371756723147742019612) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642841255) (lf 139654083887216) (lf 105015642841255) (lf 105015642841255)) (node (lf 135804250415303) (lf 7010555471708161441828) (lf 135804250415303) (lf 135804250415303)) (lf 3260687))) (node (node (node (lf 13221666949) (lf 3424599) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 112161729380396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 46734412161093) (lf 7231790286609372577804) (lf 46734412161093) (lf 46734412161093)) (lf 53332690018385)) (node (node (lf 1187857) (lf 954862086109429812) (lf 1187857) (lf 1187857)) (node (lf 57727649128457) (lf 119858981978166) (lf 57727649128457) (lf 57727649128457)) (node (lf 129206375243971) (lf 7674566191972782178324) (lf 129206375243971) (lf 129206375243971)) (lf 57731273269289)) (node (node (lf 7822230220957683957892) (lf 963853888912949272) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1564847) (lf 126458065109076) (lf 1564847) (lf 1564847)) (node (lf 1080987069898653840) (lf 7969741122048971030554) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1859795)) (node (node (lf 120409073868947) (lf 117658213859356) (lf 120409073868947) (lf 120409073868947)) (node (lf 434217) (lf 7674512142180183867400) (lf 434217) (lf 434217)) (node (lf 1777753) (lf 7305766428382346068006) (lf 1777753) (lf 1777753)) (lf 3375389))) (node (node (node (lf 79791760605869320014209030) (lf 3408225) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 99517145063557) (lf 126455380754476) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 7231844329804901122060) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1859683)) (node (node (lf 14026940553) (lf 1144037459715145824) (lf 14026940553) (lf 14026940553)) (node (lf 90068884532267569981440010) (lf 119859250413626) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5167947789) (lf 8191210134026410508308) (lf 5167947789) (lf 5167947789)) (lf 876645)) (node (node (lf 963853893275631750) (lf 8265123213309972791320) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1080961229026328744) (lf 139652339056726) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 46734814781461) (lf 6494001599448057430048) (lf 46734814781461) (lf 46734814781461)) (lf 1144050110474928310)) (node (node (lf 88521223397517) (lf 7527046293573482151976) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911276715) (lf 7305631303900850290696) (lf 105015911276715) (lf 105015911276715)) (node (lf 123159866687700) (lf 7969849220534656024624) (lf 123159866687700) (lf 123159866687700)) (lf 3326247)))) (node (node (node (node (lf 1106053) (lf 3350935) (lf 1106053) (lf 1106053)) (node (lf 2214846493) (lf 8412670153098246389800) (lf 2214846493) (lf 2214846493)) (node (lf 105015911309487) (lf 7305766411889671651336) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690034775) (lf 7969903271426765963326) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 95118293082253) (lf 3424627) (lf 95118293082253) (lf 95118293082253)) (node (lf 127005338443943) (lf 8486457135990288580660) (lf 127005338443943) (lf 127005338443943)) (node (lf 40136939708425) (lf 7969876222341210996748) (lf 40136939708425) (lf 40136939708425)) (lf 57731139018789)) (node (node (lf 15944596496403) (lf 8264898033328603856920) (lf 15944596496403) (lf 15944596496403)) (node (lf 3288703013) (lf 15301640264) (lf 3288703013) (lf 3288703013)) (node (lf 1712335) (lf 6125057705276382412822) (lf 1712335) (lf 1712335)) (lf 15772475567)) (node (node (lf 5972959257) (lf 8855193845887406506012) (lf 5972959257) (lf 5972959257)) (node (lf 3557187605) (lf 139653010145376) (lf 3557187605) (lf 3557187605)) (node (lf 65427317907527) (lf 891800694129475616) (lf 65427317907527) (lf 65427317907527)) (lf 3178761))) (node (node (node (lf 1409392645) (lf 3178833) (lf 1409392645) (lf 1409392645)) (node (lf 2617548835) (lf 8855274919476792344620) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 936823496263729160) (lf 5033746499) (lf 5033746499)) (node (lf 123710025162959) (lf 7969930297422576746566) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 385031) (lf 9060286475) (lf 385031) (lf 385031)) (node (lf 57727649128487) (lf 131953475846196) (lf 57727649128487) (lf 57727649128487)) (node (lf 57730333745161) (lf 6493947549655459119124) (lf 57730333745161) (lf 57730333745161)) (lf 15504007335)) (node (node (lf 117110136283283) (lf 8412526029114077249560) (lf 117110136283283) (lf 117110136283283)) (node (lf 3154468903) (lf 126457528238156) (lf 3154468903) (lf 3154468903)) (node (lf 101553901350691461298454544) (lf 7969903249436533407766) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 1657386792259289136)) (node (node (lf 972865490711134344) (lf 100066027552796) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 135802505322663) (lf 6051162634893771505672) (lf 135802505322663) (lf 135802505322663)) (node (lf 122609976631447) (lf 7231979450987862016036) (lf 122609976631447) (lf 122609976631447)) (lf 3227925))) (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (node (lf 55528894308389) (lf 116559775957036) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 7969660049559096819724) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1585320401457315872)) (node (node (lf 2214731785) (lf 100064618414134) (lf 2214731785) (lf 2214731785)) (node (lf 97318121824393) (lf 8634103147273783115830) (lf 97318121824393) (lf 97318121824393)) (node (lf 981897982156300482) (lf 8191093040436098662420) (lf 981897982156300482) (lf 981897982156300482)) (lf 62129453998121)) (node (node (lf 47830836387863) (lf 112160387203096) (lf 47830836387863) (lf 47830836387863)) (node (lf 3288702993) (lf 8412697199984778100822) (lf 3288702993) (lf 3288702993)) (node (lf 6107619411) (lf 7969786158045244817434) (lf 6107619411) (lf 6107619411)) (lf 2023543)) (node (node (lf 981886983818403986) (lf 8634085118581622439964) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 7010438362724686807048) (lf 1531963) (lf 1531963)) (node (lf 53332287348809) (lf 8191327237512327004198) (lf 53332287348809) (lf 53332287348809)) (lf 3522845))) (node (node (node (lf 6198790635083801870468) (lf 3539297) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229436549) (lf 9372026947921477763116) (lf 125906229436549) (lf 125906229436549)) (node (lf 98530627489893313900199942) (lf 7010501415318493364236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 6913024067)) (node (node (lf 7674638256168252833928) (lf 15704580202) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129204227498147) (lf 9371972912422530613306) (lf 129204227498147) (lf 129204227498147)) (node (lf 114912724033677) (lf 8191246162823429537812) (lf 114912724033677) (lf 114912724033677)) (lf 925773)) (node (node (lf 1253401) (lf 8486511163792654336024) (lf 1253401) (lf 1253401)) (node (lf 1466419) (lf 8855464095949909688410) (lf 1466419) (lf 1466419)) (node (lf 12544182333624451366932) (lf 7305703374689027883040) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1720444884563509310)) (node (node (lf 88521223348365) (lf 94569274638376) (lf 88521223348365) (lf 88521223348365)) (node (lf 1532085) (lf 6125057697579801018376) (lf 1532085) (lf 1532085)) (node (lf 123159866671256) (lf 7674728336952530599984) (lf 123159866671256) (lf 123159866671256)) (lf 3260715)))) (node (node (node (node (lf 1204359) (lf 3195205) (lf 1204359) (lf 1204359)) (node (lf 6509830173) (lf 119858042454056) (lf 6509830173) (lf 6509830173)) (node (lf 139650796044470) (lf 855758702970912776) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332690001951) (lf 8191327250706466537534) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 112711552835717) (lf 3252619) (lf 112711552835717) (lf 112711552835717)) (node (lf 127005875364007) (lf 119858847760436) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 936825695286984716) (lf 57730333745223) (lf 57730333745223)) (lf 15369781444)) (node (node (lf 29139004497941) (lf 7822194189957278826520) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 15704342600) (lf 11611234469) (lf 11611234469)) (node (lf 14966972615) (lf 7969759134248457289750) (lf 14966972615) (lf 14966972615)) (lf 17114652847)) (node (node (lf 119307280507029) (lf 8412490002516081475612) (lf 119307280507029) (lf 119307280507029)) (node (lf 12148170901) (lf 131956697071716) (lf 12148170901) (lf 12148170901)) (node (lf 103367511405016791359471638) (lf 936836690403262496) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293449))) (node (node (node (lf 9463472261) (lf 3375445) (lf 9463472261) (lf 9463472261)) (node (lf 11476967587) (lf 1026915279751938092) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 5534689831825006821388) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612375) (lf 972886378143219782) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 81605370723245044590002182) (lf 954846692946640920) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288670245) (lf 8412553067204515938358) (lf 3288670245) (lf 3288670245)) (node (lf 58829979623499) (lf 7453178241490100633620) (lf 58829979623499) (lf 58829979623499)) (lf 15503777959)) (node (node (lf 117108257235077) (lf 6863008534118911098904) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702695) (lf 139651667968076) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353741) (lf 6125039693076896153626) (lf 132506252353741) (lf 132506252353741)) (lf 974931)) (node (node (lf 32437539397651) (lf 1026906483658915868) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107989974220161190) (lf 7305541231908302716936) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 135804653068439) (lf 7969903257133114802212) (lf 135804653068439) (lf 135804653068439)) (lf 3277079))) (node (node (node (lf 1237127) (lf 3490139) (lf 1237127) (lf 1237127)) (node (lf 88255274414891845003001860) (lf 119858310889516) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377247941) (lf 6125012663782550487052) (lf 125908377247941) (lf 125908377247941)) (lf 123710025179297)) (node (node (lf 5436088337) (lf 1105992) (lf 5436088337) (lf 5436088337)) (node (lf 792726454291169416) (lf 128655075131446) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1053962173398212802) (lf 7969759133148945661972) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 7181262891)) (node (node (lf 84023517546404981246148614) (lf 8486457120597125791768) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 97318524526761) (lf 8855446079352376918102) (lf 97318524526761) (lf 97318524526761)) (node (lf 14295916691) (lf 8191210137324945391642) (lf 14295916691) (lf 14295916691)) (lf 7986798679)) (node (node (lf 18143888236557) (lf 8855464061865049227292) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814629418) (lf 675614717875765256) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332287332377) (lf 7674701312056231444522) (lf 53332287332377) (lf 53332287332377)) (lf 3178789))) (node (node (node (lf 756688309946753158) (lf 3359079) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 8412526037914533249156) (lf 100067638165556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98531217821735768159698950) (lf 747674510937079820) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 15369789635)) (node (node (lf 1812127763) (lf 17046757502) (lf 1812127763) (lf 1812127763)) (node (lf 129205167022243) (lf 139650460008506) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713499443340) (lf 7969930269934786052116) (lf 112713499443340) (lf 112713499443340)) (lf 630829)) (node (node (lf 18143619768329) (lf 8486529178191163850776) (lf 18143619768329) (lf 18143619768329)) (node (lf 12282405043) (lf 131956025983066) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530389) (lf 792721502327144480) (lf 119311307530389) (lf 119311307530389)) (lf 17114587327)) (node (node (lf 2214846491) (lf 100066832859176) (lf 2214846491) (lf 2214846491)) (node (lf 1482909) (lf 738665112659066888) (lf 1482909) (lf 1482909)) (node (lf 1558297154224275482) (lf 7969903263730184568880) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3326257))))))
set_option maxRecDepth 524288 in
private def p38098 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8ba247c063091d3dd615a8f748f931f241774f818c8e19243fbc5610c251f263fb87c8902b21a440a4f7581b23e023f6cf750fd93d161d58f0a906b205c41a4ea780863a9a3ecc51709f91e3e00a878f0fd91ea606e80871e8a194c3ec87a89f7303ec0bc815a9f6f009c237407b80ba01ea7dac103005539e60218e789f6705940894fb1847a09f23f9c7f305dd3ebe0228e688f5f0d2439540bf8f5e02fa7a2c5051e893eb607a8fab8a2603327d4c0f50fcb145406647bd8fca02423d6c055017e01543d487ad1146227c3cb87bd00d2056c15483a505413e9e0428f469f4b20843cb4fa38f8a208a790cf21017d3bfe19b8efe9f4303d47cf4833914a20ca7cfc33d01993e7602a80bf0f52228c3cb806d000a3c027cdc36901993c8e05f8f2302b9209605f87a90f5a228c44f8797104a01ac00384769f330ed42124f9780c20cfc0664f918412020c7c84f958c9a14da7c9c3ad1e153e4607f83ad1e8d3e3e01780908f170364285878a9f17141402a84371f153e3602a8f8b893a11e27c4c0bf0f5a1e6c03647b38f6602fa7c3c05502fe05727c2c79b10751e2e16784a300aa1e2a7c1c7a9017d3c0678082889f0306147854895914e22543a349fb881a27ea7bfc055055e00cc0344f7d82fe035c15a83331e153dee32885369e17015479588690fda0a1c00780051e153cae02a879f0f823caa790cf2105193c3e79287c68f0f005405f8f0f0f0d1fe643487f89ef30d0c3954f7780be16b40b7482b902e20aa7bac8690f951f963f280be9ee708fc13c47ab8f5602fa7b8c0e706d93dbe3cd87a685d70f741754f6d8aae185c2ff4ef580c23bd27b5c34108413da604282ea9ecf22b4405c8a710151fde44687f69ecb0d2c2104f4381ce0c9c7a1478f90d21e3a7b1c33f05413bd619f8ef49ec322b442cc8a710b11ec63d880be9ebf214c43a88b29083229c4204f5d852a0efa7adc299077d3d663ad861d0eed3d5e1be841307c13c6e0728f1a9eab068403e4f5394be188452c4f518a2e03327a7c5230c8d3d36020807c8f23038c3c847f3817e3c3c3f947f191461fc27a5c65d0b911fa644f87e89e931f743cdc89f0f353d1e02b80bf1e46058a7a2c0e1017d202645588089dfb03cc33182328f4b22943d248a99dfa0d723cac79511521dda7a1c04901453cd6042805904763cd417687e71e8322943f94f219e421fa278ec0591e691f963d488a30f451e4601f80a28f0b1f943f687850f221e5c4148f1c9e7f1eb405f478b817e1ea43d687850f161e5c4128f1d9e3a01b279ec89f10493cee32385c29e731fb443488289e6f146c3254f3584760a22799c4370b3211fa798c1851df53a660208e989e5f010c7364f2d80ae03641658185017e1ea43d687850f161e5c3de8f2b80d2000c0ad4f298a220332793cf23017d3c7e78f80be9e4b227c3de4f238f7a3c8644f87ac9e3f1ebc74a815a8ffb1e443fe4f1d800e11e278dc1f71df11ee645187b89e33015c01980d702fe3bee03480bf1df61e5a78bc88d0f913c1e78387e49e2b081c0ad407980ba01e2789c8a30fc901de02e80768f8b22943e2482191462082788c0bf0f8a3c3e45287aa8fb31e143ec82229e1b04040b647bf8f7e22343f54f0b82b601a4784c7b91e0f228c3cb425b873200ec12d4f058f221fb2781c34b07853c063f680bf0f221ec2141c347060909ee13d801b05053bfe11d82869dfb02fc3fd8efb91461ea277cc04701453bde030834b1deb08f4150407d80ba01f2447c061069608f415147938f26223a779c6150cd13bc600e8eef805209e2776c0451cd93bae29284f89dd3147c3324247848e09243aa4ee782d20f0a772c0990a013b8e0e081e49003229c4004ee189a213f276fc0f304613b763af84750b353b6e21080cb0c913b66748802a9daf195c2a988711dab210c2ba4ed38eba1dda768c6551d9f2104453886e9d9b15642f48ecb8276161a44bc8970e8d3b263e988439142210a763c10f0ea93b1641f88579156215a761c0f106d93b062cd883f109722ac4254ebf9d7a1d52401c8a110053af601280270d193aee1268eb986920c0a75bc34706013ad61a283029d67117c27c454f89a213e22a3c547018a153a758c5d31d5f154c2b94ead8032009c2344eab847e0c7c1804ea98b7a16d40894ea780ba03b416c80769d4b146422084de9d47066c750c101028d3a7e74f8c33093630b274fce9d186e127c6154e9d896212646184e9b80c612243b484869d33017407581a700f13a5e4138e95911a1efa749c0c900553a4612082430ea917163b485c500c614642444e8f80c614642434e8d8a36137a745ca7507f22bf2744c0eb034208b2743c73b06863a1629180cc9d07041c2b54e818e921d3c2e34e7f81d601740d6807890c7228c4314e7d818208c273dc6610a2a153273cc05d01da0b6403d4e7781e20dc241bc821114620da2e5c5cb0e96171273ac2710d4d39ce2e385c50ed239c2733c43b1ccd39c62898e6f80c610e42444e6d80ba03bc03d4e6b8cc214543234e6980ba03bc03c4e6789e2144426b4e658a26121a731c27704d200aa730c3490609397e122830090f3229c43c4e5d8ea61d2c14c83c29cb71afc7284e59915622a272bc11103a539562ae855f0055394e1be840707bd39461228345054d393e30b85570bf93936294852d1659) (ReplayFast.packedGroup 6 0x436621d8468a1af186432b50d58ab6161a869c4d1209d43462ad858aa19f10341f150cd8ab6117c2c550cb82d243263b685cca18f0dfc85b50c58eda0f022c4c5590b11430e3a786a10d3e014421e8468a18315642c350bf86fe0e8a85ec4d10c2542ee22f86a4a17314fc33650b78eda05a41e050b590862032859c4d10c1942c602686a6a15f1a0434f50ad90821874855c86f0ca942a63b681690bd2171a853c1cd0c1d4296340802aa147155476aced510b542861a38420a13f207c41c509d8286162a84dc6810cfe00aa84cc5250ca9425e2ad860c9f370d847cd5095845219a2849c7110e1e033411490918a8a19a2847c711019908a611480cca11b0d3c39241e9824e07a2845c8090f9d422633e86a087cb0dec1f25087843e079a842c5150a8a0332841c51d0e4942062aa8602a0ff0d1c1f98424a0fb01644148f3d1e0a3cfc0058288a0f703940665079803209e283bc6af20eb22144495073809602926afc3dd082934be26d84df1a1f10ec2804d0b9a16081c6974d0b9a1e342c1078d5e9a1f083410482111a1d406e079901a9a5f082c1048d2ea0e30b3c837c437094641b623c906b9f4a01b272bc51f0b6a395c30382290c8541a607987e4a0cf015c2cc88a11d2e058a44fc03700ae034c833889f0f721e8a833c1e30119419601a80d9059e12bc0365063806a125c23c90619f4a01aa82fc3430e72417628b8724a0b704247df50598c7a415e2b0860ca0ab04240e84e578c0e395a829c3a902b5403e046900f04454146087838103a1413e2b086310c1941360b681750b5a06e2825c10303da0742824c1d103aa04443064fc58d163f1235dc6b50d761d52823c68d0ea9411631c8664a08711142218754a08320ac23b503f87fe05223f9c08506720f743f9503d9e820bba81dcf07051140e61d680fb1dfe1efc0ad503785723bfa81acf7d08d140ce2898488a06315642c2502f846e3dfc7838286a05b14842445003a0060a2a815cf13204140a63b286390f01409e33e869ea04b10041b6502386860db2810c3a71dfd407e02f80cca03b032c2a4501b8cc208c280cc3dd0412071280bc3411f511f8e11c82ed0fc6097280ac0ed00f1404e0808174a023017c7e3500f8f4a1f6a806c04300f5402e7be846ca0130a2400984789fd3148c7f450078872121a742c34f1d093ff628f8ffca00b19f437550039e7211f2095c08d02561ede3db87a6a0030eac78a8fff8f7e0a327fec5bd09193d267a482229fd31dfc7f44ffb87563c527fcc37b07bd005674a80149fef10e42d484869feb10e42344ff3805211aa7f6c8310f661e5c4158fec9fe312cc0374fef9d2209f27f6c06d000e11da40bc2890fde205c36d4feb8b32058a7f4c34f0e513f9e1d2841c9fcb1bac33e868b05013f8e21c848e9fc31dfc3254fdf9d220a027eec79b00d93f6e2908e6e9fb31dfc2104fd7869e10727eac34f01993f4e080816c9fa30d3c7e7c52101993f363f4883a9f8307e40514fb98efe0d3c2114fad87563e4677f87bf1e293e3e42988989f1b1ee478a40e381c601ea7c3c3d708393e0e07484f7014d3df621f843d0ea91fd60348f091e291f8e3f187f4878b07841e24f7b90e6195279ac0f30a913cce02180789e4301240fc8fc08f9305bc3b683be878b03f43e443bd877a1d341e24f19851a3ce423c47ad80c21eb23dec0810f793c0602c8f009d3b016479048ab808201e23c5c0870f151e1602d8784914f080478c45c58b8a171a3e4c3390f910bae04282ea914b14247bd48a386763e42450c50d1e65227e1008fb8913b018c7d6489b84023e1a44bc2011ef922462838f8c911b02047c7488b866e3cd2444c4b31d3901b602a806c80d30154034406b80aa01aa037c05500dd071604181c4850f0164143409181020242176c08505d9071e04181c688f7016c23d447980b611e2046c0810119130e04384c288ef016c23b447f80b611fa23ec05b08f90a2e02c828a851f0164147428980b20a22146c0590519058e02b816282bb015c0ae415f80ae057a0b0c05702c1056e02b815a8983021c260408f8102023a049c08101250bbe04282ee898b021c26248839142225a43dc8a11105213e450884e90eb228443d47d1914e1f423c4c89f0f111f8e44f87e28f6f227c3db483191463e0a3c1c8a30f05207645188309037207440d4813903a204a403c81d100d1f5e40e87d690e721d4439485f90ea217a429c87510a5211e43a88468fab21d43ea488591222212417c891105d21f6448887c8f1b22ac3c6487f915621fa40bc817111521ae40b886a907b205c41e486990d22222433c88d10cd21564468854903f229440f47e1914a1f823a3c89d0e8d226644d8746912722643a3478d91261d1a00ac78d00291e263c480148f071e0c00a4eff80b23bfa78ac0ff00ae3c527b1c0611ec539960318e649cf703cc73d4e5b80c2396a150c06105410a9e03082a68547018415142a580c20a92244c063091105b602f816c82e7017c0b9417580be05d203fc05d00fd05c602f817082df017c0b7448b80c6122a246c0630919121e03184869d1f11047474fcb808a39fa728c0611ca13f2601f80e300f13f1e1a78f509e1b017c0cd8f0c9f8b1a240154fc381ca08b27e0c0e50656028a7dfc05f034205b23e4c08504120f743e481c49f7b198c2a64fbb8cbe)) (q (ReplayFast.packedGroup 6 0x487e5e88185195948762ea85d91689486e0228078a43315542b95217908221bc32d52158aa21732909c60903a548462878f22a41f0f9c755520d84020374791513d9ed21fe489e520b874a43da904ce9708fd481e2b58754a40b078c0ee8c68a40717b41165201841e16640ae51ff89e2399c86a8468a3fb47f425484af1c7547f671284b51c5147ee194836ca3f31db41e351f7803e07c41f481d0811f00dc069808ea3eb1a7c5f8c74f0b152fbe2ac858a97db2fb45f8849117dd475624d91d4a3e70eb444b51f18c5221ac3e151ef8f4a02428f6c06300be1d3c8f5c7490b9947a61fd81d2a3cf1d4c3a685cca3cb036415a833310623c8c3cb800300d1478e24f84ab184147868f08e27096e38a28f0c4ad095e38fa8efc4970946128471951dd894212742518e46a3b7007c00b83fd0802051a8ecc23b1e013c7619b8f1ca05f0abc81751438eda450a8d9cc31092630a27bfc7672365362e39e86ac9b13362424e8d8a9e933d247bf51d7a3ae12cc25a8e3ea3af38dc25b8e3aa3ab125461151d38cf61a828e8c74f0e9217225f4cbe9180d473e10f88c6a39b19ec35251cb86763e4a8e4c201187d46f60178efa811f078c0474c6798ce35240f08c7098cf078c0ee8c66a2731ee40ad4bb5840e44e25d9cbb3178e2ec40ef8bc497672ecc5da81e117c12ece0f181dd17651ede0608177046646f2047c08f0f6e04b28e3c3990d3541b6009800520d947162a98edca37b017c02e91bc987b127424d8c3ca0c710cc83151c3843e364a8dfc0c900c6017c32491bf0c8d4706031805f0ab217225eec06300be017461c8bdd0b2630ba8dfc5610b912f560c48bd4a37b32948de818d178706045e151bd80be329402e91bb97aa05f45e34ca58326063c0c28ca4a3730a3c3df8162a36f0ef41e18387084143ce879886ca36b018c030805f1a6a0eac6ea4f7b8eee35be7bd88b29827206c45a4be98556304a5f3cbe7056e2fa2461c2bd059e35ba45cc8c311712f2e6748bcb057a33628d9c06100be10641c383c6a36319ec36151af84fe46b61fe827c9f1f1d7c7c78edca357154c76e8655109621b28d4c82910d21b6a8d3c79d104e127423b800700d546961998f009e8b06147a247858f0a0a228d1c74f0ea6093a8d0c30907f20c0a8cfc433092611da7eecfdd10754676022807c9aff3a4c2444d739afe0ad46b94f9986963e628cdc0c501861dfc39551998876135a303c60703b1465e12382a0a32b17ec0e35193840e03fc0b15191841a03ec0be9052a31f158c8c6c4490ea9462e0cd816ea3130cdc1475187809e11aa8c2c20d02c541662649058a3070f541e889f8a303119402686a4a2cb07cc0a84b3996721bfc53840a1814213f24e4c51d0dc6112426c495d8c7240a42f38daf197245943328f0d076215642e185851ce21ad43aa49379022217c2ff48cf8136231669784fc917f22fc462890b02462722462c11f024e257245fc9371352048454a48b9917222fc09388bc9187233c46181231189233e090811f119d45fe03080cca2fb15648bdc76d0ea945e60b4876d22ef158430684710b9945d686f9004a2e7134427f50d98d421a7c02890d8a2e31db42e1516f8c3217f28b6c1eb1d9215e27dbc0191f6d45ae2f690d4a2d3012c055503ba07601b26d4c3a91b5121d643a880ca2cf10dc3c351658ab218e43b285c6a2c739643ba51619132211c2b9515f8aea211c44c4daf8bce4302641c313061a320a63bcc77061e36ba8aec4bf0bf9456e2aa8574a2a3104c8a85159900e21228abc55b0c2545562ac85e90b0d454e3ce802f00d1454630a8ed2a0df142c837514b8cf61d52636c5eb1971318e6368c629a8b33b40f08c9098db452c66481e118d9318e6318d44a29f18642ff514d9aba360c0ef8c909edf00bc0358f6f111932e631c866698c732e40f18c62a29707740ef8c4ca293078463951478eca1e028a2c345048a0a8a50bcf0902b5283e19f823d05a60a8a504ca17141e1144504473d8e7a1d0c2cd514382d215642c285c70b92147c7375141849609343aa513f90b221bc32b513d810a0cc43d850dda1ba1004052513b8cbe192289cc0ff1e4544de87384dea26b021c2868830a2670cec1088f3e830f061c0b051318c9e18b2897c3f303a144b63ac8774a25703c406651298a421232893c33d0632449611f8300a247009c8818e550291447e88f8c130572372a890c0eb008601da88fc2cd05660b2c603511d8ac616ec2228754a22f017c88b511b89ce138c6275061a0c211da88ccc57030e30fa7b0cf610bfd445e03185caa22b03cc0728c54a227141c24e906b08f94446222910f8d6a1222886c49d08f9442e35f82a69f0b3e1429a408d9ede0232884c3470199441e07d80ff18813c8e02b8f22a20b014401551038d0a44063b58754a1ff0314061877f0e4d0bb61988239061a0bb287ec10902e943ee2d490f98a3e1232238c51908e13c9e1008f2702c143de1f9834708390dd61f98eb6814f039c053436f86ea030c1b750f58a9619a2879ce590ee543c62a985d10ae943a62a990e8a1df18747ac90ed8cae43ae43988b2a1d317447ac8575108622ba873c5610c1d054608181d08297054400c814aa1cb1f4443750e38e9e1a7a870c55b0b09437e1a48eaa88e31104244446788ce007423850dd81d2029a86dc04b09ea) (q (ReplayFast.packedGroup 6 0x4d461e48a30a50f4c1c943534f86d61cea9a1c675252d452e8a583f92685429635386a108c642929a1cb510de6295a99fc3430e753de67bc873aa55b21cc42988470eb64ab28a5c3f907f6452c4f393298de6268a956c5530c3a4ab28a5d329229614fc334866503b613249a6934f07f217cc0d1934307924d4437988f7267e2b7a9a8c8cb267e28c29a7c5eb04594d36078873aa6971bcc5165349870e4d1e3b583c2a67f033420b834d0779452e9a183f9267a4d148a58a6522e31bcc5c8514b824e0fe41e4933f22e2173c2ee91a715860e1c8a55171843e1bcc76b8adf16d20e1c8b8533f843e049c5228a310bba0e1c99f914b1dae29629a2ca790de62eb29a1c3f9145a4d063798ab4a2e34cfc8a5c56122e21db48a58470a67f17dc2f7856122f21db48a5533d87f24cd499dcb9d0dfa29ca95bd2b707354ce63b681690b8d4cd61fc9334a66f14fc33453358dde4cce3798a6aa66314fc332532f86d60d8c0664935843e086449a4ad787922b5a990d321165d4cb602480aaa6571bc44e25329a61e0fe49948b2ea31b111c8c65329a61e0fe4990c6ef26414c3e960930ea64f03d41b653258a3a0332991c76b24c92cbe59786fd0df6292a597ca670dfe2cba990c6f30de2292297dd2fb15314c7e97b89aca63b0f2456a531ba5de26b298cc6f10dde2cca98bc0e901494c56224868ca6270f245635311a19245c40b485f6a61f147426c530d879e2852985c569039e183a984c51109b14c1e20c93058ece1e0276bc61d1dad4c0e1c3910287df0fbc3aa53018882146426c52ff9c3238442488e0aa5fb147439552fb87922b2a97cc3cf14414bde1e489b6a5eb0f2456752f393f20f2c53f52f18eb22e62977c3cf13314bb627885110b0a15742ad84dea5d71d943aa52bd8186031495e52e9818a137a973c21f043225d2972c5110cc94b8e09a802aa5c3137c2888500a4df00ac0a3926ea5bf0f444c252dd82663eca39fc73f0eed4b6e10f890e9f6b16142c3843b1f692d5e30e8b56a13b118484e52d98206051a96bd04b0ccd4b5694c88d0a157216485552d3879e28a2968c027003a0532967c3d113214b361e8898ca597158c01552c98eba103c3ba52c78892137a962c8b30ee54b0e28e834925794b06224843b0d3d4afe3b583bea57b0c2401484dea577113434f52b98212074a95bc7450ae94ad6079854ca31f463c26f52b38eb21dca958c0f506e54abe19d8c82922b049c0918914a2df15548b752ad8ae6166c2488654a5573a0c3aa52a980560e3c74fc5650ea9170e2e685c302ce17da444ce9f11114a9e2aa90811d8a15ca952cb8317522c8c5b784750c2e38f2951c56502d64322950c05108d94a7e5c8861916f94a761e78a26a537215c4365013a02606da94cc3c911b14a5e23a86aca52b103457a50f1824e43c2949c4531d614a4622685250a01485e2e88127043e485c878528f82a61672946c83f1cb244b2945c5d3163d4a261e48ad8a50f0f2456f528588c64a0e13a86a4a50327a40938b529e4f118c28048bd80ae3c9a3dbc05f00ba1edc0d788bca4ff17744e0527d8bba2c5a93dc21f03c924161108904a1cb087c32d90e503c949e61228345061149de093821f19a149d6061830923c300940e851a78bba174458750718dda1bbc4ef4ab397561bd45ce4aa995662aa43768aaa95671bd43778ab2a01f142c8384f4581a6403a3f9c2090fe535ce06d91a699070ae47a248c3918635ca63bcc8318ed44ce02c9132a2631424898511381b6444a8a1c5e92285419e10790669abf0ce46af5039841a40e27bac3331ee922ae07788aaa3af14948eb51d5894647528efd1df23c146561059194a4e70d048955053841a414a175c33905d5229606f88a49143016c45044c18a0a1302913c1ad244d0c76073831c92bb1d944ae510b869a442a938c40f1da5437607490dc911b0344446520f868e483a071c03f01c53aee3728eba9cbf0d1472f44db89b613642ad926f8876162a936c1cd0c2149ae2919269869203327fbc51f1fed499e0e6922ea4cb0e1c1df52638eb61dca930c33f054920964128001001a418292fc1010032009c860846ca3f7039c8fd4fc181ca3f0292ec3bd11b141b6836828aa4b71d44361525981b21e1292bc28d1e0e01a246bc3ab11ad49563a983c29deb0b4c77a5253886611ea809c173202606e2928c0e90151493e28e83490dce1c923c2d06d0f09493611b82ad050d492e291877f0c8d462611d9188a4931d942b0863f0b85491e31f90e6a40b01340a74d459a8a35728a4d2052292352a922cca517b605f45e852438ebe1d6c5d4523d8da248f28eec6d10d962e628ebc49d23f91b3650686cd16353a7e8eb8e9e960f03b41b94889a3ae30dc4448c3a937f2a245838127137d475e8ee91d6a483049c874523f962e48f636b8a22a47711542298a068d8b1b143688b1a811b00bc04646078222181a91cc0bd01760a1c91bc7bf02c148d611b833b050d48ce0208101033a0522918c23f04f948be2ad860ea45b1d547be922b8d0e00aa914c4391cc9130621a84e309813ad61228eb4811b03440468068a44f03ac03f4457807a129c34b8456a44b146c3048646a04b03c4812822ca44700c406c80688e4708f415347218e42032c3914f0f9e1e071a12fc237050e097c3f087e6863b0c74910c04b0145) (ReplayFast.packedGroup 6 0x4be455248e791de23ac30b88e6a8b72ae41e78a2aa8b31db42b2838b0ea9515e2ab86211db92aee3ba8abb0ee5515672a802b026a161aa29c5dd15c951469d9944fa87e4be41e785dd141951360b493390b96158c24452a5a54a2e5a55dd2c9081a2af430c8aba96f71de48968b7b0c322e3aa25c3c9158151260b483bca88f1d4c1df5445a7660f249dcd3b91595510e5918b550bba2e5aa1dc75915b937c6964943b0ee925be21384291af5259e203894a92cb25944b7862112cd25b64b9861712d935f66be8427085a36126becdf1085235f2412c05b104950763b78754a75b013c234814d06fe3df28c1d41d23064eb2a20d44107960f3448c544192860f544ff543f94320f3c54c543d881e50ee2068ac0a87310341ef8f670ef150de90c8aeea23f447c16882cd05763002a1ac105020e1d52112c225019950ce1bd8379157950c611d87f2a85f103489654278a4e509aa16c05f285710841de54298ad2183aa13c44f0bba38b2979d39b25e550962b384d8a847114c5904d2f897a13f22ead425284617842ea8b0e898f13f469784c71d1950965a089610bb62c22a11c9530ba625aaa10c2912345507e3ac8b66a83b460c49d541b8186108a94ed29d15694b3e9678ab884af096412b89f6a83310e4245541785c63ccc16e54158d8e2e9aa06c8ad0ee9115622a940ca8270f4454c54118eb61d745664f618eb618842ab8f610ee5503e062864aa81b114c582540b8aaa155c5a054098a8214e4066540787a225eaa02c7690eaa48ae342922aa8074e34015540188b2162a9ffc5590b160144235802904f916767af859ca7fb1d142ff53a38bc62a2a9ced39d27454e469c88a9ea7f7098c137802aa7f312f42fe53f795720f2457153f58eda3b9a9f9c56322054fc637e86ef14e54fbe98e8aa4a6274c4c54853eda5ea2a7a89ec33122794fae05f88670c514fa63ad85570c423d843bb50eda1da1dda9f3d13f1c9d4f961e48ada94cf299c37686f30dde29a2879d0f30cad304e609842e96b3186430e8b5892cb186430e8964a7c70f444b953e18c82132430853df8a3a463426f53dd80c63f3a9edc0290ad54f6642d93c2a2af07348ab53d7a086123a715c5c70b92147c3234c97889e38b471584e7192d4f5634f805104f14f4e0628648a7a3178c58453cf8ac6398a9e6c56325d53bae25e8eeaa2c7458c41f50aba15617f29e5c5630ea94f2642b85fea15b17748568eb0a78f113c29385dd1da33b4490c485b90b6210c90c4b0d8eb22c329e2c51b09b12c962278eb094a7158499d4a47948e1bfc3788a52948f2c943798a46a78715542ff51f982d247e29e0c01b005211a2880c67b2201453e2aa914ea77f09cc35353bba7764eba9dec68104ca1a92793c09d1e4d4eee2ef85e116254ee656a85dd15854ede7868e72a76b2dd42aa8b44a7672a2c55285dd15314ec654583d112a54e6e1e4939aa75f25ec4a985dd12c12f1e0cc8197178d4eb61e78918a753145426484f8a74f146c32451a7a752469c9d3521da752469c4b0921d16814ea69d48b44a757150c27e53a99626174c5b053a79682175c58453a59eda185c85553a392760f3453f538f8b0a4e3c2c551ed8c8e47b29d0c55925d50e3e1c6838f00554e7e340824ea73b0f241e88942a7370f3c4ff52e1a5c213fa9ccc7530e9610641e0537b887613629b3c38d0d021d52525ca4b0de21bcc3768a4ca50f4a1c37986ed14e94d769ae86f10de6293a9aeca730dfe2cea7adc76b1eb5498e3109262a69b0a7499dc6c32653148424352ed9d2209e276bc5d11dad1126224869ea50f2eac37c8a72967300ac1c6922c9497292c59c4b9b88761372525c6f70df2292a538c84f10b5299e53886f90dea299a538cb9b0dfa29c2597c3f9165e4ca499d5267843e195a597d35d22962cbc2ad860f2616499c9bd853f0cd219942f6934d04592cbe1fc9329250e4c3c5975287a6524a1c97693292296499c26493670ab6117c1fc937f0b16140402380a301861caa976d14b0ab6183c994926709e2162c08a92ed0b9e14940dd8b9121ca279a9cbc36305b54e5614d841707792d5e30c8b56a7271bc4548539187a225c29c7c13b0be94e363b5938b8d0e1d52994c6ef26514e2602380e701454ca61fc9328a667188430c8b60a6534ca49ae9332a70f1da42fa53858a4e19529c0c13b23e94d2e1c3917ca66b12c4255849f1c492d763108b5ca30f156c8c35329a66a4c3c99483f926954ca68a5933507f2499c994845f0ab6162c9c081150b0a173c266860f03764c2c933938524f6087c3eb88770792196c32b86f31462149446583870a02011c0a3802b0bd21a0452c87550c3a1d9c53c53858de629929c1c68104ca1a829c0c53f0cd23c6c280537f8cf61a7a9bec7690ea9461e2c290d50876461a9bdd37b09b200a4011801d24de17b47da537b818a1444901c669240619929bcc9850bd22d8a9bbc76b24594dd62ad8051009a162a9b9c38707e94dc62a98b5aa6df206c3348213085d4db62ee84530ae54dae37789e0a6d31bbc556532385324c8a9b2c3cf143d452e8a5935d26ca4d9e1fc933aa6cb452c9ae9334a6c703940515361824224f29afd33f25f94d76960935b8a3a137a9acc86910514d5e00d8f62a6ab18743b953538e961e028a5d14b07f24d4c943d28715694d4e9a593070de6)))) (q (q (ReplayFast.packedGroup 6 0x59c2f7848b254a19142f7841f157507be09781fb0d3e19fc97094f7021207bc6be85ef036535f633f87490e9e4dfca7584f90a7640cc32385c294e707ec9ea94f72706116c539874f0ea235f494fc02b025e50a40e581130c26059c26486489afb29cc34e87510e9e4f5422d83fb03f6530ca7b90a5025e514494f811302ca059c2f78d7ca53f1d243a88109253e04243a48751083e4fdca1e950316b64f7c9e885ef1c3d540e33d902d0e921d3ca7593d10b8553ae7528e8d0b9951463a4874f0b9e469c0b38e2aa6b705941e1529f878653ac1e050cf82d24ce43a990c494e707ec35093d508b60fec9c194c329ee00aca28812f089a4d6c539929f0bde469c867543785b21cea94fc12f02ce540c27b8f210e760b640d74a73825e06ec084810f022207c4a828755035e173c2f787570eda1da42d582d9083e29cc9fb50cf9afa51840b29501036a0b541e14d7d8c8a107c9a28abb96b650f470f4a7394e635f455d929f115a202c42090cf286d51462b481cb0c26436c27884c9267e5142a82c12f021207c40d95503825e059ca80856509fa07f429d85431c5603347e58363069a0b8aa80c74b0e9a044aa61d3d50cfa530ca7fc45f0d3d53de23193bea98707ec9ea83fb0cfa1a7c3508dfb21b613c4265870729f65146066822506d651429eac40103f64e0ca6194f329f253dc1fd94fb27aa00aca2a94290cba1cec1b58e86a7ab0fec9ae867d27aa1a82a7ec76b05324ceaa7dd42d25a953e633f845d0d3d53de9ae81fb298653cc9c1867d0d3e1a8422e94f729f20fec6fd942d296e134ca658649285153e6a6181fb29ee19f434f845d0d4253cc9c192d5273a0fec0158ecd1bf650a42698648a9ef19f435083fb27a925be4b78def085a360aa7ac6a70d4219fc23454f388ca4efaa78c7510e920f02a77c291049d53b603c82e0a9d70a5421054e98d7a1d52a73c1ab05c5539600b802308d124fe206893ea97319f4a5c4ff5a3a619ec14c949304e63fd2a49c76b0d85514603a80f683f710040fd53cb8ed63954a49530d8d02099c3504b5ba6662d6c5ba5079870e4fd2777c76d279507ee1ff81fb261a117c777858b0276460a777c45f21c52ce609d82270bda199c0fe86070b0d07ee0fd83ff23a64dfc028867b25e63bbc83c824104f21dac14e845b00420f0c1df86c3267616e43868b39084107ee1ff81fa8e7b1bcc5b441fb83f6173ca289183044e19b429f930c83f7516c0fd83fb261a14fc8c1943f044e19b433485eb0c2a507c39e530da95a4a4637f90aba61a2a42779c5251de507eea2d81fb11d650fca6194b11ee612f426894e30aaa186442d92912155538e9b28a9e90b7216c8b754c3a9864d72a70c6ff1429537e13c94dd847a4fd2a6dc37f2205433e17490cea9b318c487354d788ea2dbaa6ac45d0aba162aa69c7410eed3a7e3b48e9ea9a30f2c51854cf8de62b7a539ca5714be155453945c38d02170a517c40f081a28baa66c40d07c1532ea30917aa99314543244a538e96294aa14c1cb2851531e19e8304a2f715848bd54c5a5821362a61c67d07f652e6a5c86a09ddf4dfc77791d2a98308846d04f738cfa1a847b980510d3d3bbe0288eef08d152fea3f834106d9408ea329022a97b1bfc59f54b3847e0c1a9ead4b31bf509063a8824127a9487e90f818f02fa2f6aa5dc10902d952e633e90d91bf541e60129078a96f10ec01554b58876147426b54b38e0a4b0426b5437a86e2baaa55c44709ad51d602f810d259605d2a1dc16f07854f3e0d785f483f70fec0fd4df79bee42bea3b93ce8ef31ddc769943a83f70ffc200947501c64bcca1681f90ef21a9433f86810cfa460c0fd81af02ca00ac04e935c8ef351d42008049215e09e239ec779115a22bc42794ab296a0f3ca598a1d144a283423a873ca96b2a7454591c5156152ce1e7837b143a154c44a54b1a53a1bcca5654af944a0f3c55854ad93ee0f3c516541fa486507aa55caed15f2471457254a982d24fd486294a786960a8a9d3c60f274e184aa52c34f0e55528e23a8de6a943147c244547ba8f629e2a4fc599176947b657f840715c5170e3a4874f0b8647b26fdc67d0dd608fca394df786fe45ea3e4c7c90779303e6078df7092e37ea79dc0cb09123ceaa4ec495185947b674991ed0055502e2b481cb2816526e9e28612a817183430784d903963a4a9b8d40b26e22d0a952c645254952662d881aea8c7518c39d5497941a28642ee8a20a92b1daca49d4610ea95246a378754a91f0f3c506548d887235fa502c1af0be528065008407140927ee20789faa91741340d75489953a521e1e78a1ca90b10345755483878652060868754a8ff030c210547d8e0a1c1c066547b975a0ba457f5475880251d407390229c93390461e8e48a8f3168c2d58e90a8ef1db474f547588023e0c39d54738dd651c63838300a7a34f4429181cb0c8d3dce33e86eb1ee61a82a37c383070a00aaa36c421218951861c49460a85b0184063942c9f07012c7c1546b948a29942ee8a56a8d316cc2d3875494e729cc5378a39145a295c33a875928cf0dec8b054658186031439554638a2e1522a30c38b0055517e28a8548a8bb0d3415153d18a463e023bcc7730ef21d642068af8a3cb01648f253bb869a0a9a9d7d0a1077d4be6293865a96b718745ad48efa7764ebc9e88b4491d7) (ReplayFast.packedGroup 6 0xa92972c63325ca1832a6ec169036d530630b8656a8bf473ca3093f4a533141429a525d80a20a0292cc29d04f1487e13891d2a39f1a1424286c2a36f0dfca6e94a8a36b09c49c18e750d420e8c21f804f026200aa853c7530e9a171a83ad0750d59421e280854d099613fa458c8851161415e1be9087080e1f3c81bc80907c13fae02894b69f1318fc82b4e4f866649626ebcb9d1bab1bec59d4d9595ba0f245584d3580aa3e2268ec27907ee3ada613c2d5047a0a825eec4e308ad23ee1d5903691ef143c8cf48cb8a0e164c8cf47e581de01743f2485d868a0332416c50b086e11da407c10924251e4e1078fea8e6f03bc32e945e83db03a428884f3014a007426b40c981922344472803107920f3c46c88c903da23dc39b86ed11f51cde030805d0de6232c1b382e283db018402f83c30ea623b40f6870311f507b646f8f7f11b65474030805f077a018c0f686cb292623d20f6c8df0a5a10140f6880f10ba54ac7fc81bb05ce1bac3bf84bd1c9e183c47441ed8f261be4465806100ba1cdc37a835111e609b416d414d908220b2096c0d900d90326472812d019205dc2fa40c9825a0324324803111da031c030805f029a07b45ee91b711b12f7647f875b022a173c02e91b517ba23842c188df1a3a3dec24e8491184d2f7647f8d1d21d107b6a9288ec829b230409685cf01921924476806100be01740d7821311fe549432b886d1cb23d642028d1d24b904b6476805f00ba04b40da88e51182176490f412d91fe032432488ed003e005c096814f029a239430e8bdd2a26017c69d80611bae05dc02e81b705720eac0f681f71ad23284471c0d1005e1fd2096c8e5025a238c064864911da030402f805d17ba34d4460813b1b2934d62ec81851a7504b606486491a6a23945ee855b0c1e017c6ea88c7025a3b2c0f68d3b118205fc6d04dd5803e005c0ed81470182017c02e8d95846206da69ad52311d91ed63ea927a8063234447680310b9e017c02e87b51cfa4a6447285d9036e23023dac0310e9654dc096c5cf11da544c2ec8ecb118100c646895332a6e163ca9a94c10bde549ca9a95370192163c32488ed00c6017c02e80311b2a08848e7952f118100c62b680612a6a018c06495370b1e1924a938dd500be34d402e8c2f298223fc3a580c1046608c40d4817703b633dc96a94fb006203ec09683bd214e1ed420288e90f723fec9f45527aa6e4b5446f876b08ea23d2a60c0c90b1e192447f88ed0e960304a9488e12a4e22cc4399267118e3b2c4608233298154d6a9a953791a2239494cc76d253154d6476858f11a25494a99c767253154c637384d8aa5f04ec0d7552d83a2183a7b6c1c11ed954ae1bd83e09b9f0ea46e75529aa4e22cc95688deaa4f1d5c3b948e7892e38ba471c8ed11ce187430c88e2aa4b23fca91c61d11c93476030805f07520e9c68e5521829e06d2a8fc1270af505ee0bd817917e95476030805f0ea2546e3a483c2aa330dec3c65517818e018402f837f07ee0ef41e18767084154562cc8d72aa2723842e888ecaa230d248a091a0aa1f1afca2e478f846e1e3c91a4d5f8412357a7bac3ab1ee94b0e37392c2a31704048c551238052448aa86c2c723513c7e02b8f1e9e93035c7a4550b874e48d2a84c4a9006a01aa830c7eb0f3a01a400282889ae705fc6b9849d1d2a226c008800320c12ed60418bb4aa0f18e43345505809e3ab40a4550384323b22a76c26d23a553ae1fe939ca93b05049ea545180ea0332a0bc0f31ea14f562f68586a11f1c3c84753a989921832764c555024215d47648ee2a5fb0d0c8954d7d8c6a19a22e1c5c317561bdc59d45c38dda1bc459e41fb8c323b4a0fcc0c3018a1c9a0f7c3ff08024f540f783fb03f653ec22f81f883f714fc99f937f0d3e13e433e92fc83f307ec9ea81ef0a7e1cec1b585c31afa07e42f94d7d8e760dac1138e870cd1170e743866483f314fc39d836b267e033431b851d0cd207e427e41ef83f64f54a7b938307f607bc22f94f90d3e1d3c2c5813529f600aa0f7c3fb29f607bc0fd93d529ee4e0c6be937f0d3e19fca2885c3282e00aca1493a90c91505e2fb91d1005605ac9ce45c3a7aa35f49bf81fb0d3e19fca28867d03de17dca7b92e101323f242e191a727623cee8ef8c25293a30ea2e1d3830d3e19fc33e802b28a21d243a786a70bee3cec2e194eb1d1a1c8ca0b8fa909f15146238903309f135f60f785f703f64f54a7b938308b600ac6be874f0cf61a749e894512852072ca50861309921924a75c16b23a151463a4874f005617dca2891a70c8a122c9d892cf16b6392c71e929f09363ebc72254c388420f029e8d3d101860d8c03c82e4a8a33cec9e8943782d61724a5085c6a7a30a9ca76836b05b935f60fd938327aa53dc0f7845b005635f42b494290396184c264939d299619226bec1fb27064f54a7b81ef08b600ac9ce946127a251dc8d38d7ca7a353f49c0c76b05324a960b583c29afb0fec0fd938327aa07bc2fb86a1276235f4a7b845b00564e74a3092cf28ee19142458b5b253e519403c529f9c9638f42518c389afb1c046fd84f108e250dc4444abba8c251da539c76d273907be9ea81ef08be4e020f7c3fb29f607ec9ea94f7270629cc34f874f0ea219fc94f81fb14e61a7c33f87510e9e4dfc1fd938329864f54a7b802b025e51440f7811302ca)) (q (ReplayFast.packedGroup 6 0x174ae788291e0a5746066832f06920d346248c4704761aac15b8288ab9f10cc07595cd0a0e232c23c8c3f0d56407c1a68c46ab9b127424c84911762572e62b8fcb189d4d669ac86d8a6af0b5c9ab807aab17146cac555c983023c52ae3c0590f663c0441a80130989476604291d8ab8b0adc62d55c3989e4dee278937aab8301740778e84ab7f141cadec7e518a956ee2788c4eab730e94211503ba41e31227cecc550d520ccc81d806506a23e74283850918a2316403195b3188603dc7428c4d23e630fcadbc5bd1d1d40ee000800b207556ce354851f00c61afc6238c5b06660adc81e9069019a31540758bb1096a56d4ad98c52ab6b021c2828f9cab67147c031903d019a03ac5d886bf188e3a3c2de8f759eea30fa81ec34f1f27109c6264839987e44647c9480f89c220e46268209041a310461f8609101e04241fd81d89073146c05680b90efe3fa4a5284210e5a1b7437383d70a6a312481e8838ab630b046224e69ab6205cc0b685ad0032315c24c84a118aa39a45d855b1aa5a2ec40d28c57093e316aad7c42d189554b62518c5aa6c339e41568c44a53310b462151ed87ce100475b51bb876a394493c87131f3137161b5873b01de0b9257bcaf7184a12747164af78922125c6194adb92ae0f445484a3b859e0b046e24a3395b6101c57b4967881e103455f45af8b5e16943aa4963945e28cc2038a3a8b6b16d42dd8246928b259c49f42a592c60a9249fc93f12892f565ea8bf3030a344a5eac19917a9452ea1e91ec92c71c8c1724915922a258a7eec5c10ea93dbea3090c499f71db42e344e389c633ec2748c5489c713b42718c529dab0cd469a4dab81b63f745de4cd982fe058263fc5212a1e1afc014848e98f708042c9816098d7141c32984990a6d301e3dd8f4105d530060b485ee97ef01442374bf581a23dba26ed3c509ba452ca964be7808e053a5e0c04f029d2ef627192989773011403d49cb887611b24d5c9ab1b560b445fb49ab858a0b1c603490d921a272c09189aa935f26bc5e08bbd056e2ee25e0c2bd059e31ea4d7cc8b18fe2f02461c8c317ce2fd248ac91526c226ba48bc24104f5240648b89009797155476a85fc932b10342078abc922f088410c89949203245c10f890097932f2c5e48bd3056a33725fdc10f03a12f2666c82b717912fa65f48c0118d646ec5f48c0118d62feaad6c03903be3d12600cbe905860b241588c00a3770adc5fb4f6183823d82586c75b161932961f4947e978732945e191baab5712742488c28ab5338342148d8eab4f11b421d84fcab4b129c71b4e39a1b2119a61acc35094638e28fec21f1dc545262ac937c998f4524663516782de0f0266cc2bd059e33626d3c29905c532d625191fc98d70af416782c91b4d06fe2859166837b06f40df878698cf07846354bbb98ce32d25dbcbbb2b4a2edc1868bbcab4b0c3c1898bfaa4b71d3492d4fa3988a1a5c6274c098ab2179c2e4422383be088a5fcc8092a5522864508fa323292eee5dd8bf9062a3022ad1c471206613f2ad0c29906ce0b725f8c45f17e242ea9c5c7632715567e01385672b3b0744309559b88b2133427f5599899218cc306528388ca4a0aacbc68104ce42eaacac6090c85564e07d815eab2308dc157828aa0e713dc839496d8a8a25b293ecb4b24fa2e2aac7c9cd024626b2ac6c16d004a0a9a4bec127156125b6115866c92cb25944b6897cab17111c30284deab1350d401555878ab6161cac2c1510c253fce00d8ff2ab07011c055558184da1a82abfc45f0b092aee55d802aa5fb148c97e557d89a249b2abdd46126ed55e62b094aaa52f12e40a692189b971b2c94b4be99b962fa45ff4dcb9b960ad41578db49b9736ac1608dcaaaef015406c8331017d4b762ad8387039e4b72abac5592ae71db40b485c88b3b1d6c2ce8776aae3154c3ad8f590c3a17442ce556f8bda1632854c559215155b66d785e72ad7013c2c24ec19d5e154c760515d8aae4572ab4c1690369559e1b587010545559608181070c1d558e29f84f8aac30e9c929555f8692505a62fc1e303ba317a929c33b05193ce61468f3924a5511e3a594469e331aac19d8f18aabb0344036555b8e421c942918780aab30d2418455578a2612326a3cd47059a0b1c15d8da69a8f351c15682bf1b95351e6da82b31b5531be33280f30ccd319663281e103ba31ba632cc6503c6351a65accb518a1096612c8c46998f315c66181df19a132d666681df1979096665a81df198d095651189f904b227da129c25304aa2ab2366c6cd141a288c3688a288d9b1b3459095558daa2e7a366c6d70d9931fe15a8c7eaa8f00ccaa35553859e01baaa8c03300d5065e0c08193032e2f6a830c2b520c103fe07f815caa9f50d40a3554d86863ea2aa5d141060134061f9904899f3340424e8cf8aa9312842518d04aa8f0b040344a3f8df21bd451f537b8a224dea654c49d195155160e8954180325502aa1c37d07c12f0e0c68213194a2f0aaa0c02708d554fe014802707223df2a9ec2370511345e1d38d169b9f0eac6e7553b81de01faa9cc0430d3e09fa4eac9d5044224327dfcfbf00323d52a9bc245068a0a82a9ac10902dd3a860208ea0aa6703ac119552f8a321104247550d8d56543423c5529a0fa11e4a93c00d00263c02a92c43b2789548e31a860eaa2704040b854fb869a) (q (ReplayFast.packedGroup 6 0x3e5462895d705460a9c15483a500d2229c3cb83390f7231340b083af076e163c9eb4f9581e2310c0768bb102fe080402a80f518aa033c062849d1ae61664aa8858f18b21e843cd883d1eee31347f4877f0e5a3e5432455d78052031424455678a0a141c2848c5318a231642da952ea0b7080419b8c829f0f05dc0bf816d187d3da6198830d1f0e3da263dc58f0b3231ea76ac20f0416081461f8c411886416c76a8bb0a3370d2c012810f23361d54a3b8769054d466e07c8027004a054c2c7834b00c21d2435b82a7074a575c0af87c3105640b462892a31d0a3fa48cd95670dc6312c629842d105a310cae69114abaf30fc0c48181030a315c6218bb1247203ac7e785ccabab20843dc9537074a0ed461f818502c154de72d8e5118a21aa4a96847ca57b0e941da9193187d1ea62de8c58868f0fcc30380630a3e44240678347189603b45d887a91d8f320c62347a99cbe0d94a9b91450ed60ebc35c8754868f0fcc303851f22120d1c6298e8f0c124af42dd81d90dd23b1a1a3d5d507e6181c28f9109019e0d1c02b80870a0a1ecc41a87a918ae3fdc2d48c4f2236121c21a84c3005249d636e83088f53015c1f981830f52076c897927521ee006401386832929575602b8471294243ec629802718ae44bc0c181db0f51574e0078288aba31274ae7d13120d9572602e80ed019956361d283b52b9230faa86c4192a1710a4626481d893a128462a865d18ad130607a8c5501e2310c06780c5189e446ca8484a90f2e1e8440e883d098214cc2fc864d0ca2190c62c4fa589460b4423c8fa500dd46961fc95589eef021419c8f3e9e0f017c0bb83a50a0656345d88f7718ae54347838c512a164692783c1690a06123402f81692b1a3ddc0dc95bd18aa315c5d880b102ee0e94354955f0d7e31246238c5b23120ae425b8f06ab7b02c405d85070a0a14246288c5318b254bc97e95b318953ddeac68bb1016202f4281816902ee0e947bb8c550a0e14146288c53200e54bc62786a90d7e5424623879705723c4c1464f77ab1a2ec405880bd0a0605a402f817724ae3144ade850f0a163164629865d1eee19243218c470ece18141d9834d0eaa03344e486e30d6e150caad5257874a401caab8487189e1aa43b59043006a0ecc62382b924ad3dde292816502ee0e94ade8c4d26b2017c7bb91152a16315a7d0c333066e312c7d08c48ab7f145c3bf865d0c9156f60b4805f0a06143c62c877f1d0a192432e950cab1b05a40d0958d18aa4d6462683b1077256f4628834f086156f68218e64ab1b05a4ac6550d82d254340dc80ef18aa5636283850518a254ce7478c52aa1b02c405d911501e2141c2828509189631446298c592b6654baa85c0b1017a140c25080cd06920d0c6248c4b04760ad41438f079e0e01ba9acc42918853dde0d18f76a20b3df4882524d80c2551c0348c45005a08f401a802b1efa313a91cc1ad0cbe54ca8ffc20103fe30fc62081a50b5a54d28d4cc57034a3dda8cfc49b18b544d63b8862ca2631aac62d4ed5ab9a016c62580e1058200cc036879710423c4c76a8c47066608dc14383a50a46147462c8c53226a20b4107820b0b1e30fc87e8c409dab573462580e1058200cc03687971042140c89886a90a46147462c8c53010e20b42c785990b2230fc62b81a32b1a54d41da8c41189a082476a51319f161474629509f859200cc8374c7b82ea30fa5eec07b161703ac07688bdab5e310a351c23d05aa0a8a056c2bf015910c628795bf18b102b63518c47031202b445e832f015e02e405e8331066a05846248c4d1d2a09143ce9547176210c462a8499105a11f462986a90dce147415394a5083249e2056c061104e20ac74a87a118f6057c0b08c43000602b4106820f00d2313462c8bb101d63a1245ec6a3188e062445e8bb101b21284aa387970f72057c0b08011017611da45ec1891616141c24c80e108ee003445e8c4308ae316a585cc550862143c62c834d2b7d10c62e7919f189e011462d849f105a11dc629843123fd1a8e0c48333075608dc92692390fd61fbc7898e9510561e5c63d815f02c2310c0088003015a0834107847700d2313462c95cd17620d3cade46978866573428385e50d2e312c07087350d461aac623834d161614746298bbd213e2f72585c0eb00ba033242ac0db00d9207e19a8c4c8d474d6423c45e588ae315c7e58c4f086606b407595cd0a0e3a9c6228fa3058e543462382d700ee006ca2e86a9235211e222bc0eb00ba179462784332b9e215462580431f463114627843308e6173cae6850706864bf462c859108ee208c40f8bdd08ae314c270851d1392407c35185cb16151796075805d008a21540068013086e314c2f2851d22621aac8d2cc47069a0332898c0eb2b9a0174283847d0b1e164c2c88c3f18b206847aa9535203e4bf474282a918820d346258c4d0412311c07091a4a00708f48d7485581d6573428385e508f211dc35585930b22311c61f8c59069a148c80f45e581d601744148f050bca2154ae88c4a90ab03ac02e83430199179679e883b10523c14413886710aa03acae685070196148c62c85910c9e14dc62585e502ee3a9c03b8c4505520b5c62386ab2a1608dc8018289189a0e9405c84230ee244c229bc0e10e6a14daae7c7352b9a0384ae785230a3a31646298591177a20dc41655cf81d6) (ReplayFast.packedGroup 6 0x310c28f84870b7a30fc100858f29421aa405e8c5b05620eac7535121875a48dc92942b185620adc6228e791895037e0568c430a3e121c2de8c3f0402163ca5086a900ba03bcae08c4d075a03340b083490f823124782918881b7036c06f903ca13f02b4621506d8e72153206cc0dd01b240f662180ad1761403e05688bc9fff12346284fcb830a2ec27dfc18118853e962cc847c9cff39fc6214fa38f2e1ee48294f558752313279cc42b189939fe2158c4a97bb401c6274bbd8662312c1618cd887df128c05e80af065e018421b83ef0d5253ec72882a70e460aa46248025188a0cc40198c4b00da1e5c41084770b1e05d461f859919b23a1462c43ef815e0fbc6258ef5213e31121f7c4a3086e02f423c882b0f4202bc198900f2aa6312401682451ca21af435b8185187e46eca3a83ee93fb0ed461f81851f490b1e12282c691ef0cc4625881781ea145c7cb47eb89460af4355906c858f03b416b833f054601ec62d8043008a47340228c4f00863e8c62282d7067e0b1c50584a7092a315444e8c508fcb310c3f0c3b52a151cbe1628c4489cb141c01984b510aa1e8441e80db0a3a314c39784e50a691b6e61f8697876a3e4a2f2c06107661d547be810d1caa15aa24fc34d0a421c9222bc25f18960b5ca2e801b17b9097e056929884bb115c12e8c4d015a310c0c0820104be311c24f87eb1d2a05842cc95c118b1127e11b91310515097e0568c430302097c16b95ae84bf0d2c07780ad18860804776807b0fca313c00d8c5908660a8c2cc86a904bd115e1638c5a84bf48240b0425d815a4d62070c3a9187d02b6070825d18b63ffc628825f244e315c24f80e10d2e31340568fbf187e0ea44fe40ad98b6097c9138c571ffe314422b8c551dda313c0708697189a01741d285e5188a3e8c0568c3f1eaa006c51191cd28b902b610685932aa202b43e18c4b10560cfc47b906918b117961d28fff18a2316c12f922718ae115c62a8eed189e038434b8c4d008608f47aa91af187e1a3c10695510f8221a436d86a928b9097e1548c5b01d60b1c8068c4484bb1a5c62682d72371038662d80eb188e205c1548f3918ae06b47e5923918b20384628953d1cfe3ccc624801d005a31147d1823b205a4ca435485b11e3a30fc3f387e104ba0c3462583ab04bd038679c8c57247231647e58c4f102e0aa46238c5b01d6017435584950866143c23c88291e7a3c1441d8f1d18920d2481e8c3f203e505c28e8c5518a6179462580e10e6a2ef281ecc47102e0aa462d86ab1e72315c7e58c4f092a10cc91c8c590a1e11e44148f05104e3a541d5828b001e1e4a79cd03d18aa145c02e941706863ce4625503d98b603ac02e845718a21484066834f068646e46264fff8a423ce46258fcf8686572236dc4ab0db5205e6238fcf1896205c62885211e7303ac02e903d0199205e62d82b7244e315c19984570d56127c62a8eed189e205c0d08c3f0b260eac79c481798b60adc9138c5708ae3154776849f0d560ccc8908c451f4608dc40b4fcf98b60d0c07583730e7231542f28c510a42572234bc0eb1ffe01ec1a580eb00ba0aa416a8c4518b63f3c0668c510a2e315434b84572b953ffe1a5805d008601146228c4f1ffe0aa462d8fcf18a21a5ca0b8c549fff316c1a5801b054601146278043188a3f3c7d182c7239a314424a8a0a9f9f0174075834b1f9d3a9e7ff816084bf01740d68fcb1d4e316c8e6825f189a49cc77e8c550bca3c662908c5084bf3f2c0d68ea718b63e8c62282c7189e03b40a984051e32314412f8e7f00fe163c00e82d71d1e39941de84fb09c62b1278cc1ad18b63f2c627850f0866179424a8c551e3254ec16b8c4684bf316c7538c45058e03b412f807f0f820b5c7829235188d559e2388c5284bf08340b09185030206140018c4317623f2c0c28bb10302310c075817700fe0aa47998c45084e312c16b8c4718b60cec7d183d104bd55462c9818902c154f629080eb00ba49a28dcc42718953f463558fd118a1416e2158c4298d70f740e3400b8012002c8dc49ed963e2e442ee8b50830f30fc354858f0476315c0c3834f1899061e19780c3041a0eb414787eb1d2a05840c3817700f22ec2157c6a918ae0cbc02280511762311488c80db096655443cb8f1313da31241a28c47055e54f24f6cc450d520b9c82d8c47067e0a5c625832d061a0b044f647ff987e1e661da8c4c8587021435f8c5100b6316c06780c501861e645d880ef01d6572462a8c431896141c39a8331061a0b0c454835d040a1ffc62c883d23fe31ac62b47998472094435f8c5118b61aa406780c50066128c164806d20de1e5c3cc879f18a61fc4ab387e10ffa312c198830d05da09741ae86dd1f461cd421d8c5509e21362ab3c0f518aa559caecc5072baf1afc628556781e2310c07a8c55019e1ee441080330d52021435f8c51222622442c780112ace02e419c8c4d0d6e1af4adb8c3f02fe16640ad8c59074a3ee2adbc3b502ea52060859480aacf01544538831187e07fc1018c41189a0ed487e505b84720cdc15782889f2b03d462a85050a0e14246298c512b6e316266cc0ed176200cc0788c4301ea315406780c3040205fc82d8c471f2a1414283956718a6314415182a72a5e0aa41d2858f00d23c2466c4f95819e03b45d880f11886416c623817f040200cc04280c50186))))) (q (q (q (ReplayFast.packedGroup 6 0x131421b8c510b82122a833cc411fc2409630784de9fc3016436e86e71fbb50c46244f999f323164287850d18a2314c503c48b140e3f727cccfab18a2141c62a8f990a16314a7cccf990a8615149e289c90e061d542df86489f5716f4245495191ee0424620820904ba311c02c8083021a042c0578027017e254462c8fab0a0e14146288c530b7a1aeca974fab804e042c08681091882082404180af04ba311c02c88f7017e007c28180cd12a2316462a91151f5239fa7ccc7250e521b8c613c77b0ea925462878c510d7640b247bc01f11ed0eee36e91a11891097612e8165076a31341dd8299084e10a4625902518850eee00f83bb11ef033c06d80cd0a2e31521ddc02505460aa41dd8c510212310412e83b5189a082404180af11ee315428384270852312c6218a0f05ae57346228bb1006634d247bc25d076a313400f941726b1207e88a80f511790eee12e810b021a0eec3aa816b004e1ae424546c18d721b043aa425d821a042c01280b78c560a9a05ac4c507ae49d2057c025065e02d412e82a7015e30fc085810d0c5502be197801f016e009405a825d054e1c540668c5b0e021c4c150881f18a202e407c80af11ee2ec40c2815da402057462c858f0b26192462b865f23fd23de05682d701de01d46218c4b18aa060439a849b12a1205e3c9815b02c631642c785930c92315c32f8fbe815f0cbc00f80b7004a02d412e82a70e2a033462d82a105521c4c354881f18a202f4057802700321f0c74a882b0f3a130c24d84791f4a11f40038437086631642c7806d18a6313c3258bb10c0a182485e846b184e474a261cc55222a03d40778c4318962ec40bf84a32aa5097640f8c51016e02d405e80f9074a0e2c12e86a90d6e1c4c38a862b18b651dc0868569187e192c62c879320ce1f0c629882b0dce3e94624849b11ee315212ec38b074a207c62880b70dba02d405e80b9015e0cbc07c80270032007c01282a30552205c6258331066a312462686e50dce0ed41db875518a630fc72a8111086e31047cc8bb1015a0b546218c45211256343dd883304ba11b4261911b18a93e660c2815b1d2a1e7474bd52d00dd205e50782d7188a2ec4008881718a92286013802522161afc371838b28ee122a411c01f01de3eaa40fc0b5004e1afc81647cd9046058a05bc0b5065e03e401280b70a2e1484291851d18aa314462c8c530f9a0a9c1d2919f103e30fc2cc879310473a5c416481f804a02d419787cd054e04341dd83b5189a544491347cd816e1484628851d18a610dc2918c590a2e315405a80bd01f2009c00c801f0d52316c24d847910461f143e683d7071e4654315811118811f3605b871d0d521474629852318b2148462880b5065e03e4012830918920ce462684251f320e94161d067187d02de05a80bd015e0cbc0138019003e009406680b706123124198833918963134ae480f11762310c3c486a90d6e1afc1618c5b18a2311477a83a5292a0ed44fe819305a2044461f80070fea31023c4c72506d60a8a05bc32f003e033405a8027003200941c780b70c560a9c39282a30e560dac20c881f189518ae35b94e8816f009c00f8019071e0f5c05a832f01f2009408685690222159461f84df1882314c05b86a90d7e31441f388a11fc231621f3c3f91d6a0fd205bc2a70e5610648d09372816b311c19d8337189a31241f38c470666312c19780b52b922ec419d8c4d003e49cc621920918aa0cdc62480bd015e009c01283090dca1074850838b28ee1dfc8dc871318b204342458c3f2a2a314205acc470676313419780b508420cdc624833b07ce313205ac51d18a6148462884370a46316400f920918aa0cdc624833318960cec62680bd017202dc05a832f01f200943b8871906060c2418c83d707e6311462082370bf646543e387cd0f1221ac019862b1762194484f52098a2e3e8247bc8f7066e311a8dcc77d0dca1d52503c51d0dc644da008c34d00660aa406d806518b612d48dc806d1f2e1e5c078836b06ca20843dc88631886064c9048c3f23fe00445038cd90e52312472f950d1ca1482662192092a15489e19c8c48a4130d341da8fb9283631643b8877d0a120814328862d0b1e56dc12486b7054d47fe62181530402414c0ad81af189a0e9420e83f727390b1e106879b00ae036c7bb8c490f2e2084004801110620cec19a8c4718960b1c5d88a07228a283c1548c4518b646e47cb91bb885203c462151b98a421394628510380d6405e25a8c5a9603083400380030066056c62287c3141e20ac503c6a91122575a096c2b5025925362908fce89f70d0c7a840d781ae065403544e3810a0c344544347815a310c1a38c4b2b823ce21a3c05d015a310c80b950a81bf316c06f844118a610e4627801d0a3e02b4621805d068e315427d84e301b61414253894d160243ec8ff86a9140e03b47cb95c91f3e01ec623832f18920aa48ec4a0780ba312c1668427140e313403a8e849603315425380ad1886315c329866d16010d1e06f8443004e02b46218347187e3ff42de8175220610a41d88c4c868f037c21c8441068e03bc00e8079015a054c0d9434789fe1cda06fd4a101be0ac635f8c4681bf316c8dc80df18aa147c0568c4305620d1c19783332b92312a1a3d4a10d52147c243858f0b7a30fc1009121189a036c8ec8bb518920d1c62051b9815a) (ReplayFast.packedGroup 6 0xbbe0418059187e081c057815f069623dc02b800b18a2060c62a8507017e3a5407c83a5257a563478f87930b26310c0bb8c5918ae03c432f823282bf057c62d41c58016314402c8c3f0106081c07c80af1e8e164c62b859918b23c7c0bb80570f561f1421581c51886076c7dd42b18016314402c8c3f0106081c07c80af1e8e164c62b859918b23c7c0bb80570f561f1480c81db08563eec621415f989a002c628801f069a057c2818507019a315488a80f518863ce4625415f80b2002c1a688f70d5230fc103808318a2015c05780f9003e1ec43d98831017e205441587971d2a03843c98c590a460334261849b08f210dc629815f0ee2205a0afcd5f082a31241eb86e724f1002e0af82b100b230fc1d5800a851f0af462d415f804e057c244428d8e5a3fa20b1c3f31891057e00583a500b230fc01280cb054e0eac623400b8016147c62c8059187e140c107851318aa036c07c80af0a32314c0438f1f02ee031400c80791f95002e02c8c3f015e009c00c84870912163c354800b18aa057c5d880ad104603bc621807b00f20804154829702ee3a9c623415f851a312c01384870b1e122402c8c3f01f2057c2d48c59041e058c74a818501b21aa405790610561057e1468c4b01b2009c24385651d36016462b85c72232057c74a879d18b612dcaa9428d801631540c1c01f01bf03d427d400b804e1224354848700b230fc05780db001631642d48c5701be2ec4177815f223212cc62587c11d2a0a34782879d188e01ac002828e81bf02b406f818318850bbe0138487001631642d48c5700b2057c74a911909661e74177400b81b6009c24486a9090e15942c78059187e02bc07c820f0a123d1c041800b1882311c08786c085df0364aa98c5a851b0094177833f1f2e22741468c54867b0cf403643bb856a04b419ec005050d057e02c8c3f01f2163c2d4911902bd0bbe02c8c3f01f2009c177833f06820cf46238c4d1892121c244858f0d5246143df918885df016461f80af01f2007c066889d2b92033c0788c551762310c0bf820102b63c7c74a80010f3a440a146c50518a61afc450878881c30164070425d81e2310c62d817f1fba3c2a0e1c34d0d7e0a9c24783a50b1e464a085c7cb0ff21f1c3f4823b075a0bac1aa828680b302bc07c80270212042c0868c410106070c12e8343069e0d241a68c4b189a312462380d907ba01641dd828d18a23eac62c8a0718a646542868f10851b070c1a18c4b069a311c159834f189a0d24624902103860d346238059021231041a78c4d069231241ee823b0686312c06c825d0196020c05780f9004e1f9c3f48f410f8a3cfc17781c70a161b7414643bb83860d346238349189208ec1a18c4b01b20d3c62680cb02123104086810b015e1aa435d8c5118b60adc7f087ed05110a362fc84df18a509760e180c30212310400f820b041231647428c4c8387446c00f87f3019a033c1dd8c4d04ba311c02c81091882020c086810b015e009c317828d0dba14d462987270efa3e643aa86e5084631241d2816b04763bfc3f387e91e8220cc79f82ef038646823bec3bb18d63132393c10b021a0eec626828d0a6a314c31786a90d761df462845358dc631ac3aa428d8c5e446c00f87f3019a033c1dd8c4d04ba311c086810b021202bc01394a50e4e1aa435d872d18a2316c3be8c53204a136427085431f7231541d28507093614d47e6828c8efb446c00f87f3019a033c1dd8c4d04ba311c0848c41015e03e4285877d18b220d40ff8c43015a4454ae68785176120d60418e9d2a520e94734477d80b2020c1058e9d017e0e9478b842507ae4652317d11b003e1fcc06680cf0776313412e8c4700b204246208083021a042c05780f9004e00943b8877d0efe1d5462c820b20ce314c28685fb017e1ec43d98f1710ce3c1441a91950c5e0f5c2c791a1061231247f38efea3431b7434184c5091610dc628511b8fe60974623909f9fba316a833c6e3204931ae3be83b908451fce78c825d188e23dc3f98c490a0601640848c41010602bc291851d18b2314c10585fb086e1ecc41a86df09892546ae28c4b05724d845d847f3821231043f9820b0a4631623f9c50304ba311c02c81091882020c05780bf0f663c5c41a80b58a0603e401285210a4614746288c5918a617ec8ca843701690eee12e8c4700b204246208083015e03e4012820911ee254478b87f30a061484291851d0f66314462c8c53106a17ec8ca843707ba0eec26247f392a23c5c47b81091882082412e8c470106043408580af004a1fcc35486bb18a2316c7ee8fe11892468463586dd0dce3164629850f0bf6571a7f0c209015e03e4013823b07ba476478e81c70a161f9c2fc8c531e82137c36e82ee9fbb0adc15e8c4b2b922ec2635d1a10dca1b9c3aa8613213d1fce00f80cd12a23c5c47b81091882082412e8c47021a042c07c8027004a3e6483387f318a63f848d08e8d189217e463547f3804e419c7d58c5111ee04246208083015e082412e8c4700b2042c086801f019a3e643d988350f621fe401284371fba4684624823b05d61bcc3f94fdd80b21b7426285f9213e1d543728fdca13f1dec2df864aa0cf23dc0848c41010602bc104825d188e0164013810b021a007c0668f990f6620d44a88f1701f2009462c906718a617ec8ca83dd1892468437286dd0eaa)) (q (ReplayFast.packedGroup 6 0x31640708077017e311c0058c5100b230fc02b80af003e02b497e95cd1762312c7f68309105220ac78287a10776055403743098016314405f8c472b9a007c05b8c5925fa312c0ae80ad1762393c3548059187e02bc02b8077038a03840c18fed0a4602d46208027105a11dc62980130c12203c26b415d817e311c05b8c59003e0aa40ae8c43015a4bf45d882b5189505760e28183016e316407080770016314402c8c3f015e03e400c82011ae6057479141c5838a01dc05f8c4700b230fc05780f9069e0d246268c49041a0eb47d341c581b2057a03bc0b718b201dc06c80e102bf0d0c62540778016314402c8c3f0b26315c2c780b718b20d1402c8c3f017e311c1d5815f189a002c6288059187e164c62b858f016e316405780f900ee060c1778fbf1e3d057e0058c5100b230fc05f8c47016e31641d680770306148c89880af017e311c84f8e9c80ef01dc0428349189101de1a18c4b018602fc6238059187e015c05780f900323cfc78f87e902ee0d246248eff05520ad403b8bb0817f0d3405f415d82ee01f45d840bf816e316405a8c410222043c02c8c3f015e03e400f802501c202fc31581830a460a9c06683a51e8e0834626877f23360c24a074157830a01ba05fc059187e05740ab8159016e316407080b518820444087800b18a2015c05780f9004a18ac0c18523054e02fc74a88170efe1d9c1e0415d816e316407080b5188204440878059187e02bc07c802502ba2ec40568c43040218ac0c182a7074a3c7a0aec00b18a2016461f859318ae163c0ae80b718b2038405780f9004a07140af83458402083462182ef18990c260e7842085df148c3bf913a8393146caca41c58016314424e80b718b202d46208027010e0004629806b0a36182426b87a10c86138441e864d0a65057e02b8f1f0f661eb41d2882b000e0a9c354889082bb02dc62c80e1016a31040058c5100b230fc02b80af003e315483485151886033410080ef176205fc0ae858f0b26315c32e86430c12314c04388310f2e130c62d415d816e316405a8c410016314402c8c3f015e03e47918825010e125c6298c4f0c12399a070c01f019e036c066851518a902de05a8c410222043c012815d188e03841a5815f074a02da0afc15d188e03841a58059187e083c0058c510b3202d46208111021e02bc07c80250f261f0c41588f71e8e0214043800d1892314c23f83f30d5249e415386e9076e1d52070c01f02be31340058c5101f2016461f80e10f263c940ae8c47041e166402b80af1e8e3ddc6248345030505760ae8c4b00b230fc107800b18a2166405a8c41015e03e41a188f703063c8c7a381c502ee0e941d68c43189a03c420e81c90459060e05a8c41004e009404280871892060c62941c582ba312c1a188f700b230fc107800b18a2166405780f90561057602c8c3f041e002c6288599015e03e406c815d176202b462181c50563060479141c5804a02140438c4918a607140e3c6e72ab1071605a8c4107e63ce20aec0d902b9060e28e86e70612073c26f415d80b230fc057820f1905042e83e952708fd02d60058c5100b230fc02b80af0106081c0ae8c470562312c0c180d90d5202d462c85990a1e527c3d98177105611fc00984331e02313c15482b5233a2ec205ac0b5189a0ac4625810b003e03640e280cd02ba311c02c800b18a230fc3bf81c70a0e10c488a8bb1188656e444b41c7816a31343bf82b11896042c00f80d9038a033402c8c3f040e020c0dd8057015e03e401380190f561f1417783a5084a0f5c1c781c7022617e42b2940e85df0ac462580d905dd02d61588c4b02ba311c02c8c3f075a02d2158c15d188e016461f8207015e0d0c47b81c52b92320c5d841c580b230fc10380830016314402b80af0a06147429185170f66314c62c8c55105610dc2cc919f08ed060e02c8c3f02ba311c1d58c4b02160574623800b18a2016461f801f0306140c2838431019a44545d888971885060e62580b5189a036402c8c3f040e020c0058c51015e03e47a3858f0b32164c62c8c571fd256fc39d40b5821603640ae8c4700b230fc10380830016314402b80af004a060c3d588a3056207143e288330b1e16642c98c4907ae316462b80b506121b743738c53086e13142fc86430cbe416a0c1c00b18a2016461f801f0a06141c0668c5501de44545d891f31885042e06c815d188e01640dd9501187e081c0058c51015e03e401380cb069e0d246268c49075a0f7408582b1038e143c28585070bf231646298c5509be1c6c3258f4f0aca3d2a0aec01f02ba057e06780db01b2315427d8c4a82bb020c02c8c3f040e02bc02b81bb02ba057c05f8e952a02002c62880f9004a0d3415383a507161e4c62c8523102e1dfc1e0415f8016314400f850f0a0e316462a834d282e3ea445e415d8376002c6288059003e00940af834b11ee060c625815d05420e941c581130ad2159417785030a1e033462c877f281d0bbe02c8c3f040e020c05780f91e3e3cb40c0903c82bb0bbc62a815f069623dc02c8c3f040e020c0058c5100ae02bc07c801f0a2e505c62d80cd1886130c077879717621ee4418817f0a1e05743bf8c5885df0a640af834b11ee1aa402c8c3f040e020c0058c5100ae02bc28387b31056316c24d8fa51f7231620c1c025030631541778f631dea0b5c62280111761) (q (ReplayFast.packedGroup 6 0x8cc6238333015a2ec415a80d9017e1274283823b18920d24066805f187e0b4445b805510623cfc69a8fed0f2e1fa4002806f02b20a1a168c20d068e313211dc233188e02b45d880b5056a11cc05f82d1189a0d3c11d8347203e30fa1a3c34f040e08046208c4323ee033211dc233188e08ec0428507015a2ec424e80b506660ad406c8055001620c479f8fed0f2e1fa42c7806f050e05dc0ac834685a308cc623823b010a141c0568bb1093a02d419982b501b2015400582d110623cfc7f687970fd2163c037828702ee0eb41a3c16f187d0b4628380ad1762127405a8233188e0ccc15a80d90016083461f82d1050e1fbc7898797025a01bc003817702de163c82042d184660e9c623423384660d2c6268427016908ce1198c5500c23d42119c061016a02b45d88c5b059e12d406682330a4231441ec85230a3a0a9c62c8c53074a0f7436d85990f9a20b4001882b0f420b0a119cc5b2bae1aa428180ad176212d405a873501b2148c28e8c5918a63e2c79e882b10761e8429b88a52aa6193462181770465057e198815e816b312c05a8c5a859313c42a542c3893a215215bcf871885097e03180cc816b02b45d880b50d52097c1618c4700c20d1c5078c450592314406f82b6859302b41ba8bb0858702d43558c5106864f7205ac0b5015a2ec40318c510946237405a806300c2017c92d9347016a018c03080ad176231442518c4700be235c61f42bd848e0a8a15bc4e518a9036e2518784816b02b45d880df0686315406680db0a06148428e852318a2314c62c8f8b010e20a479e8f05016a097c8378033188a283c62391331e3a40ec626425f815a2ec415e82c9188e283c62240b581be31540568bb10a3a314c2908c511f1620ac3d088291e0a3cf4043852318b2140c25a80db06861c7405a8c470d7a097c05b806c84bf02b45d8800b000600d40198c4f188a3bd411e9105074a0ecc16140b5815a2ec489987eb2b723132056c05d015a2c2c12f8c4b068602d438580cc846f56dc62640ad846e314462d80ad1886115c62386ab056e030c06280cf01da03bc7ee8c4b18aa1094199850709360b448e49528856f08dc6288c5b08ae311c35580ad188601741b982b71896037c1a1833d18aa033462985070936148c21b8c5908f220dc45242b7988e08dc62d805d056e10c40668517017e3152218c0ad0862310a1b9cc5b015a310c02e872d016a312c39a848f18a902d605a834306e50a2e3d48c3e846f2534807415f861a0d7205ac25f189601740af80db0169057e12f8c4b05b2311416b8c47046e03b41548c5b015a310c02e800b02be572428184c30172482419d833718aa3134624894d067a148c7e88c5118a6316424d84370ca211e4413882910ce3c1414583a518f618b431487710bf641fc62044c398b6097c625815f2b92140c16b8c47055202b4621805d01be25342918c5518a2316424d86ab040a54a20afc25f02bd123e28b80cd08630d3c79c44258666141c24d86ab0a6e20ec79e87e920110cf628e8fce85a302b4621800b0ca2194c8d48c58817f3144623833301b6140c28e852318a631648cf80bf226254a205fc00b040a083c6218c3f015a02fc5d8882d105220ac78287a100de0cf40bb82d0882b081462143d986a21474629852318b2467c21b8087046a016c06d850300160a1411e8245188a3124198830d082a138c3d88f3f227a1cd43fc8f3d05da11dc23c86e118f6165c2ca859920ee30fc1ec8798882b032c76a83dd841e08443ff43758a420d1a032c51f068e43ec62b84b30a3e01841a6806501990d1e7cb801181e2310c0c98a0f188a03d462a8347002249821a3cc5b01e2310c1a387e1187d0d1e06780f518aa12d45078c45059201bc3cb87b901e2310c1d28cd91e2a31246208429228a0914626836506e9019662580650b9e030c0cc82a5084e31341da81b512a5035e01980cf01ae01b462182c101e2312a1a2c00b0b1e164c61f83b502e90c2615a833301b2002c3cd87e900de0eec0bb911905a30e940b642b18a6e316a146c525056a0ccc06c86a92b6a3e7462941c5989e00d425982b5051a36acab341b1987e083441c41839ce2313a0aec67d0d49055688a88bc81c33dd45d840bf8016163c2c8816f0346315a058c33f0542543c62882a3086602c205bc2d118b502c6354806118b602c405ac0df18a902c606d850713f902be8f6912e80ef2ec405880bb017a02bcaa68076815f018476340779886312c79c8c43176202bc623850300b2054c3bf80b50c92492c03b922518a6142c62885a918ae06c486a88ee80ef140c3bf86490b1e01640bf80b10016441c620807707ae226c2128e95075e0edc3ce82cb249902d66218bb102fe054c281865d2812421462b81b11fd21afc35e8c512a92142c2c9894f18a655e42e440af816202ec05e8c8280ef1dfc05d85030c92492c2c785f91e1e226a02cc34d069e311c8f98c4c8017007c0138059187e002c62880b51882043c08880770a06143c285850718b2314c62a860909be135c37187550ef639ac9128c4328120d341a1834f188e312c626834723e62ec203bc059187e02bc07c801f016e316403b81c50306148c06680bf18aa44547d480ef1886312c5d8817f241902fe0e280b718b2060c070807700b230fc05780f9017e310c10082b0817f05740e28183016e) (ReplayFast.packedGroup 6 0x1da406b4013801605b402c800701e202d40568013001a208402c800701ea315405a858f015a2ec424e8507226211f206bc00b02da00344108059000e03d462a80b50b1e030c0568bb100223bd43548c450066035c8cb85b918a23e5488640d780b202b45d8800700221aa407a8c5501e202d42c782a92226004e0dc85b118a1003602c800701e2310c07a8c55016a033c0568bb100161e5c0068c4700221da40098c570b62169c6288247093a035c7b18f87055201ba06bc059000e03c4621800d0fc2311a009c0b500b202b45d88007001a311c00887690f2e03c462180f518aa033c060800b0966065406b9509188a313c77a823d07664412006c797015a2ec415c8059000e03c462180f518aa02d406780ad1762003462b85b118a212740c9806e801b12cc0ca806e800f02d40038c510b62315c0568bb1002612cc0068c54802702d40038c510b7a31642d88c57015a2ec462580d9188e0c2441d800d18aa142432782b0801b312c02c80f32531001e62580d9188e0ccc0568bb1056a02d42c780070f2e2084789800d22620a24009847a801b001c3cb8c4b01b2311c19980b50b1e02b45d884a118ae44c42d6800d18b1001e0568bb11896036462382b500b2033c005800702da05dc037849d02a9001e0568bb11896036462382b5016a163c02c80cf074a001c62c85ad18ae1284070806e800f0ccc0568bb1056a016428780db040a310c88a95cd05860eec00390410fdd036e02c80cf0215036662580d900161a5c0b640d9816a05a406c8c510b721704123910a81b302d40b481771896016406780c3015a2ec406c87972a8e311411e82a105523a5a06cc821016a05a4625858f015a2ec406c8c590a1e036c19895371891036e05680590186003435482a4801b143c4108059019e02b45d8805508fa11fc24e800d222a105441840d9816a163c02c80c3015a002c2db85bf209a091c88a95cd054e141c354847c816b002c0ba80d9189602d434b8c46816b02d4628913101b2312c19980ad17620ad405a8c51001605d40b78f0700b2033c06d40d9816a3144005817502de3c1c0bb83a500b2033c0568bb101ea315424e80bf189a0ed462382b900de1e5c78995ce817f46ec02c40b5801605d40b78f0702ee016406280ad176202d40ac9007017e03dc2609532817f002c0b7817702ea016406780c5018202b45d880f524ae312c73295571f420cd4342876b046e311a05ac00b02de016405680b5222a06e205ac00b02de016405680bf016a312a05fc0ad1762315c2598525001605d40b78f0702ee016406780c506a203dc11582cb00de1e8441e82b10c9e3164324877f1f2502d607881b880b302fc6288521017e31440568bb10466311c1018059187e083462680632212312406c87971e2623ea02cc059017e314403180b50466311c0568bb1056a002c0ba83a501b21e5c7898eff24d2312206cc059025a315405f8c51015a2ec405a8233188e0ad40c18bdc80b304b462a80bf18a2018c0568bb1016a08cc62382b501b208ec6269109189201643548f1d1e261e5c0c385b118ae06647f84187815a2ec405a8233188e0ad40968c55017e3144031823b189a442462480590d523c7478987970306313c1018c3f041e31642d480cd055e061a02cc23b189a080c0968c55017e31440568bb1016a08cc6238059187e083c62c85a918ae39bc0e24059825a315402c80bf18a208cc62380b5015a2ec42d885bd18ae3164259864f061220ec158423b840602fc628820d04220a2a101c203189202fc628806324d202fc78c4203825a315402c80bf18a202d41198c47066602b45d882b501b2015404291d91e7e1aa43cd81831fb6313a0c1c03509522152096c059017e314403180b50466311c19980ad17620ad406c80550a26316c0668349189202140968f3f23b21e6c3549065030504b605f8c5100c6144c066834f025906c61008c42825b3134289820d0422080c61f8c5918863ff42de8e7b0cc21c2432440e1815a06645d84059825a316405a8233188e0ccc06c80ad17620ad407080590362313405f8c5100c63a12096c0b50466311c19980d9015a2ec415a80e100b206c462680bf18a2018c284850d18aa314c1a78f2880b3038461f8503017e314403180b5015a2ec40968c590a12143462a8c531e5211c402c870d1f7a310a096c0e1187e02ec05f8c51016a03640568ff70b52313c0968c5500ee56cc894412d815a2ec405d80bf18a202d41198c470a0a12a4629828d2a5d038605f8c5100c602b45d880b50466311c15a800b01c205b40b783a50b7216c42de8c5718b214242868c5518a6316c2208f29096e0d246248eff1e261e5c0969065005a313ca3093771ce1038605f8c5100c602b45d880b50466311c15a80d9001605dc78381750b6216f462b8c590a12143462a8c5318b63ca425b955320220d243cb8c4d2056312205fc00b047602ec07080bf0b1e05bc7838174847708cc6239131015a2ec405a82b50666036406dc0db18b505660d1816e817f038402f81590a16143c62980bf18b1056605a8233188e0ccc0568bb1056a0364085d131021502fe05f8c550a2a02b45d88f2902b2125c40e95bb0a91056605a8233188e02b45d882b518b60d243558c491e3a1fbc789882b0f2e11ec003812c81c302d41198c47015a038205fc473016a)))) (q (q (ReplayFast.packedGroup 6 0x2b45d882b50012311a001c001015a02c402c80f7006a314c621806718a2001c61f8bb100da311c00187970f723c4c74784710b1e1aa4ae9889a806b001c61f80ad0a1a00d2001cc4300da311c0038c3f015a2ec40bf80b100b203dc62580770002019c62880cf00d201ac0018c4f1ce248a4354858f20c23a5444d406d80ee00040338c5100da311411e910a80db001c61f80ad176205fc0588c4b00ee016406780c32a8e1e5c3f880b3189210ac0368c4c816701dc00080671cb63142004c0b1189600040568bb1001256c2058c0010176001c61f8059019e02b45d880f518aa01960328ec680ef000405d8007187e016406780c5018602b45d883a500ee311c12e8001074a01dc62380b10a123164292806718a202ec0038c3f00b2033c06080ad1762312c07b82b52b7a3c2c2d491188163001c61f8059015a2ec462a911501ea310c44b8c4a80ef0164032881f18a901960338c51015a2ec42848c590d7e0192033c007187e016405685070a1e315488a803580ee3162004c23d00b2030c0568bb105520a8c0048c4b059e316a004c05901ea576462a400580b2030c11e82a905461dac06080ad1762002c1d791050596313c0588c4a8003016406080ad1762002c0008005188e0024154800d075e0edc16582c51896311411e800f802602c4627400d855202b45d88ef70e5d00260038c3f015a2ec40c28007187e00d40d88035001a1e7c3fe879710421fc40038c3f041e31641038c410002001462380670012312c00580b3075e0edc05a8c51017e311406b800f1891035e02c80cf05da057c36e872d21fd02fe02c9115000e30fc06080ad1762002c0098c4f095210cc465847718ae163c17740b580b244540038c3f041e31641038c41015a2ec40328e570d8102ce02c9115006a00343cf88690ffa1e5c3f88007187e081c6208001000a311c03380091896033c06180ad176243dc624806d188a1c8c3548c5b0e6a12d436c86fd06b901b611c8f68806b00040028c4700ce00246258007187e016406780ad1762015477d802d000600d40198f1f189e31141d280d880cf002c042808318923104007c245015d00160568bb1000e30fc0c289510002001c61f80590186003c0028207041e310462c800d0f2e3c4c7dc877f074a108477f8162801b01640038c3f0402310c88a820f18b2033c0568bb12a1201bc62795cd096631447fb8c56800b00346258951000e30fc02c80cf018a02b45d8805510623cfc77d91e50f2e1fa4002858f00de0a2423a86a91ffd003e0038c3f00b2033c0568bb1010a020c0598c491882482c785400d800e30fc02c80cf015a2ec40788c430402320a004c007187e01640788c43040203d462a80cf018a02b45d8805510623bec3cb8003006a01bc7918c4f093a163c8038c508003001c61f8059019e02b45d88c4d041a000462580f1188605fc0048c47051e472a004c007187e02b45d880590002312c0788c4302fe003462680cf1dea3114019800f114e01a40048fa2801f02b45d88ef50e5d000600680ad1762000416082b5016a311411e8c468003016406780ad176201540038c3f189a08340008f3f0fd23c944188797001a03140358c4f00da311c1d691cb1d3a0eec06b80bf0d52019c00782c3230a31442c78fe280db00340038c3f189a08340568bb100aa0164067800110621e5c0358c4f00da00b40198c4501b308f402c80c3018202b45d8800b054e1aa401594b70872314c628878b18b501b60038c3f189a08340568bb100aa016406780011e6101ae0568bb1006a01b2000c00d189a001c61f8059018202b45d8800b010a021c00080091892314c0358c45047e3fac62780b500da1e5c3dc818520a5035e1d68286816b016406180ad17620aa415a82a1188d01b602c80cf015a2ec4005818300d2445415b406b989a02b45d88007187e06140568bb10012001c61f820d00b2033c1d480d8801b001c61f8c4d041a016406780c1015a2ec400583a5001a311c05a8085010e00246248c53048a01ac6278feb188a01b462a911501ea310c625817f01b101b60058085189209140438c5300b203047f58c45010631040048001074a001c61f820d019e03140568bb10a4a035c62580f701b2446403687970f7246142c7900718a21e4c62c865f039101b60568bb105820164067901700d903660ad8f092a8d035e0038c3f00b202b45d880f10022310c14c817f035e0b1445d406b816a002400083a5000e30fc1068059019e02b45d880d7189603d40788c55188612a40bf8a1700d5035e05a8009000e30fc106805901ae445482d40d7874a001c61f80ad1762035c3dc818502b5035e0568bb10f2e0b2c0c140bf80b2315488a80f51cfd02d60038c3f041a02b45d883a5017e3cb46254013847a4412006c007050a0ef2003c059015a2ec400380f11886064c070800d1e26016400380f518aa02d406780ad1762004c1d2876d01ae311c06d82a906ca3bfc06c8c49070e3aec3aa95d10b72314206dc0d7188e02b45d882b901b5038602c8f95000d036e00980d9016a05a41fb918281b3035c623800d1e26004c1d28eff1892218c02c800701e2310c07a8c55016a163c06780ad1762449c622902f246a3e5405c8c4d28fe1dfc3b88c590ca218b206bc01300b2001c07887e48027001c05a8059015a2ec40098c470022) (q (ReplayFast.packedGroup 6 0xcfc8954207828e052c02790e081ff081c07f479b809610ec27a846a8593144416447998c123a323cbc74b24a902ce0598af7094212642498c22816702cc3cb84ad094a30aa3cbce2509663082059c0b31c4d1e4e3a48751056d1e2e1f48f6a8f13088496d4785828245523bec5430e751d1e32a8eeb0bf91cbe30e8f7a83eb184c0fa84fc8e4f117ca7c869f0e9e1a042c5909d25c51ba687592668dcb114c76046e18a46192236dc551251e02da36cc29d049d1b162f68eca8d7b0a5414c87248d670efc1e086aba5720f9a34bce8f09f1194e33d90ba89c717b4271465198de3f1c332464f9faa40a2271d0a91b5e156427185848c87012c7e0462f9fea4dfa316c5eb0b9517063ad85530b36214c96245b981ce131a2d9c6710d8e1ab22d8c09b098d02ce0598e368b4f156c9ba8fee8b2f31bc2a5866483cb049c0f2459588ce164e236804b09f9164655b83c915c114de040805501a246f229ac51720d914ce3b485c88a3f13440ea45158e320332287c767287514268d2832c8a071344ac285690292013c023917289f71bac1a4872889cb4bf439d44e38cca4edc33344c585fe093a261c37b073513061e083c306960af2247c1c10432101c771908b2a8511fe1bf8df688fb0e1c85b447b82d23bc40ac946129bd11e631f917888ef18fc239c5612165115e2e890ee8867019c3a790bc886322d43bb4425881a3d62119cfc50dd5080e1018232882b19c43af874687df156c26895850b150f76268958487b34a14a6540658cfa019c0ae9173047e0124190806487771d7c425887f1b150ea645683a7901621649fe83e081c3146c070434799da339c6568bd119a247cc66d433b86760d1c5084375a086121a1b9c01b004a05221aec0c304590d1e504833b089e282a1a2c04f20150cee91d8a08866f243419b8121024e24e219bc95f023e2a5a18ac04b20150c363b1878086133f5c3c04305869610720dfc49720d620b2043c087037d0be608392ca85df18dc33585130b950bb60a085870ea615742af93fb07450b461bf94db28050b3e36093f4858f05443fb42c3808e4c5a15dc10303a50296072804701490ade821848a856315a42b38e62855f1da414c8ee7289205a483c87530ea2171c2e4947f0a3e12140669495068201cc0ac82da851f1c34210428da87a2b8a145c61921e50a2659586ff14bd0a1e32b929b0bf9097630c913f0bfd08ee5ad8b9684070aec4d54005800a47741018b9e846f2b0c1e48a8a846726ac15c82ad17fd080e34791dd2829072601481c586920c020d8c68b00cd065e0d588aa832b009400c827c830f010c03e41838ab21574a7e416388c2162a0afc37f027a0e8a0adc37f02ae42da0acc04d008606d20abc3f7084105561bf93f4825b0fdca3f410b865a0fe496184fc81c310ec26f40db804e00740a340d981b2271c08f8a9281b3048409189a481af01841a693248183146c066400b8016322c63c830d190102fe05f8cab031e2f6205fc17d030a2f3a05ec61716d902ee5b98b59170102e62c585f2816f1d2c3a983c0816b11d435940b395ee12a461640b181020cc418788a8815f1c3c4b680cc8027018400940ad8f461e5c3fd888d2aba14a41ae4077832e2f52037c5592afd01b62fa858680d70be4375406789a21baa032c0a3018603a42a7830280b300ac72a9400806b13e4019c4ff002303a4051400f8ea21d241df400d927e103c4a2400b8016376c1898db480170c541878dac80130d0c39c8370800f169c2d98246800b2c5c3628b2080071c84394851d0dd500060038c3f001e3d5400783a5001a311c0048007187e02b45d88005188605fc0008059019e030c00580031dea31140198bbd00d231243cb82450f7202bc88391fe8007003c1d2800d188e00240038c3f015a2ec40028c4302fe000405e8059019e312c07b8331000631246288c5b1ca20fbc3548c5320c61b9cae1400f801a311c0048007187e02b45d88005188605fc0008059019e002c0078c4b06620cd40018c49189a314462d82450946554c05787971f1a3102007c00d188e00040038c3f00b203040568bb10016004401a8c4d00ca31245de8c451dea08f416986bd075e003a032c035189a00346238009000e30fc0568bb1000a310c0bf8059019e002c12280af18821fd40168033188a0b4c18c8d1c806b016407a8c55001a311c0048007187e02b45d88005188605fc00080bd0172033c58080690f2e0b1c89c400d8012001c61f80ad17620014621817f000202e402c80cf01860304005833324120cec19b8c4b18aa313462483ab1e563c140068c4107e644bc89381db188a3d2420095910ca20c143548c5908421c0c7f4400d800e30fc00080590182482462a8009015a2ec40028c4302fe033c7fd8e950f3a405c0374009815a02dc5d84005800201640568bb101e2312c1998335188e3134004800d058200146224009800201640788c4b066a31341988c490666311c05e80b9000e30fc0568bb10006314400487972baa163c1a2859918ae0bbc62c400980b244540568bb101e2312c0018c51093a001c61f80cf02ad000e0008335189a0cc46248333188e02f405c8007187e016406780c5015a2ec400586bf1cb60ebc1db93d7030a163c92695d50f2d00060038c3f00b2033c0568bb1000202ec004800300ca4452004c0b11896) (ReplayFast.packedGroup 6 0x27fc4db8acb04da53b410f812709124ee46c18ced1e1a474435047b5a626171498e8a7a8b8b1ec482786310b891ad601084310ac210041fe83f90d6a1ed445088a5114e2b6437788a915a629ec4ca8abd216642f4a1987010c2a06ec45b94cc91530fe41fe84010042228445284310d6a1ed456c86ef20b222a455a88cd1f36205a454c561115226d44d890b3217a1034380861503761ff445bc813116a1de2454d2fb1582049c2b08821037642f456f48a78c624cc2452c3fd114a229c37783c91559229e1fe83c91569229645087b507f20ff42b090bd113a228e1e48a84913b10041fc81bb0f6215842098f57102622d476986151139228620083f907fa20ec9fb489d8b8a183241dc5610c7e491c3b290550b8d1ed61fe843126251ad62c886f50dda1ad43da8ac507922a3a3dac7b509a22b5c55447b58ac21834309904f0c2a06ec41d8a7d159226cc55f87b515a120ee93888ad10163d5c1e48a828d6b1ad42b0883b16691ad635a93e5155d1ad682c863f0eca11dc35a483b8c7e20ec41946b58f0220cc924834f0d6a1c92448c6c1078521a68509279077921767cd8508840f081c4c186ef1315205e39d854328f9008642e8021102d205631f87650611081e37a86ed1301008682c840107f21ec42b083fd040e4e7497985e922aa20541308585058e008427a84dd065a0914178945105b5081e82c840107f21ec41fe8891102a460c1fc83fd08021ec482c8891102a1584450858521aa21a410382c708e2497c14c889c91430fe41fe84010f624164448876d0ac2209444e8061052a0a648bb863f101e1374066946100e24dd4172489d8f6220543b6856107861d441c588332b3a50b4937816326ea010417048918eda15843d58389048e12241e1882510d1205e1fc840107fa10c442e881690d343542b0876d0fca17240808206902f2b6c2f4881722a921761fe83f910ba1174434930d102921a642e845f07fa10c456d485d8ac210041fe90e10b1617a443487490b562172434c3f9080215842c590e10bd22094448867b22ee18fc434489188020ff4941954e90d30fe43a8867b29d6203e1e18869078113761af8365019910c62b0840107fa0fe4270843109ba4c34a7c8815101e43842c590270d3e20941639301278a47aa40ac5e922aa20543f980312381203e21884dd08ca53e41fc83fd08021384407889d21aa2094448939c913b53e41fc83fd08020b1c2c185c5278a19f444bd58123051e263c489d7043225e2448c76d0ac250b4a6594611ede19ec1e1886988420a5426048639726087c4f4485da50655940a34831921208844de45c58ac2439c82a85c489bb137441885cf07fa146431893b29063137421886f10b9e146431889ed07fa18c433e9581289d137637b84dd16a6137437b83f915fa137441884310dee138420083f91642170c4f4844f0cfa049ca8f8833107a20fc5d782511cb2474c206912d174d215613686a69077272430644dd88621bc41fe84dd16a219f4ac0943e89bb20c421886f107f2137457d867d2b0220ea26ec4dd106210c4378840110aa279c58f8127089e20f412886a690ab409c21844dd886213842b0840107fa0fe475693c129ca56747f5843b2112137241ec57b22b2130a41dc3cf140520e61fe943e906f45641cd48358a4e3dea419c561248e2fec975483188621bc41fe8ab509c20fe43ff482d904a45da415c1d129b11ffe33e86a121b245d2218c6fb07fa2ab437d84310ffe17ac96f47ff8862173c3ff86fb07fa2ab420086fb13c22d2c5c58b17043e20a622785270cb6209e767951e904b16b482a90e6886310c41fe86fb104a05a43fd482587fa4a24556482392ce28ca218c6fb0dee2e7c3788b9d0a3218f42b086310c7e10c43fb87ff09aa208c2e487010911208e1fe881d0df616ec3b684e108ce0ff4a3e882301de511479d8b1690474a24270846715462a54a138a88903b00c48df44318a3218f431f86310c2a1ffc37d84e10ac210041fe83f90376054482a81d117f6009c7db8af5086222fc41285bb137e06cc1188f3501d602ca218c6fb0dee20743788431104520962e4910f0ea9208e37d8b4d13c62e3493d821f16321f5c2ee887725f110c621889a9156a2a8c380840d24f62a9c3e787590f2910c6411882113ba1c0420687fd0862276a411cb870e0210343fe8b850863204c3ac8430904349ec40fd08b0ff920764ef8af315562e845a48b890f6b1ff409387b5102114662b0840107f2439c30690550b96171c22085191d351ffe270840107fa0fe43ff90d5102f461c1634815a9b218c496b480f8ac218fc9238765212e41542e691770e264c023ffc5e90df61fea3fec40d2a551fee4c283d115591fe608781d68b37155c310859a8ec350443b08ae28feb2d6c5c147f3826604fc01547f182ca55ea111c1ff04451fbe0798fc68fdb174c95647eb8eb64d523f4c49b2b551ec6266959e810b0214abb47ad804a1ec229ac74f0f590ed607a8534860b0ed4182449f8d7e127a076c0ed26ad002607a80088fcf067475047e58bd255d23f0c769239d1f36030885c83ef1dc4a0f40a583ee02923e5c5592ad91f1e07490728f8b0dfc85747bf9d5a4eb23d9c38b29051ec600c940a8f5b159c52947ab87124e323d4ce8f245213f23d1c6eb0a4249a23d0c04d1db1088e06982228f3f))) (q (ReplayFast.packedGroup 6 0x339c0178209066a0aac3de834719f900ee1fc840103aa0ff40a58771024603640e08d6300760d7483d842b0842351201dc05b07f20ff4200812301b207040ea814b0cda331c0f6832306560ca407480cd065e352c6b28d571aaa353406e803b0472046410a8117010d046602d81191262085c08d80868233016c08c8217010d036606c8959024e24ca056c3f900d21dc40568179869e1082056c3f90042100446e81d50c6e0ff40a580690ee2241c47d858f061605e4336822d019e03ac07280f11a8a10ac6618cad19ce33fc5e8800103860cd40178cdb075a0ad48c987b9015910ae2068123891e048c49741c3998632b46738cff17a200041048057066a00bc1558cfd068e1ef444685070f4e33d479285b50882070a1a3c4e109da466467942ab89ce14120bcc3f9004210040ea83fd029639ac66381ed06460cac19487c701d20d1c066834d08561e3c6a58d0d1aba35546a68d571a9e05e415590388f1f020c0ee80fd1a26360c6cc8d6d1af636346b88057086a00ec1d682ab0f1d10ae6688ced0856339a1a3c14b00ba018445c8346891f047c0908a8080d323ec20088bf091e241c47d80210b1e10041fe83f90c720754469866d121a235410c8973038201a4818814b1176330a034c21d1f5e1f1c5f28cc718d200bc027814701f20404686889b1d2a1e741e7806891ab243447d88d307f2008420081d50c72123c48388d51a9524361fc8639121a123a48ac6bb1ce1234e01083f90c721004247890711f608b407888d3121b0f444a545058a0a1ef2469c63906ba10840ea88d31aba23560e093e291a74f8c0e08601884e355a247c90711f600842c7840107fa0fe446e86150c7218dc0ea8aa1127a2a1c46a88d304323b240e08a9b1a961f2c6d7835d0cc208b40a381151d4644ac2108d67019e03e42478ee31a1a355c6ae87cf066a102c42b8f470a0a180246ec8fb11b924262ac8e730b091fbe82287ef197123ee20083fd102e23ec1fe85e7004210041fc890907a222f44b089711292456c1bd81c1107e2024a6648fb8bce00841fe83f9120e24244868127122a1d9431c8781080a0f444b888fb129124564c88aff2a062e0a486c3d112c1242654c8a85153e540c49d490788020ff440b48fba2b60dec0e09037107d23de1bd81c107c217fc96784050c2a451a46ec401117f31bc1168666917b22f4ac78121023e2a6245ec9611226049c49d48bb823e245244eca8507a22522412d40715492076a6994cc901f428419647f79ba2222c6f147b5880e550a106c20d2241146631f87650d6a0c22279ccd302f63452218cbfb1d7e07421ecd2d3156d0b3e4c786f51309008628c876d0ac2203c27981690b920fe420080210f6a20943fb847108620b3c85e87ff0e022272167c3f907fa100428c87b50c6213cc3b68561101e05a42e488250fee0b3c3a8847108821ad440e863d09b20f644138f9b0e76150c45bc70d0199209e4198b9f0dde2aca167c4710ac20b3a412c76d0ac22fec82186bb294113ce1fe918307fa10c456d87b50c62100411783fd0042052c1fc85190d6a203c40e876d0ac21ec427994ed0f5622fc41988ef104a22dc2e4882708da518401584ff244a3aa2413d4ed08020fe400c826b2b3a484cad08cc7104d22dea76840107f241540b58cc7005609acad08827a0e22eaa412c51909e60a6420083f90f6a18c41fe86b5101e207431e84dd06563f2416f44f388020fe43d887b50c620ff428c880f0c7a00843b685610912172482a87f7045e23bc0a593b109e6331c40bc817135913ce7e484f321b602ca40bc3d11225203e1fc8401104a209c40b87b50c7a0fe420085190d6a1db42b088bb285a203c26e8bfb117a1fda40bc827116e1ed431e8631004215841fe8817114a0ff446bca23119b0f3c55648cb9f924674a9d8500917f158434190bd17f645ea413c8b70f6a10042e786310c2a008421883fd16662cb44e28b2715222c14229882724cd22f61fc942d08021ec4268946110d2027c135832c902f10041fc87b109a2567400f801908da153c8b9832901d2205c2a648bb853250b41de947f1d0922de1fc8401104a146435a876d0ac250b445b875117f60e241c587f711763fac35048bb8ea21a7a45bd101101d22a63a8880e8f6b14643b6840107f2439c82a87b517f60f02452c6ef2539228629f873a913b2ccc37a8b3c90671bd440ac6ed17391ed628c840107f2439c82a86b50eda10841a58bfb07851ad62b0863f248e20cc306851d20aa4444864451987f220541fe83f90b8a1464203828c8a330ff49ce86b507920fe41fe84010862008428c85c50b9e15842f58ac715c626dc9f792f325f6049c41081bb0c1e42f430a8adf24ce1bbc4368ad91cb253b43bc46b587fa29fc1fe8ab907f20ff420085190b8a0df42e786b50bd62a944d686e90c2a439c0dd94cd102622d496446e98dd249c235ac3fd079a24ea103d4ed040d1716a258a84824717144dc8123120d1716093811f128d14661fe83f90d6a228c35a83c908620ff43da85c5151a18c428c45c587fa0fe420085c527dd1ed61fc840110760ff455c86b508620ff4989864d0042158420083fd113a4ecc307861524e222cc439926713591ad61fe8a7f07f22b041fc840110762b8c1fc83fd080210c4010883b0d6a1ed498990590f62193420f840d079e) (q (ReplayFast.packedGroup 6 0xd2c3f78420807305a43b685590f9636bc4ae9031238204cc01c922b115100e6a2c917d028e00e4a304057a942474201cc4390fc900be49b9542802b0fe401785eb002a411401c806900ad02360938bca80d305a43b6806100c6031c2e484210ea647e202bc02f0bd60054332866d208a18dc115803900ae00ec0b4876d036a01a404180878b92021605b834b0f2d020e0b4803f003a01ec14a834f077900fe0b483f900aa056401f94a1053e0ef47b5880e80d308ac066405782d21db411585eb0f9640c48e087e50872033402ad46101b900ee1fc942d08020ff401d8f6b084242841a593f507162f9c902832c807705a420083fd29e25124a2c87cd17ce48143cf832c8073008420083fd07f24fb401c85c503824c7a01cc02f0bd60fe47eb8021080207546ae8039064a180201cc02f0bd60fe47eb8021080207546ae80391aaa0c6c3004039805e17ac1fc8021080207547eb8d5d007231a41948600807300bc2f583f91fae008420081d51aba0ce41738d4d07fa4bcc154830b011200e4196836700ae164200ac3f90042100401781d507fa005402a803a80af1bd437687e280ab17ac02b80551fae40a40348d5c80af17ac6368d4b1ed6021a02ac1692036445c2e590cf0a2649ca01dc01507f20084200802f03aa17ac0bb864d0b1e355c01d83a502d23434213842d1aba352c115901b222e35a42e590a7041e4fd402a8161069635943e184210a1a21ac89a403b805e17ac00a83f9004210040ea8d57084e3f5c6ae4015805e17ac0bb802108020ff400a8c6f0cce445c042811b205200ec0b481a1010602347018def1bfe304410881ed1e524bcc9f693f719120cbc1548056810700bc2f58015007605a4042802107fa02340418e02811b00bc2f58015007605a488b8c6f011a407ca04853d07fa4c4c37b8590811b0ff4056403b8236021401785eb002a445c63781770c9a00842c7830b0b96144c02a808d06360ca41928123065e0d7c1b0809300763bb427f85968127041470b403b8376342c08b81190472024c07f8d3b18ba2f6c068803a81271eec3e18f4110d60bac0498e1e824717ac2e58513222e033208dc085005e17ac00a911718de05dc32680210b1e0fe48088fd70b963a0499c851300aa4424375808d0682417c39c8e5d256102367018dff011a3492042c02f0bd6005488b8c6f07f2021480885cb02f2144c32741179bd6347c046c20b022d021601785eb002a199c0bb864d0042163c200808d03da0c8c21380848233370c68d81178bf614348f880fe820b37a46df8d370472301c07f40859c3e385c6f0820b0bf61434314886510ce3c9404280ff18363a24696408d805e17ac00a91170cce31bc0dd81770c9a00842c7830b084e387c105808d1a5a172c07f80550f86385c43580938bf61434314408d992205dc0b48f0d0342351460d82cb0119020e2fd93ec80b70984135802a80af188c29b40559e5211047528717206500ee04185fb0a1a4fac5da805517b5005601d802f0bd618e43308093002a015c02d842d1911016e1fc8f6b022d015e01785eb0076198431b863908020ff41fc832901d2046402e803f019a016c5f381b302d2015a02dc02702ce06cc08280dd00af107c4b74015810605dc010858f08020ff41858c7303da0c8c19583290f8e36646ba8d6d1af6363411c82bf007a10d408c805b17ce1f9c07c8d1300ae005407f405b810606cc66885bd01fa096c6c987df00b61e0a08cc1b70372059c5f340938cc218dc31c8615007600bc2f5864d0125034e7568bc0812710041fe8093036606dc02e804101de053c0138105019a03741fc841f07fa034c97940dd8eda3c0c7b7409387fa022401083f9037605dc200830b02d2059c20f92fb25e64fb404980dd03c2331c5e58bc1097a13ac27f931281bb0aa402f830b011a2fcc07780cd01a70d7c4b7409383be07fc06982231e8a1f6c01b87a5179613ac049403b805e17ac20083fd07f215646d784e3206204cc3e3803b00be05a42df953f0fe61e848a0832d1f5202b61af92f2807717ac81884e30cc236bc0a8813312ba15640bb858f036e3bb4154803b1a1a352c10081190b7639c435480ad1a9e08341d58d5d01ba3a9a08cc7e5083e021e2148d5c807717ac8188daf09c6257433081b71dda1f1c099855902ee00ec6398c5d010e1f9420f811788523242043c2a90b1e16ec73886a9015a31f4106900101ba324201dc5eb20623bb41548daf00ba138c330813312ba15640bb864d0b1e021c2dd8e710d5202b408b82af0075045e07f87c11e4a3c143ee82231ae255848008d8301bb0cbc21040ad848e1b0414c8390810f17ac271866112ba05dc326858f0fca107c01d80ff1e4a1f741118d8300d350f49fb403b883e34b42148d12805f10041fe802111f600bc6d791db00760d7403487710f96051c08080870cca18dc082855909ca1ca429986bb0e51021e7358908807736bc3e58147020a40c42ac866d122a36bc3e58147020229cc604402f80d21dc448388fb004210041fe83f90616052c46e863703aa02b402f85bd0076330c67a808300b600bc3368cc719a207b4191832b06521f1c0ff8cfd19be33546738cf30a1610dc1988239007a03740de913c805f016c1fc840103aa330c02f830b06ba19841168e8920f6108467f80cf01e22f446a280010a0e) (ReplayFast.packedGroup 6 0xf637a8aac802f005401083fd002e2a9454f811b0c3200f208dc3fd07f2005c542820900422a7c0e08015154a100408f811b12760e9c43793a324cd046e54f81c1154a087c0918a992766046a091c8d122aa082c08a8a7f0386422c3da411f950a103401ecab90e12048c55b401787f2005ca2583f9002e236c01e83fd0416227200bc03d0042005c47483d125ea082c4b840178412005408f803d03fe0ff40e0882107920f4400b92f327ee53b43848ad90dea164200bc559002a10041fe87ab040e005c0f6420787fa4b3c8c187130e12081a0ffc8ed07922b541059406807b047c00a802104120ff41fc820f042200f45ba8b45276a4c7447581c129da0a645c59449080a07fc589420f913a0f444b8897b12c207048fe855510421f3c42b880911ed07fe229952b216a15e201ec211079e047c010803d25ea2d0c50f94ed16f22c4422985dd0dea20f40ff8b7e807b0824108837b079e047c18581c123fa083c3e987cf0aaa200c42188571012130c2bc860307c20f9401e86990dbe10243f14211879e0fe41858a0329da2bd437a8e8b0dde1c0457d411f8412049c08f820f87fa50fca768b4b0dea1bbc5a9870116a1047e1048015022a049c08f820f043e100401086a907fa0fe41859155045e25c44a481c1273a0f3c1cc918303aa34f4a768299063e261469f8d410dde222a107cb4522aa25ea104c3fd080208244d683cf0ed2231c40b899929da0a644f086f513d25684135945e841b0c8c19586a521b61baa105c5590f5607b2104c3fd080226b420092f683ff0944ad041ed8ab245542f487e50fe606fe21c8584803f10ec89b4017802e007c02e805f1cfa06bc0db85e9029d048e37687131569046e9e1929b24cd0466075900c820b5184015868b22f903fe37d8ada810f455411787b70ab2162ca6a8465010e15b40164087a8c245f484d806983aa021a01cc44d02b900b69ce915525f50056010840107fa0fe40168015007201a41e48ab9153e26b43ae81c11eae204c45a8df081b32d5409389ea816f09b41b386a7261a422439d807f8f8e142201cc01507f20ff4451401587fa00b41fc840100420054560806927ee103403f861514fe26dc56781c100721ff203fc5cf0cce084c03f81151b5e024e53f89b7024e4bea03fca7f27da26dc0e0881f1dc501a63b28639061100ee430885f102622cc40e40399022204c42f88b50e7e17fa016c3f9007600b4384942d007600b401c85450a7a22da01cc0150b9e00ec1fc86650cda4114a1684e4805b00ec016854506d21cea016c3fd080201a40b4816b01fe36bc00a85cf117e16f41fc9055007600e4010858f045a19b429f80b701b201fc0f6832b06523f2486e802d117a2f1c0498913197632c465e8bc5196e32fc659821d058206fa06cc0150b9e0ff42008169024501fe03483fd080205a40b580ff1b5e00542e788bf0c2a00e4010840d00fe0cdc3ac8777115a202c42c8817023603649fe94cc80ff00e40b48401045a02dc01d80150b9e22fc31b83fd07f2415402f80210616041403f807900860d9c934832c820b05a40b580ff00022f1c0498cbb178a12b42778bf4816f00ec00a85cf0cda14fc1fe840102d205ac07f8daf117e16dc31b805f0eda119c3e380b70ea2225a05bd3c108ce1d5433e869d10b9024e48981c112e101a604980b7069a01a2049c76d002a173c1fc80b7012618e4068c179077902de3b680150b9e172c2e4863907f202b60bc80b680d300542e7876d0076024c31c808307f2108405680690cd902b62a2825e812719942e385632065020e2898ee880d300542e7803907fa40a405b90c529e233ec1bb86150c6e097c238946504561bac1739439023100ee00a85cf020a00ec81884e30fca10e431b8489020a00ec3f280150b9e40c421c8daf02661db48e087cb0ab21eac015403b820a05a43b680150b9e00ec31c8781208a32e420d8c6f222e4ce42e58e812abe3ca4375849f0f2d00fe4cc835b13d100ee1fc8105002a173c034803b022a05a43b680ad036a024c3a98751214e172431b80cd007e110424287a30e4100ee1fc8105002a173c0ff863900d210041fe803b01a20e2c049403b87f2041400a85cf03fe18e4034863702d208ac01d81b50106024c0b4876d0ea617243a881b508020fe4034802103aa05dc066803f003a11043d1807b10d20aa414a8cc519c232bc7d68cdc8107041411583f9002a173c31c80690c6e05a4066809301061d4401f8439090a1a7c00241ff87f204140b480150b9e445c853809283872a7c77189ac837b1bb455a4105802a173c20083fd020a048e45f81198c724b3a082c3fd0802008400a8039020a22f408c411b8382036208cc03907fa10040108015020a173c08c8615117d046608c83d112c2244c4b881c10aaa24dc3fe41058eda173c2ac87cb1b5e04540a381010b8e1854082811907a2263c37b82cf00de255a08cc93b102e086454f8117881a070477187cf1cb2202440e410592ba4b3a07fc14b0f96051a06ec027003a053a043c7510e9e05ac08940838eda021a01cc0150b9e10041fe83f9113a05a401c8083002e007c02e9520810700542e783f907fa22740568401007205a43b680930ea60e2c85385c90c7218dc06680d10076020c0da40d182d206cca6e8041029d02b6115866d01de5372049d0b727ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x70c37d958113c107fe37b89e8838719f40e141eb85ee1a2ca7741e98ece18d43c040e58802279c00f932a807b19cc33a89e129da279200fc03d07fa100440b85ed135a0f3c4cc83c9136e231c0f289e901ca279c00f85850b1a15742af87f300b60bdca1040e5880203949b541e586ce2282092c75b0ee9039601e840107fa26b41e78817133217b4136807faafe1d3c85d403d8802231c1fe8125007a565c03f826d21762fc433f87f3102d01fe20083fd263500f620083fd135a4bbc20089e107fa26b41fc89bb06f600544e781e5007a27442ab84150dea279407289e8807b100400a89cf07f226ec4ec81e5116a10944f589e1080204941fc87b10ab6231c1fe89ad007a41541e48817136e1d9c03f84610dde51844f383c309a242cc14a85152b0a026c03a81af203613f201ec401024a156c01e41e58802278409289d907fa26b41fc89bb06f600544e7881303ca27a407289e5138219c40f389d10ab607a4a9581bb007b42f401e41e993c226ec20689eb0e0600f20f3c5d70aae185c7c741e58802005a092c401138a04940e1c6fb13c1049620089c5024a19f437889e6824b10041fe89ad2b024bba091c38b1f65039620083fd135a4bbc20089d907f226ec00a89cf06ce1c2439d89c113d614942eb875b081a1cba044d4ed25dd01fe1f7803d8dde279a010c68b049d007e22f80178dea278200ac40107fa005c01e801f002a27341e48817228626da00ac401003e02244f0807f108e100400f802113a200544ec803d24fe4864226885525dd022603f88470042100400f89d10aaa00544ec936d138101fe0108401003e27442aa803d07f226ec1bd801713ca0224072807f13c10396044811f007a100400f92ee811300f4200801f13d24bbc200801f0dea278437689e7010f19f4ac0407f8ce21bbc44c89e70eb21c0c4f5401f802a008401e801707f2007c5788b7503820f4498e897b0eda450c5a293b5024e01fc406881110861f5442f857903d2420422684e9011212f427f8b2c80ff0704a9587fd080a10a45cb87811dc618549e487ce805b1f544238ee322b6084c2e781b2803f008401e801f26ca008400f8b1100420fe400f8aef007a00b4093821f0bba039403f808710522caa03fc01f00fd0396128826d107a114c5bc4087805a1774010801f043e00f40438b7f0a5a1bd432d8b7910de0574420844d2a3d021e01685dd003e00f4093821f00420d9c8448b7908a6547c42488410fae21bc0f5865b01121494085407f80422df437786ed16f22dfc1b3807e803f03940dd803d005a049c10f83f906160704043884910821f5c43781eb01122b942ee865725f2196c86b861515ce14942968aff09fa140474587030e1e007a043c3f901ca0704016803d024e021a072c03d07a20fe4010803d043e00b409381e50fa6210c3e7885710120f24072840502460a34092915b2786453c2e78615219e2642092caef10422e0a091c3f9004200f410f802d024e07943eb87d310861f3c42b880901ca101443b87650f0218549e192670bba2c42072d52b15de021ea29915a805b087c00a8401004200f400b858f07fa0fe41858123005a2d0c5758b4f03820f444b092fb074a05a40ea80872a562044409880b0faa21cc45a881923fa079c2178115024a022406a8b0902c22d540728d070366564c2e787bb25f247ba0b0c7590c321dda072cb09043e08c4062807501e655a42e792f90cb62c9c39988c50e062d4a043c3f9080200844b081d502d21db41d28aeb11c20aa42c78405084e102ca42944916aa0a543c08523019a033c1b280751a8634245f180e502c2318474a9152805b048c2008021007a005c1fe83f9038607fc1e8802d03824fb2016c559043e00b408a882107922b8c4a18ac30eca17a4099858503ae3f6c2e48f0d0fce021a0ffc1c3043e00542008021007a005c1fc876d228608bc0ea83d112e226244a981c103fe156408a858b089a430401e858f073234f4192826d1a864de421386710d8e1a6c43a952a83ff0704460821f23fa20843e78991101254ac20284270f02350c29184dc838700f400b83fd07f20f2444e91431581048e00b83fd1072460c8a192f2823f0d9c136908900fd046e10d85df1d91021e6a48be10942352a01ec01500420ff4200801707f226b45528a9f150a087c0e0811b007a2adc08f8ab502461f4442c81c32786045454c808726d1048e1fe83f90802008400a811b007a2adc00b8ab1150a26b4552821f153e070408f8ab5115a4acc55c870f10de196429288d10de22a44462809b211d047e54f811f074e22b43818b7b1571047e2068703157100f64d68aa5043e00f4437811f0cb100f654289ad153e0704552821f0fa221640e193c3022a2a64043803c823f14b4545411b87fa005430a8021153e2a9430c8ab90eca1e042028401135a087c00b8ab1023620642178351110221bc1fc8a850382234408f8703156a19d437786f1155a2a44545807f23064bcc4fc91430d9e0acc54c93b3211e1ac432d85430136124427e84bd254d01fe200826d10aa1cec986807e823f0ff400a861500422a7c552861915721d943c08405080226b410f811b103210bc4378ab70e661bd437b865b155a2a442e7806f2765046e1fe83f9150a10044d681c1101621641f083e30e8a0b9c30184bd0dbe2ad43819005156e) (ReplayFast.packedGroup 6 0x18402f83bd0f2e018c06487e50efe4c422fdc06300c2017c6e78d2a8757018402f805d18060eac5eb45e580be01843cb806320f2432c31c942c8447018402f82231ba1177e2a991608b8b07049d245bf8b7e17145cc86d51635171636786c9162d16fe5068a230d8e28922ddc5bb186e239c71d45bd8dd60d24aa545bba3ae1fa4618450988be47d2276c1cf0805139ea1a85810f41123e340823d0d41121e5ad945a886f1bd45a9440b8c42457216ac2d51642555451442d5a47a48fc3698a0c859b474c23642398dda2c7a01bc05d008608f416a807b0472030c06286a3006e1ae4205843928c214342434037847a010c16a823900f6030c35186b7006e0b341fb843688831254ad24437808601ec02e837f0ed613a427687551caa03bc06280e328fe1c4c20588c52069102e021827e875f38cc71f84911c8d0b3602e8043047a0b5403d823901861a8c35b803706fe14343b584e90bca09fe34f91ae8123547c0938836806f0b5401b803fa91e2a2a01bc05d008608f416a823900f6030c35186b704fe123c01f827907f200da01fc45d279500de11e82d501c639e4021807b01de030c351827904fe123c044805d0472061c3b586b70b7e0c2c28483a5023200fc01b8091193e34e444f8d9e81230c2c1d28091085a102a048cd790e620b3201bc04304f20c2c0c38177074a01ec06780c31cf2046407183af086e34546cb8c7501f600dc22080910f4e3c9490091911b4a3f646c3444189c2139c71c8d9a875f010c13c830b030e0e9473c811901c60ebc21bc49b086e110469043af874a0ebc44f842d19150ebe2168d26807f08f416a80e31cf2010c03d80ef01861a8c13c827f0112061c28481190b7a06ec2dd83af035600fc669842d19d10ebe02e8043047a0b5411c818700f6030c351876b0d6e39e424785bf0a1204640d985c5043a368c7be8429075e38822ddc04300f603bc73c8119030e16ec667842d19c900fe0fe849b177600fc67145bd847a0b54021807b01de030c351848f04721dac35b85df00ba3df48828755043a04442de45df808601ec077827900ba51842008bfb01ba16f22e4ce3d1c8a126c72545c5893610dc6fe45bd997a331424d8cc08a130174021823d05aa08e403d85cf030e030c351876b0d6e04642de848f0b7e09fc13c85c51efa14222e2c5cf28c20e2c0d994f9080248122dfc3b302d213a42f245bd8b9e1dac077805d06fe14343aa8e550cda469a2ddc1ab0b6f38042168d9c888337f46bb8c85035611022dac6050a3652aa29bc4e9057514ce0e093e88a2b1db42e491d10ea614321adc35506b629d21acc35b06b2264a289ce550b1514367778aba8a172b341e58a1c8a1308740d9450583be2662276c76b09d913be0ea811289db0dfc1e044e98eaa138e2b48567005512e656c83cb1445127e4cc83cb136d03f601b80fc891f010c13f867b2a71111e22394da8883227c67144378e6a0b361668a28886b2b841e58a28885728a41ac89f68817348c44f8c86881306741f8c10102dd0fbe33e83e38e2e13ea1f0c5811d050eb63288780872348145e086a481ef01d411580f686c3263c1e88ab6868f2dac23a8ba686832e4c5b585d116a50ce623a8bba866f0a4416d4335830a05f45e64331994e063c5eb432fa3d20fd218dce5f05060efa175c51d2a610b062b48112857f0fc45fd42b596ba2e32155c6890d161fca150cb2f212d096e1d58da880af015c740423980f6030c1504223875634c210ec05d0082562210bc12f03f9085653586f514e9084626986330c2104ae01b80d5061e03f607e81e10255083e58985d912a5082629f873b09fa039c0ff420792d62c3c2f18b6083ff13f491084f88387049459986ff14d5049637e86fb149d03969f8801f94d61bcc5ce401788022704200812513ca03944f08017003e19cc38089e6803f100407289e1003e27342298015139e174c09289e5002e154c1fe89ad07f226ec1bd91610eb61c244f54125880203944f08015139e007c4e6855307fa26b41fc89bb06f61d7c338878d107e4a4c4e040e587fa10044d680e5002d02268e983250e75005e2008015139e005c3af89e513d20ff44d686f50111005e2008015139e007c4e689e91382005c4ec852d0386113485686ed13d6279c3898124838710044f486f503fe27820a6c5d31d62053425c4125880200544e789e9003e27344e085d313ca1b2c23a85ef225238fa01ec3bb10da195200bc401002a273c00f89cd13d227042e981c3138a154c1fe89ad07f226ec1bd88c7002e00f42028407081a26dc4f587670f02185431d812513ca1bd423a8f8f13c23b0433792ba824b1c4c38f9409119e033201ec401003e273400b89d1002a273c4f489c10ba600f41039219107e1bb472c89e7024a1c4c4f542078802270400f89cd07fa26b422980898112278201ec401003e273400b89d113d2270400a89cf13ca1bd44f0803d089a07fe34f867d0dda279a01ec4750d96174c90c8ec1252e212430a85250e664dba00bc40113d2005c20081c3138a007c1fe89ad118e07fc337820713ce00f49774207841a134403384fd05e650220ffc401002a273c00f89cd1382154c1fe89ad07f226ec1bd8893110a27a46e5808913c9070e20081ff08020ff44d686fb13c2039608f92ee803f10041fe89ad25de100400f89c501ca)) (q (ReplayFast.packedGroup 6 0x1c148cc49ed82d613024eec6f12539275e4d28165103d2756a1a81b493a31db4a1b497793aa086410f8976938f10e434f49bfa78a2cba4d2c751134926f635386a11373119440f49b588be438cabf49a58e9226924d9c02b103e26c622d869e935f1edc33f847e8fab1a9c22d87d48483090435049ab8a760b4c39d49a9836a06cc03a8230823306d408c81b2934b0f0c1e0848f294d265629d8500932714ec39d498ba9f2117c284869f0d021fca4c0c5e900dd015e33f805692f3123c9fa453b8a8614ec0664973818a08c24b8cebd286925b643489678a8a1cea02ec3fb00b9257e29f935f04111df6434877d0199257675e945885bf21a416f49599cb21faa4a6c40d129925469e981fe8caf10a432b494f881a18744a6c21f21d9252e014801d04f90ad615a8b70928b48bc28d8936927f06cc0db80411cd924f60d78bb90b1524e68689545245d24de2ad958492671e9c3aa49318dde27ca497c55b0ea924563d38820921b068c1e148f3832a15aa20bc41701991f3600e87cc8fa723cc3e948db828a236a484c70b0e1a0332483c8ff0b0e161422c87f291ff15743d387f308c2163247dc6870e9e1a143f9858691ef4244066431589f20c5427e45958a7e1654ab145b98b72228247ac6bf0b9523963e588e491e755ac2c348ed98de0332474c5450199239e29f933109ca42e2472c46b20611e863d0858a851f0a640b4944926921c24147405982760162469c55b11a5238608181d691bf08ac41648dd8c720eb246dc137005523661c5935a91ab072c16048d3a6ea3f7a468c4e305a1233e0808cc691931ecca1d48c7881a227e30e90ec85f30be49be48618ac621821d4c103029107ee20981fb0c3207041d44237913e08da176c5ed05d923062f390308f1f1e3c51f8b1491771c5438b80cc91731e9c2898839116f059427748a98bea4352451c8390745227e58b83fd0f45226e2ac8860912f1e9c2c34893828242fa3aec63f0eb92236061823090ef0314116487589a2455a02cd09d00b1181e8c3909689ef0b8480a82dc89cf0b8416e80452029060e3a7818280bb2ce4362813b0bda089c2c6866d0cce012c27b860700b902a607380a88047008c27345138046144a435c02324d5145601185148a6f008c29b44e9804613a2271c02309c50eb601183ac8a1b008c28642ab80460aaa0f6c02303d9082e011820a820b008c08247a180461e8202dc02300b5137601184dc8fe7008c3f94055804601523f8c0230fe111ee011847a89cb008c272472780461c9a434c023265d08ce011823285db008c17642b180460ac2060c02301810be601182f890cf008c84a4865804648aa430c02328090abe01182ae90bf008ca2f485d80465242168c02305a102be01180ae90ab008ca3e484380463ca241cc023220920de0118fea81bf008c06f482d80463f5202cc02300b120a60118f6e9043008ca4a481f8046426a40ec02325512066011954c9027008ca0b480f804646d2403c023211d08960118224900b008ca5b47c580461f123f7c023299511fe011847e8fd3008ca2a47e3804651ba3efc02328111f7601194608fb7008c9fd438f80460e3a3eac02321491f4e0118fb48fa3008c91647cf80463e7a3e6c02322451f0e011912a8f83008c7cd47bd804641ea114c02304511eee01190848f73008c74347b78046398a066c023019900ae011802a8f4f008c72a47a58df62c123d1c6fd14891e7e34493cc8f3b0e1c20c90b68f1f1bf437a8a428f1b18d485947838c6a548ca1286108eff1d9c300475d8eca20b441d47458046424a39fd0490c211cd631a86010b2e1d2c97245b1804614fc38185b1211d1cce0ff80a3003a3a32398c731162e1c0c3778b1e8e632c5c36fc6f516411b5690c8ec50bf91b4e01293da8c9f1b4c3a5864e8da7134433e86eb07da42f21f9c023217a073c85984d107e608cc74285430d93025427e46bb87da184a35cc4652302162a358c0ab22d201240ae46a38686039c1b846738cc20fcc85e466180ce1a0c7f44659a16655f43a786508c9f008c1fd867d0c9e0192328c4d100ce3404308464f80ce118c17f83eb09d111565848455162d18a631a874f0dc61832311c7550c07008c7e24601804618d41d645fb845635f22f2c02304c64fec34484e8841f08c48094207841e081a2c9c5f30eca439ca5d91768aef18d433344158b26153a203c4590b090eae1f981d487370e4c11b4377a90205ba12dc1470b0d088e33a8dca8193096c68b8d18818f185490a4063892e3642030c8c303c626ba02fc5f909ad017686e81fc8063103c22b40238062008c06388d911be0fdc20e88db080e17ec1d584a3044500c6a8b802391a2008c02f806125aa0ef4202879700ba0f4446081b5036e045410980311efe018c46d904b044e548c46388e91dc607045fc87ce80630174011805f07a223040db8213079e232403092d5077a1014a1688ff269223d4896806100ba22d440d842f06a20b8a011c05f00c24b541de8405004650b49a4838707861db401888d107a2230447f88f511ca17b447080c9251a154c2e7857480472344030805f0ece0f0c1bb951d0b9e017401183cf07a2232446080630bca17b447288e10aa60324a7e82e111ea09441cd8805100e211c20a8577257623ca064c05f00ba045409381af044e231a031c3d11182) (q (ReplayFast.packedGroup 6 0x29768c3893694b7306c0c98d8294ab24ac379898c94a329440c9818117ad2946688818517d50e061c087e303922cc251bd14d122528d64029472933f009c5344983879a26da24bcc1b092e38424b2c64512ca387a493c98d0de2255a08dc6f90dea249c51a8a5114b6298408d899e91cb23944c149299252268451b8a5514c6046c52e4b318ea229343f14af3972218745b44a778f6200aa536c301000529a626a959c949b133c3754a49856a43b24efc6ff166d248e49186f90dee1bd45244923924629a437f8b3092471bec37e8a4c8feb1be437e8b9e84772d6c11d87f5123b185c5b7491b94ee1bd453641fb9236240c48e8925124607ec49649838df21bf44c148e58df21bf44ef8b8915e62d2408d8b768da3230409b8c091efa35fa279c5e7118210e447242b994d61b4453a425997660ae412c44b1a9f21eda0c5c5ab0ea904864e08b051612254c0908a4482ff13cc0c5817f195d12ae60c8bdf096e12ac2588c2297ab3cec8ef91e317a92f265e48c03092e12a47074bc99c12305424e8e069593145c56445e1922617844e648618d062182030c06117912eee134867b10c1077e5dd8bb3092e31940008c2103be32ea430ce9f10c200aa612c4a9093a37d2610cccb092e333260ccbdf183212b42528c36983330a42598e2e85972fa400582ca9823295c2f0892a981713e423885ba97e319ec50b4bdf97e22f7c25384a918752f7e61984af1c8d14ae5908b050a562c4a0bdc17b17bd301e34086a4980b198c2dd4c03982e124460c4bff8e0a135a5fccb790c422d8a5fac98f0da22612103cf5314f102f605e820697e70574402900497e338cc71684b518492f9e0278a969263013c23642cb926227c2159c2cb05660ae460842cb980a0b2c6e44be5a252112a59dcb51089e2cea5f1cb6925162d425f0ce3318763cec25495571c8d2f76013801d02912f6e41b843b04d211b2562cc0b092230322ddcac50b752f660c7818519512f568ef91b28bb724642ed8a1c97a32dac5bf8621175d02f605e85e30bae25aa05ec97b0bb62d8205dc0bd01752f3e3a8844a90ff21fc41f4ae995d20ba4528421b93222e5c10d89ea972b25ac5b0821b139d2d7e1748a5696b3149c59e40bb96be2e5431080ba817b2d6405e80ba979b0ff49434bcb903e1f748be4bc7978e2fc22d8c53f0b6219a25e3c45f29aa4b8402485132b2e028c06280e909be3aca5e2d3311e6e558a5d8d0b91f862ec25decbb50c6a1cfc28e84d90f06009c0e84bb5883207a22fdc71d0e3e1f7c2fd80cc976314fc263933097430e1c3d887dc970f21944104b859e36028c2a0866c97072fc485d8133027e207a453c5e920611cce2f590b90a7e229c998822b0e66131a5bdc5eb16f51d962f58764970342e478d843c95ef19ec57b4b7b844e42e25b9d59711fe55fa5b8c45f2afe4ef447f4b6da9f2294a407c80f04e21d4435045b98b721ee25aec9b10f6e1f525abc55b293648ba5a1c67b22912ce622e87e2966b3a345974b1d828604d440f4b198a7e0824450933f06d61474066497192e20522520cac90a2e21dca83493588e23e2219fc33f054d241649a890485eb1e9c17a91a291bb42ec5198bf08e4f1c9c52040578cf6015a3b2c76511b916c631a85b08b371d6c2cd42bf8e9a0afa21ec53f0a010f8621e83e08f5b009c3d649b18cfe26c258ac55d2801217e3b6885e8163035405847c58e9e1f124e9c37f2951088e3af8222934f4b9c485822113a5241648289a69623011c9704b0b9c2a307c24b8e0c928b24dc26c815112890d7e1af82dc857f1d4c15f952296071d8c58149638ea6157c2ae87db0745208e41186fd12c5027604e80529607219449946858d0a4f32070cea501c21732580c75328020e0c46d81630fc52bfe2ae88da95a70a4c5694af78ec613a2577c55d0f6d219e31c866a864f18d438e871f10cd029e19380a695af05c4a89855f0b0d2b4e17a824e95a31d8c3004ac9a11a40a215acb5705690a9615282e284b3096462f8c671a7d1c8e17282e3069a1c8a090c08b0241290629f845f114214047a186a6947b2b2451e86f114812b2637986ff16050afe31a82bf0f012b1665a91d51842129c6154abf8bd215642038abd8fe64552036c7a700d90486090800083b3076431a830894872af458e86f314852af637686f914810be643282f8957708f415149c38de6270a559c26928b92aae38885ed015d2aa6062837092db1c44387896d01992a8e1a182e295430d9403a82e494fb1ecc53e4a9b8e32135a54bd43502912a5608683c0952719ec8d8843926750f1e3b3955b069a0f1a547c75109812a3638787111b8a0332316c1690c592a262b289d0950f1e9c2c24a838abe29ca362c6c5271d04be3ee802b02ca04bc46a4a8189c6183253ec9c714e529ee33d82990fc251648e98a73a70609cc0154a538f4e282251fc1a90cc928ce33f868111b5285e3a487510e9e0fc42604a1191b21eda48ad4f90cf6119448a4a098fe64f523d0c7a1261a2822507c5232405282e39d836b267e0332504c7a729f228223d0c01908ca1e844de4a098cf620823d0d4f90d3e1d3c3a487a0940f0dac42a48e991d21cea044c8a10a7e0224503851d1ef20c948444a078a7e0ca427e40898a7e02224fec67d28b1238e03b8965194230e469d88e31ad1233ea9a88ce93e7) (ReplayFast.packedGroup 6 0x5cc08981d5216619748a58bea870316f453684f1099613443fb43719c0e30542508e0a852f0ff414b82b9250d0cd62328b388573422419a800d07fa0fdc23382b90746307c4984335801a02ec1fe82b907460874551429787fa4a1c00683f71846001415c83a3088a0a5a15cc3fd07ee1d441c18a6d018630a214bc41f2296383470a84911616124c0cb8e20801b00345e6416da9762f5a070d37b01c23a3c2f985d514c50386415816d01c108760a085831d322f3a107c3a3160224e2038c9630b15003605d83f7083e0ff434182cf046e0034038826304de0e745cd88611d1e208c49181c908da12442a088ba81db12b42498c1680e30b3c1fb80bb0d060ff41ff820f07461d4c3a68383070a16f42408381099613443fc807100e6129473380ed04560872076d48b0cd101c62688237083e452c0388335052e442c0768e67008a0b945f58e7717ea05b45e140ed9cbe08dc20f84a51bba38343c880ed18ee0ae219ad14b083e0cd43cd804505b60d0c73b816d03332f0c0cc4335a2961b74354841f055212946e6879106e20cd2038c44d094a01c445d437186020d744b2420f859e00341fb80bb0d060ff41ff8481039224c41078131027a00ac38b829306e20b6c3c887df0a01083e107888b052e25461b882e49117083c61c895089030b3c24043359856222c6ee42cf84e24222006c0bb05da0fdc20f83fd07fe08dc1678daf12c6162c0068263073a208c5cd88371d1e1e6caa084cb09a213c43fb91250c560cd43fa82b88fef0d7453043358dba1aa41548beb066a1fda5cdc6830e2e4494375400d859e258c2c580bb1b5e0fdc1768683083e0ff41ff83a30e9a0e0c1c28b010b7a05c48b48805008a0b9438b8e7720a22f0c0068198859f02ec17683fd07fe0e7c1d08145059e1c5c1498923028a0bb44a8858101e128de56c83cd130925461b8820f05b50b3e3d380f18c5613da05dc3fd01e209c405d8a66856b2bd41748a6a817728dc078839d04de09c41fe83ff07ee0ad405d82cf20161e3e236874903910b3e3c78823088a107c24880111836421a05dc3f707fa03c41318a37056a09bc13883a107fe208c3d38587083e001467882cf0bd202ec48dc4d1216653244a840bb8c8a02ec71142cf845e0b3c0c68d86856b0e74137827104c60fdc20f83fd10c21a0c52484d10c8a0ad48d385ef104602ec70f42b58c8a3a3c1fb8271046e09bc13183a1083e0ff428984f1104602ec70d8e130936388a05dc0bb0dea1be415a891a946f28dc0784445888a44a252dc46b2a8220143448c1c946f0ff4138892281e303c45e649a18a0213fc077884281e30ffc1fe8c3301e20e8c1c08a3707ee1d343a987510b7a13443fc9089134128de3c8804500e2421a4d0c823083e12940258965111a39dc172496598c6278437a86fd134112962658053012a0876066834305c9083e3c888ab0a0103c61fe9287043a42240788c3307ee107c1fe83ff000a452c2528131027a180c1078aa2894b17dc4778e20843b03c40a08145026e13dc72887210c060d3400140f198660fdc1fe83ff23a608742529287234e17bc8e9914b0d062594078820f8f2201d484381c9126103c62f7820f202603c41724965883e08bca8985031b0634b40c08964894b0fdc20f83fd07fe050411785f5017a544c4118d831a5a06044b2893709a2299a10ec3f7073e30cc20f83fd07fe30d48a592870ed2474c1a282370d061d542b1856111c2129410e813d10c21c5c149837105b61e4403a8501108613fa1b8d38906e203d4280421d845e23bc1b98a97043a011c52d8a36894b1a0c3b491d3068a17dc2d781ab17920ed41724499a5fe129470484991c0d129624984a51c1d24e65cd9525127130f60ba81ae98730d0c16d4c3780e60b6a619c3fd18664d7261ac39f2292051409b886498674224240c3fd12451116238902d088a120427d4c3182fa34a2617c9570df62612616d0431d264f5a19ac2d917110cc619a8330985737746db8313191930a655493bb05b92f3e455866c931b2634377898496bf07342b384d50c252d268d385ef1c1637842298b5116be2baa253c753179d12462488b491c0e129c70744919c2a124470e4bb397662cec5cf4c2384e20572610cfc90bee222260fc689039307245264c1d89f6032c5364c1b818603143944c198d1251ca554c34306e12a8e554834d15452aa63948aa9054906de03a822b036d302661a84b5187a30ba601c00905c511062e98b4a875f0ebc99a8c031c5e126471443af875e1104716849b1c4d300e25284931c75112e26a844a841f17bc1074beb983e387424e8e1497bf3074709849d1c352cee37a86fb1679261e2f791a70c8a08ec70f497592ea261c5a549e58d8e25d46468b3714de022c4f2433f85ca0cfc1704ae99c16378459d8975130e2ba2524c1c50dd5261e2278453166525d62288453164d14ae726852a925b057440285bc924b01d4a3149218dfa269c4ba8a49130d247e496891f124a43a44904bd99286264448986e912f5260e10c898297af318c4c14bb38dee1bd45994b899bc637cc1878c9496ef180c380941c892312447064b49893612547044b319c16306c2578e208333318c4894189883e249c8a58185831234b40c28c1a831306240cc8bd694c7386460d849d1c2102fe19a80bf17b22f5a530c64b0cd1)))) (q (q (ReplayFast.packedGroup 6 0x107c2f7932101c3180c2d780bf81e22c2a05dc00d07fa1c0490f9320811f001c176800702824554070876f017e0fdc1ff80bb16020e8c131807107fa1e440c78461162a13842b68177083e258c3ed885d0b0e03e434681ad1046246c322808e81c3001c0a080bb001a02fc58083a31cf21cec386853a811f08ec6778d85011e324a05fc00d000e05040c780bb162a45541fe83ff017e1dbc4b18b0107461d54131868d0dc61c8c1b1836b0a7607fa05fc007028202ec006896316021c2c315886905c502ee00680070282063c8aa83fd07fe0fdc05d8ff32a82258c176858726421c043b788a30ea228d42de80bf008a30f205fc9732276074491791988177050403840819cf22492003c0e1001a001c0c7816d01760ff41ff80bf0a7e02043c880452b4d02060068007031e05b405f853f07ee0ff404080e101760ffc08d835d10ee190c27e843b08da006c13782a705bd046e411841f21724cdc2f985ad0c6207540cc804b014611b4a32843f039102fe1fb83fd01c2001c0c788230176107c1ff822f0bee23bc05f8ced1b06063448981e303ba32446ae804b17f60352070c0bb001a001c0c7816d08c22c5404083fd07fe03846d7876f12c61f8c3aa83a304861a34371820881c30fdc0068007031e02ec0b68081083e0ff41ff822f03021c8c0c289631e86161c41185cf023626145ec861501c242cc9f8418f84e21a843a883a2830b0e8c1c1833e82db02ec040800d030205b423393c104e20cfa0b6c0bb001a02040c281811fe60cfcaa0839d1072001c0b68daf0edd061613894f3031105b600680bb03023fccaa0800702da0ffc11783fd017645a4040800d07ee107c19f811b04de20dc52a860328e505b61fb914a823705b408d40bb9cea02ea0b8cf331cf2259a078c0f1182a128c70340f1895e125460b40bb82e2001c040800d07ee107c1fe83ff046e061441180bb01e214fcab18471093103c611b8823083e03c43c8818f13ca25d46758e0b032226120c7c791046e107c7108e0d19e2325460885e10ae20644045895481e308dc411841f01e102ee1fb83ff07fa0034040800702e2061411b80bb0a7e14043c88c0a817708dc411841f031e1e440f089e512ea33ac05d89851d1230c20f0c823083e07ec706418f846e208c20f818f0a7e558c2388bc8831f08dc411841f03f633ac60a8201031e02ec64689130cc6197c0f08bc91ab611c48244201a4a202ac5e4801d205907ee4ba8236817732346758d81031a02ea0c2c237083e08bc2fb914b11de33b47058d83031a269c489845303ba078c4ad894720ae25020b8c071000f0ffc003800d01020e84027818902e605c410e800d01020e84003804f031205c41cf83fd07fe0fdc2c18237009e107c41181fb00523fcc29f866d170a568c08984fd14c63c341ae88770f860614a3286e712562edc63b84b31bbd07ee2c18137009e20140fd876f1efa00aa0fdc823083e3f4c36881850e9251cc4c64189a7064f420b8c00707fe05c40b9cbdd126105c6003804f073e020400683ff07ee04dc2c1858102e201e406281511fa639bca328b770b963e0432388050dce06c452e4171800e160c11b804f0742020400683fd07fe371419f82e5014600a47f995a3076a2222070c6fd03f5001e1d0800d000e01046e28078800f0ffc003837301020e8419f4007874200343538081028a001c46082370ede371427b8079067e00a4123848b0afe2f52003c00d074237141ff822f028a1a9c1cf808107ee13dc03c833f0492107c070823722962cc42fa80070b1e16bc5288b0b13121b1c9bc40e18b9e40c405e4081801a0fdc20f83fd07fe1c048a58081017e05c40b9817d1b8a486c070417d84e209bc233846d08760822070c70123a60e8c11b84670ea61d341c280e1041105ce1ff83a1009e2f74166417187fa00343808e7501c903c64ba8c2f182a063c67540bfa296107c2fb822f11de29544c18d8281030fdc006914b083e0204078817d030236bc1fe83f70e020ffc0b88271073a08dc05f90d517622b5c0c28926817f1c2c6d7857d200e18ac6018173017e4fc44c241719b5e1c048e9820f074608241c281710662249a078c08107ee00348a5841f00e20fdc73a823711820ff41ff839f07420514a898dc509ee01e40518e5f087a06240c2857f01e10626495898512ae11446154181808a3ebc9a7807881030ff40068701010209c40724081810205f41ff83f7083e0ff40068701229608bc1d18385160207448b48bd714a905f600683f70e020e7c1d0804f026e160c6e284e700f20a4c015889b08b2544c0c4408180e20e7c1d08137028a13dc1498081113617d208dc11b031a0604653411b999205f46884113845a19b207dc8e5023624a205dc1e3122502060a28a86801b020400683fd046e09c415c8a42810300341fe823704e20574521400d801a1c840898297073a09bc13883a1001a02ec1fb83fd07fe111406a808081db0dc407684968103107c4118005010233c206ad00b0f1e119a040ce1509223834585801101de124c01b82d9192a3ccc7108dd11be6020406a8177035a069432e83331b0e34c471180fb0b3208049084113801a1c8405d8297074236bc00683f707fa098c137851328320e7413883ff14b61e9c2c393d50ede0e0430184810f2205cc7d781130a3e13f2240c005083e) (ReplayFast.packedGroup 6 0x63c3b3837f059e1c0c10a84810bde402c39882b7075e0044970918d09fd12061bf82cf0902194210ac767042917160c780e4831306242e2880f01c91716381870c83232bd44f08b7916c617145c541898e1a062451b86fd03211cce38180e483130b3c13894f703111c361fe870c887f143401581c9262a10fc01a46e78df228e44d18a4528d6297c3738a648e471264352470d803e09c484492868dcf070429690e48dc709c446e8c230cfa116c2318a9707461b463a887e308c61a92354c5f5017a368a328c5f317610d7643b835d0e49191e2dd87308bcb001c1bf917b0ac242fc13182710706257498a959c8707001c85f826f0eda0dfc1c185e5052a05aca364631800e0e841764497892e001a10ac37f217e098c138826f0429107e1b9841e8433086433245e18df62cfa22ac97508a916be5ff94728b5b4a545d1459985220a5453645718e1e21a4066854501ed0ad615a8b9c8adb0cfc015451f96ce2d3c2e88b8e89ef25148c6893689eb1d9c8b3441f97ba107a167c2cf07fa4d72167c3fd059e070a273ca9b0dd5137e0408730896f1cc42fb848917a912d63638b8e8323064451844b3980a1632052c0a5058619b2257c5f711de4912256c5f30e6912a637f86f9167912960b4805508a1128e97080470022028c27c80c5258d0aee40f86a080f3013c2f985d506e6140c5248a6d09e213d426580c306ba1fdc03c82ba863b013c3aa8a97286a072414893f50526093c2b58aa9063a03d477044a1866a4e8224ccf7d240d125e3b6837f00560a4424ac179077d0cde1ff876d06fe1c44387875d12ba463c06688690a7613f427c8791012a116401587db066d124e3b6837f0e221c3c28c918f0a760c5210ec145026e0872248d4650145120629f87670e221c3c80584f9019a46341158d7d09bd114621090c6858f45ec98a82c6889718e42f5944c888b2f54398441f8d1a4aaa1e6c37107050e7e29f854f17890d8e3cb84ee85770fc415d8362870709bc131837f0eda14341e1868902d61f6a1c0c1c902ca2364a8083bd194a21521b8c2951355055e8638155052a055a19fc4e3089500261bf83ff217e00241b9876d067e1b8c2868be7008e14021b1c64511c50cfe27e84f9008e402a199c145026e180c8be400991560022176c3ff05d90cc6961846d09f1072630181c90055002600482e485bf28fc33442a78c060a9c3a5958509aa134c0158291049e0bf421083bd24660b7a17cc02b09aa08ca176c37f077e42fc1fb8f6b05250b8e3d8868d22f50b663b3841b1eb90b5e14a82e08573041c4e842a789d20a449d7824e852f180c12f875500523a0a149c3c324660b6a12fc60300564634375871b060108de0349458845b156c4cf802b0f0a0bb448d9540843b08040154219a81e044a107d0bf028205140e4820e833308840cc421592c6144c3aa8ebd1145083e46d829109ed080622c918d006907ee3b388b883c7148c27d41e1802213e20eec4e3123506b60f486350836420c39f41858f6a061472941ab8c6a18a43c6865126a5066610c899c83230f34495418585ce06ec219417fa30e561a0bec219044227620bdd3191ba903b623890972942447487c40e18c0624ba031cbed1b1212a403140bf8cfa093c5f9408fa0b2134427d40838d0e2b4a040c4ab0b7616bc2f9401f8fea0852006c17f02f62f4a003c007101e00340038081011e0fdc20f83fd07fe08dc41180ed01061e440398075017e119c00f800d000e020c03a8854817f14fc28089cb03fd020e0068007010203b4041876f07ee0ffc1fe808f104608dc20f9129017e119c0be818501c2257a0c2c39f0689020e07683f707fe0ff40068007011e02044118237083e17ac0c0846701061e4403a8855003f25d400f89e51c19020e2338237017e12ac39180830a8a0d8c12f41818bd61ccc07cc53f0cda03c6115885481db0ff400680bb8e020392040c3fd0176063c07283f707fa003404780bb031e208c11b8081000e107c380816d01c209bc1ce80d50922150c42a40e187461d4c3a6875107060e140e485bd0056132c039886905b61c1c15340bb800e203c1fe80e5011e0fdc11b80e1000e02ec0d58e9907fa00348a5813d073e107c0b680d501da25bc93e86fd28d503b639c849881c30ff40068701243e039205dc3a1017603849c1833e81c302ec1fb83fd001a023c8a58007027a04c41cf841f046e03940b680d501da03842f740bb87ee0ffc04783a12296001c09e8131073e020420f82e1052629dc17c898681030ff405d818f264202ec006800701e202041d180f900ea0fdc1fe818f011e08dc4118467083e06040788007034a023c2f783f707fa003407c816d083e02ec0c782371046119c3a9874d0b9a1cdc24840f9800e03c403a807307ee0ff400680bb031e023c11b882308ce107c3809463003e0b64a6382d707462d243f087e281e30ffc1fb808f0176063c003823708ce107c8a58975182a383425a84b701e238245988edf293217ba05dc3ff011e001c00683f7083e0ff41d0813d015653d42338237017606ac03a80f910464c840c0c16d09321c142a440f9846e119c20f870128c6531c8a5897515d230aca3540bb81760ff4047800d07ee107c2338237104603e4076932102db11c4816811b8052306207cc3f707fa023c411823708ce001c09e8131073e)) (q (ReplayFast.packedGroup 6 0x1c0ca894b031e018421a856a80e311440c783dd087e001c0ca81d112961d9c030874f06ee0dfc9968bbd0ad615f42df82b7030e1cc425981df001a01c437e890288a30184003843f07ba252c0ca874f0706063c228843500ce15aa228c0610e9e1c0c0c7876706fe114449784ac88a30f7421f800700c21d3c1c1894b09cd10fe03083dd031e1d9c3a78377010b09a43a7837f000e232404282a2886b1d9c2be87311196302c090c65d0fbe106c3c0406187fa063c0308121087e0dfc9c583dd000e09f40288434887f0484030818f0ece001c1ee8e9107fa252c13e804300a20dc221ac37f2716001c13e8043032a143c21a830509e910d61bf876711221112090c1210be5107e003841e824301840c787670b16048485f441f8c565172090c0071d2201448d640b993e21bd44fa4061831e0dfc3b38755000e4404340945d0242063c1bf87670eaa02e41fe867d2202001c1ee869d04ee107c15b8bd5141a290c388806106da039c07a850114790186117873b118600440308830824302e40c7837f0ece1d5488085870cfa063c3bf876706fe0ff41ee869d083e0adc5ea8a4317624cb4090441f800e061a05cc18f06fe1d9c3aa83dd0d3a02e21eed0bf031d0f364e1899a87070ff41c1439f92161bd4488438387ee063c3b3837f1cbe39841c1874f11910e0e3b3871b2a950e062f4858886e31cc45ea903309561cc21b1c5470c8d0d1e48c8a1d0bb2288219cc999142a022c4fb433786de2fa219acb3316f212fc5ce4331826204f401542ed8e62122c2f782ed063b3cbc1d742ed8e62469c2f78be085a70dbc88f820e859f3a4482342c78e361c6406640a78092029a15cc3cb15b9064698c8dd6831f063c00383fd0321063e381818e854f4504aac418f87fa001c21a8007031d09c633e84a1204d09be33d8335125d098e1b789f7144e280c4cc842b143e0ba40e08d5084b31bfc56342378382287a116c259122508768668bc682e305c44fa86ff142506460ee81910de6534210dc6fd1461085637c8a30831f1be40c7420f831a28a2100d01b09c9077651386f313ed06461e58ade831f53444fb418d8df227da0bec4d122e905ce2548a4f0dee29d20b8c6f90dee27ba036c26904ee01b20abd4d51295001e1fb800681ab05e495f40bf8ed60a6424a40798bf600263898bbc800f0024003876b06fe0a641df817907fa01e400440078012001c1fe80798e12487c00f406380c610b46078c25158901c6485897f067225a2004c3f7001100ce3ef84fc80130ffc1678033000e0ff41bf807900e202fc00480d502ae098c137843e82af001c3b6837f059e42fc1768291052a0b1c10a897117ba087206ac00707fa0b3c13886a129ee2c640c7867f094a05242fb82b8801300cc00380bf0eda01c403c83fd059e055c37183cd001102fe06a83a1017e0ff40728033000e035403882cf0d4253dc3a482ed052a203c0a48101084253c206ac0bf07fa171205fc0bf074202fc03882cf00f200cc00383fd06fe422406a8131027a0a9c0e4860300520a4412783310a4a14fc49891a70bde191411d8e3103221a646e140d580e201e48448033017e04541fe82cf0a06035411785f1234e191411d8da1043610a40be81f71242247a06ac5f302e62e0205fc071059e01e4019800706fe0ff485f818f04c609bc06a816d017e0dc41c040bf8be60e7c0ee822f0be61754322823b1a0638f46d08977172a063423a895280e300cc03880bf028a04dc16780070eda0ff41bf8201092d02fe0388033000e1db41bf90bf0bca2fbc1318237114501c603882cf017e0ff407240718066001c1fe82cf041e0b3c05f80790066001c1bf83fd217e01c4131826f0f4e05c411684d1115242f4a3982d320aa546a0b8c033000e42fc131826f0f4e0b3c1fe837f02e222dc0e441718066001c85f826304de1e9c2c382cf07fa01e40b680bf06fe07242fa853f02e21c14169836302f20c741df4333a9ae2c8a169c2d311410c7618e83b90c960ccc37e8a39040e29142068bde866716b458b8bf917bd0c765d186fd14f101e61fe8079250d08760278b10842b114400340bf84e2237203cc033000e0dfc03c81570eda02fc0c48631052a08741378214843b00cc00383fd059e01e405f876d02ae0624318829506fe0854027804112a108563b681490202530a0c4c37f066502fe003837f217e0e0c131826f0a1a01a4301407987fa007c0198189042a0b3c003837f07fa0e941548271184619f4894845b08c601e42cc831d026202fc3a581c905fa08741ee91a70bde0454322823b1c7a1b9c149c347164108762cc87df21420ef48c5819f0cd90856167800707fa083e09b81450c060724131820e831300cc00390bf07fa09c400f403387fa0b3c3868189042a00cc381821d0ca2124a10ec2cf0e060e8446e8336806708540c4837f05b21d9c167870d0e06087401987b10e1e0e84328841f026204f4434802b05220a4a20fc76712e2013c023899480671c340c48767042a0b3c381821d06fe0c6c328841f026204f41d0876706fe402c251802b231a00cc18a44a380520a44251824e8ca31c341388a8c843b0dfc1678141026e50ec148821c89030fc41e1421583120dfc3b382cf0e1a42fc0c7826304de120410a8703087f257421f44818e061ec434684e8842b062485f826f0e1a) (q (ReplayFast.packedGroup 6 0x3ec402481951cbe01c40eb822f000e0dbc1c982d511de17dc095400d87ba011c00380691f6201440248195006e01c40c7804100120dfc814863903a21adc35f83050b961cc416a80811dfa0032038c04100120f741fe8070808f0ff40208709001201040238519010a001c389819503ae52cc1b78187223e098a042c0090082011c0c7837f04ee2eea038c18f0ece0dfc0038b430ab204340a280e0808f0ff4020870907ba0214004818f00820dfc9a3816b0292011c9198373000e01c4389830706de0b541654085831e0024020837f22fa1a1c34288db07b901c6004818f06fe01045a1867b0ece0c3c1ee4041800e0104038807d847a5172038c0710082001c1ee837328b901c60208009031e0dfc8be85590492107a020c071074201c405c8bdd010a063c03e876701f625c4020804f020e1c3c25b4107831e01f4388870f00e21d9c05c808501f625c4066804f00820dcc5ee868d06fe151426f40fb817201c40c780090ece0dfc1e1816b0292013c35340b3816628f205cc3fd020e063c042807d00121d74387837f22fa4b1c388800701720db47b893ab264102e6388899326410216381807d87fa01c41d08137001202e4042883b031201f407d4189817201c4083800711c20dcc1838188810b18e45648084820f063c0388107001104de03883a1031e01c4004876706fe02e409b807d17ba0dcc3469469078501f605c8009031e001c038875d0ab2238403e81899e9a0cdc1314137817201c40048137148217da09bc009031e041e1bf8a3322f902e6003818f00e200241bf879f020e062405c86b501f502e61b986cd06de40a431c87191d6e3d34244833725460524023800b0171041e004818f0ece09c40f0407187fa01c439980698012063c35a83dd001201a40c7407187ba01c40c7800906fe001c083894b026e0a9c07d917b08ee090c17142a794821c6c0c3873125421f7c60541379246041e1ee818f020e0022034c9af00d211fa083c76706fe0f0c0b589ae80e30ff40048559031e0dfc8be800707ba090c038827d01c3058c9ff4071801215640c7837f22fa1a742c5400987ee00241d080710e22002400380e106e60a9c38482a281c300240c7837f01c21f34083829d11b50386004818f0ece01c43888007020e0a8c01482470afe160460380e0820f063c1bf8767001204dca1d407180120e841fe818f0ece0024038810706ea0d741bf8a6717ba1a0c28192aa854f063c153800886eb0ff41cf810686bb19ec187cbe70d490ade1f89346854f1d9c1bf848083c319f45f3815c820f063c004807106e61d9c1bf8007020e529c0ccc3f10781041e0048007031e1d9c1bf8199020e04042604199831e1d9c1bf943a80e30ff4038407d8ece0a9a038c07100fa05be3898a6680e301f40c7816f045e01c4003836f001205143b386cd033204342c2919d017a1aa47028c3b147624020ccc0070aba1604070cf4d06e101f60c78071001204dc1bf80e100fa1f343db8009026e063c1bf807101c201f4880858123990386abf8aef00fd01f60048145026e063c3b3837f00fa038427b407d801204dc0c7876706fe01f43aa855d0f6e00240c7837f0ece01f43aa83e10d4901f60c7807d001105be0388007031e00240a281370ece0dfc3bf88bf0c763d340b7819906ea1cc45ea83e10fa10666004818f06fe05bc038877f22020f8433d83a10d4905be003800900e23d340c7813702de1dfc0f0819907c215741b841e18012063c3b3807106fe04dc0b7877f000e06643a783e10aba07841e386a7111e23220f0c7b702b906660c7876706fe001c260410d800e3fba03ec007142d01c60c7837f001215fc0a2813700e24e2c58140718012001c09b818f02de15fc3b3837f098100261fb83fd0011018604d880680130024384818f00c21d3c00487110ece0dfc0038198801301f43898a6700c20f74158807d00e201841878713043a001c0c783dd04ee061c477822f00121d9c1bf81e10222043425782b7198e028c00880c506ea30844a942b7921e1bb448841e180c21d3c187807d0e2608740c783dd04ee1d9c1bf856b0932111c0f084ff061d01f6038822f000e0c3c00480610e9e0e0c03e921d087e1b346d189a701f6019c377878880fb063c038822f000e0dbc187800900c20e0c3b3837f0726156c2af858d03ae117c8ce80bd0b7e0adc398812b1f062222038c06100120c3c45f863b00e21c4c38f958b0fbe00cc3de866c80e300240c7877f00c2001c03e807106b901f60c7876700120c3c45f863b06fe4f5c030874f06ee1dfc00383830b1a01c4230873100fa22243e38e670dd60f1c20d8032861f0ff41878709061e0e7e3898a4a861f0ff4030874f031e1d9c1bf8007087e248c3888199873e0f72095ce051a0a37b46b58da3194604ac1878198873f2aec464435d87ba07a64a588f2810b0d743354071831e1d9c3a78377010a1a82004c5f507fa01c41ee806103d200242f980070e3a063c38f876706fe15f40c383750e621f7c2dd400987ba001c0f48195129601c4030818f073e00242b5439f87ba4cb40c7800703d206540e8876700c21d3c1bb80710e3a0dfc2be818706ea1cc438482d50966003600681df073d07a603083dd0be6157c25840718bea0ff421f83dd031e1d9c1bf8007032a01c40f4888f287501c603883dd087e) (ReplayFast.packedGroup 6 0x161409994b5046510d6420880110f21a6c95b83970ade2252215c41924c9107e0128389052250ea20dc281047e3f9220acb5f183d104e2ad887509a2427485e90b30396180c3bd85bc880f156c32093a887e71344ac343f18bda19b21f7c1c1229d0f86338951887bb14fc26884fd0136215212dc5f504b50f3626884148413134410443c785224fd21cfc01508050d2e2f5886682b7431c0ad834b02a90e3627987e4870703bc2a5415b8012056a0bdc68f02f5020e130808286ef156c4cf43158d0e0c521bac02715110dc676686c486db001c4e94363800e46da1aec58f0ec10d6e3448a4c86b31574203433b8ea614da19bc0c5141d083633e820c862b0e34569430f87e619cc32c430581960fba176c75b0e5d04d609a860285c70e1c9cc910085a70e1c20c83fb125e1aca165c55b21c21eac48a4243a2f6158412142bb900a2a02158c41b052a5122153c45d08ca1f743d6881f125d0a5e82e8668850718d43a2427f8ece0e1c20c83c72ab605941a4832e84fb11d464d427182ba27f40f0426fa1c243443f985f483bf17a40ef4147a286051a131c2910989097e33e89f30dd50926a54918284870ec42e6421182d217ac0da41fb8e9e2c742c541e98e9e2a3a0f0c46508ba2f2a0efc55921521f94a50845d0b09075ea1a8390837306e460081ae833b19a42d1866c831f15642f4876d02d238aa0a3cdaf0f9615642f380db13a2051a022c2e529ea0114353418982d206d4ab98045291905be4d286a082b30b64aad415782d217ac02b406b89a201ac27d85230e7d0516268806705ee00ac27186132166043c613413785ee401438a84d682570be440284e30d7504365dc80eb0365041e1c7840281f7134427d8c1b0a2e07fa070c29d0db202ce8509446815f14fc16f406980aa1082023c3cb15c500be20981c1005d00361ad842a80130ffc1fb800d0e1200240c78047001a1c3c0b481550f0a1c441bf8767000e274c8bf84c10ac21c0c8c7848f00d201c62a1831480d3001c0c78009001a011c0aa89d307fa1c0c2479320808f003438483fd008e0394381800c808f063c004800d0e221d9c003807115762364023818f06fe1d9c13b82690101011e034818f06fe0034038826904ee1d9c00480070e222aec46c825f185a0f0c9ef80af01c2011c1d081d104ee001c05987911d1213fc3c891a700f6331c0778a47147a325c1e640b383723c8411884ff01e602ca070c26904ee050444b40af831e1d9c1bf80090786067c2f7837f04d209dc0fd406980e20e8400680090e2202bc0c7800906fe1d9c006870f000e1c440388abb11b2074413b826904be24340348635010b4cdc3c140698012063c3b3837f000e003438880711576021446c80470ece2364034408580122aac0064071801a0024388800700e2123c1514071831e42fc098814102be1d9c1bf80710e060c6c40f824f09d101c60c7876706fe01c2006c3fd00120034042818f02aa05a405c829d06fe001c0708107006e09f409e805102b206bc4b992b501f61cc2083c18f06fe0034004808502aa0a743428331217d03ee2dd85a50d8103860c7837f001a021488087c523a502e631c85eb11e902161fe8085000e038401b80fb1f62014405c8c7f08890386083816f001902e6006818f0ece002404280b901c201e42f74107831e0dfc00680b90a6a440207dc18f001a021405c837f05624402070c0070282169c13790d081730ff404283a1010a02e4006818f00121d9c1bf80070c561afc38993df01f607a405c800d031e0dfc0048085006e18ac3b386bf0e264f7c07d871d053e03840b281af10263c844628a4a81f700dc003855f0aba1edc801804900a213fc2c685ed06c502e605c83a1010902e60c7837f001a00243b388d9017202140b780e18cf6011c34f40b9800e063c004837f010a055c006876711b24cec3a786871072162a042c00d031e002485f815f0262021405c829d11a102e60c7800907fa42fc098815f0ece0dfc1df80b906fe2194168824f09c502e63898282810b0024006818f217e05041bf815f02620ff40428767052e299a042c7670cf61c8c389831b0db22bda006c00d031e001c00489d302aa0ff4247801e801b001c006807d017200340c7837f00121d9c85f814107fa038407d81070f6202141a283710f222682083c3fd0172248a07dc18f0012003407083fd217e050405c85ef035a06ac49140e1a17e05043b3800728ba1b4c12340b9801a001c559818f001242fc0af81310575021614d8330801b063c3b3837f00120f0c006819d000e0ff41694071903e1c8a006c18f06fe00243b388d903a20efc1e18007217e0ff400680710d9a252c04280b901c2014417640e188da0bb205cc94b06de1d9c0d682110c0206ac24588df034a4cb45fb8731223e077c19d899706b237e2042c0070012063c1fe90bf00e2252c366800d06fe1d9c1df841b11b215ac086804300a2122c17687310b761f7c4914071831e00241bf90bf0ece2364134827700e2020640f84e880e3063c1bf87670012236485f800d008e01a685f827704d2001c40f827e808f1a7424c400d801a01061fe801e801b001c0c78009217e0ff40ab8767142100261fb80410e120ff40c78009008200340b7876706fe19ec5a18a9717ce09dc352400d87fa00240c786b5001a0f74023800700d2))))) (q (q (q (ReplayFast.packedGroup 6 0x4fc02c815107f209720a8c36717420fe40038a7704c20a440a882db0e921f9c12783bd05e210820dfc09500a6020c08b80bf083506d625582930136566a05fd143055602fc2ae8476822f025402c8b3b00a6020c0bd80bf0e06450c08a83f906ee08ec37d8b2d138a2cfc5958ae7043e045a067c52b17262d6459040bf826604fc3f9805b0fba07aa041c053012a0a642428083017e0d9ca7384be817f014c04180950d1e209c38980cf05a6133c1ad832309fd020e04a8053027e04cc4328083090a0a643b58b3b06ce1c2405f94fd0d86539c0df40838ed60e1c041893280a7025402c868f00a61d9c0da843107f20b3c58a84b70e0611143ee82910d1a24bc25342cf836a014c381817a836b016402980950d1e2cec58a81b5104d0a4e25b87dd0ece156c25582cf154106d625b809f87f21d9c3ee83b90056129c3d38165216612ac1e0866121be2a82029c095093a2c5402981b521a2162c970855f013e016c01583f9016506d604a83f90526014c24e809508620e0402c81b504bb1bbc5c88bad163e279c5b48b7d04ba2bea0dacb1508c21f7404a836700b21a3c86a85cf036a1a3449787570dde13cc5c88bad13ce253457d4053893a2c5404a829308620e0402c805308c21f741fc8397077200ac3d384ac84bb087c2eb8557038209721cbc55b072e069224ec095052610c41c083f9002e1bec5948b2d167e2c1457392430bae253a218c3670ed60a6446c82dd1b4e016c03a8b1528c50a4e149841a85eb098414882f50165106e34788268527025459d829300a50ee613081ea80a72c542c587530abe016c02981eb0a250a4e04a8b3b07f21a3c58a915505a6001402c848b08c21f741dc86450476390437a82928773156c03583978e9210c2169c76b0532236402d83f900a602fc5c3409580b21a3c092809509ee098e3b380070e12100c1c384190e0649941e082d30522241c346819f1629033e09f84590b021f743f882be812b1a3c0728095027e049402c84fb22860e5c11d82ab09ea033c3f987a708ed033e1c380070d1e098c20d84bd0dfa268c5328a4514b2297c10f85d727cd025634780e509ee049427d9143072e08ec04a80cf0aa21e9c14894470f2e10140a986fd14ca29e4522850314b1033e09284f709ea02541c38b1500b213ec8a183970476162c2c385cf019e1d2430181650782101437e89a314ca29e410f81f721d9033e1c3848b04761914003868f0eaa1d5c28780cf24ba08fc0128855065e01d420283b9035e084c37e8a6521da29e2067c72d09c205dc1548dbd19ae2154067807506d6150c5fe8db31b82488c24e85071f09143e00386fd0d2628b45328a4514b2297c537839503cd025623088550a86025428044f580b213d21cbc12509f6450c1cb846d27e105461df81511db648ba236c55b055606921cbc55b09ee049427d91430d1e058c3a480e5034b42cc03393d310d5058e2ad8163162a1f7486a9143000e234c49781a505220a54015868d25ba11b20d2c3bf078606941cb939707d21082281c5d70b3913ee34780bb09ef1a3c00f44f5800e100a242c3c70fca12143f944e7965211d459b4381878e15642f4838106ea0622258cab9154a2a742128a84872f156c9d3405988021a3c02c93f10e06007a02cc13b0d1e070c58a8ecd0dfa296400393f1003e28b45328a79148a016430e848b14de19c423a84b10c8a297c67b839703cd12d625a8b1288272bc4a958aa4880f04ec58a84f50fba0b643b390d10ab6101c209892f09ce1f44066868d00ea0a4417040bf8ea602fa27ac13b00e6118404e40b3852202cc8d1443188621d52279caf31759139e0b288d4895f42cc26881e288631a2c25743b38ece1c44384870f019a08944348075035e0b6c1d98f7d0eaa1c0c3464415a07e42fa15fc299268d072eacc8767057e2ed40d595230862415438486bd268d04162ac909d217a10540e5810489bf21e442085730af61d0c8e343cd878e05a42f581b7044e1d9417794dd00e60a040668295289241e47b582dc878f0e241e3419b9e6e07fa0c1c415079903062f68aab0a7e241c85c9331045607fc28d80c10c9645ac201819b2729016609d8b150ed60a640c194fd11b21a1c02c44bf86b21dac25f41b58522098416e410d821a06d2262c7cb10be0a740f644bf91f64cec14e890686cb3eb46b04201a172080499841218ece048207bc54101360d9407b44b784d6014a1afc5ed06b21d9c1d6863b09260b641af826b0fb90d7e14a835e894f00ac3d384a68967236401544b18ab642cc9e98854895f11b4228829511b112b60ea81228957101c5d082d90199014e0398052894f0e2c0b2813309dd1296380929c89471bec85542af8eda17ac0b48e5d0b8e18e415744a18e2e1c5424944978e3a1c7c249c7df019a137404d80f6834314fc1b383f902f20ef40b2849305b606940d090b88927016c1958d0f09f9123e3259336891317bc0dc8edf12e612341d743158bda0d6414c876b11b223ec02d8489069e10841c3831511fe1d52244c2991eb6511c1c48a08888b0d9c38887670e06111446c88070a760984135832b00560314acd88c480a7027c09f846100a511de22c84cf17c911b6228838b02ca530a228c7a70056188c22c84cf2252129a190c35b08b2133c19084fe888b0b6c03a8806887f17b43d3831f27aa) (ReplayFast.packedGroup 6 0x2b6a0e5c55b0506072c5de41438a7e13441ee81f50805041600380530dfa0fe40bd40c7800e014c0e980c7000e014c3818096818f014c12e8105026a001c1358083104a0a1490e80c7276104160298105026b001c092c6fd002a05ea082c053000e097408281430036009420f874b07f6096a082c0e9026a0494003805303a6014c003825d04d64ec437d8adb259e1d6409a8825020a4e4437e8619000e22742068777115a22cc1d388730382205c16782210bc6435a167c401125504162ac8015217a041460f8bfb03a24154862801900d104d6003805304ba04d43b3841f028703fc142826b276211d42fa80bd104a050c1ac822f102e122c8e14135800e014c12e92cf104a0a1430e826b276202f42fa86fb08ea2b6c1ac848b0dde38f40db81350c890a1654e83d112d504d62ad88a907e6069484e8134820b0054082426b93120f44558414386b21fa423081430b190976029800701d21c040e9c6ef036f4b3455a417b92560f4451640e9800e014c04bc6f506c1020ea09896080a7020c074838700a61d9c20c806105b20f040b2817b176a0e1c20c832f260e18ec06682910e0615c418183e7012e074a0bdc68f07f2007a029c0e907f205ec07483870106014c00384f703d605a42f590b7036e105c31b853d0cc907ae13581a10dfa29143638a6e834306fc37e8a4514b229bc229855324864a4c338825c82f703a41fc84fa81d3020c029868f02f607ac167836703421cc4388870f0ae2201c249844b01d21ef403a84672252018a0d0c17b059e0d9c04181eb00a60b840d088a1002a1e9436382f4834305ec00a8053010605ec0f582cf05c2001c0d08a8b15ca2c8c58d8b0f161a10341bd86710aa62254a0641a180a6020c0bd81eb059e0b8400382f103420a1422986ef05ea19c419587410d5e220443c88410d364a4c1ca8a9c86570c545b78b6903ee0f749b89076862b174c15542f596ce2ea457c840d2486458c94942f188a6178437d81f716522cdc5488ae70aa6174c338946685c31bec59380f70dde21545a842cf82f60b3c3478083167603dc16ec2c7104d0b3e36f817b03d60b3c003801508a60b742a992431d621bd441f8ab715fa0f845d342dd8dea2daa167c053086d07ae0bd81eb06ce0cda0f5c08302f607ac24b8b3a83d707ac36f42af8dea2ada0f5c053010610dc22982af0dea2bf45b58baf081a3ac43ad916282f713dc17a800702f606fe37e8a2c82f7014c04184f702f609ac34781bf0303070c00383cd0301060e29f8182837f1e8c0df86fd14b106fe2a992430dfa4a4c5378a3907c220fa0bdc68f0175045e450870b10d1031e22981ea8107020c08b80c7024b005417a40c7822e00540418117051e05ec06384530f45031e3d182dd05e21b1c33881690eda001c34785dd0dfa03945168a7909be1d6445680c7070e42dc20281610eee049452f40c7947205b41bd840d22c2031c3bb417b80a6045c00a826a822f014c003868f234e045c0bd84530e622a2c5898b0f16461d6c34a86990d2206fa0bdc05301060c5402982e104d5045e0298083234e1a3c167836706560cdc08b873102f60ddc377870316d10dde23a875f1d5e211444285b282f71bbc3818ba4822f014c04182cf0656469c1b38337000e05ec08b8aa5162612d45b084df248611d444085b2822f020c02982cf0656469c08b8b0f16460d7e757883f108239644378260822f014c04182cf0656469c1b3833702f619c400386c70dde1bec0f58b29153a2dbc5b484df03ee21bc20089cf2a3e499c42288470c2a2d6c43e90b30aa2045a0f5c6c70ce2154c9218eaf0526211442381eb157105ee8d38b8f16362d9c5d487ed1d5e22cc420886f02f50cde6d3807512110cae170831596aa1bbc3818b5085c32d145a091a70c3a1d6c20089cd043e43b41fc9484859f020c16782e105eb1a3c39942e1a7e21c0417082f18dfa2992170c2dd0f461bf452c829314f10b7637e8a6e859f014c135c6fd14ad06fe21a81a790de22b41304011809200420bdcb670a3e09845d4405b82f609ac02d88650d863a3c24181bf034d027609c809c8107020c02986f528462d4a155c5530ebe4582149c5dd0eb211d430e8ec084c3187432b8f5884bb211442381eb90fa045a0dfc09b0a9a13e20d3ce8f0f5213fa0bdc2dd05c201cc432933b0d860ed421c869682a313442de41178d360e5444c40838dea014c3478083000a007c00a8116824b18548bc4117974e2e4c5908b530bba17bc5b58e3308ea506471f40839726014c5a9868f003e209c00a8b2116d61c4c7588baf12b220fa030c7670855014e02985ed000e045c02e8aab00c2241c85c801b05220f1c060836704c20bd416d81a727a90186029811700ba2aac2f6868f071a04941fc817f0106018414a8150810714f419b406186ce1a3c0bd808327aa157c030417b80ba17b434783f902fe0d9c16d826104d610fc0bd41518c9623b2041c38d155601742f6800700ea069c3f386670cda0ef429e80830c95045e02984f716760d7c25b85ed06b21f7448383b9062a1c8204ac1a7070619b2041c17f0c0e18cc20b40618bda4f542c6855d00b630dc2354059887616f2029c053012a020c08b80bf037e016438883f9088a0a4493c89070b060184195899480c30d9c030832c80b302540df80530106045c05f91430266)) (q (ReplayFast.packedGroup 6 0x156c0c6420b8416450a11bd12909a237f41da86a309f900e601c86f914c908d68e9829904e6217a0c6d37525d900e601c818c825319ec4d894fc811f133401a403d8dda2d4201cc08f0ece08dc094852d046e1cb437c8173250e05ec53782350d9600e452c89fd0f3a0f1c60f802b14e6118c0ae403988ea00f430a861714be134485990970ad2295c0a6856714e600e20acc38708320562047c237011e07ee3b581298cf6474c14c8a7d0d85023e11b852d0e5a1be40b9928714f229bc11a867d03f604a4047861914bd08de396801e846b173c03f946a825329e4537823514b101fe1ac807f150655fa071cdb1058a0ab46068dc701c6451464283131bb104761bd875f0aa60c5c1a98357084e0c441ef880d1006213c44184c3238a19dc33c811d0252187c30d8786846708cc76041c58c3a071211ac61d03f508ce427844d10b221c43a342218f26506434f4205936219f484481a50ad229ca0fdc65521d64aca0e2c7ed238a057e459884f10e209820adc9b903f5006600c802702d601a6034882881770e1c057c69f0d420144286408d85461b4c15e407b86f60c52029c45b08c61f72021c08d04b6056c04683fd09f602341fe807b011a0e8434780e5011a01ec12d80bb00a6010c383800907ee1a3c75580af0092014421e81c2815f1a3c0ca894b0c0608cc078870500fa019c0e1407d891e135a021c053011a00241ff807b07ee01f436e868f032a1b34006836f04ba33a488f87910086322c8d792310c0608d40018ddb069e37cc0e883c51ab101ee12d80bb011a002402990bf02be02bc0e280c3040a088403d8202840b0a6ca2e41c58e56148c28b82de815f096c04690bf02620ff40af889307ee0ffc05d800900a61a3c102874b0506093c0578a6902f2567426984d106620ef423782fd2316067c06686670cda16fc22a80f50f7600346fc40af91c2071401482fd046e02bcac1846f01e21c1432585bf08aa0b7c64c8d8f1ac24c9c6a38504815f031432580ae846f1b34006836f1a8e35644cc82371405093e3478053011a02ec12d82050506057c85f81310c060ff444983f707fe0dfc00486eb049e54bc402851d0056072419f88e10c960b3c061834f0e0e0ef48c590f4859f05dc53680f105be199c2df8455264e067c6a38de51ba60d946994283811a096c0af90bf0262180c1fe889307fe02ec00480530d1e45141db945d00520a6c00180f10b7e24c414184552b510a0e21e93891141081685f813107fa057c44983ff06fe00243118205077e0f0c096918b033e404433642058c0605dc326914528ba1bac01486d30536000c26886050c1611bc07882830cd2560c22a82cf264e38d46b08c991b1e002c10295ac85eb0f544b0425b811a0ff412d40bb811a0ff405d42f187aa255a0fac1f513ed0b86a5f90110e7502ee046800904b60b8405d90c702aa0d8c0e9c3f7037d02ee04681d307fe002434783f701761bf44d18a6514f2296451c840d043e07dc30e90ed0bae2912170c08d04b600241fb82e1218e3d940aa42e1811a096c44990bf022a002437e82af94ca29e452c813514ad0a463798a2684f728845158a19026a287212dc05304b6097637e89f684b71bf40fac3d5125504964808a21145604941a38a1d118e280a0f5ca2907aa263a0e9c08d07fa13da0dfc29f0841023612e808d03a606fc0fa870f0e221f0447441d3811a014c14881d283430fe4501408d80a6128c04681a104ba07ac3778ab504b614fc1ee80f10e0a19b433485eb0c95096e04682ae83d706fc046c08d0802014c25181a104ba023412d805d16f6014c37784a503d5096e029808d080209ea046c25b00a64bbc12e81a103a60b84a1f86fb215614fc377929d07ba4d9445080f10cda19a42e78615065234bc04642e183a6097402981a1094617b4473427b84ae1a3c13d836f001a0b546da42cf88aa119c6dc42838e0216fa12ec05303ea0a44141840105060fe412e403b881a18641f781c10075097602988eb04ba516c167801505050b3e542840d135a087c54e84b10eb6187422b88ad21da2a6442c86ef0df6173c7b68ab515220fcc54f425d80a607d412e82918e06229212ec28308020a0c1fc8053114a014c977945b050623ac12e8291002a521a148c3cf14062864206924084bb014ca2d88eb0df642ac1cf805325de521c1e7861d0eb6280c12e821f081a22b487688590b9e3db41f98a1e8507096c0df425d884a280a12dc0530dfa0f3c4fb42218dde289a10cc9e7024e2d420fac2af03a7014c37a92d28397295c09389a28343014c8c14199954a0f4c4bd41438f2a20fa09ad0e908523b5a092c7590eb6286a082c3730332529c24040ff838254aa074c38b2549031e1c483b8818b0314265853903fd025e9a581c880430e241488e9122820082029c053026a001c02980e9012e1c0c0e94097800e014c0e98053000e4b3c12e826b050a025c04180c7272218843af93b10baa11d437240c780a6031c0038097010603a412e826b27621b1c37d81a107ba2b6a04bc00700a6049408280c700a6001c347825d012e03a4388870f019a151438181cb01fe231404d80990805025e00381d3000e4b3c142826b113a050c9c886210aae025c9d886fb15b614fc0fa8817043207042e785ff14e2515a0fac00708021bf40bd4143800e156c04b86fb0286) (q (ReplayFast.packedGroup 6 0x2762ad87670086234c96f818902760dc42038ff30765016601c8043173e01641b0823508f1016601c8059250e2dac2f78b530bba29d447e88f900862e7c3b3867d0e262e9c8948475013a0fec57e80ed019e151c71b40ed8bba11d408e8236813b4a040eb8cf480b300e402c863f21520d8202cc03900862e7c04781728043156c3b3867d0e26008449786b922520e2c1c387dd00b215b2032c097008602744fb8a2300ca03b43b685610dfe28540b1838726ce4404124416393ee0a440a8c67d02a103b650c8a2b02c62872032c0391452025c0218a2303de27dc37f8a1508be019406cc6f32539027604b809d01da036412d81ef01060a3c022c26303de4e0c2b0876d04d60e1c05790b70cfe0a0c4df8613039e02045398073277e0114069836b046206e2141d059294909ae13181ef003209ac9ae408391de17dc041426ba70653dc53b4263a706422433e89fd204e09cc8bd87ef106e0e1c08d425b813a036401c8361046a4a1c2b0867d095e05ca06cc09d01b21dac9bf80f385322a4a06cc09d007203cc0f7826304d603649ae938329ee26c4271802b039e4e9a06cc22103de17bc8d38205204e113406989df04b611d467a80d9052609c637f8b2684d708849c185ef234e09ac183873d05061cf42f791a70c3a09c429285c927a61ee2141d47b29462ea2138c61d05da521437991ab174909ae10294b884c7072c1574213a8e23982079cbaf16d6058c5a940ed812e02742ad80f3042653cca7c93830fba00ac3f7910101da05ac95194f10c7a5292109c76d0ab619f413889fd269616f426a8a7281e7025c2ad809d01e6173c05e8ecb051103ce04b809d011e156c0b994f329f24e0c3ee802b220205b496e80f30426097652c825b8dfe2ca2109d24304261874a5e40f3a6ba156c9c194f329f200ac0b287dd0fe60b0496e910101da42246fd817909a618241de8295006e033415680f3035d084e53c8a39149e1874206883482db05ec37f8ada811f156c03f845f0bea4ef4868837104de04fc047409d808602742e785d70bc649f486a8b63130a12148a1409d808600e45cf8ba3013a2d2c96f816316c603942b0816d070e42dc18781c282db010c5d1828f25e216b40b690cb0c2a43b40e1821f042627820b1c7ed11661faa04ec04300722e7c96f820b0ab6070c07281a50e0211b43a48162812f00e404b89f9145a2adc04e87110e1e21a439d87030a764e4c55a409d953e010c55681ef013a173c9d985e3051224ea04ec043155a07bc4d6821f1572435c4378841013a2a643799219156a057e2269026813b010c55681ef135a087c55c90d710da396430c938329e653e43d3802b0fba02740b582bf25662ac204ecab900862ab454e815f22022ac204bc09d012e093e01c8a2913ee06de37987032539027604b809d0e221c3c43480cd0e061cec2a1935c825309ac0bd8711050a08841fd8475113a0c043818de705d206da041c083045e205c0a59276813b00e41278b7f06c202742e785dd16a62dc40b9409d84b62d4c12e81290f3a0ac41e3830102e60f1c94389fd06b60724539807308c60272094cb6b0c2e4f1c59e823302522e9a119c6170aaa1d7c76e84750466213212ecb5310c627a4940915b109221043eb886f23fa530457e879d16d5096e53a86ff167a096c943424f80861ccc5cf4189808629ac13186ff1665025e01c8043012e28a44fb8a23143e28ac0f789992306062430c92670dfe21bc50a8841049e2864093915a849f117c4c0937f143a057c51241898bba175c50c818f1439025e01c8097049e09742e785dd0bae0a0c0f793830512469c0b4823500ae0dd4350869f072229cc2b1818885134e0ca7994f900561fcc0b289a885072d4c5b5823503bd097612e9383050629e437f8b3f29ee26c413087dd0056059415f86f317522eb44fe902d047619142f783331c790a0e9c182bd14be0a2437994f7136209845be802b0e0205944fe823b05050af69c181ef0c320af4162862f26ba52e4844867d0d62409c1c382730a1a43647ed86450bde390c71e8ca109d6139a162c619057a4e0c0f794f713621f740158165057e0a0c41489fd080a0b1437989e7174a087c167c75921d90b164d18a6f043e1d6414542838c8a17bc11081f705064a7c2928f7b080a53c41de80370d410af69c181ef29e653e43d387f304c200ac091935d02ca4224380902713fa40b412f864507560ef401b81af12e63cd4156cc091c910a0e32285ef04421722130c9b10fe6142212ecbaf14ea2dfc12e84a9250e0fec33e825b15fa307c5a9826116d60f1c11a89fd14da166453981c9068630da130c7ed1166109212eca7510c6435c43784a9250e210412d928122b62d4a12dc67d29fd093e0218b79049e175c93e8b63078e2afc0e1424f80862e8c30c8039173e093c4f081c301ca1c045cc815f16c60fec109cecd078e010c5d192f10b5a006460f90ed0056084c03981390371057ea2b885302bd093e0218ba30c32499c072887110da1c044278e5917324bc4a2b877716c6101423e85ac812f00e4021836102f64b7c04b85cf0bc623bc03f86ff12ad025e02192df270607bc96793910c3205ec37f86f315b606dc04b94f713621c042fb88bd029600ac1ba86451a05025e33e807f08be42ec2fa93bd04e627f404b403980720aa437c94ac831b) (ReplayFast.packedGroup 6 0x84a568095015e14fc94840af804200048c18095015e42ac07889dc815f08ac0ff851d105a035c07883bd0f5e05940d184030cca484c9b94095a95a1be41ec400f811a003c12083be80e724644cc8a25142a283423a808b015d0166000804311ad0116a07819a8003030402c8a7b00b20084000896d0eca0362000c0c1012a4e0c02c8045004207bc0a3895f000217ac0ab837500e5025601080c100b203641e385eb02d2055c1ba80bb00e6089ca6e81b305de0252039c1ed02d217ac1c8821100e600ac4e3851481770f1c0f685eb017655a4a6e8227072102ee03989b28167179c037405981820084059896d012e030405980f3004207bc58c80bb00b228b205dc25d03de02ec07d811102564d740f79027089a034c110815f1d6220fc37f8e5913be2cfc4e284e7225a049c2148ccc82bf1bfc582412ba48603ec9c18a4514de293c2e98475089e3b049ae8615040e4224a5c9027261609cc095411181e24d7207dc27114ad02ee00085f311cd02ce06081fb005a02cc06c80f30042030405d8173250e026611380fb07f61d9c163867d183e02642a08f271dca1f7424c87550222085a0a8c44d1d8103ee3b380fa817702cc06c80f3004203043b38403070e10645da80bb078219f40b28499204d02ce07980c102a22dac5908ba716a6490c23a85d302c605cc94380b317a2057c760416396d62d4c2e98553174e4a042ba8173250e20fc054884b17a247120a8c1510df229ba0a8c1510df229620a8c6f902a1056e87c952f0916110c30641598a5205320a8ca4514ae174c23a815902e62914365847514ae174c0a880b381661c820acca7914be081c2cd8f5f256502ce33e84d100ce12bc0f1830524da0c0489280b282a3295c2a981cb0aea4a1c41f80a9040e0eea000cadb02f6205c0a588bd000103ce060802101e653cc393938329f2294c0b6412f80c2100a079c021018203642f6807f02e503661b086f902f50306010804301822ab402192df0302007a060c0430042030406c8aad00862d8c96f801f01e62d2c58b85d30ebe11d40978ba30e221c3c3a28571019a185404c84551d8104be58b84750ebe2d2c2e9811716f2070c0c180e4822f154c310859b1d822134226845510b24fe4ab1409d8086027207dc601024235f206cc0210182010c556805d25bd03060218021003e2ab45b189e1162e4b7c0608b4b01b203ce5cc8117038503662e981270aa615d441f884b1dba18540e180e501e24cda060c043155a4b7c01080c1038502a633e80fa8003022c000879101524cb417240af98e2064c5df40ab9096167a016ca2d0df22ada010c02d004200fa016c021162600b405780ab008a008406c8a44805b008454580af004229149d8802d0e0603663798b1e805b010c58b8b0f03de2c8c4e080d9034e1bfc4208b05005a43c458440d98b9e0a248d340bb8ece0562057c021148a1be459040ab8042010c58b409d880a4c8c2d64045a70619f405d8044811f4e0ca7b89b2808b4e0c84489fd1bf620dc81340038cfa000a01cc4d12b3900b64c585f500fd00860108039172600b4532870322e100b601080391726023c475809d005a010c5c588250416011204ec04317164dfc8e98051013a288448b827912f2066204ec2990fc21f749c08a72805b23ac0218b8b03de29949c18825031e00b41c380af0cfa45c2016c9d9154a2d14093816916ea2e5c5788019081a070420986f310222e44016867d0721023e01080431716025c04788eb14ca010c5c586f30dfe2e441028b2c812f1dac9bf80f302c5023e0108b6100722e4c5c7847511d6191411d8043171607bc1108825011e17bc8d38e3c811f4e0c4ec8a6529e609840558b2d01163272010c03900420aa404b808f00420aa401c8043025e2ab455b809d0ac2056c0478021025e00e455b809d0ac21db45168043155a0aa48c1816909821bfc1c38a9102a2036204eca2d00862ab40f789ad15720aa454e85d70eb618740b18ab10d9e027410f9267253a43b4438867d080a213c36d81a52521058e3b5937f23a62a4c0289258813b1d6c04e415ba3a6245c88040ed853a138a04ed2b311624d0a047c021055200e40478097825e28b40db8ab6811f0084154808f012e07bc0978a2d153e26b455c8619013a2a649d98555278e2a440ad876d230605a4076803b043e07a454282870de60e1c83c84bd253a52a412286ea82b74ecc55c8a9f0c3226b451682a90c8a17bc1aa821f1c0636841a18ec2813b027455c8a9f03de26b454e85d70eb6087c145412f879e0082094c3750d4a0e44086411d80924d8a076d37f23a6118c029897904f102760c79182812f010c466802080cb049c032408f8072008415483d880cb428c1f740218072010c04b8021155a27e45168ab700ca1c0c9a04065945a0194131934080cb28b437f8a91040a4d0202cc6ff1521008604b8065049e0164010808f0ac218fc38489352621023e02c80210e221c3c38491a70bde1ccc9c18703011e0fec0948225013a53148618613019a459403a81b8813b4e0ca7b89b1025d023e02c871100421ccc9c187670e1e1c240418403070e10641e080cd02ca01d46e2920510721222010c7670086008431f87090e063e2498290a9054245dc3ae847104864b7c0b5815a80431d9c04e94f3011e0084a7c938316ae09bc01582a709d9)))) (q (q (ReplayFast.packedGroup 6 0x2fc58380c117723bb407585b6817f22245ea800d0a8d02f601f8221017a02fc060c31d0d4d02fe60d8bb8817b00fc4448bd50a8e13c4a6483f920921844243929e8163030c065854d075e2ee444440af82321a92031c88d03460a8ca15405d8fba0172006c45b00a6118c02e4003807a016ca7c898b00561f743f9812302ca13040b780630ece0fe418f809d001a000a04ec1af127a00dca3f83bc800722344b9913b0006136c82440998b0a11743f94095800a460a02ac74f0cfe0152043c9d9139a27acab889ce81071a7c353874904ea12ca03ad30d005609d43ea4063823205ba02ec02b02ca2364a5383c080ab1db43ee89ed0055003698694f900b600ac0b5800d00aa0a8a02dc27508ca1a9a02cc68104ce1a9201ec74f25061e9a010c04311ae001600080150009003e86b8ecf22b500363b680e8800b0014000811f000a00040068043162e0d9c3fd80210e221c3c555800f0e12201c24684930f7a151403a846700c500860028043000200345d1802103ca0642010c043000a2d8c3ad8aad0ff600040068b1711e20d9c39682a9018e1c045cc847500422d2c22081170aa62de41ee815b166625d42338b251d8237d441f83f90c4e1894213842d1012005c57a8ff9024e02c48b640218bda01741fc890713c24a5457a817f0a662de2006c001000a047c010819100860014006870317450086021800516c600045c5800d17461fec556836708022c5c4f080211696485c292873a8043010c3848b990e062e7433a84b707f22bd41bd81e7036a2de2006c04300022d8c58b8043171618743ad85d70ee2010c5c5840113c2087c87683f90b5900160108001012a0014a76803d16d62adc5d38b210ebe00345a985530ba6021c5d5867500b62ebc02c8afd2a3220fc2ba84012501016e3b88720807b016c01e85c280b32ed413f403d80b6026402c805b01060e94154802102ee0014000826d29da025402c805b007a027400094ed04da1a943a88749015e1bb45d640af88020b643ef83f909f206b49ef409d874a0aa40108177000a000413694ed012a016402d803d089a014c3768bad156a2d443b3840105b23abc1fc8017035a556c41f8afb16fa101440480fe807b026435381f7089a00f4041c6ed17c500f611c80830d9611d401e85531d5e17040a68845107e189c298882f110a396442584bb016a44b42cf84111e15003600685c3018e19f49418b6c812b02545b580950002001404380998dda2da204ac0590bde469c000800529da02542a380cf01322cf45a98b93174e2c84a138475283238da04cc5ef019e469c2a394ed225238dc04c86f709cd026637b8b04812b026404a80590bde469c000800529da09b45a98ab717262e9c5908baf0aa61d7c23a80af175619d405d86a50f2602746dd40bb88ea1134a0c8315072a36ea057d4ed174e2c845a9867d204e4a1422d814504662dfa04fc67d250a051204cc05900020014a76826d010e020c2f791a701321a94337879304721d7c23a803d0dda36ec2a98ab5013b0e641ca915e8133113411c86cb01321bb45c8409988ea00f4296814c812b1dc4000800529da016c39040838dda2e9202dc001010e001202cc001004200141368b83010e170a002cbb30042000400280f702ee0aa402d8059104e1284000405980862c5c5b1844105ba010c5d18b9f17322d8c58b800107f2010c1d28aad16962bd42a9805880b7000401080050bda241c063882680b311d4365875b285e103445688af1016213c43d87fd1ff2167c7c880b4800b00042008043162e2e2c5b18b9f0a5a01642f7800500b60254389883280b714b42eb8771013a0bb2002c5d7000a020c72384752aae38fa02cc04300b22e8c02d8713104d016e02180591746000401088150ece12dc063809f004e114202cc00100421dc402c876b05320b4c46c845900b501663b880430042000440a83f900b102565c689e316ca2abc5a6852d242d020e5a389db242e2a9a02cc0c7096e1e9c05f8b150056048c0ea86e121650086041800108020164010800104da02542f980990ece0fe41d6841f0c7613740579559065a026c7e482d7019902be3b38601058e08342a0810a813353b439094ed259e19f403583f9102e0a1444e8f612721025e54a8754812b0004136808d88be1a9a02cc00108020164041cadb0dee0d8202cc0210bea02f403f814b045e209445e8083120a3342010c0430ff5003e3888570801b17b403f4001800252b4948800100420034046800f0eca017402c8099296102360068059000207bc04a40618276117cab7400f8002460a006c0010042025c00686392052460c316852111be17ac0b4893f0695003601080970ece000400687090e221c3c8c180cd155615141158d7d011a04ba006c021012e01640009183001a01e420183870832018417187130d550036000802100b2025c8c1800f263652b4855808b07b20034a44836f007e14a405792512aae321464584750dae2892057cc8722d24cb4353400f8ece100c4c58419176a01841a6800e812f01640008021230602bc04b85eb08f6474a04bc0af012e0162057c021000201648c180af0eda17ac0b4847b03be07a409440af800200848c180af012a52b4948948928b607dc98d90b9266e00fc2e785ed0c2a50fc3b98553115a22bc420884f0aea47144be40af8002) (q (ReplayFast.packedGroup 6 0x3400080370082001c0228053027a53d2029cbf12a0a1a92022c3fd2b060fdc004800711262fc40fa86a50b06506402282f107aa0d544a9899112d62624489894908ea103404580e3297e323a022ca0d144a287419c85db04f901060008037001a01040988b5c8083237408a800907fa0dfc003810517e21d2c352919d08c617cc02c841507520404020853f2662044c02290bd28c9010613d822f05ea01dc4bd8991026a25aa006c03700020dfc1d1826904ee010402983fd07ee002402e800d16da1ffc9ae400d86fe0e8c13b826907ee0ff40038063001a2d744af874b02fa12b2031d563087a124408e817d018a307c03e405d8082014c01b800106fe0e8c134827716da0ff41fb805d0ffe292a02ec03700020dfc029800700120e8c134827707fa0fdc4d88b5d00ba1d2c39080a90959014e020800107fa014c03182010002001c0fa94e10dfe0bc2031c3fd000e01660fa86f903d5014e2f9804100020dfc01b83a304ee09a41fb800907fa001c28994d50d3a117ca0c805328ba0164a9a80d080b30dfc00383a307ee0024a2e932d030e07d40318069245e197c02c83d5045901a62d7902280c71cec88f866300b301cc50e4053830e0dbc0b8945d223d010602c8001006e0024020805306fe0e8c13b83f7000e04640b2881f0f6e1a7c13b83fd17b6116c8ba935c80b7228c34f4059800200dc00480410bde014e1bf83a304ee09a41fb80070f4e53542c3806302ca1eda020c001006e010490e85f106fe08bc1d1826907ee00241fe8007030e517409282b31e8652fc3e483bd02a6233c04389eb081a26ea020c37f00da0e8a01bc00107fa00da01fc04317462d8c5a58135171500de0218001000e29ac01b800907ee00fc4f08ba316c62bd437f80e5166608247b08b78807f010c5358a2313c22e8c5b185ad17160d547ac821f182500de02080008043288c1ea8984800b278457a8b79066a0ad40e08d5280074a342bc40018002100404a8003004200fc2f58169000a18e405c90a727e9001601f80210002010c0018095000a235c02981690bd619ec26280370d3d014e0b485eb0cf61dac059928523a6099c08c80dd103a01a201fc0430006025400288d7004219ec01f80012912014c38491d326fe516c133827501122db48558ead08d250fc71c90c3164a4c0c380883f2b3a4a7442b840b29c5014e0028003012a5224010803f00020f6402c943f0ba6154c029871f00f21c74a7180cd045602f43ef809b0cd213f42808615097a113436a4053800a522401f802107b20164a1f85d328b602f40218095000a235c33d80010d3e11348e98275261a1d6c3b589b100a601d4274816529c60f043109219080a050a02cc0430006025400288d70cf600042f682cb25062dcc5b690ab005204dc4ee40218086000c04a800511ae00842f5816902ae051c1ba8391021a02ba010c005012a52bc01f80010086235ca4484750ebe016ca1f85d30aa601643678021263627e422681272a3e20fc425859f02a605bc128883d0341016602c80050006025402d943f295e52243af803f08ea0004041870f0e061c44066929d045619d42d890ab0d5a21fc592408380b2000c002803f2912016ca1f85d3295e1d7c23a804311ae00041fc8083013a42ac2278ec11de6053204ec03f08ea1d7ca1f85d3266e18548e28851110a4d0c94e820d02a210f2041c095000608ac00294af0ebe020c8558b25013a2112041c095000608ac00285d3295e1d7c04193310c2a4714428809d910a4d0c42a929c8107000c04a800502f208aca2d94af0ebe068c32f83bd10aa4a749a1888710a6515ca7180d70e7d0166002809500b650fca57803f291211d402188d700020f643658021261a113402c945b0ece00340ac90aa80b31b2c2e9805880b7010c0018095000a235c000805b261a2db202cc55308ea1d7c7578ec1029a211441f86270a6220bc4428e59109612ec05a912d255e167a010c6a70d3e09d44eb4003800210040008015000a0084001948911d602fc04e943f00b21c249bf945b089a0d7a02cc021000602742f78005017e00fca44918302ee23ac000830b295e11d406087670e220fe4041801b004a00a43408267071201649e0814f09161c8c29d8e371b7633d40e893e10a5e0e646b180b101fa326a041c003000a0084a44803f017e0274a5780c10e221d9c3af8475287e17bc8c180010546020c2a9844d001a3abc01b883f02a602aa060d43f11d60714a2d409d804200043d0802100024c3400280030002027438887670042460c151808308ba119402e409d8042000404e802504ce26f204ec005004223aca44945b0c3a52bc3af803f08ea02fc8c18001013a2dcc8558527270a3dec4388405109e16840a9945d077902760008021007a00148c194f90fe6030413a802b02ca0fe4031c063013903068c1816f02ca26f2001c00300024c3401040b18712099c04d8323019a0a6c9cf403781a60432001c001002a001400190ab0dee0f62001c02100061dac058867b012a00048e9869f152626c401b807502ca2752058c0b10bdd02fe01f88eb0bae5222058c003012a00141ec80b1017b1bdc85540b18042000401e80050ca6117c2c587f306421bb494e40838d3e19fc04140038002005400080050042025400188eb007e469c2f7822101620f6429680bd0ece) (ReplayFast.packedGroup 6 0x20e0ae8083074604c4198880517e6046c1828300810719f43a9874d070a24b2002c00915c60fdc56083ff136e452c518827707420e7437f8ac70392001456781c127d22b340b3856509dd01f61c287b70da101ee00083fd04b228c2010c00114fe1bf4010407982ee0102024c005159d01060248040806b4b8405192e9006901de000859080eb00245d7407380520074140406d845201ae31a834f0f01019e003804100da09b435394ed2b0219bc0469089080202dc003806b0b9e0054a0c844d06160174022807300a6113402c84750ebe1b2c2e785531d8215cc0a68615108a149441788850cd212ec11181a900ce33e2039ce8b16a62adc5b5837b055501ae00a95810cde09b404686a729da001c035807300ba011436580530ba62d4a039c26d21120234a7686a72b0219bc0358749000e00541fc805d008a014c3af84750ba62a64575837b20ea1c84300937080d70054a0c800700d6005402e80450d962d4c55b80bb16d501b613686a729da0054a0c844d2b0219bc0468401016e001c18585ef234e01ac02e80450d96014c7458b5300f62ada035c015000e38fc022805d08ea014a034c4cb0fb1019e10c8ab480bb00046ca805d000e2892031c1cf05f1017600082b880b7000425c4049800e012202cc00125f5015630e8d6f0fd5014e0008a9d07922b32027c5f90c89013612a804d04a6095c516404d9446094c5354045808a2a2c000839a808b0004561800707962832011c00125e5002e005804d0e764cfc28e89c90d3e1a848cc843b00a2029c26c82eb064a014ca6c804f0b6a1394434866d008a008c0fe858321b10116380804510b9014e30487c30cd1013e19286690c1e3b0c13284e28047100c48b83f48017013c00585450e0e210a005c04f204e4224028843b0a224664011867d1c723cd42a4855b245e03bc029800b047a20dc3e98103021201549dd81af270d01563f793ce8017000402790270a2219f484491991c72156c011922f00a61c04026876f009e4224005826504d24bca005c04f0cfa409c8448511233238e42ad8023245e014c3b4843b0a9203d40778f35001620dc55e810302120a9488f8bc31231014e3aa8e91021e20da027d30926f61122011c511009e15240779027211201442889199087619f4026804f29921fbc71c88190b6a008c2d594790b52217402980552b024bca02ac6c300160a940c640538e024eea011c023009f1c1c3dd40238a22409c8cc867d1c72435421d908900461d3402681ef0c12532417583f507420e7a026c703261d012e000800925e501260009440808b00043b740439cb20582020c001273900fe11f83f706021c1ca594039847e0a040039230800b011451880050c9e010a002c04500822b540028ae1007e1c0c57184d100962b648028213004a012401c404b843601160028ae1007e1c0c57189b700822b543808add07f200541468acd043e187416784570b9e0fcc565403f800a2b84381800515c2076c00b803f146101060028ae10e022b741ee804514621c0c01f40058082001410a40498ab615845658acd0c3a17443f5835f1166113443990990a9d01168698acd03562b8c268853f07ba558c27e8a3100964d8c33490b90c2a173c56184750b822b2c75980438dfa2b62020c6f515b100fe37e81ef15b100de8028305224900861fe8a30800b1cb41fe92f3000a2b7c39686ed15c10016813845b29da19f403384d1013e01ac179800501410066061841c802727ec500400da31a4c22005c0c32039001628b87288003002c002800106fe4fcc006867b2202516423f90bf0d4e0024027805300550036002800100160104863815507ee00240df400b800a1db4000800b06da05540b483f7048e0024056400b800200140058019001a001c026801280330004002800b001a0fdc004876d0d4e00643ea81e10f7d004e134805508fd00361bf8007074609a413b80550a19002e0028001000e010c02083ff06da0d8c8638155048a0fdc85f83fd14d6002409694bf1df216fc0054005801a1dac002867b00020dfc8e9937f04d2002441c87b303a6025a002c0430002001c0068021002604c409e88650ed60014014934c800b0004006876b0086001c010801302820dfc1a2800480270004003800d006e00241bf83f707fa004c3b59347077e51fc170400580860004003800d006e0084098813d05a221940a0800907fe045401f876b06fe0cc4274833b0e02111cab1837f00860fdc1fe831b0009004e0008007001a00dc1fe837f074606543b58701053e400c0098049132a4c8201bc00100120034000837f006e440402280538cf60dfc13483f701c10116000800d0ed600dc022805306fe0cc47be83a10d4d014e000837f001a011415b8037053a19ec3b59101286a2bfc02983ff21620522029c3ff17cd0116000800900020dfc1fb800d01aa00343b5803700020dfc1d1867b07ee09a40df809700b500de000800900020ff40218001000e01040228a2314d60dbc006837f05aa014c01b934680a704c409e886507fe001c14e8fb106620fdc2238e5f0dd6002c0fc8ef8808b0004004800106fe0fdc006876b092a00041bf800707fa0e8c1fb800d2006397c02481bf000e0ff41fb804314d60dbc16a85ad171101060218001000e0082006c00107fe003201bc409223d003600680010742))) (q (ReplayFast.packedGroup 6 0x1c0c060404b8096002437980c7815e28b2025c04b023e031a066c37b06f22b02064c00513f1031e377805a818b1bbc06040c38df600e2060c00115be00141e48a27000e2ad205fc6c7008902f603b802d01771be405740b98ab6014205bc47300a102d6380848a8167183402840b18802016c37e80af80024d42056cf672a8501ae2e9804480b7016c003806a801b0034028402980522db2055c0db29a9025e2f6809680a301440038005143d02a62298044814f0ff404f40a3801201da024c04915bd0286011804787fa001c00480470106002c000800513fe288404489f7081e4b2445a88b3103621cc21783510e76149432d86ff0b9e525c4da8a14813f047c011409d8bde2e0c2fa4099800e016203fc07f0016262c2fa4097807a02642c3400587960f3c00240958322002c2e14021a5820082046c6f500ed01ae0358aac811709b401140899332087c5104087837a01da030d41106ba2dba01acb7300c20d6410e845f027e438401a40858ba20d7a041c00903dd01ee00089b6804300844df40798002142a038c00127ed01b6000931c80d70004944406380024e6a028c00127d9009e0009444804b00049f7401b80ee0e4c0038071145100662068bae801b003400c871f0c6a0c3438e87df0035003600c871d0c6a1c4c3c1830d0ec600345de80788037009c6be400d804a006438f86350e260c34568871d0ec650a4193806d07f600343a9860d2a464dec0ec80cd0fbe43441d880ef2602479c502400d80321d8c1fd832715a218d400681210611003600d8019064e1c4c3b1800c803700643b183fb0c6a50a400d8610804b002400c871f0c6a2b443b1956500c601ac84b860d00f60c9c93687df061200940cf813900a101ee5e09205239901ae00c871315a201040d48d7d26f64dfc031c0190e261c24413405181da1e5a012c00900321c4c56892d10be64c24827401b8002076200cc0251afa01ec0128d7d00821d9400c863500a2018c3a587670c1a548c87e801a80c700946be80410eca006428b86350f0201ac06680ef000210749858c3c80a300946be85170e9218a4044401b835e03bc16382c90d3e209a00cc0251afa145c31a95650032018c028801b0012052a028c1d1245d006e0048063003200946be805103560b0c31a87032aca15dc2f690f5029e481407a801b0e7e071c043406380a20fdc0128d7d01be1c6c5da8577032e020a028c0251afa021431a93370a7202243a5860d26f600242bb81210032065cab2905f00c60d34046859300a2022a046c5ed240a022e16d8022811301ac3924085803200946be80850a2e0222042cd7d0aee18d43a5860d001202149844089804a18d403588f70e49021606d85ed01b9006600c874b03e6548a00cc635003207340008308803318d43c083fb010a000400c40858c6a1844012806b1afa145c042829709a243d2042c6350e060212043c32d080500960008024804f237c0204025804e1c3c38880250199009e013802505b9020e1528022804f18d401386110c1a1d2c3c0807987d20c22013c00b0a3a009c392804104560b1a013c51d00d61c6c004874b2a4601e420083f903a2009c03e84d880f31474035874b2a461c6c3a4874d069a002c92794c5001218d40f884032616020c03c937b0d3d020e08e86430d4901e600486350a02118c15d939f04ca008a031c63503564cdc392402180422cd2028c55b0c1e43449ba92d8808f28ac00080468017018c028800b023e4d72031c06300f101ee2a2880680f301e4028c07b0a7e01446be9337001616e2028c1ef00a2474c005895f0103019c031405180f64cdc29f800b010213f421e84c70876562c3cc851b0d3a014401088a10f723de4434832528fe2084201914b0742318c24f40818a7e3d0c39d40138002004a03dc07b000e0e4c002800b07fa0f2c0ee407b8082089c03d80811632008a040c07b00fb019c011407b80f202dc011407980164d72034c7590ebe2dba026c6f100730004989400b807e0134503804d0e0e47ec005870700d20334005853f09fa134499b843d0072012ca074039809a0da4005845b08c619f429f8703007207bc03e810680e719f41fe9581004501c61e5800480c70ff4011403f81e20102005c04d007e19f4844869f001638e4907870304be1e2c91780011f7100fe33e86eb0e0a422418c8869007e3dca026c96710a900e6334819d031619b2012c22b008100861fb83fb004600841fb83f9004a1344026864f007201cc9ba8062804b0fe401280e480c7018c95084f880c74a8400884fe804b0fe401082651d7209cc27189b1004209cc1c7808f039e184c1fa84c9069e1df2010c0210c9e009435086a729ee1d3c3a887490d0202040e7861309924dec505402180424cf4026c4d1086606c4031870710aa14ec364402187da0082012c3f7004500861fc802109a23ae417d824d0496009475a84c900e2562c613807907ee14fca6c88a10f5e21ac19e886901ce14048039493084605d40268203019227fa03cc3f90042134426680711d72132403c873b1ef20934125801b0f9e19240739149059a140203cc3f90042134475c82fb0a7501c61fb8b2e80430fb4308886b07da184c2ad874b07d601c2002c0790002250c53f802115b20ff451894cf000a09a4844400580020ff41fb8009000a0574041846300f5) (q (ReplayFast.packedGroup 6 0x22b440586fb002e00e4a9581bb00290016001804d000201840208005000e0fdc0a080791456280c009801b01720394a4e85cf0112227c510401b8006013450e85331331005600180b901b6004606b80c4801b155c55c8a85135a29fc310802e8007000c0068005001e006c053805b0df60352007c005001e1bfc06a400f800a27dc00380c6801b00ac00b8021003e003c1eb80110002452c00a800d00b61bbc060802500b2009c20080a900f6547c0329241107e01240298e5922a202da015c3fd003d008600880ec803f0054007801f0022003402d86ef01821bf452b8a7928d6299405480210e0201743388759005600c42ef916114b2154405b80db0c2a06ec00083d7145e28c4056877880630df4064402b8eb2155430c921922c24f6441f83db0085008625e885b01ad005600783d7003e0044006805b0dde030437e801514ae29e460f8595097a035c01085cf007e42e2010c55500b602a437780c10dfa1c0402e86710eb24a9c8b081c106f6005c1ff89a2802b003402d86ef0182007c0078701002a0ff402e801706f600ac02c867101520082015c5cf01f21752010c2ab00a5003e00f8011001a016c37780c1001e1c041fc801500ba02fc5758aed0ce201a406f80a900d63abc43f86ac801f003402d86fd001e28e200fc00d0066007a008c0030125003e1fb80c6801b0084000800d001e00dc008802b0062030437980ae80570034007802b0096452c01b80cd0022002c01a87010cfa017405086a10d3e02641288dfb089a024425e912d115a21648b7806c806b03049a286f3006900de0158047002d00d652b8a3914ca00ec4d140318cfa00d2015c0030035008600a800c8023004400cc3ff002d0046200839301ba02f2006c00d01821bcc00880190042027c06340218096020c00083fd1462295c52c8a6514f2034c0184019801a03043798003006629d2008c00d01821bcc001800b004229d2006c0030cfa01cc0228b5316d6154c027800d00321a9401580eb0c42498c45688590bfa12f427f84f9002200da015c00900e6011405e4019800601145b5844d16a601ac757883f1cb201cc027800d24c601d405e400d8cfa003406b805501d61bac035844d08b6118c3ad8eaf107e39643b987750c2a02cc037802b05fe006457e404f800601145b58b5300e619f45c98341009e035c37582e700aa113422d84631d5e021441f8baf00ea2024389801700ba1d7c06f8ec10c2a014405981bb00de0f9401582ff15f9015606b867d0dd60d2435280fd09fe4494008c3fb0021013e001804506822d4c33e92bb17262dac30b8eaf107e03bc07b40458cfa012c00591a70bde0284003869f011e26c404c844d016a0094027804500a9013e005804b01ae1c1403780e6808b038c0278ed1008a392a02ac0e3009e38f2019c00300430ff403b40038dee018c593800300661bdc5948021167e193439680cf00a900ce00a803280c71bd402d8081006702ec01940038e5a000c20083ff0179000e37c8003015e00ca01ac03501c100ce3968017000e03a2001c00307fa005a001c07d0066000c0364033872603c2001c6f500b60fe41c986ed01821cb406c80330aaa0004038806300f6452ca769027024e01742268002806719f494280d700ce1bac17b808703a201bc0598033013621aa043c08701b601bc015407d87261bd402d807d0041028e0e880da811b016c02580090119024e02580a280af2a14000944a8043012c00480f2801f0fec02b800101ea003c1e4800b01fd003e00080fb1462096402680570726000407a80fb012626dc56a821f00962b8c01180ff1596023c9dc8565001e012405586dd0042036a07fca310dfa016a07dc3c900ad03d607d80f500ad03f606b84f881f702ec02b40e9800a083a02bc3f7002d013600a80e9009a034402d404d809a17a4020404da1820104453845d0266013453981410045013602680410bd2015c350404da11203040008fd3028201340008b831fa503de02e875f01be3b0207ac39300ed03ce03b80f18dee00e206ac0d50071017e28e805e819300045184087810e032406d40ef9cb22e4c5b587130fd62eba076c0051456001c03840eb94f21be45d740e98f0a0102073c6490165039605c8586817f017405f805a81c74ccc48e8b9681c3035c52491e101b5014606b8050808b126c02240df88ea0112028c61100a1036e309805081af134402840cb89a60142064c4d500a102ae0e78050810f159c028406f8ad2014201ac56100a1007600e80aa805317b401a401d803a00a201bcdfb006d019e06583e280ab174402a402dab2e035c0204017802e01dc37a805b0dee2a4401680670191005e0258ab9010e005c0708a2d0dfa1bfc02d8a910016009406f806f0dd2036a037c045004a173c9d985d700de2a72070c0e115221bec07140e180962ae4043801701ca0f741fc80e081cb012c55c8087002e009406f800114fe49c4456880b07f22a140c280e0810f03040728086802f26b400b84010059005e073805b0dfa005c51640e7809607bc4d640e181c20142072c6f30dde28b4071c09f00b503860ed8a85081a14cc1cf8a9c81bf185430c861d00a211cc54e40dd809607ba06dc00114fd03661c9805881af17b4483407b879201ea06ac0071429034e10f89a2812327aca21809081a31bf4063404b8096) (ReplayFast.packedGroup 3 0x141fe8005080200340018001000a002433e80070016007402085ed012e099c17b86eb00be032c0728597014a0cb440c83430f860fc2006c003000200140168006801300040038003001a0254003c00507fa001400080a701e600140008003009a565c1fe803d2afe022c04e4005800e0024002400d80520102003c0010006003c02680bd00fe008a002c3ff00090006000801901620006046800500b6000402b83f901a10006001804d011a0014029807100020f5c8a58007001a14cc03d4007800202341eb914b000a01c402d8007000602e402093d50266028c046800500b6004406140078006013402980251eb2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38098 : (runProg 6 (evenMask 217) (s38098,get4 s38098 0) p38098).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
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
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h32 h46 h54 h60 h64 h69 h79 h94 h96 h100 h116 h119 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u118 := (R u54 Z2772 54)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s38098 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3564,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z710 7),Z5101,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6807,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7723,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3786,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z915,Z5330,Z915,Z915⟩,⟨Z1802,(R Z6980 u116 116),Z1802,Z1802⟩,(R u121 Z2542 121)⟩,⟨⟨(R u65 Z415 65),Z4733,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1070 u69 69),(R Z5656 u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7165 u116 116),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u119 Z2852 119)⟩,⟨⟨(R u28 Z552 28),Z4890,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1268 121),Z5836,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,Z7453,Z2171,Z2171⟩,(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u32 Z777 32),(R (R Z5176 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R Z1603 u79 79) u96 96),Z6856,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2413,(R Z7792 u116 116),Z2413,Z2413⟩⟩,⟨⟨Z293,Z3861,Z293,Z293⟩,⟨Z964,Z5396,Z964,Z964⟩,⟨Z1827,Z7031,Z1827,Z1827⟩,(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨⟨Z453,Z4775,Z453,Z453⟩,⟨Z1108,(R (R (R Z5705 u60 60) u100 100) u124 124),Z1108,Z1108⟩,⟨(R u119 (R u71 Z2022 71) 119),Z7241,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,(R u119 Z2872 119)⟩,⟨⟨Z577,Z4934,Z577,Z577⟩,⟨(R u94 Z1331 94),Z5861,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2214,Z7483,Z2214,Z2214⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3708,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z845 65),(R Z5254 u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),Z6885,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2441,(R Z7830 u116 116),Z2441,Z2441⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4042 u60 60) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z982,(R (R Z5429 u60 60) u124 124),Z982,Z982⟩,⟨Z1893,Z7063,Z1893,Z1893⟩,Z2659⟩,⟨⟨Z482,Z4803,Z482,Z482⟩,⟨(R u71 Z1163 71),(R (R Z5759 u60 60) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2071,Z7295,Z2071,Z2071⟩,(R u57 Z2941 57)⟩,⟨⟨Z609,(R (R (R Z5000 u60 60) u100 100) u124 124),Z609,Z609⟩,⟨(R Z1390 u92 92),(R Z6729 u116 116),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2235,Z7558,Z2235,Z2235⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3741,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z891,Z5292,Z891,Z891⟩,⟨Z1756,Z6921,Z1756,Z1756⟩,Z2489⟩,⟨⟨(R u7 Z344 7),(R (R Z4582 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1020 u92 92) u116 116),(R (R Z5506 u60 60) u124 124),(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨Z1924,(R Z7116 u116 116),Z1924,Z1924⟩,Z2738⟩,⟨⟨Z518,(R (R Z4866 u60 60) u124 124),Z518,Z518⟩,⟨Z1212,(R (R Z5800 u60 60) u124 124),Z1212,Z1212⟩,⟨(R u121 Z2121 121),(R Z7375 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z3034 57)⟩,⟨⟨Z657,(R (R Z5045 u60 60) u124 124),Z657,Z657⟩,⟨(R (R Z1470 u30 30) u61 61),Z6764,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2257,Z7656,Z2257,Z2257⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z719 7),(R Z5128 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 Z1555 32),Z6818,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2336,Z7771,Z2336,Z2336⟩⟩,⟨⟨Z247,Z3799,Z247,Z247⟩,⟨Z940,(R Z5357 u100 100),Z940,Z940⟩,⟨(R Z1814 u100 100),Z6988,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 Z2550 121)⟩,⟨⟨(R u65 Z424 65),(R Z4739 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1075 u69 69),(R (R (R Z5670 u60 60) u100 100) u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1986 7),Z7177,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u119 Z2856 119)⟩,⟨⟨(R u28 Z556 28),(R (R Z4896 u60 60) u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1276 121),Z5840,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u122 122),Z7461,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3649,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z799,(R (R Z5190 u60 60) u124 124),Z799,Z799⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6861 u116 116),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2423,(R Z7801 u116 116),Z2423,Z2423⟩⟩,⟨⟨(R Z297 u69 69),Z3880,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z970,Z5404,Z970,Z970⟩,⟨Z1831,Z7046,Z1831,Z1831⟩,Z2613⟩,⟨⟨Z460,Z4781,Z460,Z460⟩,⟨(R u94 Z1116 94),(R (R Z5723 u60 60) u124 124),(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2042,Z7257,Z2042,Z2042⟩,(R u119 Z2876 119)⟩,⟨⟨Z585,Z4946,Z585,Z585⟩,⟨(R u28 Z1347 28),(R (R Z5868 u60 60) u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2220,Z7492,Z2220,Z2220⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3715,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),Z5262,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),Z6889,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2452 u79 79),(R Z7846 u116 116),(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4182 u60 60) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z986,Z5467,Z986,Z986⟩,⟨Z1899,Z7073,Z1899,Z1899⟩,Z2670⟩,⟨⟨Z488,(R (R Z4824 u60 60) u124 124),Z488,Z488⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5776,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R Z2078 u100 100),Z7300,(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z2955 121)⟩,⟨⟨Z631,Z5015,Z631,Z631⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6735,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2239,Z7584,Z2239,Z2239⟩,Z3446⟩⟩,⟨⟨⟨Z162,Z3756,Z162,Z162⟩,⟨Z899,Z5300,Z899,Z899⟩,⟨(R Z1760 u100 100),Z6928,(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2504 u110 110) u128 128)⟩,⟨⟨(R u71 Z364 71),(R (R Z4642 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1032,Z5545,Z1032,Z1032⟩,⟨Z1931,(R Z7126 u116 116),Z1931,Z1931⟩,Z2764⟩,⟨⟨Z529,Z4870,Z529,Z529⟩,⟨Z1224,(R (R Z5812 u60 60) u124 124),Z1224,Z1224⟩,⟨(R u121 Z2128 121),Z7392,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z3058 121)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5054 u60 60) u124 124),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u94 Z1476 94),Z6782,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2272,Z7674,Z2272,Z2272⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3595,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z725 7),Z5142,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u32 Z1562 32),Z6835,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R Z2345 u110 110) u125 125),Z7778,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z270,Z3830,Z270,Z270⟩,⟨Z945,(R (R Z5371 u60 60) u124 124),Z945,Z945⟩,⟨Z1819,Z7005,Z1819,Z1819⟩,(R u54 Z2566 54)⟩,⟨⟨(R u65 Z431 65),Z4748,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u54 Z1080 54),(R (R (R Z5685 u60 60) u100 100) u124 124),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u71 Z2007 71),Z7193,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u119 Z2860 119)⟩,⟨⟨(R u28 Z562 28),(R (R Z4903 u60 60) u124 124),(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1282,(R (R Z5848 u60 60) u124 124),Z1282,Z1282⟩,⟨Z2194,Z7469,Z2194,Z2194⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3661,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z808 u79 79) u96 96),(R (R Z5220 u60 60) u124 124),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1659,(R Z6867 u116 116),Z1659,Z1659⟩,⟨Z2428,Z7812,Z2428,Z2428⟩⟩,⟨⟨(R u7 Z306 7),Z3884,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z974,(R (R Z5410 u60 60) u124 124),Z974,Z974⟩,⟨Z1835,Z7053,Z1835,Z1835⟩,(R Z2636 u55 55)⟩,⟨⟨Z469,Z4789,Z469,Z469⟩,⟨(R u7 Z1132 7),Z5740,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2049,(R Z7263 u116 116),Z2049,Z2049⟩,(R u54 Z2891 54)⟩,⟨⟨Z594,Z4952,Z594,Z594⟩,⟨Z1379,Z6713,Z1379,Z1379⟩,⟨Z2224,Z7515,Z2224,Z2224⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3721,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,Z5271,Z864,Z864⟩,⟨Z1724,Z6894,Z1724,Z1724⟩,Z2463⟩,⟨⟨(R u7 Z335 7),(R (R Z4306 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u28 Z990 28),Z5488,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1905,Z7078,Z1905,Z1905⟩,Z2678⟩,⟨⟨Z492,(R Z4846 u100 100),Z492,Z492⟩,⟨Z1182,(R (R Z5784 u60 60) u124 124),Z1182,Z1182⟩,⟨Z2083,Z7332,Z2083,Z2083⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z5034 u60 60) u124 124),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z6744,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2243,(R Z7603 u116 116),Z2243,Z2243⟩,Z3452⟩⟩,⟨⟨⟨Z179,Z3760,Z179,Z179⟩,⟨Z905,Z5307,Z905,Z905⟩,⟨(R Z1764 u100 100),Z6939,(R Z1764 u100 100),(R Z1764 u100 100)⟩,(R u57 Z2509 57)⟩,⟨⟨(R u71 Z368 71),(R (R Z4685 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1050,(R (R Z5570 u60 60) u124 124),Z1050,Z1050⟩,⟨Z1951,(R Z7143 u116 116),Z1951,Z1951⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨Z543,(R (R Z4881 u60 60) u124 124),Z543,Z543⟩,⟨(R Z1232 u96 96),Z5817,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2151,Z7419,Z2151,Z2151⟩,Z3211⟩,⟨⟨(R u94 Z681 94),Z5067,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1485,Z6788,Z1485,Z1485⟩,⟨(R Z2291 u124 124),Z7702,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3615,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z770 32),(R (R Z5155 u60 60) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨Z1592,Z6851,Z1592,Z1592⟩,⟨Z2404,Z7787,Z2404,Z2404⟩⟩,⟨⟨Z288,Z3839,Z288,Z288⟩,⟨Z952,(R (R Z5380 u60 60) u124 124),Z952,Z952⟩,⟨Z1823,(R Z7014 u116 116),Z1823,Z1823⟩,(R u54 Z2579 54)⟩,⟨⟨Z446,(R (R Z4766 u60 60) u124 124),Z446,Z446⟩,⟨Z1103,(R Z5697 u100 100),Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z7206,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u119 Z2865 119)⟩,⟨⟨(R u28 Z566 28),(R (R Z4919 u60 60) u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 Z1302 28),(R (R Z5855 u60 60) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2207,Z7475,Z2207,Z2207⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3690,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z817 1),(R (R Z5233 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1689 65),Z6878,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2433,Z7824,Z2433,Z2433⟩⟩,⟨⟨(R u7 Z314 7),Z3974,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z978 28),(R (R Z5417 u60 60) u124 124),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1839,Z7059,Z1839,Z1839⟩,Z2655⟩,⟨⟨Z477,Z4794,Z477,Z477⟩,⟨(R u7 Z1143 7),Z5747,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2058,(R Z7285 u116 116),Z2058,Z2058⟩,(R u119 Z2914 119)⟩,⟨⟨(R Z598 u92 92),Z4969,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1386,Z6718,Z1386,Z1386⟩,⟨Z2230,(R Z7544 u116 116),Z2230,Z2230⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,(R (R Z5283 u60 60) u124 124),Z882,Z882⟩,⟨Z1743,Z6898,Z1743,Z1743⟩,(R (R Z2478 u46 46) u64 64)⟩,⟨⟨(R u7 Z340 7),(R (R Z4362 u60 60) u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1008,(R (R Z5497 u60 60) u124 124),Z1008,Z1008⟩,⟨(R Z1920 u69 69),Z7096,(R Z1920 u69 69),(R Z1920 u69 69)⟩,Z2689⟩,⟨⟨Z503,Z4860,Z503,Z503⟩,⟨(R u32 Z1197 32),Z5793,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2112 121),(R Z7351 u116 116),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z3029 57)⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5040 u60 60) u124 124),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1458,Z6759,Z1458,Z1458⟩,⟨Z2249,Z7636,Z2249,Z2249⟩,Z3469⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3776,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z911,(R (R Z5312 u60 60) u124 124),Z911,Z911⟩,⟨Z1788,(R Z6957 u116 116),Z1788,Z1788⟩,(R u57 Z2522 57)⟩,⟨⟨Z387,(R (R Z4721 u60 60) u124 124),Z387,Z387⟩,⟨Z1058,(R (R Z5579 u60 60) u124 124),Z1058,Z1058⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7156 u116 116),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R u62 (R u54 Z2787 54) 62)⟩,⟨⟨Z547,Z4885,Z547,Z547⟩,⟨(R u57 Z1239 57),(R (R Z5826 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7439,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R (R Z3235 u55 55) u61 61) u64 64)⟩,⟨⟨(R u94 Z692 94),(R (R Z5086 u60 60) u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6794,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2295,(R Z7710 u116 116),Z2295,Z2295⟩,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3566,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z713 7),(R (R Z5113 u60 60) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R u94 Z1547 94) u96 96),Z6809,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7727,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3787,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z916,Z5334,Z916,Z916⟩,⟨Z1803,Z6983,Z1803,Z1803⟩,(R u121 Z2544 121)⟩,⟨⟨(R u65 Z418 65),Z4734,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1072 u69 69),(R Z5659 u100 100),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨Z1977,Z7167,Z1977,Z1977⟩,(R u119 Z2853 119)⟩,⟨⟨Z553,Z4891,Z553,Z553⟩,⟨(R u121 Z1270 121),(R (R Z5837 u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,Z7457,Z2177,Z2177⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z780,(R (R Z5181 u60 60) u124 124),Z780,Z780⟩,⟨(R (R Z1604 u79 79) u96 96),Z6858,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2415,(R Z7794 u116 116),Z2415,Z2415⟩⟩,⟨⟨(R Z294 u69 69),Z3866,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z966,Z5397,Z966,Z966⟩,⟨Z1828,(R Z7032 u116 116),Z1828,Z1828⟩,(R (R Z2610 u116 116) u122 122)⟩,⟨⟨Z456,Z4776,Z456,Z456⟩,⟨(R u94 Z1110 94),(R (R (R Z5707 u60 60) u100 100) u124 124),(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R u119 (R u71 Z2023 71) 119),Z7243,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,(R u119 Z2873 119)⟩,⟨⟨Z579,(R (R Z4935 u60 60) u124 124),Z579,Z579⟩,⟨(R (R Z1338 u92 92) u122 122),(R (R Z5862 u60 60) u124 124),(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨Z2216,(R Z7484 u116 116),Z2216,Z2216⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3710,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u65 Z847 65),(R Z5255 u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),Z6886,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2449 u79 79),Z7837,(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u71 Z321 71),Z4058,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z983,(R (R (R Z5452 u60 60) u100 100) u124 124),Z983,Z983⟩,⟨Z1894,Z7064,Z1894,Z1894⟩,(R Z2663 u116 116)⟩,⟨⟨Z484,(R (R Z4811 u60 60) u124 124),Z484,Z484⟩,⟨(R u119 (R u71 Z1165 71) 119),(R (R Z5766 u60 60) u124 124),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨Z2072,Z7296,Z2072,Z2072⟩,(R u57 Z2945 57)⟩,⟨⟨Z615,Z5008,Z615,Z615⟩,⟨(R Z1391 u92 92),Z6731,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2236,Z7561,Z2236,Z2236⟩,Z3430⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3750,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z892,Z5295,Z892,Z892⟩,⟨Z1757,Z6923,Z1757,Z1757⟩,Z2498⟩,⟨⟨(R u71 Z361 71),Z4590,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R (R Z5508 u60 60) u124 124),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1925,Z7121,Z1925,Z1925⟩,(R u119 Z2757 119)⟩,⟨⟨Z519,Z4867,Z519,Z519⟩,⟨Z1215,(R (R Z5805 u60 60) u124 124),Z1215,Z1215⟩,⟨(R u121 Z2123 121),Z7379,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z3055 121)⟩,⟨⟨Z663,Z5046,Z663,Z663⟩,⟨(R (R Z1471 u30 30) u61 61),Z6768,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2260,(R Z7658 u116 116),Z2260,Z2260⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3591,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z720 7),(R Z5132 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u32 Z1556 32),Z6831,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2339,Z7772,Z2339,Z2339⟩⟩,⟨⟨Z267,Z3800,Z267,Z267⟩,⟨Z941,(R (R (R Z5361 u60 60) u100 100) u124 124),Z941,Z941⟩,⟨(R Z1815 u100 100),(R Z6990 u116 116),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u121 Z2551 121)⟩,⟨⟨(R u65 Z427 65),Z4745,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1076,(R Z5674 u100 100),Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z7179,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u119 Z2857 119)⟩,⟨⟨Z557,Z4898,Z557,Z557⟩,⟨(R u121 Z1277 121),(R (R Z5841 u60 60) u124 124),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2187 u110 110) u122 122),Z7463,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3322⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3651,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z802,(R (R Z5192 u60 60) u124 124),Z802,Z802⟩,⟨(R u32 Z1614 32),Z6864,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2425,Z7804,Z2425,Z2425⟩⟩,⟨⟨(R Z298 u69 69),Z3881,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z971,Z5405,Z971,Z971⟩,⟨Z1832,Z7048,Z1832,Z1832⟩,Z2623⟩,⟨⟨Z461,(R (R Z4782 u60 60) u124 124),Z461,Z461⟩,⟨(R u94 Z1119 94),(R (R Z5730 u60 60) u124 124),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨Z2044,Z7258,Z2044,Z2044⟩,(R u119 Z2877 119)⟩,⟨⟨Z587,Z4947,Z587,Z587⟩,⟨(R u28 Z1349 28),(R (R Z5869 u60 60) u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2221,(R Z7499 u116 116),Z2221,Z2221⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3716,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),Z5264,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1706,Z6890,Z1706,Z1706⟩,⟨(R Z2453 u79 79),(R Z7849 u116 116),(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4246 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u28 Z987 28),(R (R Z5471 u60 60) u124 124),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1900,Z7074,Z1900,Z1900⟩,Z2672⟩,⟨⟨Z489,Z4825,Z489,Z489⟩,⟨(R u71 Z1172 71),(R (R Z5777 u60 60) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2079 u100 100),Z7303,(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z2956 121)⟩,⟨⟨Z632,Z5016,Z632,Z632⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6737,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2240,(R Z7586 u116 116),Z2240,Z2240⟩,Z3447⟩⟩,⟨⟨⟨Z163,Z3757,Z163,Z163⟩,⟨Z902,(R (R Z5301 u60 60) u124 124),Z902,Z902⟩,⟨(R Z1761 u100 100),Z6933,(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R Z2505 u128 128)⟩,⟨⟨(R u71 Z365 71),Z4646,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1044,(R (R Z5549 u60 60) u124 124),Z1044,Z1044⟩,⟨(R u54 Z1934 54),Z7137,(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨Z535,(R (R Z4874 u60 60) u124 124),Z535,Z535⟩,⟨Z1227,(R (R Z5814 u60 60) u124 124),Z1227,Z1227⟩,⟨Z2131,(R Z7393 u116 116),Z2131,Z2131⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5056 u60 60) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1478 94),Z6784,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2275,Z7682,Z2275,Z2275⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3596,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z758,Z5145,Z758,Z758⟩,⟨Z1566,(R Z6837 u116 116),Z1566,Z1566⟩,⟨(R (R Z2346 u110 110) u125 125),Z7779,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z271,Z3833,Z271,Z271⟩,⟨Z947,Z5374,Z947,Z947⟩,⟨Z1820,Z7006,Z1820,Z1820⟩,(R u54 Z2567 54)⟩,⟨⟨Z436,(R (R Z4749 u60 60) u124 124),Z436,Z436⟩,⟨Z1082,(R (R (R Z5691 u60 60) u100 100) u124 124),Z1082,Z1082⟩,⟨(R u71 Z2010 71),Z7198,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u119 Z2862 119)⟩,⟨⟨(R u28 Z563 28),Z4904,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1288,(R (R Z5850 u60 60) u124 124),Z1288,Z1288⟩,⟨Z2198,Z7470,Z2198,Z2198⟩,Z3335⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3663,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z809 u79 79) u96 96),Z5221,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u1 Z1663 1),Z6874,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2429,(R Z7813 u116 116),Z2429,Z2429⟩⟩,⟨⟨(R u7 Z308 7),Z3885,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 Z975 28),Z5412,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1836,Z7054,Z1836,Z1836⟩,(R Z2638 u55 55)⟩,⟨⟨Z470,Z4791,Z470,Z470⟩,⟨(R u7 Z1135 7),(R (R Z5741 u60 60) u124 124),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2052,(R Z7270 u116 116),Z2052,Z2052⟩,(R u54 Z2894 54)⟩,⟨⟨(R Z595 u92 92),Z4960,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1381,Z6715,Z1381,Z1381⟩,⟨Z2225,Z7519,Z2225,Z2225⟩,Z3390⟩⟩,⟨⟨⟨Z87,Z3722,Z87,Z87⟩,⟨Z875,Z5273,Z875,Z875⟩,⟨Z1726,Z6895,Z1726,Z1726⟩,Z2472⟩,⟨⟨(R u7 Z336 7),Z4310,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z997,Z5490,Z997,Z997⟩,⟨Z1911,(R Z7080 u116 116),Z1911,Z1911⟩,Z2679⟩,⟨⟨Z493,(R (R (R Z4847 u60 60) u100 100) u124 124),Z493,Z493⟩,⟨(R u32 Z1184 32),(R (R Z5786 u60 60) u124 124),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u57 Z2086 57),Z7337,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2963 121)⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5036,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u28 Z1408 28),(R Z6746 u116 116),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2244,(R Z7610 u116 116),Z2244,Z2244⟩,Z3454⟩⟩,⟨⟨⟨Z181,Z3762,Z181,Z181⟩,⟨Z906,(R (R Z5308 u60 60) u124 124),Z906,Z906⟩,⟨Z1765,Z6942,Z1765,Z1765⟩,(R u57 Z2512 57)⟩,⟨⟨(R u71 Z369 71),(R (R Z4686 u60 60) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1053,Z5574,Z1053,Z1053⟩,⟨Z1954,Z7148,Z1954,Z1954⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R Z544 u79 79),Z4882,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1233 u96 96),Z5820,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z7421 u116 116),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R (R Z3232 u55 55) u61 61) u64 64)⟩,⟨⟨(R u94 Z684 94),Z5069,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1487,Z6789,Z1487,Z1487⟩,⟨(R (R Z2292 u100 100) u124 124),(R Z7703 u116 116),(R (R Z2292 u100 100) u124 124),(R (R Z2292 u100 100) u124 124)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z771,Z5160,Z771,Z771⟩,⟨Z1597,Z6852,Z1597,Z1597⟩,⟨Z2406,Z7788,Z2406,Z2406⟩⟩,⟨⟨Z289,Z3840,Z289,Z289⟩,⟨Z954,Z5381,Z954,Z954⟩,⟨Z1824,Z7018,Z1824,Z1824⟩,(R Z2584 u58 58)⟩,⟨⟨Z447,Z4769,Z447,Z447⟩,⟨(R u94 Z1104 94),(R (R (R Z5700 u60 60) u100 100) u124 124),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2018 71),Z7211,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u119 Z2866 119)⟩,⟨⟨Z573,Z4926,Z573,Z573⟩,⟨(R (R Z1313 u30 30) u58 58),Z5857,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2210,(R Z7477 u116 116),Z2210,Z2210⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3691,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z823 1),Z5234,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R Z6879 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2435,(R Z7825 u116 116),Z2435,Z2435⟩⟩,⟨⟨(R u7 Z315 7),Z3979,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z979 28),Z5423,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1842,Z7060,Z1842,Z1842⟩,(R u119 Z2656 119)⟩,⟨⟨Z479,(R (R Z4797 u60 60) u124 124),Z479,Z479⟩,⟨(R u7 Z1146 7),(R (R Z5748 u60 60) u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2059,Z7287,Z2059,Z2059⟩,(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨⟨Z599,(R (R Z4977 u60 60) u124 124),Z599,Z599⟩,⟨Z1387,Z6719,Z1387,Z1387⟩,⟨Z2232,Z7548,Z2232,Z2232⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3737,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z885,Z5286,Z885,Z885⟩,⟨Z1744,(R Z6899 u116 116),Z1744,Z1744⟩,(R (R Z2480 u46 46) u64 64)⟩,⟨⟨(R u7 Z341 7),(R (R Z4414 u60 60) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1017 u92 92),Z5498,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R Z1921 u69 69),Z7103,(R Z1921 u69 69),(R Z1921 u69 69)⟩,(R Z2690 u60 60)⟩,⟨⟨Z514,Z4861,Z514,Z514⟩,⟨(R u32 Z1200 32),(R (R Z5794 u60 60) u124 124),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2115 121),Z7362,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z3030 57)⟩,⟨⟨Z652,Z5042,Z652,Z652⟩,⟨Z1459,Z6760,Z1459,Z1459⟩,⟨Z2251,(R Z7641 u116 116),Z2251,Z2251⟩,Z3470⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3778,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z912,Z5320,Z912,Z912⟩,⟨Z1789,Z6960,Z1789,Z1789⟩,(R u121 Z2535 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4722 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1060,(R (R Z5582 u60 60) u124 124),Z1060,Z1060⟩,⟨(R Z1973 u118 118),Z7158,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨Z548,(R (R Z4887 u60 60) u124 124),Z548,Z548⟩,⟨(R u57 Z1242 57),(R (R Z5830 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7440,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u119 Z3254 119)⟩,⟨⟨(R u94 Z695 94),Z5088,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6795,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2310,Z7713,Z2310,Z2310⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3569,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z714 7),Z5114,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1553,Z6814,Z1553,Z1553⟩,⟨Z2332,(R Z7728 u116 116),Z2332,Z2332⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3789,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z917,(R (R Z5338 u60 60) u124 124),Z917,Z917⟩,⟨Z1805,Z6985,Z1805,Z1805⟩,(R u121 Z2547 121)⟩,⟨⟨(R u65 Z421 65),Z4735,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1073 u69 69),(R (R (R Z5661 u60 60) u100 100) u124 124),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1981 7),(R Z7168 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u119 Z2854 119)⟩,⟨⟨(R u28 Z554 28),(R (R Z4892 u60 60) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1271 121),Z5838,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7458,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3645,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z795,(R (R Z5185 u60 60) u124 124),Z795,Z795⟩,⟨(R Z1605 u79 79),Z6859,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2418,Z7798,Z2418,Z2418⟩⟩,⟨⟨(R Z295 u69 69),Z3868,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z968,(R (R Z5401 u60 60) u124 124),Z968,Z968⟩,⟨Z1829,Z7038,Z1829,Z1829⟩,(R (R Z2611 u118 118) u122 122)⟩,⟨⟨Z457,Z4777,Z457,Z457⟩,⟨(R u94 Z1113 94),Z5713,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨Z2030,Z7244,Z2030,Z2030⟩,(R u119 Z2874 119)⟩,⟨⟨Z581,Z4944,Z581,Z581⟩,⟨Z1341,(R (R Z5864 u60 60) u124 124),Z1341,Z1341⟩,⟨Z2217,(R Z7486 u116 116),Z2217,Z2217⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3712,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),(R (R (R Z5256 u60 60) u100 100) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),Z6887,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2450 u79 79),Z7843,(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u71 Z322 71),Z4082,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u28 Z984 28),Z5458,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1897,(R Z7066 u116 116),Z1897,Z1897⟩,Z2667⟩,⟨⟨Z486,Z4812,Z486,Z486⟩,⟨(R u71 Z1167 71),(R (R Z5772 u60 60) u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2076,Z7298,Z2076,Z2076⟩,(R u57 Z2947 57)⟩,⟨⟨Z620,(R (R Z5010 u60 60) u124 124),Z620,Z620⟩,⟨(R Z1392 u92 92),Z6732,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2237,(R Z7562 u116 116),Z2237,Z2237⟩,Z3443⟩⟩,⟨⟨⟨Z141,Z3753,Z141,Z141⟩,⟨Z894,(R (R Z5296 u60 60) u124 124),Z894,Z894⟩,⟨Z1758,Z6924,Z1758,Z1758⟩,(R (R Z2501 u110 110) u128 128)⟩,⟨⟨(R u71 Z362 71),(R (R Z4614 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R (R Z5530 u60 60) u100 100) u124 124),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u54 Z1927 54),Z7123,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R u119 Z2758 119)⟩,⟨⟨Z522,Z4868,Z522,Z522⟩,⟨Z1220,Z5806,Z1220,Z1220⟩,⟨(R u121 Z2125 121),Z7384,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z3056 121)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5049 u60 60) u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6775,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2267 u60 60),(R Z7665 u116 116),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3593,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z722 7),(R (R (R Z5136 u60 60) u100 100) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u32 Z1557 32),Z6832,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7774 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z268,Z3823,Z268,Z268⟩,⟨Z942,Z5366,Z942,Z942⟩,⟨(R Z1816 u100 100),Z7001,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2556⟩,⟨⟨(R u65 Z428 65),Z4746,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1077,(R Z5675 u100 100),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z7184,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u119 Z2858 119)⟩,⟨⟨(R u28 Z558 28),(R (R Z4899 u60 60) u124 124),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u121 Z1279 121),Z5842,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7464,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3323⟩⟩,⟨⟨⟨Z35,Z3653,Z35,Z35⟩,⟨(R (R Z805 u79 79) u96 96),(R (R Z5206 u60 60) u124 124),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6865,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨Z2426,Z7808,Z2426,Z2426⟩⟩,⟨⟨(R u7 Z304 7),Z3882,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u28 Z972 28),(R (R Z5406 u60 60) u124 124),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1833,Z7049,Z1833,Z1833⟩,(R Z2634 u55 55)⟩,⟨⟨Z462,Z4783,Z462,Z462⟩,⟨(R Z1125 u118 118),(R (R Z5736 u60 60) u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2047,Z7261,Z2047,Z2047⟩,Z2878⟩,⟨⟨Z590,(R (R Z4950 u60 60) u124 124),Z590,Z590⟩,⟨Z1358,(R (R Z5871 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2222,(R Z7510 u116 116),Z2222,Z2222⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3718,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),Z5265,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1712,Z6892,Z1712,Z1712⟩,Z2454⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4254,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R u28 Z988 28),(R (R Z5479 u60 60) u124 124),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1902,Z7075,Z1902,Z1902⟩,Z2673⟩,⟨⟨Z490,(R Z4838 u100 100),Z490,Z490⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5778,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R Z2081 u100 100),Z7316,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z2957 121)⟩,⟨⟨Z635,(R (R Z5019 u60 60) u124 124),Z635,Z635⟩,⟨(R u32 (R u28 Z1400 28) 32),Z6739,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2241,Z7597,Z2241,Z2241⟩,Z3449⟩⟩,⟨⟨⟨Z164,Z3758,Z164,Z164⟩,⟨Z903,Z5302,Z903,Z903⟩,⟨(R Z1762 u100 100),Z6937,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2506 u110 110) u128 128)⟩,⟨⟨(R u71 Z366 71),(R (R Z4666 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1046,(R (R Z5557 u60 60) u124 124),Z1046,Z1046⟩,⟨Z1937,Z7141,Z1937,Z1937⟩,(R u62 (R u54 Z2774 54) 62)⟩,⟨⟨(R Z540 u79 79),Z4875,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1229 u96 96),Z5815,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2136,Z7407,Z2136,Z2136⟩,(R u121 Z3060 121)⟩,⟨⟨Z679,(R Z5061 u100 100),Z679,Z679⟩,⟨(R u94 Z1481 94),Z6785,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2281,(R Z7683 u116 116),Z2281,Z2281⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3611,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z759,(R (R Z5146 u60 60) u124 124),Z759,Z759⟩,⟨Z1579,Z6848,Z1579,Z1579⟩,⟨Z2401,(R Z7780 u116 116),Z2401,Z2401⟩⟩,⟨⟨Z286,Z3835,Z286,Z286⟩,⟨Z948,Z5376,Z948,Z948⟩,⟨Z1821,(R Z7007 u116 116),Z1821,Z1821⟩,(R u54 Z2572 54)⟩,⟨⟨Z440,Z4750,Z440,Z440⟩,⟨Z1088,(R Z5695 u100 100),Z1088,Z1088⟩,⟨(R u71 Z2012 71),(R Z7200 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u119 Z2863 119)⟩,⟨⟨Z564,Z4914,Z564,Z564⟩,⟨(R u28 Z1290 28),Z5851,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2200,Z7471,Z2200,Z2200⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3670,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z811,Z5229,Z811,Z811⟩,⟨(R u1 Z1666 1),Z6875,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2430,(R Z7815 u116 116),Z2430,Z2430⟩⟩,⟨⟨(R u7 Z309 7),Z3886,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z976,(R (R Z5413 u60 60) u124 124),Z976,Z976⟩,⟨Z1837,Z7055,Z1837,Z1837⟩,(R u119 Z2651 119)⟩,⟨⟨Z473,Z4792,Z473,Z473⟩,⟨(R u7 Z1137 7),Z5742,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2053,Z7275,Z2053,Z2053⟩,Z2897⟩,⟨⟨(R Z596 u92 92),Z4962,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1384,Z6716,Z1384,Z1384⟩,⟨Z2226,(R Z7520 u116 116),Z2226,Z2226⟩,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3729,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z877,Z5274,Z877,Z877⟩,⟨Z1729,Z6896,Z1729,Z1729⟩,(R (R Z2475 u46 46) u64 64)⟩,⟨⟨(R u7 Z337 7),Z4311,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z999,(R (R Z5492 u60 60) u124 124),Z999,Z999⟩,⟨Z1914,Z7091,Z1914,Z1914⟩,Z2682⟩,⟨⟨Z499,Z4849,Z499,Z499⟩,⟨(R u32 Z1193 32),(R (R Z5788 u60 60) u124 124),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u57 Z2089 57),Z7339,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5037,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u32 (R u28 Z1411 28) 32),Z6749,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2246,Z7615,Z2246,Z2246⟩,Z3456⟩⟩,⟨⟨⟨Z184,Z3763,Z184,Z184⟩,⟨Z909,(R (R Z5310 u60 60) u124 124),Z909,Z909⟩,⟨Z1773,(R Z6944 u116 116),Z1773,Z1773⟩,(R u57 Z2518 57)⟩,⟨⟨(R u71 Z370 71),(R (R Z4702 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1054,(R (R Z5575 u60 60) u124 124),Z1054,Z1054⟩,⟨Z1957,Z7154,Z1957,Z1957⟩,(R u62 (R u54 Z2783 54) 62)⟩,⟨⟨(R Z545 u79 79),Z4883,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1234 u96 96),(R (R Z5821 u60 60) u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2159 u46 46) u58 58),Z7430,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R (R (R Z3233 u55 55) u61 61) u64 64)⟩,⟨⟨(R u94 Z686 94),Z5070,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R Z1499 u125 125),(R Z6791 u116 116),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2293 u100 100) u124 124),Z7705,(R (R Z2293 u100 100) u124 124),(R (R Z2293 u100 100) u124 124)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3620,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z772 32),(R (R Z5163 u60 60) u124 124),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R (R Z1600 u79 79) u96 96),Z6853,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2407,(R Z7789 u116 116),Z2407,Z2407⟩⟩,⟨⟨Z291,Z3841,Z291,Z291⟩,⟨Z958,(R (R Z5388 u60 60) u124 124),Z958,Z958⟩,⟨Z1825,Z7019,Z1825,Z1825⟩,Z2596⟩,⟨⟨Z450,Z4770,Z450,Z450⟩,⟨Z1105,(R Z5702 u100 100),Z1105,Z1105⟩,⟨(R u119 (R u71 Z2019 71) 119),Z7224,(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,(R u119 Z2868 119)⟩,⟨⟨Z574,Z4930,Z574,Z574⟩,⟨(R u94 Z1319 94),(R (R Z5858 u60 60) u124 124),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2212,Z7479,Z2212,Z2212⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3696,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z840 65),(R Z5247 u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R Z6881 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2438,Z7827,Z2438,Z2438⟩⟩,⟨⟨(R u7 Z316 7),Z3986,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z980,Z5424,Z980,Z980⟩,⟨Z1871,Z7061,Z1871,Z1871⟩,(R u119 Z2657 119)⟩,⟨⟨Z480,Z4798,Z480,Z480⟩,⟨(R u71 Z1158 71),(R (R Z5750 u60 60) u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2064,Z7293,Z2064,Z2064⟩,(R u57 Z2939 57)⟩,⟨⟨Z602,(R Z4995 u100 100),Z602,Z602⟩,⟨(R Z1388 u92 92),Z6720,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2233,Z7549,Z2233,Z2233⟩,Z3425⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3738,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z887,Z5289,Z887,Z887⟩,⟨Z1746,Z6913,Z1746,Z1746⟩,Z2485⟩,⟨⟨(R u7 Z342 7),(R Z4494 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1018 u92 92) u116 116),(R (R Z5501 u60 60) u124 124),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R Z1922 u69 69),(R Z7105 u116 116),(R Z1922 u69 69),(R Z1922 u69 69)⟩,Z2719⟩,⟨⟨Z515,Z4862,Z515,Z515⟩,⟨Z1205,Z5796,Z1205,Z1205⟩,⟨(R u121 Z2117 121),Z7366,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z3031 57)⟩,⟨⟨Z653,Z5043,Z653,Z653⟩,⟨Z1461,Z6761,Z1461,Z1461⟩,⟨Z2253,Z7652,Z2253,Z2253⟩,Z3471⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3780,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z913,Z5321,Z913,Z913⟩,⟨Z1790,Z6967,Z1790,Z1790⟩,(R u121 Z2538 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4723 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1062,(R (R Z5584 u60 60) u124 124),Z1062,Z1062⟩,⟨(R (R Z1974 u110 110) u118 118),Z7159,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R u28 Z549 28),Z4888,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u57 Z1248 57),(R (R Z5833 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2164,Z7441,Z2164,Z2164⟩,(R u119 Z3255 119)⟩,⟨⟨(R Z700 u110 110),(R Z5090 u100 100),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6803,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7714,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3570,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z716 7),(R Z5127 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1554 32),(R Z6816 u116 116),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2334,Z7769,Z2334,Z2334⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3791,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z938,Z5339,Z938,Z938⟩,⟨(R Z1813 u100 100),Z6987,(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u121 Z2548 121)⟩,⟨⟨(R u65 Z422 65),Z4737,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1074 u69 69),(R Z5666 u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1984 7),Z7173,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u119 Z2855 119)⟩,⟨⟨Z555,Z4893,Z555,Z555⟩,⟨(R u121 Z1274 121),Z5839,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7459 u116 116),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3647,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z797,(R (R Z5188 u60 60) u124 124),Z797,Z797⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6860,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2420,Z7799,Z2420,Z2420⟩⟩,⟨⟨(R Z296 u69 69),Z3875,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z969,Z5403,Z969,Z969⟩,⟨Z1830,Z7044,Z1830,Z1830⟩,(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,⟨⟨Z459,Z4778,Z459,Z459⟩,⟨Z1114,(R (R Z5715 u60 60) u124 124),Z1114,Z1114⟩,⟨Z2041,(R Z7246 u116 116),Z2041,Z2041⟩,(R u119 Z2875 119)⟩,⟨⟨Z583,Z4945,Z583,Z583⟩,⟨(R u28 Z1346 28),(R (R Z5866 u60 60) u124 124),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2219,Z7490,Z2219,Z2219⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3713,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z851 65),Z5258,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),Z6888,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2451 u79 79),(R Z7844 u116 116),(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4114 u60 60) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 Z985 28),(R (R Z5462 u60 60) u124 124),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨Z1898,Z7069,Z1898,Z1898⟩,Z2669⟩,⟨⟨Z487,Z4816,Z487,Z487⟩,⟨(R u71 Z1169 71),Z5774,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2077 u100 100),Z7299,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨Z625,Z5013,Z625,Z625⟩,⟨Z1393,Z6733,Z1393,Z1393⟩,⟨Z2238,Z7581,Z2238,Z2238⟩,Z3445⟩⟩,⟨⟨⟨Z156,Z3754,Z156,Z156⟩,⟨Z897,Z5299,Z897,Z897⟩,⟨(R Z1759 u100 100),Z6925,(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2503 u110 110) u128 128)⟩,⟨⟨(R u71 Z363 71),Z4618,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1023,(R (R Z5540 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1928,Z7124,Z1928,Z1928⟩,(R u119 Z2761 119)⟩,⟨⟨Z523,Z4869,Z523,Z523⟩,⟨Z1221,(R (R Z5809 u60 60) u124 124),Z1221,Z1221⟩,⟨(R u121 Z2126 121),Z7388,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3057 121)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5052 u60 60) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u94 Z1475 94),Z6780,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2269,Z7669,Z2269,Z2269⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z723 7),Z5138,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u32 Z1560 32),Z6834,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R (R Z2344 u110 110) u125 125),Z7777,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z269,Z3829,Z269,Z269⟩,⟨Z943,Z5367,Z943,Z943⟩,⟨Z1817,Z7002,Z1817,Z1817⟩,Z2560⟩,⟨⟨(R u65 Z430 65),Z4747,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1079,(R (R (R Z5678 u60 60) u100 100) u124 124),Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z7185,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u119 Z2859 119)⟩,⟨⟨(R u28 Z560 28),(R (R Z4901 u60 60) u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u121 Z1280 121),(R (R Z5845 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,(R Z7466 u116 116),Z2189,Z2189⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3656,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z807 u79 79) u96 96),Z5208,(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z6866,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2427,(R Z7810 u116 116),Z2427,Z2427⟩⟩,⟨⟨(R u7 Z305 7),Z3883,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z973,Z5407,Z973,Z973⟩,⟨Z1834,(R Z7051 u116 116),Z1834,Z1834⟩,(R Z2635 u55 55)⟩,⟨⟨Z467,Z4785,Z467,Z467⟩,⟨Z1129,Z5739,Z1129,Z1129⟩,⟨Z2048,Z7262,Z2048,Z2048⟩,(R u54 Z2890 54)⟩,⟨⟨(R Z593 u92 92),Z4951,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1378,(R (R Z5872 u60 60) u124 124),Z1378,Z1378⟩,⟨Z2223,Z7513,Z2223,Z2223⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,(R (R Z5266 u60 60) u124 124),Z859,Z859⟩,⟨Z1723,Z6893,Z1723,Z1723⟩,Z2459⟩,⟨⟨Z334,Z4274,Z334,Z334⟩,⟨Z989,(R (R Z5486 u60 60) u124 124),Z989,Z989⟩,⟨Z1903,Z7077,Z1903,Z1903⟩,Z2676⟩,⟨⟨Z491,(R Z4840 u100 100),Z491,Z491⟩,⟨(R u119 (R u71 Z1175 71) 119),(R (R Z5781 u60 60) u124 124),(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R Z2082 u100 100),Z7328,(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z2961 121)⟩,⟨⟨Z644,(R (R Z5027 u60 60) u124 124),Z644,Z644⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6743,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2242,Z7598,Z2242,Z2242⟩,Z3451⟩⟩,⟨⟨⟨Z166,Z3759,Z166,Z166⟩,⟨Z904,(R (R Z5305 u60 60) u124 124),Z904,Z904⟩,⟨Z1763,Z6938,Z1763,Z1763⟩,Z2507⟩,⟨⟨(R u71 Z367 71),Z4670,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1049,(R (R Z5564 u60 60) u124 124),Z1049,Z1049⟩,⟨(R u54 Z1943 54),Z7142,(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨(R Z541 u79 79),Z4876,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1230 u96 96),(R (R Z5816 u60 60) u124 124),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2145,Z7412,Z2145,Z2145⟩,(R Z3069 u124 124)⟩,⟨⟨Z680,Z5062,Z680,Z680⟩,⟨Z1484,Z6786,Z1484,Z1484⟩,⟨(R (R Z2289 u100 100) u124 124),Z7701,(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3613,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u32 Z761 32),Z5151,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨Z1590,Z6849,Z1590,Z1590⟩,⟨Z2402,Z7783,Z2402,Z2402⟩⟩,⟨⟨Z287,Z3837,Z287,Z287⟩,⟨Z950,Z5377,Z950,Z950⟩,⟨Z1822,Z7012,Z1822,Z1822⟩,Z2576⟩,⟨⟨Z441,Z4761,Z441,Z441⟩,⟨(R u54 Z1089 54),(R (R (R Z5696 u60 60) u100 100) u124 124),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u119 (R u71 Z2013 71) 119),Z7202,(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,(R u119 Z2864 119)⟩,⟨⟨(R u28 Z565 28),Z4918,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u28 Z1291 28),(R (R Z5852 u60 60) u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2206,(R Z7472 u116 116),Z2206,Z2206⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3689,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z814 1),Z5232,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),(R Z6876 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2432,Z7823,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z312 7),(R Z3927 u100 100),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z977,(R (R Z5415 u60 60) u124 124),Z977,Z977⟩,⟨Z1838,Z7057,Z1838,Z1838⟩,(R u119 Z2652 119)⟩,⟨⟨Z476,Z4793,Z476,Z476⟩,⟨(R u7 Z1141 7),(R (R Z5745 u60 60) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2055,Z7279,Z2055,Z2055⟩,(R (R Z2903 u55 55) u64 64)⟩,⟨⟨(R Z597 u92 92),(R (R Z4964 u60 60) u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1385,Z6717,Z1385,Z1385⟩,⟨Z2228,Z7531,Z2228,Z2228⟩,Z3415⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z879,(R (R Z5275 u60 60) u124 124),Z879,Z879⟩,⟨Z1735,Z6897,Z1735,Z1735⟩,(R (R Z2477 u46 46) u64 64)⟩,⟨⟨(R u7 Z339 7),(R Z4322 u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1002,Z5495,Z1002,Z1002⟩,⟨(R Z1919 u69 69),Z7092,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2685⟩,⟨⟨Z500,(R (R Z4857 u60 60) u124 124),Z500,Z500⟩,⟨(R u32 Z1196 32),Z5790,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u57 Z2095 57),Z7349,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3018⟩,⟨⟨(R Z650 u69 69),Z5038,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1447,Z6755,Z1447,Z1447⟩,⟨Z2247,Z7627,Z2247,Z2247⟩,Z3458⟩⟩,⟨⟨⟨Z188,Z3764,Z188,Z188⟩,⟨Z910,Z5311,Z910,Z910⟩,⟨Z1787,Z6950,Z1787,Z1787⟩,(R u57 Z2521 57)⟩,⟨⟨Z386,(R (R Z4714 u60 60) u124 124),Z386,Z386⟩,⟨Z1056,Z5576,Z1056,Z1056⟩,⟨Z1963,Z7155,Z1963,Z1963⟩,(R u62 (R u54 Z2786 54) 62)⟩,⟨⟨Z546,Z4884,Z546,Z546⟩,⟨Z1235,Z5825,Z1235,Z1235⟩,⟨(R Z2160 u58 58),Z7437,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z689,(R (R Z5071 u60 60) u124 124),Z689,Z689⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6793,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R Z2294 u100 100) u124 124),Z7707,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3633,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u32 Z774 32),(R (R Z5170 u60 60) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z6854 u116 116),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2408,Z7791,Z2408,Z2408⟩⟩,⟨⟨Z292,Z3854,Z292,Z292⟩,⟨Z961,(R (R Z5395 u60 60) u124 124),Z961,Z961⟩,⟨Z1826,(R Z7029 u116 116),Z1826,Z1826⟩,(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨⟨Z452,Z4774,Z452,Z452⟩,⟨(R u94 Z1107 94),(R (R (R Z5703 u60 60) u100 100) u124 124),(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u71 Z2021 71),Z7234,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u119 Z2869 119)⟩,⟨⟨Z576,Z4931,Z576,Z576⟩,⟨(R u94 Z1320 94),(R (R Z5860 u60 60) u124 124),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2213,(R Z7481 u116 116),Z2213,Z2213⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3707,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z843 65),(R Z5252 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),Z6884,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2439,(R Z7828 u116 116),Z2439,Z2439⟩⟩,⟨⟨(R u7 Z317 7),Z4010,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 Z981 28),Z5425,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1879,Z7062,Z1879,Z1879⟩,(R u119 Z2658 119)⟩,⟨⟨Z481,Z4799,Z481,Z481⟩,⟨(R u71 Z1161 71),(R (R Z5752 u60 60) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2070,Z7294,Z2070,Z2070⟩,(R u57 Z2940 57)⟩,⟨⟨Z605,(R Z4996 u100 100),Z605,Z605⟩,⟨(R Z1389 u92 92),Z6724,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2234,Z7553,Z2234,Z2234⟩,Z3427⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3739,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z888,(R (R Z5290 u60 60) u124 124),Z888,Z888⟩,⟨Z1755,Z6919,Z1755,Z1755⟩,Z2487⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4506 u60 60) u100 100) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1019 u116 116),(R (R Z5504 u60 60) u124 124),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R Z1923 u69 69),Z7114,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u54 Z2729 54)⟩,⟨⟨Z517,Z4863,Z517,Z517⟩,⟨Z1209,Z5799,Z1209,Z1209⟩,⟨(R u121 Z2119 121),Z7367,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z3032 57)⟩,⟨⟨Z654,Z5044,Z654,Z654⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6762 u116 116),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2255,Z7655,Z2255,Z2255⟩,Z3488⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3784,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z914,(R (R Z5325 u60 60) u124 124),Z914,Z914⟩,⟨Z1791,(R Z6969 u116 116),Z1791,Z1791⟩,(R u121 Z2541 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4730 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1067,(R (R Z5586 u60 60) u124 124),Z1067,Z1067⟩,⟨(R (R Z1975 u110 110) u118 118),Z7163,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨Z551,Z4889,Z551,Z551⟩,⟨(R u121 Z1265 121),(R (R Z5835 u60 60) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2166,(R Z7442 u116 116),Z2166,Z2166⟩,(R u119 Z3257 119)⟩,⟨⟨(R u7 Z707 7),(R (R Z5100 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z6804 u116 116),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7719,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3551⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38098 ok38098)
