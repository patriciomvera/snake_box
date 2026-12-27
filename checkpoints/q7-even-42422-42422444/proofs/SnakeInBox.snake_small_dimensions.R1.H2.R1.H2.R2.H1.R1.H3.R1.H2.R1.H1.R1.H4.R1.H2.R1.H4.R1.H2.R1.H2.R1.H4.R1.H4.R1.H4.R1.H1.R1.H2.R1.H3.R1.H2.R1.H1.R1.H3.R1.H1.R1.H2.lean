import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s31620 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819738704125280280) (lf 90117) (lf 90117)) (node (lf 4228112407) (lf 8633995055385167888428) (lf 4228112407) (lf 4228112407)) (node (lf 58829979623499) (lf 116556286443604) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584194605) (lf 7305577262904345001996) (lf 7584194605) (lf 7584194605))) (node (node (lf 614411) (lf 9328967780) (lf 614411) (lf 614411)) (node (lf 1351817) (lf 100062403706934) (lf 1351817) (lf 1351817)) (node (lf 15101206673) (lf 128651317035110) (lf 15101206673) (lf 15101206673)) (node (lf 1693419988264583256) (lf 8191210135125922136086) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013707411) (lf 8265096191712208519192) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 123151745499194) (lf 12282388643) (lf 12282388643)) (node (lf 66526426865689) (lf 1130517865612050452) (lf 66526426865689) (lf 66526426865689)) (lf 3211543)) (node (node (lf 2214797333) (lf 10470015004) (lf 2214797333) (lf 2214797333)) (node (lf 1432213954964701214) (lf 15704342630) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 53332689952801) (lf 1130507971886301232) (lf 53332689952801) (lf 53332689952801)) (lf 3375445))) (node (node (node (lf 1204359) (lf 11543863340) (lf 1204359) (lf 1204359)) (node (lf 88521156264080) (lf 8634085127377715462188) (lf 88521156264080) (lf 88521156264080)) (node (lf 1679437) (lf 117655798054998) (lf 1679437) (lf 1679437)) (node (lf 1648386740367212622) (lf 7969741114352389636108) (lf 1648386740367212622) (lf 1648386740367212622))) (node (node (lf 6346382602072256233604) (lf 6715389545532692463640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1053937981793255562) (lf 8633995060882726027318) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102762974726248130400632852) (lf 138002266234954) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056429) (lf 8191210137324945391642) (lf 2056429) (lf 2056429))) (node (node (lf 86321931657363) (lf 1008889886260592664) (lf 86321931657363) (lf 86321931657363)) (node (lf 1098981675319574676) (lf 128651317035066) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 52232909905947) (lf 1130494776270176282) (lf 52232909905947) (lf 52232909905947)) (lf 3195173)) (node (node (lf 720660063086346376) (lf 954848890963263516) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 13624713411) (lf 954875279242330188) (lf 13624713411) (lf 13624713411)) (node (lf 8302034753247350751392) (lf 1130517868833275972) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3277151))) (node (node (node (lf 2483134469) (lf 128652189450298) (lf 2483134469) (lf 2483134469)) (node (lf 15235063971) (lf 94566456623148) (lf 15235063971) (lf 15235063971)) (node (lf 8707854109071898132620) (lf 8053882970) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 679987) (lf 7969714097152671875092) (lf 679987) (lf 679987))) (node (node (lf 1433735) (lf 810731503863889944) (lf 1433735) (lf 1433735)) (node (lf 103915728511117) (lf 100064014581814) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232775720983) (lf 1130522262853320712) (lf 52232775720983) (lf 52232775720983)) (node (lf 14093884496544902398014) (lf 7231979450987862016036) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6641530511650192507012) (lf 774704905331245084) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1107986125593821334) (lf 14227898452) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241820749) (lf 855771897982861344) (lf 6241820749) (lf 6241820749)) (lf 3309873)) (node (node (lf 10470252682) (lf 85770363502620) (lf 10470252682) (lf 10470252682)) (node (lf 14295801989) (lf 112157703045196) (lf 14295801989) (lf 14295801989)) (node (lf 13134604257418382426148) (lf 5534689829625983565832) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3244399))) (node (node (node (lf 1630343) (lf 1138800) (lf 1630343) (lf 1630343)) (node (lf 12148056197) (lf 12080627764) (lf 12148056197) (lf 12148056197)) (node (lf 14966989007) (lf 1053965465624068192) (lf 14966989007) (lf 14966989007)) (node (lf 958517) (lf 8191327227616722354196) (lf 958517) (lf 958517))) (node (node (lf 10805715085) (lf 116558433779736) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 15033172026) (lf 1450033) (lf 1450033)) (node (lf 135804116066455) (lf 882782501033508876) (lf 135804116066455) (lf 135804116066455)) (node (lf 3260681) (lf 7969849220534656024624) (lf 3260681) (lf 3260681))) (node (node (lf 819738705199775878) (lf 85767947239452) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94905178124557991190806554) (lf 835674) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364451415) (lf 1130500274633703462) (lf 69825364451415) (lf 69825364451415)) (lf 3162439)) (node (node (lf 88521223348365) (lf 94565516656684) (lf 88521223348365) (lf 88521223348365)) (node (lf 1712327) (lf 963886876946251860) (lf 1712327) (lf 1712327)) (node (lf 7181459499) (lf 8191210127429340741640) (lf 7181459499) (lf 7181459499)) (lf 3449251)))) (node (node (node (node (lf 155659) (lf 83572212580376) (lf 155659) (lf 155659)) (node (lf 18144022470681) (lf 954857685714108460) (lf 18144022470681) (lf 18144022470681)) (node (lf 99740291179273090748661770) (lf 116556689178708) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906726093) (lf 8191020978444014092300) (lf 15906726093) (lf 15906726093))) (node (node (lf 1663115) (lf 9329049702) (lf 1663115) (lf 1663115)) (node (lf 32438613270563) (lf 116560447045686) (lf 32438613270563) (lf 32438613270563)) (node (lf 6107603027) (lf 128650914431082) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 7969903249436533407766) (lf 1007707) (lf 1007707))) (node (node (lf 14161207443) (lf 963853889181499416) (lf 14161207443) (lf 14161207443)) (node (lf 4094074931) (lf 8456454202) (lf 4094074931) (lf 4094074931)) (node (lf 14564384981) (lf 1130493676490096662) (lf 14564384981) (lf 14564384981)) (lf 3326231)) (node (node (lf 2214797321) (lf 918820092602056732) (lf 2214797321) (lf 2214797321)) (node (lf 1564854) (lf 15704391786) (lf 1564854) (lf 1564854)) (node (lf 12986944727638820388896) (lf 1130517867491098672) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3539285))) (node (node (node (lf 1335435) (lf 12080734260) (lf 1335435) (lf 1335435)) (node (lf 123156108083344) (lf 94564845912108) (lf 123156108083344) (lf 123156108083344)) (node (lf 42336231399437) (lf 1053959968065929302) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194609) (lf 7674638245168773726220) (lf 7584194609) (lf 7584194609))) (node (node (lf 7527046286980775231620) (lf 7895981166252251250712) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941055131661) (lf 7896161326730020814902) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311307530389) (lf 1130485978969063432) (lf 119311307530389) (lf 119311307530389)) (node (lf 2105581) (lf 8191327230915257237530) (lf 2105581) (lf 2105581))) (node (node (lf 117108525670547) (lf 83570400722968) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 116561923440716) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1130511268944838682) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3227943)) (node (node (lf 972865490711134344) (lf 963856090218020892) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 14161600707) (lf 963882478899740748) (lf 14161600707) (lf 14161600707)) (node (lf 9445746396616225063072) (lf 1130517868967493702) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3440993))) (node (node (node (lf 9463472261) (lf 14228185172) (lf 9463472261) (lf 9463472261)) (node (lf 12013887651) (lf 954862082686664756) (lf 12013887651) (lf 12013887651)) (node (lf 5436465227) (lf 8053899354) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 7010555462912068419604) (lf 2023651) (lf 2023651))) (node (node (lf 1187857) (lf 7896026202248525037592) (lf 1187857) (lf 1187857)) (node (lf 8707709976289488486564) (lf 100063075139638) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 103367511432038939215151126) (lf 1130485979237498892) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195139) (lf 8191327236412815376420) (lf 3195139) (lf 3195139))) (node (node (lf 7822230220957683957892) (lf 810733700873879580) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120623157) (lf 14228062292) (lf 8120623157) (lf 8120623157)) (node (lf 15101305037) (lf 1130514567882424352) (lf 15101305037) (lf 15101305037)) (lf 3211577)) (node (node (lf 18143888236565) (lf 85770363519004) (lf 18143888236565) (lf 18143888236565)) (node (lf 56630687883331) (lf 112157703061580) (lf 56630687883331) (lf 56630687883331)) (node (lf 6913024071) (lf 5903633718300100444168) (lf 6913024071) (lf 6913024071)) (lf 3408241))) (node (node (node (lf 145136608681988) (lf 1138814) (lf 145136608681988) (lf 145136608681988)) (node (lf 161635054706722) (lf 954862085102796852) (lf 161635054706722) (lf 161635054706722)) (node (lf 999913480378728646) (lf 123153759010912) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8523817079) (lf 8191048005539336503318) (lf 8523817079) (lf 8523817079))) (node (node (lf 11879456905) (lf 10201366552) (lf 11879456905) (lf 11879456905)) (node (lf 1369155862660481040) (lf 917562) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9076770979996205891734) (lf 1103500665357533196) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3195149) (lf 7305793463174249873470) (lf 3195149) (lf 3195149))) (node (node (lf 963870385950048390) (lf 85769960505372) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4094124061) (lf 1032282) (lf 4094124061) (lf 4094124061)) (node (lf 105785658228184424664121374) (lf 1130514568285077542) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293511)) (node (node (lf 8117288054694580748428) (lf 116559775957036) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1712325) (lf 116555749474388) (lf 1712325) (lf 1712325)) (node (lf 1126029664987136202) (lf 7674755336560062316552) (lf 1126029664987136202) (lf 1126029664987136202)) (lf 3219847)))) (node (node (node (node (lf 548883) (lf 83572212760600) (lf 548883) (lf 548883)) (node (lf 10625473221738958618640) (lf 954857687458938924) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 129206509478091) (lf 117655797973078) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584178279) (lf 7969669056758351577100) (lf 7584178279) (lf 7584178279))) (node (node (lf 81000833945388945089052676) (lf 6346382606463792283672) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10994736881380184383498) (lf 12214632502) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14295916691) (lf 137998105485324) (lf 14295916691) (lf 14295916691)) (node (lf 1007709) (lf 7010501423015074758682) (lf 1007709) (lf 1007709))) (node (node (lf 1220629) (lf 963853891194765336) (lf 1220629) (lf 1220629)) (node (lf 4094074901) (lf 7517012026) (lf 4094074901) (lf 4094074901)) (node (lf 14564384921) (lf 1130507970141470742) (lf 14564384921) (lf 14564384921)) (lf 3440925)) (node (node (lf 88520954929301) (lf 918820094346887196) (lf 88520954929301) (lf 88520954929301)) (node (lf 4765294659) (lf 1032312) (lf 4765294659) (lf 4765294659)) (node (lf 141302345490641) (lf 1130512370872401982) (lf 141302345490641) (lf 141302345490641)) (lf 3277145))) (node (node (node (lf 1597603) (lf 12214255627) (lf 1597603) (lf 1597603)) (node (lf 2886000675) (lf 1053936877919060012) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939109294114897932) (lf 117656200872022) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007735) (lf 8191210129628363997196) (lf 1007735) (lf 1007735))) (node (node (lf 647199) (lf 774702706307989528) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 954863183406465078) (lf 97318390292645) (lf 97318390292645)) (node (lf 9003002018649834406084) (lf 1130494775062216712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007229) (lf 7674701306558673305632) (lf 2007229) (lf 2007229))) (node (node (lf 117108525703317) (lf 83570937610264) (lf 117108525703317) (lf 117108525703317)) (node (lf 34638307581975) (lf 13691027532) (lf 34638307581975) (lf 34638307581975)) (node (lf 1810525) (lf 972862189759823898) (lf 1810525) (lf 1810525)) (lf 3162411)) (node (node (lf 32437539397651) (lf 85770363420700) (lf 32437539397651) (lf 32437539397651)) (node (lf 8338874188302428700867) (lf 112157702963276) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7181492323) (lf 1130522267282505802) (lf 7181492323) (lf 7181492323)) (lf 3375461))) (node (node (node (lf 13221601413) (lf 1138778) (lf 13221601413) (lf 13221601413)) (node (lf 55528357404707) (lf 117659824472116) (lf 55528357404707) (lf 55528357404707)) (node (lf 5302214727) (lf 128651317035098) (lf 5302214727) (lf 5302214727)) (node (lf 2056371) (lf 7674701299961603538964) (lf 2056371) (lf 2056371))) (node (node (lf 5435957261) (lf 819738703118647320) (lf 5435957261) (lf 5435957261)) (node (lf 8707709976289488437388) (lf 100064014680118) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119311441649815) (lf 1130491476795719692) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293443) (lf 7674701309857208188966) (lf 3293443) (lf 3293443))) (node (node (lf 10256777031044749778962) (lf 100066027552796) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 34638710399003) (lf 14362116182) (lf 34638710399003) (lf 34638710399003)) (node (lf 14832738461) (lf 1130494776941264932) (lf 14832738461) (lf 14832738461)) (lf 3506491)) (node (node (lf 18143888187405) (lf 85769960947740) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027736550504854511682) (lf 112158240014412) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6912794663) (lf 7010456377123196321800) (lf 6912794663) (lf 6912794663)) (lf 3359091))) (node (node (node (lf 1122437) (lf 117654589980683) (lf 1122437) (lf 1122437)) (node (lf 12282355879) (lf 963869284760207412) (lf 12282355879) (lf 12282355879)) (node (lf 12396716465226540220432) (lf 128650377511012) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8523800679) (lf 7969732112650693017622) (lf 8523800679) (lf 8523800679))) (node (node (lf 14027202705) (lf 10201530392) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 1053954470104891450) (lf 11879686289) (lf 11879686289)) (node (lf 53332287348821) (lf 1130491477332590612) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 7969885257028256448574) (lf 3211535) (lf 3211535))) (node (node (lf 1677910037) (lf 117658213859356) (lf 1677910037) (lf 1677910037)) (node (lf 12685058221) (lf 15033303136) (lf 12685058221) (lf 12685058221)) (node (lf 123160269340878) (lf 1130500274902138922) (lf 123160269340878) (lf 123160269340878)) (lf 3260747)) (node (node (lf 8117414157133615890572) (lf 11543560236) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613961) (lf 1008922872280514644) (lf 1613961) (lf 1613961)) (node (lf 1126029114627145898) (lf 5682263784414951669772) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3441021)))) (node (node (node (node (lf 1138821) (lf 85771235934236) (lf 1138821) (lf 1138821)) (node (lf 88521223381137) (lf 94564711612460) (lf 88521223381137) (lf 88521223381137)) (node (lf 927853687049044106) (lf 1008923971792142422) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7181492303) (lf 7010483400919983849484) (lf 7181492303) (lf 7181492303))) (node (node (lf 95118293049477) (lf 7822122132363240767512) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361715875) (lf 12214796342) (lf 129204361715875) (lf 129204361715875)) (node (lf 1744981) (lf 138000118751274) (lf 1744981) (lf 1744981)) (node (lf 892989) (lf 7969759136447480545306) (lf 892989) (lf 892989))) (node (node (lf 46732801155093) (lf 1053925882802683928) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996995733) (lf 7517028410) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272217) (lf 1130522263792844822) (lf 15101272217) (lf 15101272217)) (lf 3211553)) (node (node (lf 119307817394327) (lf 954848889621086236) (lf 119307817394327) (lf 119307817394327)) (node (lf 6644359235) (lf 954875277900152908) (lf 6644359235) (lf 6644359235)) (node (lf 123709622460577) (lf 999903578733396030) (lf 123709622460577) (lf 123709622460577)) (lf 3490139))) (node (node (node (lf 1409359877) (lf 9060433978) (lf 1409359877) (lf 1409359877)) (node (lf 6644129827) (lf 1053936878321745964) (lf 6644129827) (lf 6644129827)) (node (lf 114912724033677) (lf 123153356161114) (lf 114912724033677) (lf 114912724033677)) (node (lf 1007715) (lf 7969669061156398088212) (lf 1007715) (lf 1007715))) (node (node (lf 1433745) (lf 98966247473176) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 963870383869182006) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834291348) (lf 1130512367248523272) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 9445858999802391134396) (lf 7969903254934091546656) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 99516339626117) (lf 83571340410904) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322663) (lf 13691240524) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241869853) (lf 1130493677161185312) (lf 6241869853) (lf 6241869853)) (lf 3178801)) (node (node (lf 85231410240267290920763402) (lf 1008892086491807772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13758931139) (lf 1008918474234003532) (lf 13758931139) (lf 13758931139)) (node (lf 59930162520101) (lf 5460866824533992112136) (lf 59930162520101) (lf 59930162520101)) (lf 3506533))) (node (node (node (lf 7231862348606289805445) (lf 1106022) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185315) (lf 12080431156) (lf 11611185315) (lf 11611185315)) (node (lf 647239) (lf 123152819322976) (lf 647239) (lf 647239)) (node (lf 9224480056518695862450) (lf 7969885233938512265236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3288604689) (lf 83569595072536) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 13690830906) (lf 11745452199) (lf 11745452199)) (node (lf 118211661586583) (lf 1130500272888872972) (lf 118211661586583) (lf 118211661586583)) (node (lf 3514795) (lf 7969849217236121141290) (lf 3514795) (lf 3514795))) (node (node (lf 100615582834835) (lf 819740902544556060) (lf 100615582834835) (lf 100615582834835)) (node (lf 32439015923739) (lf 14362280022) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690034767) (lf 1130514568150859812) (lf 53332690034767) (lf 53332690034767)) (lf 3277119)) (node (node (lf 85837127663781805736230924) (lf 100067101294636) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14027382981) (lf 963886875201421396) (lf 14027382981) (lf 14027382981)) (node (lf 59930565173323) (lf 8191075019440519381000) (lf 59930565173323) (lf 59930565173323)) (lf 3252619))) (node (node (node (lf 1138699) (lf 9328967770) (lf 1138699) (lf 1138699)) (node (lf 11879637129) (lf 98963563528244) (lf 11879637129) (lf 11879637129)) (node (lf 15101206735) (lf 8456634468) (lf 15101206735) (lf 15101206735)) (node (lf 7986667575) (lf 7969786155846221561878) (lf 7986667575) (lf 7986667575))) (node (node (lf 1812111379) (lf 918817894384107544) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 116554944118842) (lf 3959873587) (lf 3959873587)) (node (lf 53332287348761) (lf 1130500273425743892) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326223) (lf 8191291221909447508030) (lf 3326223) (lf 3326223))) (node (node (lf 1677910025) (lf 10469818396) (lf 1677910025) (lf 1677910025)) (node (lf 1564735) (lf 15704342628) (lf 1564735) (lf 1564735)) (node (lf 14967029966) (lf 1130514568553513002) (lf 14967029966) (lf 14967029966)) (lf 3178833)) (node (node (lf 6375612447) (lf 11543756844) (lf 6375612447) (lf 6375612447)) (node (lf 1777801) (lf 116556286427220) (lf 1777801) (lf 1777801)) (node (lf 7315742797) (lf 6272559594774731063308) (lf 7315742797) (lf 7315742797)) (lf 3359103))))) (node (node (node (node (node (lf 155653) (lf 819738704393715736) (lf 155653) (lf 155653)) (node (lf 6375596055) (lf 918828890037256236) (lf 6375596055) (lf 6375596055)) (node (lf 58829979639883) (lf 116556689096788) (lf 58829979639883) (lf 58829979639883)) (node (lf 7315693645) (lf 7453151215494289850380) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155211) (lf 9329049700) (lf 1155211) (lf 1155211)) (node (lf 1450121) (lf 1053942375476838454) (lf 1450121) (lf 1450121)) (node (lf 1008921229322190992) (lf 8053981286) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056315) (lf 7453367393773962166294) (lf 2056315) (lf 2056315))) (node (node (lf 14161191059) (lf 954846690732048408) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 6711623738) (lf 12282388627) (lf 12282388627)) (node (lf 66526963769369) (lf 1130525562193559572) (lf 66526963769369) (lf 66526963769369)) (lf 3227927)) (node (node (lf 1677893641) (lf 7822338307344378200092) (lf 1677893641) (lf 1677893641)) (node (lf 1432213954964668446) (lf 917606) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 53332287299617) (lf 1130511270421233712) (lf 53332287299617) (lf 53332287299617)) (lf 3391829))) (node (node (node (lf 1335431) (lf 1008900883859898412) (lf 1335431) (lf 1335431)) (node (lf 1008894837687255184) (lf 1008900882047959084) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 44535388921925) (lf 117655261200470) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648386740367179854) (lf 7453250294686092181516) (lf 1648386740367179854) (lf 1648386740367179854))) (node (node (lf 7526974222789667537028) (lf 774702702684110872) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1417261) (lf 918834387058524214) (lf 1417261) (lf 1417261)) (node (lf 102762974708232082422267924) (lf 138003608412254) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2056413) (lf 7969885237237047148570) (lf 2056413) (lf 2056413))) (node (node (lf 99516071190675) (lf 1008889886931681304) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 8053981242) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 52232909840411) (lf 1130496975293464602) (lf 52232909840411) (lf 52232909840411)) (lf 3227941)) (node (node (lf 7969714099905612644488) (lf 954848891365916700) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 14161584323) (lf 954875279644983372) (lf 14161584323) (lf 14161584323)) (node (lf 9445746397716005191840) (lf 1130522266879852612) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3318163))) (node (node (node (lf 4630618117) (lf 9060728890) (lf 4630618117) (lf 4630618117)) (node (lf 11476983971) (lf 94566456688684) (lf 11476983971) (lf 11476983971)) (node (lf 8707854107422429315212) (lf 8456536154) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 111830139851395718072385586) (lf 7969732111551181389844) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695879) (lf 100065759117336) (lf 1695879) (lf 1695879)) (node (lf 103915460010125) (lf 1008906379606097974) (lf 103915460010125) (lf 103915460010125)) (node (lf 48934106488855) (lf 1130525561388253192) (lf 48934106488855) (lf 48934106488855)) (node (lf 2105568) (lf 7674701308757696561188) (lf 2105568) (lf 2105568))) (node (node (lf 7822122132367603810436) (lf 774704905868115996) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1107989974220062870) (lf 14227914836) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820701) (lf 855771898385514528) (lf 6241820701) (lf 6241820701)) (lf 3424565)) (node (node (lf 85772310036618) (lf 1053928081826037788) (lf 85772310036618) (lf 85772310036618)) (node (lf 117111747289221) (lf 112158239916108) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604253569890156580) (lf 5903624711100845686792) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3260783))) (node (node (node (lf 1122313) (lf 1106040) (lf 1122313) (lf 1122313)) (node (lf 810742502000967812) (lf 954862083089530932) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893198023) (lf 1053965466160939104) (lf 13893198023) (lf 13893198023)) (node (lf 2007253) (lf 5903651740395191353366) (lf 2007253) (lf 2007253))) (node (node (lf 11879456909) (lf 117657945423896) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672337) (lf 819258) (lf 62125695672337) (lf 62125695672337)) (node (lf 9076798002144061571270) (lf 1130512367516958732) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293449) (lf 8191210149419573297200) (lf 3293449) (lf 3293449))) (node (node (lf 963853893275631750) (lf 1008892084880883740) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1548349) (lf 15704342618) (lf 1548349) (lf 1548349)) (node (lf 69825364451407) (lf 1130507971215212582) (lf 69825364451407) (lf 69825364451407)) (lf 3211591)) (node (node (lf 103914654638221) (lf 94566053527596) (lf 103914654638221) (lf 103914654638221)) (node (lf 14027382921) (lf 1008922871206723668) (lf 14027382921) (lf 14027382921)) (node (lf 7181262891) (lf 7453367386077380771848) (lf 7181262891) (lf 7181262891)) (lf 3473785)))) (node (node (node (node (lf 286731) (lf 1008889888743620632) (lf 286731) (lf 286731)) (node (lf 18143888220177) (lf 8634031084182186917932) (lf 18143888220177) (lf 18143888220177)) (node (lf 99740291233317385855918090) (lf 116556689244244) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 15906726061) (lf 7231799293808627335180) (lf 15906726061) (lf 15906726061))) (node (node (lf 1155085) (lf 9060728934) (lf 1155085) (lf 1155085)) (node (lf 58827831877675) (lf 117659958689846) (lf 58827831877675) (lf 58827831877675)) (node (lf 6107619411) (lf 128651317084266) (lf 6107619411) (lf 6107619411)) (node (lf 1007675) (lf 8191327228716233981974) (lf 1007675) (lf 1007675))) (node (node (lf 12013756563) (lf 8265105198911463276568) (lf 12013756563) (lf 12013756563)) (node (lf 3557187621) (lf 123152819290170) (lf 3557187621) (lf 3557187621)) (node (lf 119311441764505) (lf 1130494776001740822) (lf 119311441764505) (lf 119311441764505)) (lf 3195163)) (node (node (lf 48930482233353) (lf 918820092736274460) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564846) (lf 15704506474) (lf 1564846) (lf 1564846)) (node (lf 123710025212113) (lf 1130522265537675312) (lf 123710025212113) (lf 123710025212113)) (lf 3424599))) (node (node (node (lf 1597579) (lf 98965375369268) (lf 1597579) (lf 1597579)) (node (lf 1335331) (lf 1053936877919043628) (lf 1335331) (lf 1335331)) (node (lf 59928551710733) (lf 1053959968602800214) (lf 59928551710733) (lf 59928551710733)) (node (lf 7583965233) (lf 7969786150348663422988) (lf 7583965233) (lf 7583965233))) (node (node (lf 139275) (lf 774702704831594520) (lf 139275) (lf 139275)) (node (lf 59926672416811) (lf 954863182601158710) (lf 59926672416811) (lf 59926672416811)) (node (lf 117112149942421) (lf 1130488177992351752) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105565) (lf 7969732118148251156512) (lf 2105565) (lf 2105565))) (node (node (lf 117110136283283) (lf 83570937593880) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228309031) (lf 117661435084876) (lf 4228309031) (lf 4228309031)) (node (lf 104576584825608357357895706) (lf 1130512368456482842) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3260711)) (node (node (lf 972865490711117960) (lf 1053928081825939484) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 15235342531) (lf 1008918473160212556) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 1130522267014070342) (lf 1859683) (lf 1859683)) (lf 3490145))) (node (node (node (lf 10000343173) (lf 14228217940) (lf 10000343173) (lf 10000343173)) (node (lf 15235113123) (lf 98962086772788) (lf 15235113123) (lf 15235113123)) (node (lf 5436465223) (lf 8456552538) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 7969786154746709934100) (lf 2023635) (lf 2023635))) (node (node (lf 1140957193) (lf 819738701776470040) (lf 1140957193) (lf 1140957193)) (node (lf 8707655931444491223180) (lf 100063612010550) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 119311441748119) (lf 1130488178260787212) (lf 119311441748119) (lf 119311441748119)) (node (lf 3219847) (lf 7231979452087373643814) (lf 3219847) (lf 3219847))) (node (node (lf 7822230220957885309060) (lf 8264952078723155656732) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 8120623129) (lf 14228111444) (lf 8120623129) (lf 8120623129)) (node (lf 15101304989) (lf 1130517866417356832) (lf 15101304989) (lf 15101304989)) (lf 3359035)) (node (node (lf 18143888236557) (lf 1053928082228723740) (lf 18143888236557) (lf 18143888236557)) (node (lf 1468220762757849154) (lf 112158239932492) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 6913024039) (lf 7010438362724686807048) (lf 6913024039) (lf 6913024039)) (lf 3441009))) (node (node (node (lf 145137145552900) (lf 112159514902604) (lf 145137145552900) (lf 145137145552900)) (node (lf 161635054829607) (lf 954862085505450036) (lf 161635054829607) (lf 161635054829607)) (node (lf 1712209) (lf 7517028452) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 7010483406417541988374) (lf 8121147495) (lf 8121147495))) (node (node (lf 14026940553) (lf 10201382936) (lf 14026940553) (lf 14026940553)) (node (lf 1369155862660481040) (lf 983098) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 9076798002144061472918) (lf 1130525561656688652) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3244301) (lf 7969876249829001691198) (lf 3244301) (lf 3244301))) (node (node (lf 1253401) (lf 85770363158556) (lf 1253401) (lf 1253401)) (node (lf 4094074925) (lf 15033204832) (lf 4094074925) (lf 4094074925)) (node (lf 105785658228184424395685918) (lf 1130517866820010022) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3342663)) (node (node (lf 8117414157133615939732) (lf 117659287601196) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14027366537) (lf 116556286345300) (lf 14027366537) (lf 14027366537)) (node (lf 1126029664987136170) (lf 7969903241739952013320) (lf 1126029664987136170) (lf 1126029664987136170)) (lf 3375485)))) (node (node (node (node (lf 548899) (lf 83572212826136) (lf 548899) (lf 548899)) (node (lf 87046200935750735069642768) (lf 8265105209906579554348) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129206375243971) (lf 117656200626262) (lf 129206375243971) (lf 129206375243971)) (node (lf 8523751531) (lf 6272586616372495335436) (lf 8523751531) (lf 8523751531))) (node (node (lf 81000834017446539126980612) (lf 702645108646051864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 10994736881380117200906) (lf 12214648886) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14430134467) (lf 137999447662624) (lf 14430134467) (lf 14430134467)) (node (lf 1007677) (lf 7969732114849716273178) (lf 1007677) (lf 1007677))) (node (node (lf 15944596496403) (lf 963853891597418520) (lf 15944596496403) (lf 15944596496403)) (node (lf 3557072917) (lf 8053882938) (lf 3557072917) (lf 3557072917)) (node (lf 15101272277) (lf 1130512368188047382) (lf 15101272277) (lf 15101272277)) (lf 3490077)) (node (node (lf 84122774184073) (lf 7896161312436369653788) (lf 84122774184073) (lf 84122774184073)) (node (lf 5033730115) (lf 7896161338824648720460) (lf 5033730115) (lf 5033730115)) (node (lf 123710025113761) (lf 1130514569895690302) (lf 123710025113761) (lf 123710025113761)) (lf 3359067))) (node (node (node (lf 7158066364012550996100) (lf 12214951990) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 94565517017132) (lf 3422871587) (lf 3422871587)) (node (lf 114912724082885) (lf 123152148201562) (lf 114912724082885) (lf 114912724082885)) (node (lf 974947) (lf 8191327223218675843084) (lf 974947) (lf 974947))) (node (node (lf 1216014782356914186) (lf 774702706844860440) (lf 1216014782356914186) (lf 1216014782356914186)) (node (lf 103915728511147) (lf 954863184614424630) (lf 103915728511147) (lf 103915728511147)) (node (lf 9003002018649834406036) (lf 1130496974085505032) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1941725) (lf 7969849211738563002400) (lf 1941725) (lf 1941725))) (node (node (lf 99516071190661) (lf 83571340263448) (lf 99516071190661) (lf 99516071190661)) (node (lf 65425170161703) (lf 13691043916) (lf 65425170161703) (lf 65425170161703)) (node (lf 6510321755) (lf 972862190162477082) (lf 6510321755) (lf 6510321755)) (lf 3195179)) (node (node (lf 50029725442067) (lf 1008892085283848220) (lf 50029725442067) (lf 50029725442067)) (node (lf 1613893) (lf 112158239834188) (lf 1613893) (lf 1613893)) (node (lf 15772442819) (lf 1130525565817438282) (lf 15772442819) (lf 15772442819)) (lf 3391845))) (node (node (node (lf 11074183301) (lf 15033491552) (lf 11074183301) (lf 11074183301)) (node (lf 55528894341157) (lf 12080332852) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989323) (lf 8053981274) (lf 6375989323) (lf 6375989323)) (node (lf 1859795) (lf 7969849205141493235732) (lf 1859795) (lf 1859795))) (node (node (lf 2214731785) (lf 819738703521300504) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 1053942376416755766) (lf 11879702699) (lf 11879702699)) (node (lf 135804250415255) (lf 1130493675819008012) (lf 135804250415255) (lf 135804250415255)) (node (lf 3318163) (lf 7969849215037097885734) (lf 3318163) (lf 3318163))) (node (node (lf 10256777044238889312274) (lf 7527091322972686172188) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 33539064422427) (lf 14362132566) (lf 33539064422427) (lf 33539064422427)) (node (lf 1008927826794610844) (lf 1130500274499485732) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3522875)) (node (node (lf 33537319477261) (lf 85770363600924) (lf 33537319477261) (lf 33537319477261)) (node (lf 14430036163) (lf 112158642667596) (lf 14430036163) (lf 14430036163)) (node (lf 1925227) (lf 7969687068957837836296) (lf 1925227) (lf 1925227)) (lf 3391859))) (node (node (node (lf 10268844169) (lf 117657073221718) (lf 10268844169) (lf 10268844169)) (node (lf 819750800901554310) (lf 1008905279020679220) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 101553901350691461298487312) (lf 128650914381924) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523800663) (lf 7453232285785140805654) (lf 8523800663) (lf 8523800663))) (node (node (lf 7674638256168252833928) (lf 10201579544) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318457409680) (lf 112157702848570) (lf 97318457409680) (lf 97318457409680)) (node (lf 66526426882133) (lf 1130493676355878932) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244303) (lf 8191246185913173721150) (lf 3244303) (lf 3244303))) (node (node (lf 18143619768329) (lf 10469720092) (lf 18143619768329) (lf 18143619768329)) (node (lf 12685058205) (lf 15033368672) (lf 12685058205) (lf 12685058205)) (node (lf 15034212566) (lf 1130507971483648042) (lf 15034212566) (lf 15034212566)) (lf 3342667)) (node (node (lf 2214846491) (lf 128654404042796) (lf 2214846491) (lf 2214846491)) (node (lf 1777873) (lf 1008922872817385556) (lf 1777873) (lf 1777873)) (node (lf 1941613) (lf 5903624713299868942348) (lf 1941613) (lf 1941613)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 85771236016156) (lf 1204357) (lf 1204357)) (node (lf 123705863938201) (lf 94565516918828) (lf 123705863938201) (lf 123705863938201)) (node (lf 1053955576194228362) (lf 1008923972329013334) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 8523702351) (lf 7969714092754625363980) (lf 8523702351) (lf 8523702351))) (node (node (lf 112710479093893) (lf 8264843990133075312664) (lf 112710479093893) (lf 112710479093893)) (node (lf 783720904639398026) (lf 12214845494) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 48933972369477) (lf 138000521404464) (lf 48933972369477) (lf 48933972369477)) (node (lf 761917) (lf 7969786158045244817434) (lf 761917) (lf 761917))) (node (node (lf 46732801187861) (lf 83570937511960) (lf 46732801187861) (lf 46732801187861)) (node (lf 99517816152213) (lf 8456552506) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008925627905638552) (lf 1130525562327777302) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3244321)) (node (node (lf 119307280507017) (lf 954848889755303964) (lf 119307280507017) (lf 119307280507017)) (node (lf 5570650179) (lf 954875278034370636) (lf 5570650179) (lf 5570650179)) (node (lf 141302345441441) (lf 1130525565012131902) (lf 141302345441441) (lf 141302345441441)) (lf 3539291))) (node (node (node (lf 2483101701) (lf 9328869434) (lf 2483101701) (lf 2483101701)) (node (lf 11208532131) (lf 1053936878858616876) (lf 11208532131) (lf 11208532131)) (node (lf 8707854109071898132676) (lf 123153758814298) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007699) (lf 7010456383720266088468) (lf 1007699) (lf 1007699))) (node (node (lf 1695889) (lf 7822230218754297856024) (lf 1695889) (lf 1695889)) (node (lf 103915460059277) (lf 963870384271835190) (lf 103915460059277) (lf 103915460059277)) (node (lf 1761367) (lf 1130514566271811592) (lf 1761367) (lf 1761367)) (node (lf 8523800671) (lf 7969759141945038684196) (lf 8523800671) (lf 8523800671))) (node (node (lf 117108525670533) (lf 94568469331996) (lf 117108525670533) (lf 117108525670533)) (node (lf 855784546461073558) (lf 117661971955796) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6510321749) (lf 1130494776672829472) (lf 6510321749) (lf 6510321749)) (lf 3211569)) (node (node (lf 85232590831888008332066826) (lf 1008892086894460956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14295802051) (lf 1008918474770874444) (lf 14295802051) (lf 14295802051)) (node (lf 55531981545509) (lf 7231754255613330292744) (lf 55531981545509) (lf 55531981545509)) (lf 3359083))) (node (node (node (lf 1122439) (lf 1138790) (lf 1122439) (lf 1122439)) (node (lf 12148056227) (lf 128654940913716) (lf 12148056227) (lf 12148056227)) (node (lf 778319) (lf 123153356193888) (lf 778319) (lf 778319)) (node (lf 991349) (lf 7674755343157132083220) (lf 991349) (lf 991349))) (node (node (lf 5436088337) (lf 1053925882802421784) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 14227767354) (lf 12819226795) (lf 12819226795)) (node (lf 135804653068487) (lf 855760902866583564) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 8191210146121038413866) (lf 3178761) (lf 3178761))) (node (node (lf 118207768879251) (lf 10469457948) (lf 118207768879251) (lf 118207768879251)) (node (lf 94905178124558541550665770) (lf 14362329174) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 69825498701915) (lf 1130517866685792292) (lf 69825498701915) (lf 69825498701915)) (lf 3309887)) (node (node (lf 88521223397525) (lf 11543199788) (lf 88521223397525) (lf 88521223397525)) (node (lf 14564253893) (lf 963886875335639124) (lf 14564253893) (lf 14564253893)) (node (lf 59930565173291) (lf 7010501413119470108680) (lf 59930565173291) (lf 59930565173291)) (lf 3375481))) (node (node (node (lf 106507) (lf 128652189450330) (lf 106507) (lf 106507)) (node (lf 1450151) (lf 12214288438) (lf 1450151) (lf 1450151)) (node (lf 15101206733) (lf 8456700004) (lf 15101206733) (lf 15101206733)) (node (lf 16577650871) (lf 7305766419586253045782) (lf 16577650871) (lf 16577650871))) (node (node (lf 1812127763) (lf 918817894920978456) (lf 1812127763) (lf 1812127763)) (node (lf 12282405043) (lf 116556286296122) (lf 12282405043) (lf 12282405043)) (node (lf 66526426882073) (lf 1130507970007253012) (lf 66526426882073) (lf 66526426882073)) (node (lf 3178773) (lf 8191327250706466537534) (lf 3178773) (lf 3178773))) (node (node (lf 48929945346057) (lf 128653330300956) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823216705591) (lf 917604) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1130517867088445482) (lf 1843297) (lf 1843297)) (lf 3211601)) (node (node (lf 2080595991) (lf 7822338316140471222316) (lf 2080595991) (lf 2080595991)) (node (lf 972891882010476680) (lf 116556689080404) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 7315742765) (lf 6493920523659648335884) (lf 7315742765) (lf 7315742765)) (lf 3383707))))) (node (node (node (node (node (lf 286725) (lf 83572212318232) (lf 286725) (lf 286725)) (node (lf 6375858207) (lf 7896161321232462676012) (lf 6375858207) (lf 6375858207)) (node (lf 58829979607107) (lf 1053958869091172436) (lf 58829979607107) (lf 58829979607107)) (node (lf 7315693613) (lf 7674512144379207122956) (lf 7315693613) (lf 7315693613))) (node (node (lf 1269899) (lf 9329164388) (lf 1269899) (lf 1269899)) (node (lf 96768164659336) (lf 100064014319670) (lf 96768164659336) (lf 96768164659336)) (node (lf 1728595) (lf 8456634470) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 7674728322658879438870) (lf 1040507) (lf 1040507))) (node (node (lf 10403111059) (lf 954846691403137048) (lf 10403111059) (lf 10403111059)) (node (lf 819754100241744018) (lf 6845841466) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 12691792317210438565912) (lf 1130488178931875862) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3277079)) (node (node (lf 48929945329673) (lf 918820091930968092) (lf 48929945329673) (lf 48929945329673)) (node (lf 11732696719070832541726) (lf 983142) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 12986944728738600517712) (lf 1130512369932877872) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424597))) (node (node (node (lf 1597575) (lf 12080701492) (lf 1597575) (lf 1597575)) (node (lf 123156108116120) (lf 1008900882584829996) (lf 123156108116120) (lf 123156108116120)) (node (lf 59928820162635) (lf 117655798071382) (lf 59928820162635) (lf 59928820162635)) (node (lf 1648386739964526670) (lf 7969759128750899150860) (lf 1648386739964526670) (lf 1648386739964526670))) (node (node (lf 7527046280383705464964) (lf 94568200896536) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26941055131685) (lf 918834387595395126) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726246480931749908) (lf 1130480481410842632) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056381) (lf 7969903251635556663322) (lf 2056381) (lf 2056381))) (node (node (lf 117108257235091) (lf 1008889887468552216) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 8456634426) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 50033349713947) (lf 1130500273828397082) (lf 50033349713947) (lf 50033349713947)) (lf 3162407)) (node (node (lf 972865490711134356) (lf 8265105201110486532124) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 15235326147) (lf 963882477154910284) (lf 15235326147) (lf 15235326147)) (node (lf 9445746397716005126304) (lf 1130525565414785092) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3342687))) (node (node (node (lf 2483200005) (lf 9329164346) (lf 2483200005) (lf 2483200005)) (node (lf 12013854883) (lf 100067638165556) (lf 12013854883) (lf 12013854883)) (node (lf 8707854109071898083468) (lf 128649974825050) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056437) (lf 7010510426915794632724) (lf 2056437) (lf 2056437))) (node (node (lf 1695919) (lf 7527091320773662916632) (lf 1695919) (lf 1695919)) (node (lf 130303739076749) (lf 1008906380142968886) (lf 130303739076749) (lf 130303739076749)) (node (lf 65427317907527) (lf 1103463281961631756) (lf 65427317907527) (lf 65427317907527)) (node (lf 3162371) (lf 7969849213937586257956) (lf 3162371) (lf 3162371))) (node (node (lf 7822230220957885309074) (lf 98966515908636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653868811560468630) (lf 128657088397396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 1130507970812559392) (lf 6241755165) (lf 6241755165)) (lf 3522869)) (node (node (lf 10403070090) (lf 85769423994908) (lf 10403070090) (lf 10403070090)) (node (lf 954875284410613892) (lf 112158642569292) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 107598678076771388835266596) (lf 7010429355525432049672) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3285391))) (node (node (node (lf 1188963496839159812) (lf 1138808) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1368103) (lf 954862083894837300) (lf 1368103) (lf 1368103)) (node (lf 14966972619) (lf 123153356292192) (lf 14966972619) (lf 14966972619)) (node (lf 2007221) (lf 7010456384819777716246) (lf 2007221) (lf 2007221))) (node (node (lf 14026940557) (lf 10201284632) (lf 14026940557) (lf 14026940557)) (node (lf 167129056116752) (lf 835642) (lf 167129056116752) (lf 167129056116752)) (node (lf 8191327264458147414166) (lf 1130514566540247052) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3326217) (lf 7969903263730184568880) (lf 3326217) (lf 3326217))) (node (node (lf 7896026202252887867526) (lf 85768752545820) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094124085) (lf 917594) (lf 4094124085) (lf 4094124085)) (node (lf 69825364451359) (lf 1130511269750145062) (lf 69825364451359) (lf 69825364451359)) (lf 3227975)) (node (node (lf 121506572181645) (lf 94566456180780) (lf 121506572181645) (lf 121506572181645)) (node (lf 1777863) (lf 116554944168020) (lf 1777863) (lf 1777863)) (node (lf 109412288167125515646877738) (lf 7674728314962298044424) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3506553)))) (node (node (node (node (lf 548875) (lf 83572212678680) (lf 548875) (lf 548875)) (node (lf 53328528777241) (lf 954857686519414828) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291233317385788735498) (lf 117654590013526) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15906480301) (lf 7453160222693544607756) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217805837) (lf 8456552459) (lf 42334217805837) (lf 42334217805837)) (node (lf 10994520700901422022666) (lf 12214550582) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 14430150867) (lf 128651317149802) (lf 14430150867) (lf 14430150867)) (node (lf 2056427) (lf 7010483408616565243930) (lf 2056427) (lf 2056427))) (node (node (lf 14161240211) (lf 963853889852588056) (lf 14161240211) (lf 14161240211)) (node (lf 3557187605) (lf 123153356161082) (lf 3557187605) (lf 3557187605)) (node (lf 15101272279) (lf 1130496975025029142) (lf 15101272279) (lf 15101272279)) (lf 3277083)) (node (node (lf 5972959257) (lf 918820093407363100) (lf 5972959257) (lf 5972959257)) (node (lf 12819284142) (lf 983152) (lf 12819284142) (lf 12819284142)) (node (lf 123710025179345) (lf 1130525564072607792) (lf 123710025179345) (lf 123710025179345)) (lf 3490135))) (node (node (node (lf 1335443) (lf 1008905281906409524) (lf 1335443) (lf 1335443)) (node (lf 2617548835) (lf 94566053871660) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 117655798153302) (lf 44535388872717) (lf 44535388872717)) (node (lf 1657386792527724592) (lf 7453340366678639755276) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 253969) (lf 8264916047727113371672) (lf 253969) (lf 253969)) (node (lf 24741897609229) (lf 8265096208204882935862) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510599237781) (lf 1130491476527284232) (lf 121510599237781) (lf 121510599237781)) (node (lf 2105533) (lf 7969759139746015428640) (lf 2105533) (lf 2105533))) (node (node (lf 86321931657349) (lf 83571340247064) (lf 86321931657349) (lf 86321931657349)) (node (lf 4228309015) (lf 13690945612) (lf 4228309015) (lf 4228309015)) (node (lf 104576584816600607743361050) (lf 1130514567479771162) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3309863)) (node (node (lf 1269787) (lf 85769423896604) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 112156897656908) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 1130525565549002822) (lf 6913040483) (lf 6913040483)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 14362402902) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 112162266251316) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6376005711) (lf 128650377511002) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 7305766418486741418004) (lf 2023603) (lf 2023603))) (node (node (lf 2214731789) (lf 819738701910687768) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488486540) (lf 1053942375477198902) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122610110881991) (lf 720652914045222924) (lf 122610110881991) (lf 122610110881991)) (node (lf 3252619) (lf 7305766428382346068006) (lf 3252619) (lf 3252619))) (node (node (lf 47832447000599) (lf 810733702350274588) (lf 47832447000599) (lf 47832447000599)) (node (lf 8120606745) (lf 14362034262) (lf 8120606745) (lf 8120606745)) (node (lf 14832804045) (lf 1130522264463933472) (lf 14832804045) (lf 14832804045)) (lf 3391803)) (node (node (lf 33537319477275) (lf 1053928082765594652) (lf 33537319477275) (lf 33537319477275)) (node (lf 1468229558850871362) (lf 112158642585676) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 7986798663) (lf 7969669054559328321544) (lf 7986798663) (lf 7986798663)) (lf 3457393))) (node (node (node (lf 145137145610249) (lf 1008918476045942860) (lf 145137145610249) (lf 145137145610249)) (node (lf 1324114369164140578) (lf 963869283149594676) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 62128917192781) (lf 8053899364) (lf 62128917192781) (lf 62128917192781)) (node (lf 8121147479) (lf 7969714098252183502870) (lf 8121147479) (lf 8121147479))) (node (node (lf 11879587985) (lf 128653061865496) (lf 11879587985) (lf 11879587985)) (node (lf 167133284016144) (lf 1032250) (lf 167133284016144) (lf 167133284016144)) (node (lf 9076798001593970114710) (lf 1130485979774369812) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293453) (lf 8191237178713918963774) (lf 3293453) (lf 3293453))) (node (node (lf 18143619768341) (lf 112160655638556) (lf 18143619768341) (lf 18143619768341)) (node (lf 4094074909) (lf 15033221216) (lf 4094074909) (lf 4094074909)) (node (lf 105785658223678075989245982) (lf 1130522264866586662) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3162443)) (node (node (lf 8117414157133615939724) (lf 123156845821996) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1777861) (lf 1008922871475208276) (lf 1777861) (lf 1777861)) (node (lf 1126029664986939562) (lf 8191327221019652587528) (lf 1126029664986939562) (lf 1126029664986939562)) (lf 3391869)))) (node (node (node (node (lf 9518817198302440800260) (lf 83572212875288) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 10625756950164884652048) (lf 963864886311043116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 129206509461699) (lf 1008923970986836054) (lf 129206509461699) (lf 129206509461699)) (node (lf 8523751527) (lf 7010456379322219577356) (lf 8523751527) (lf 8523751527))) (node (node (lf 81000834017453136398098442) (lf 85772107743256) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 129204361732267) (lf 128655075131446) (lf 129204361732267) (lf 129204361732267)) (node (lf 14430134419) (lf 137999716098084) (lf 14430134419) (lf 14430134419)) (node (lf 958525) (lf 7010510430214329516058) (lf 958525) (lf 958525))) (node (node (lf 29139004497941) (lf 1008889885857890328) (lf 29139004497941) (lf 29139004497941)) (node (lf 93091568025196665124454420) (lf 8456536122) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709622493337) (lf 1130514567211335702) (lf 123709622493337) (lf 123709622493337)) (lf 3522845)) (node (node (lf 119307280507029) (lf 954848888949997596) (lf 119307280507029) (lf 119307280507029)) (node (lf 5033746499) (lf 954875277229064268) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961569) (lf 1130517868430622782) (lf 123709890961569) (lf 123709890961569)) (lf 3391835))) (node (node (node (lf 1089541) (lf 1105978) (lf 1089541) (lf 1089541)) (node (lf 6644097059) (lf 94566053888044) (lf 6644097059) (lf 6644097059)) (node (lf 114912724082829) (lf 1053965465221333082) (lf 114912724082829) (lf 114912724082829)) (node (lf 974931) (lf 5903633724897170210836) (lf 974931) (lf 974931))) (node (node (lf 1187979) (lf 774702707247513624) (lf 1187979) (lf 1187979)) (node (lf 97318390292621) (lf 954863185017077814) (lf 97318390292621) (lf 97318390292621)) (node (lf 9002984002601856041108) (lf 1130500272620437512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941693) (lf 8191210140623480274976) (lf 1941693) (lf 1941693))) (node (node (lf 117108257235077) (lf 1053925883742339096) (lf 117108257235077) (lf 117108257235077)) (node (lf 100617327796375) (lf 13691125836) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869909) (lf 1130522264061280282) (lf 6241869909) (lf 6241869909)) (lf 3244331)) (node (node (lf 50031738724379) (lf 8634085118581622439964) (lf 50031738724379) (lf 50031738724379)) (node (lf 55531042021443) (lf 112158642487372) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442787) (lf 1130522267685158992) (lf 15772442787) (lf 15772442787)) (lf 3424613))) (node (node (node (lf 13221666949) (lf 15033524320) (lf 13221666949) (lf 13221666949)) (node (lf 10773132750418740527108) (lf 123157382692916) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 647243) (lf 8456634458) (lf 647243) (lf 647243)) (node (lf 1859763) (lf 8191210134026410508308) (lf 1859763) (lf 1859763))) (node (node (lf 3288473609) (lf 10201022488) (lf 3288473609) (lf 3288473609)) (node (lf 11879702695) (lf 100064014762038) (lf 11879702695) (lf 11879702695)) (node (lf 122609976631495) (lf 1130494775330652172) (lf 122609976631495) (lf 122609976631495)) (node (lf 3350935) (lf 8191210143922015158310) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044239291973655) (lf 819740900799725596) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 34638576115739) (lf 128657222615126) (lf 34638576115739) (lf 34638576115739)) (node (lf 1826911) (lf 1130507971080994852) (lf 1826911) (lf 1826911)) (lf 3162431)) (node (node (lf 85837127663781805736280084) (lf 85770363666460) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14430101703) (lf 112158642733132) (lf 14430101703) (lf 14430101703)) (node (lf 7315742795) (lf 7010483398720960593928) (lf 7315742795) (lf 7315742795)) (lf 3424627))) (node (node (node (lf 1187977) (lf 117656200593419) (lf 1187977) (lf 1187977)) (node (lf 11208532105) (lf 1008905279423381556) (lf 11208532105) (lf 11208532105)) (node (lf 12396716473473078771728) (lf 128651317035108) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8523800631) (lf 7969741119849947774998) (lf 8523800631) (lf 8523800631))) (node (node (lf 1204243) (lf 7822338305145354944536) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 112158642372666) (lf 1466419) (lf 1466419)) (node (lf 48934106603545) (lf 1130494775867523092) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260687) (lf 7969903271426765963326) (lf 3260687) (lf 3260687))) (node (node (lf 2214797335) (lf 123155772080156) (lf 2214797335) (lf 2214797335)) (node (lf 12684992669) (lf 15033417824) (lf 12684992669) (lf 12684992669)) (node (lf 15034212558) (lf 1130511270018580522) (lf 15034212558) (lf 15034212558)) (lf 3391821)) (node (node (lf 2214846487) (lf 11543642156) (lf 2214846487) (lf 2214846487)) (node (lf 14564335753) (lf 1008922873220038740) (lf 14564335753) (lf 14564335753)) (node (lf 7584194667) (lf 6051198665889813790732) (lf 7584194667) (lf 7584194667)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 85771236081692) (lf 1335429) (lf 1335429)) (node (lf 123705863938193) (lf 94566456442924) (lf 123705863938193) (lf 123705863938193)) (node (lf 1053954476615417994) (lf 1008923972731666518) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 8523669583) (lf 7010501415318493364236) (lf 8523669583) (lf 8523669583))) (node (node (lf 112711552835717) (lf 702645111464624152) (lf 112711552835717) (lf 112711552835717)) (node (lf 1053937981860438154) (lf 918834385582129206) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 48933972254741) (lf 138001460928574) (lf 48933972254741) (lf 48933972254741)) (node (lf 14020074998952721350716) (lf 7453340374375221149722) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 83417800140907063963435012) (lf 83571340165144) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 128650377510970) (lf 103915996881045) (lf 103915996881045)) (node (lf 52233044189211) (lf 1130491477735243802) (lf 52233044189211) (lf 52233044189211)) (lf 3277089)) (node (node (lf 88520954912905) (lf 8634031075386093895708) (lf 88520954912905) (lf 88520954912905)) (node (lf 6644392003) (lf 8634031101774372962380) (lf 6644392003) (lf 6644392003)) (node (lf 141302345375905) (lf 1130512371275055172) (lf 141302345375905) (lf 141302345375905)) (lf 3162463))) (node (node (node (lf 4630585349) (lf 123154631229498) (lf 4630585349) (lf 4630585349)) (node (lf 11476967587) (lf 1053936879261270060) (lf 11476967587) (lf 11476967587)) (node (lf 8117504253868195217548) (lf 6845923418) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 811091) (lf 7969687075554907602964) (lf 811091) (lf 811091))) (node (node (lf 1433739) (lf 810731501850624024) (lf 1433739) (lf 1433739)) (node (lf 103915728511141) (lf 100062403969078) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232775721043) (lf 1130517864806744072) (lf 52232775721043) (lf 52232775721043)) (node (lf 8523800639) (lf 7010555471708161441828) (lf 8523800639) (lf 8523800639))) (node (node (lf 117110136348821) (lf 774704904525938716) (lf 117110136348821) (lf 117110136348821)) (node (lf 1107989974220161190) (lf 14227816532) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321741) (lf 1130496975696117792) (lf 6510321741) (lf 6510321741)) (lf 3244337)) (node (node (lf 85232590957989897477251082) (lf 85769423978524) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 117111747289283) (lf 1008918475173527628) (lf 117111747289283) (lf 117111747289283)) (node (lf 59930162274341) (lf 7453115184498247565320) (lf 59930162274341) (lf 59930162274341)) (lf 3391851))) (node (node (node (lf 1237127) (lf 15704612970) (lf 1237127) (lf 1237127)) (node (lf 12148121765) (lf 12080513076) (lf 12148121765) (lf 12148121765)) (node (lf 14027448523) (lf 123153356210272) (lf 14027448523) (lf 14027448523)) (node (lf 958565) (lf 7969903248337021779988) (lf 958565) (lf 958565))) (node (node (lf 5436219409) (lf 83570937249816) (lf 5436219409) (lf 5436219409)) (node (lf 12819226791) (lf 14362001466) (lf 12819226791) (lf 12819226791)) (node (lf 122609976533143) (lf 855760903269236748) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 7969903260431649685546) (lf 3211529) (lf 3211529))) (node (node (lf 118209782161559) (lf 918820090991296540) (lf 118209782161559) (lf 118209782161559)) (node (lf 94905178124558541550665754) (lf 15033172058) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332690034719) (lf 1130525563267301412) (lf 53332690034719) (lf 53332690034719)) (lf 3350935)) (node (node (lf 88521223397517) (lf 94564711350316) (lf 88521223397517) (lf 88521223397517)) (node (lf 1630405) (lf 963886876006727764) (lf 1630405) (lf 1630405)) (node (lf 59930564976683) (lf 7969786148149640167432) (lf 59930564976683) (lf 59930564976683)) (lf 3408249))) (node (node (node (lf 221195) (lf 9060728922) (lf 221195) (lf 221195)) (node (lf 1368201) (lf 918834384642457654) (lf 1368201) (lf 1368201)) (node (lf 14027432081) (lf 128650377511014) (lf 14027432081) (lf 14027432081)) (node (lf 16577642678) (lf 7453340372176197894166) (lf 16577642678) (lf 16577642678))) (node (node (lf 10134659219) (lf 7896161310237346398232) (lf 10134659219) (lf 10134659219)) (node (lf 12148170915) (lf 117655797940282) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 1130512368053829652) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195157) (lf 8191327257303536304202) (lf 3195157) (lf 3195157))) (node (node (lf 5972893719) (lf 10469900316) (lf 5972893719) (lf 5972893719)) (node (lf 69823216705567) (lf 983140) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332690018385) (lf 1130522265135022122) (lf 53332690018385) (lf 53332690018385)) (lf 3244369)) (node (node (lf 4228112411) (lf 8265060173910305767468) (lf 4228112411) (lf 4228112411)) (node (lf 1663051) (lf 1053958868151615572) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 7010429357724455305228) (lf 7584194661) (lf 7584194661)) (lf 3408255))))) (node (node (node (node (node (lf 548869) (lf 10201686040) (lf 548869) (lf 548869)) (node (lf 1318945) (lf 8265096202707324796972) (lf 1318945) (lf 1318945)) (node (lf 99739700883462732043010058) (lf 116556286525524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 7969660049559096819724) (lf 7315497005) (lf 7315497005))) (node (node (lf 1400971) (lf 128652189450342) (lf 1400971) (lf 1400971)) (node (lf 1400875) (lf 112162400469046) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 8456700006) (lf 5839167571) (lf 5839167571)) (node (lf 1007723) (lf 7674755344256643710998) (lf 1007723) (lf 1007723))) (node (node (lf 12013723795) (lf 954846691940007960) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 128649974726714) (lf 1482805) (lf 1482805)) (node (lf 123709622509781) (lf 1130491477466808342) (lf 123709622509781) (lf 123709622509781)) (lf 3293463)) (node (node (lf 5972893717) (lf 8265060165114212745244) (lf 5972893717) (lf 5972893717)) (node (lf 12819284142) (lf 1032294) (lf 12819284142) (lf 12819284142)) (node (lf 12986944728738600517664) (lf 1130514568956166192) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3490133))) (node (node (node (lf 1204363) (lf 12080021515) (lf 1204363) (lf 1204363)) (node (lf 123156108116112) (lf 1008900882987483180) (lf 123156108116112) (lf 123156108116112)) (node (lf 44535388921869) (lf 117656200724566) (lf 44535388921869) (lf 44535388921869)) (node (lf 7584194641) (lf 7010555458514021908492) (lf 7584194641) (lf 7584194641))) (node (node (lf 7527046286980976582794) (lf 7822194189957278826520) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 33538393350187) (lf 918834387998048310) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974726248130400518164) (lf 1130484879457419272) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2105589) (lf 7969930273233320935450) (lf 2105589) (lf 2105589))) (node (node (lf 99516339626131) (lf 1008889887871205400) (lf 99516339626131) (lf 99516339626131)) (node (lf 1098981675319459988) (lf 8456699962) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 104576584825608357357961290) (lf 1130507970409906202) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3211559)) (node (node (lf 972861642219094152) (lf 8634040082585348653084) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13624729795) (lf 963882478497087564) (lf 13624729795) (lf 13624729795)) (node (lf 9445746397715736690848) (lf 1130514570432561222) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3408225))) (node (node (node (lf 4630814725) (lf 13691347020) (lf 4630814725) (lf 4630814725)) (node (lf 15235080355) (lf 12080070708) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 7517028442) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 7969759133148945661972) (lf 2056439) (lf 2056439))) (node (node (lf 927837190414745734) (lf 7822239225953552613400) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 6936768500368374268044) (lf 100062404050998) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 52232641372183) (lf 1130484879725854732) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 7969903257133114802212) (lf 3187075) (lf 3187075))) (node (node (lf 7822230218758660702340) (lf 7822230220953321111580) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421721) (lf 14227996756) (lf 3691421721) (lf 3691421721)) (node (lf 15101305045) (lf 1130512368859136032) (lf 15101305045) (lf 15101305045)) (lf 3178809)) (node (node (lf 1286173) (lf 85769960865820) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 1053954470105104460) (lf 1630279) (lf 1630279)) (node (lf 13134604257418382180388) (lf 7969660047360073564168) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3309935))) (node (node (node (lf 1188963496839159812) (lf 1106046) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 161631833481250) (lf 954862084565925940) (lf 161631833481250) (lf 161631833481250)) (node (lf 14966972615) (lf 123153758945376) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 7969687076654419230742) (lf 2023543) (lf 2023543))) (node (node (lf 10805715081) (lf 123155503644696) (lf 10805715081) (lf 10805715081)) (node (lf 167133284016172) (lf 15704342586) (lf 167133284016172) (lf 167133284016172)) (node (lf 9076798002144061571222) (lf 1130517865075179532) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3178765) (lf 8191327243009885143088) (lf 3178765) (lf 3178765))) (node (node (lf 963870386017198214) (lf 85769423634460) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 4094124077) (lf 983130) (lf 4094124077) (lf 4094124077)) (node (lf 105784551419033653416149022) (lf 1130512369261789222) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260743)) (node (node (lf 6936696433977169445004) (lf 112161729380396) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1630345) (lf 116555078385748) (lf 1630345) (lf 1630345)) (node (lf 129207851638955) (lf 7969885227341442498568) (lf 129207851638955) (lf 129207851638955)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 1053925885017407512) (lf 286739) (lf 286739)) (node (lf 53328528777233) (lf 954857687056285740) (lf 53328528777233) (lf 53328528777233)) (node (lf 113813212455107) (lf 117655261102166) (lf 113813212455107) (lf 113813212455107)) (node (lf 130307833036972) (lf 7674521151578461880332) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 80999653353768227677749252) (lf 9329164390) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10994736873683535806474) (lf 123157516910646) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 14295916739) (lf 8456700016) (lf 14295916739) (lf 14295916739)) (node (lf 1007725) (lf 7969714100451206758426) (lf 1007725) (lf 1007725))) (node (node (lf 7748434236364146507923) (lf 963853889986805784) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074917) (lf 123153758814266) (lf 4094074917) (lf 4094074917)) (node (lf 123709622509721) (lf 1130500273559961622) (lf 123709622509721) (lf 123709622509721)) (lf 3375389)) (node (node (lf 5972893705) (lf 918820093944234012) (lf 5972893705) (lf 5972893705)) (node (lf 1597507) (lf 1032304) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 1130511271360757822) (lf 123710025179297) (lf 123710025179297)) (lf 3178841))) (node (node (node (lf 1597587) (lf 12214919222) (lf 1597587) (lf 1597587)) (node (lf 2885984291) (lf 94566456524844) (lf 2885984291) (lf 2885984291)) (node (lf 100344827939109294114947084) (lf 117656200806486) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 974965) (lf 7969849200743446724620) (lf 974965) (lf 974965))) (node (node (lf 647185) (lf 774702705502683160) (lf 647185) (lf 647185)) (node (lf 26941055082509) (lf 954863183272247350) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311307415701) (lf 1130493675550572552) (lf 119311307415701) (lf 119311307415701)) (node (lf 2007261) (lf 7969786161343779700768) (lf 2007261) (lf 2007261))) (node (node (lf 99516339658901) (lf 83570400739352) (lf 99516339658901) (lf 99516339658901)) (node (lf 3691307031) (lf 123158993305676) (lf 3691307031) (lf 3691307031)) (node (lf 104576584825607806998102042) (lf 1130517866014703642) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326247)) (node (node (lf 32437673631771) (lf 85769960767516) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235375299) (lf 112157031874636) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 1130517869235929162) (lf 7181475939) (lf 7181475939)) (lf 3539297))) (node (node (node (lf 11074117765) (lf 14362435670) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 116560312827956) (lf 1351717) (lf 1351717)) (node (lf 663631) (lf 128650914381914) (lf 663631) (lf 663631)) (node (lf 2056403) (lf 7453340371076686266388) (lf 2056403) (lf 2056403))) (node (node (lf 3288473613) (lf 819738702581776408) (lf 3288473613) (lf 3288473613)) (node (lf 8707709974640019669132) (lf 100063612026934) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610110881943) (lf 720652914447876108) (lf 122610110881943) (lf 122610110881943)) (node (lf 3260675) (lf 7453340380972290916390) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856673923090) (lf 810733702887145500) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 171527438237720) (lf 123159664394326) (lf 171527438237720) (lf 171527438237720)) (node (lf 14832803997) (lf 1130525562998865952) (lf 14832803997) (lf 14832803997)) (lf 3440955)) (node (node (lf 15944730714125) (lf 1053928083168247836) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468229559387799623) (lf 1053954470507790412) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7986798631) (lf 8191029983444245594120) (lf 7986798631) (lf 7986798631)) (lf 3482023))) (node (node (node (lf 10268778629) (lf 1008923970718318603) (lf 10268778629) (lf 10268778629)) (node (lf 12282290339) (lf 963869283820683316) (lf 12282290339) (lf 12282290339)) (node (lf 12396644407632502292496) (lf 8456552548) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8121147447) (lf 8191075027137100775446) (lf 8121147447) (lf 8121147447))) (node (node (lf 14027071633) (lf 10201464856) (lf 14027071633) (lf 14027071633)) (node (lf 11879702701) (lf 112157031759930) (lf 11879702701) (lf 11879702701)) (node (lf 1777753) (lf 1130488178797658132) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 7674737351848366751806) (lf 3162383) (lf 3162383))) (node (node (lf 13745439023113) (lf 116558702215196) (lf 13745439023113) (lf 13745439023113)) (node (lf 4094009373) (lf 128657893703776) (lf 4094009373) (lf 4094009373)) (node (lf 123710025162959) (lf 1130525563401519142) (lf 123710025162959) (lf 123710025162959)) (lf 3195211)) (node (node (lf 8117414155484147122316) (lf 11543543852) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14564237449) (lf 1008922871609426004) (lf 14564237449) (lf 14564237449)) (node (lf 9224435015574619766954) (lf 5534689831825006821388) (lf 9224435015574619766954) (lf 9224435015574619766954)) (lf 3416479)))) (node (node (node (node (lf 1106053) (lf 10470121500) (lf 1106053) (lf 1106053)) (node (lf 10625756950164884619280) (lf 963864886713696300) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1053955576194228418) (lf 1008923971121053782) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 8523702375) (lf 7969687071156861091852) (lf 8523702375) (lf 8523702375))) (node (node (lf 112711552868493) (lf 7526974227183351070744) (lf 112711552868493) (lf 112711552868493)) (node (lf 129204227498147) (lf 12214730806) (lf 129204227498147) (lf 129204227498147)) (node (lf 963886882651390098) (lf 137999850315814) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 893021) (lf 7969741122048971030554) (lf 893021) (lf 893021))) (node (node (lf 46731190542357) (lf 83569595334680) (lf 46731190542357) (lf 46731190542357)) (node (lf 103915996995749) (lf 128649974825018) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564368537) (lf 1130517865746268182) (lf 14564368537) (lf 14564368537)) (lf 3178785)) (node (node (lf 88520954929289) (lf 8265096193911231774748) (lf 88520954929289) (lf 88520954929289)) (node (lf 5570617411) (lf 8265096220299510841420) (lf 5570617411) (lf 5570617411)) (node (lf 123709890896033) (lf 1130522266477199422) (lf 123709890896033) (lf 123709890896033)) (lf 3440987))) (node (node (node (lf 872488965) (lf 1138746) (lf 872488965) (lf 872488965)) (node (lf 3422904355) (lf 94566456541228) (lf 3422904355) (lf 3422904355)) (node (lf 112713566560397) (lf 123152819290202) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 7010438369321756573716) (lf 974899) (lf 974899))) (node (node (lf 1187975) (lf 810731499703140376) (lf 1187975) (lf 1187975)) (node (lf 103915460059301) (lf 8265105215404137693238) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002017000365523092) (lf 1130507969201946632) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1810621) (lf 7969876233336327274528) (lf 1810621) (lf 1810621))) (node (node (lf 117110136316053) (lf 83570937692184) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015642742935) (lf 13691191372) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869901) (lf 1130525562596212762) (lf 6241869901) (lf 6241869901)) (lf 3309867)) (node (node (lf 50031738740763) (lf 1008892085954936860) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042086981) (lf 8634085144969901506636) (lf 55531042086981) (lf 55531042086981)) (node (lf 128658095751330) (lf 1130525566220091472) (lf 128658095751330) (lf 128658095751330)) (lf 3457381))) (node (node (node (lf 13221798021) (lf 1138788) (lf 13221798021) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 12080414772) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989319) (lf 8456699994) (lf 6375989319) (lf 6375989319)) (node (lf 1728691) (lf 7969876226739257507860) (lf 1728691) (lf 1728691))) (node (node (lf 5435957257) (lf 954846689523875864) (lf 5435957257) (lf 5435957257)) (node (lf 12819243183) (lf 100064014827574) (lf 12819243183) (lf 12819243183)) (node (lf 122609976631447) (lf 1130496974353940492) (lf 122609976631447) (lf 122609976631447)) (node (lf 3482023) (lf 7969786166841337839658) (lf 3482023) (lf 3482023))) (node (node (lf 10256777044239291965458) (lf 819740901605031964) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 34638576050203) (lf 14362214486) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 1130512369127571492) (lf 53332690034775) (lf 53332690034775)) (lf 3244351)) (node (node (lf 85837127663780156267462668) (lf 98967589650476) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 963883583311200390) (lf 8265105231896812109908) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7315742763) (lf 7969714090555602108424) (lf 7315742763) (lf 7315742763)) (lf 3473779))) (node (node (node (lf 1253513) (lf 123154631229530) (lf 1253513) (lf 1253513)) (node (lf 1368229) (lf 1008905280094470196) (lf 1368229) (lf 1368229)) (node (lf 14027448525) (lf 8053981284) (lf 14027448525) (lf 14027448525)) (node (lf 7986798647) (lf 7969759134248457289750) (lf 7986798647) (lf 7986798647))) (node (node (lf 1543675923) (lf 918817893578801176) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 116554273030202) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 1130496974890811412) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 7969930293024530235454) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233367) (lf 10469802012) (lf 48930482233367) (lf 48930482233367)) (node (lf 103915929829532) (lf 835684) (lf 103915929829532) (lf 103915929829532)) (node (lf 123160269340878) (lf 1130512369530224682) (lf 123160269340878) (lf 123160269340878)) (lf 3457357)) (node (node (lf 4228128799) (lf 11543707692) (lf 4228128799) (lf 4228128799)) (node (lf 1712265) (lf 116555749556308) (lf 1712265) (lf 1712265)) (node (lf 7315742821) (lf 6124985642184786214924) (lf 7315742821) (lf 7315742821)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 85771236130844) (lf 1597573) (lf 1597573)) (node (lf 123705863905425) (lf 1008900881242652716) (lf 123705863905425) (lf 123705863905425)) (node (lf 1053955576127045770) (lf 117655261184086) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1648379043383132238) (lf 7969732107153134878732) (lf 1648379043383132238) (lf 1648379043383132238))) (node (node (lf 112711552966797) (lf 702645112806801432) (lf 112711552966797) (lf 112711552966797)) (node (lf 1053936882281627786) (lf 918834386387435574) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 102762974726248130400632900) (lf 138001997799494) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105595) (lf 7969849208440028119066) (lf 2105595) (lf 2105595))) (node (node (lf 83418980732527781374738436) (lf 1008889886126374936) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098981675319574692) (lf 128650914381882) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 51133398212635) (lf 1130493676758532122) (lf 51133398212635) (lf 51133398212635)) (lf 3178789)) (node (node (lf 119307817394325) (lf 954848890426392604) (lf 119307817394325) (lf 119307817394325)) (node (lf 13356277955) (lf 954875278705459276) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397716005191888) (lf 1130514570298343492) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3244383))) (node (node (node (lf 1409392645) (lf 9060532282) (lf 1409392645) (lf 1409392645)) (node (lf 12013838499) (lf 94566053969964) (lf 12013838499) (lf 12013838499)) (node (lf 8707800064226900869260) (lf 7517012058) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811059) (lf 7010483405318030360596) (lf 811059) (lf 811059))) (node (node (lf 1695883) (lf 8264952076524132401176) (lf 1695883) (lf 1695883)) (node (lf 97318390243469) (lf 1053942375477100598) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 1103500665089097736) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523604031) (lf 7969786163542802956324) (lf 8523604031) (lf 8523604031))) (node (node (lf 117110136283269) (lf 774704904660156444) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161174) (lf 123159530176596) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321693) (lf 1130500274231050272) (lf 6510321693) (lf 6510321693)) (lf 3260721)) (node (node (lf 85232590957989897410068490) (lf 85769960849436) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 14295867589) (lf 1053954470105088076) (lf 14295867589) (lf 14295867589)) (node (lf 13134604257418382426180) (lf 7674476113383164837896) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3457387))) (node (node (node (lf 1368199) (lf 1106032) (lf 1368199) (lf 1368199)) (node (lf 11611185285) (lf 12080578612) (lf 11611185285) (lf 11611185285)) (node (lf 14027448519) (lf 123153758863456) (lf 14027448519) (lf 14027448519)) (node (lf 958549) (lf 7969930269934786052116) (lf 958549) (lf 958549))) (node (node (lf 9731940489) (lf 112160387203096) (lf 9731940489) (lf 9731940489)) (node (lf 855780697969082534) (lf 737338) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 135804653068439) (lf 1130507969470382092) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227913) (lf 8191327239711350259754) (lf 3227913) (lf 3227913))) (node (node (lf 118209782145171) (lf 954848888547131420) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178115550791936065562) (lf 819290) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825498701911) (lf 1130496976098770982) (lf 69825498701911) (lf 69825498701911)) (lf 3547567)) (node (node (lf 86322065875085) (lf 94564845568044) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277897) (lf 963886876543598676) (lf 13356277897) (lf 13356277897)) (node (lf 7181459531) (lf 7969849198544423469064) (lf 7181459531) (lf 7181459531)) (lf 3424633))) (node (node (node (lf 352267) (lf 9329164378) (lf 352267) (lf 352267)) (node (lf 1450149) (lf 100061598400566) (lf 1450149) (lf 1450149)) (node (lf 123709085556881) (lf 128650914381926) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147481) (lf 7969849206241004863510) (lf 8121147481) (lf 8121147481))) (node (node (lf 10403094675) (lf 954846689926742040) (lf 10403094675) (lf 10403094675)) (node (lf 12148170899) (lf 117656200593466) (lf 12148170899) (lf 12148170899)) (node (lf 53332287332377) (lf 1130514567077117972) (lf 53332287332377) (lf 53332287332377)) (lf 3162391)) (node (node (lf 18143619751945) (lf 10469965852) (lf 18143619751945) (lf 18143619751945)) (node (lf 1432179320012849182) (lf 1032292) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 53332690018337) (lf 1130525563669954602) (lf 53332690018337) (lf 53332690018337)) (lf 3342673)) (node (node (lf 6375596059) (lf 918828888695078956) (lf 6375596059) (lf 6375596059)) (node (lf 50032947060803) (lf 116555749572692) (lf 50032947060803) (lf 50032947060803)) (node (lf 7584194637) (lf 7231790286609372577804) (lf 7584194637) (lf 7584194637)) (lf 702645114081869848))))))
set_option maxRecDepth 524288 in
private def p31620 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb6c1348f7584560a826d1c0dd1b4636d61fb8db69b4703746c18da107ee35aa6d0c23104d1360e06e80af0e5a1b4c3b48d8307ee36a26c1c3cd079e0e4425f8d8307d60fd46d14d839b420fbc6da40ab9f5235848078f7501063e047c790191ae208c405583f71b12036c69f8197200e363481282690e5a1b4c3b483e71b0a0f341e78391097e360c1f78d8aa04b17441f38d84a00f3e1c02e8651200e1da4369872d202209a419485d102c2059c6c280fd1ea5401e807900708ce11946c28d8720471744810c3950799407e230900f1f2a361c2bc8f990976405e6c2900b8ba20e541e840ab9ac240646b882311f0e349406480ab196a034c06b8d3f1b123c841428d8d009e402c365872704d21744809c3e11b09402e041900f0e661dbc8058f951b0e178c291828f08160a8c21080a49f2b020c3468f949fb30e5426383d09f033dd40418fa91ac2405c80c8d71071603147c08fd920253e06118868d1f0e34947c082690ba236147a88d870bc63e646c6901d8a46406e628861518993e067c38d25201e1ca439686cd0da61bcc3b480b31f0207fc69f8d8d1e42401c6c450198106403c6b0868d05b60a7415c838d05420ca4115828504ce1cb436983f107ce1da46c18d85072217441e650178d1a01f403f8d251ae23ddc16d9015805a0a82809cd0f201e02cc37986cd0e520cbc808c68d04ce3e141158d7105b60a827ecc0831f023f64804c1dd1a7d3dd67ba83889f0307cc0fa8d251f02343a7ccc4dd0af13dd67d490091b1235847db8f891ae208c419482670e521b343798cd900f6403c32886471eea02cc0668d3f1f320d02807c68d08aa1164806cd871ea236127ccccd900f63c846c6845b0166032c65a819701de3c847c3805d0d4a1a8c32786471e7208a40f7859901fa3e640b1500b88b6117422f8d871b0a178c1ca852308193dd67ba8f871a4a07fc0f98d8d1e4234fa804cd611f6e3e246b882310652099c39486cd0de6336403d80d1089e02cc7ba8f871a4a07fc6c6807b089e1cb436987690e4e1b2c3b7900708ca119c6c38d850bc6109c1ca8408a00f113c2bc84bb09ba36142e883cea00b05e47e850039ea236b2800c0d502f202cc37786f30d8e1b3436d87031fff0194001814e9ffb0bac0594fe59fca113c65e4ffb811e0b947fcc6e91fef1fa439d4ff5811211740634fe99fd202ca7f9c7d90e053fc63468b8f1712185c5c14fef81b23dfa7f6c7031fd71f643794fe98dea3f9e7a1814e9fcb3f6c65e8fe3816618ac175c6f705d61d0636987409fc3001c1e64fdf8bc634527eec07d00fe348a7edc0dd01aa32f27eccd2503f6343a3e6c08303c21f323a3c31302e20d3c0a78fd50e8d3f5e3b784089fab1f9c37f4fd38076034c0b98fd180ca3f3e0598f7b9ef61b6a386c7c50e193f3616d838a9f97138c0b14fc981661bcc36683890e520ca41334fc79f0a3f1619483889f8702cc37786c70e723f0615182e49f373e6c3924fbf83f6053a0eec1dd1f4d3ef63f387249f771fa43854fb78d4a1a8434682cd05a2021c16d8fb69f730b447dbc23d05413ed63f387609f67112c0ff80b30dde1bcc36386cd0ef21d94237855707953ec63f486f09f5f1bc40594fad85ae0e2a7d5c0b31ef61c5a7c7c3890ca2191c7c74fa985ba0e2a7d3c08503813e9607e81609f47099c7d0c7050f8a1caa7cfc14f00ca3e7637f8f9b8fce1b6a7ccc3e309c53e5e3fd87d09f131a340438f889f2b10d420d4f3b81123cea7c9c313008a09527c8c6d30e593e3e1c58f8d85ba0d023dec7ef0f793e2e39680b30da61bda7c4c2db05393e1e0428f809f0b08c41334f838e4a1b1c39c82e49f0304140e24f7f85ca02cc7bec7391ef71f9c37747cd809a028236bc6d70f993de605c838a9eef02140e24f758ca2191c1a04f738cc60efc2a684b0848b091412386588db31b643f24f7182ba0d027b7c1b503a93db63348f609ed70dcc0978f698cca0bec1904f67847e00ca7b2c6750d813d8e331848d0a16153c09884b29ec31a1436047d58faa190a388c7110f0b1f843c24f5f8f321eb43a847938ff61e4a3a1c7e10e853d76016802f0b6d3d6e0a684c89eb30b6c14d4f578d023d562c287a98fbe1f843d44f5389ba135408744eb874e13aa7a8c08908c60e9c20f4f4f83223d3607e81409e9702ec2ba4f4988ce13742b847558fce1d527a3c0bb04453d163b38f438f8a1c127a0c0bf018600ca79fc5fd1e7b19742e382418d3a1ed43f087f0847f08fc12086589e77119420f4f3981ce065c11044978206125a79bc54908813cd6324865309cd3cce23085709e633c84792479d8fce1e72797c0fd02853cb62a484449e5702dc1134f298d1a2c82793c0ed05e516763b085978fce1de2275c08908c61062272c4eb0c9613922c8c59d0b2e1ae22c5c5910b161ae2792ccbb0a46330a791c3d909c910ce04483a108653c862c98f1f88c215d2219c43308ba106278ec5370d1210042fc8f1b8a4e1a743c98f198ff61faa78bc24305353c563ee87b38fde1eca297c6890ac611542974f138d1214dc200852c9e2314cc2944f0f88f212040634f0d8fb63c2e3fd87f897bb2f745f884f318312f7627b84fd17b93c264be836915d13c1e1b789f49e0b123c24880329e073bcc2e88ed49e03090c16c82729dff14cc34485570916149a340c65b0d01) (ReplayFast.packedGroup 6 0x2ae1718f8701563ea43468fdd0f820aac17386191ad23d446b384590d8e0a2430886170c3d28f67fc80928d971fa4374461f98aa2c9414581b71ff90a267d480ab0d8e187c14446c781ba033c6b58f3119a90a267d4868d1ea2359c22c80ab05120ba439c86c71f8a3132144c68d189a2c74144902f0d8e1ce4176461f8d1a18ac30a8d6b1e623edc66a82a9147918667d48f8705c60aac17387c11fba02ac30f85d10462369c64f86cb0ba202ac30c86110c2e3e047988fb719c628744f280cf1e513e060558da918aa2c9406e8f29836e3f2264fc5d101560a941548d5719c60a047988da91fb6113c3158c9f0c2e0a2c5924c9f8d1a313458e81b70d9b02cc37986cd0e523f1a173c68d1a4234b42e88f511a550aae3e08f8705c602ac7d486a30d3e1a342f182ab1a4217446958f991a6e0b9c1f08c4d191615842ad8c2918c213442cf42e78c560f8469742ab8f82178c22a8f871fba0b8c0558fa906f2327c7c08d6f1f32359c1ca82e7055618a479482e90e721b1c3b68fc508193ca606c80dd1a763c846b542e79f0e3f742f18f811ade3e646b385cd0b92325c2f184550d1a406c292851f1e520a9c1a98fc516421b1c30a873905cd3f163778731051e0a4411781b71aa202cc14080d51961327e3e085e31f0e3f7417180ab06f2173c2e585d11f8a407415582a72036149428f8c9f1e531a0c3608f1906b23ca264fcc9f1f32328a78cc6430d3a3c643e8502f8dde1cc405981b705251b0681786c0a063196c7b6902f8d3a3c643fc501b8d1a406a815cda91f3236da812cce31f3233aa80ec2310bc61b2e14787330d961c9c7e34feb8b823e5e3218f970f613f1617187c10bc63e06346901c8f833e1c7ee82e301563ea43468d5f1a4617446bb8f511f323e046bc8d7f08aa07fc29180b30de21bcc36586cd0ede1ca43e08fc504cd3f5e30a861118a11f0634685d11aee3d446bc845500261034308861718a90bae02780a085c73e1c0558fa90d1a0bac7a88f9905c61f046af8d7f1a4635e422d80811f023e646bf81ff01661bcc36683890e520ca41354f8181ba03546bd83e319651f061f38f8085c70bac7cc8f8701563ea4171861f0bc63f5c69087c11add3f5e03f82311b420a3c3938da58fd21cca3e0cfa901560bac30f85e30a461a345b1461f80fe3e643468f511f0e34b46b48db303fe08c422d8fc901ba03546d783e319750b8e03f8f990d1a3d447c382a3054a0aa430f862b05c61f046968d691b6607fc6d0845b1f151f367f587288f8311542f187cd00fe1f0436687291b420f846b547c18d1a1bcc3e080b30c4a15945b147cd80fe33ac6ae8d6f1b6e020c02780e5014a368421084390e4e369436583931fad187e7cc8f870f9a11542f1861f0f821b3439490251b4235ba812c68d189a36842918d208f9b0aa415282a300fe3e643468f511f0e33946968d691ab236cc6d0804f08b607fc39387290d961b3438586f30f8202cc30f80dd05161f346d74f9988ce3e623e6c0830d1a3d447c38d2d01ca117c0508f99038e36cc22d81ff016606e406c80f91a921f3467f4f958c26312a7c4c6ef0fce1b9a7c0c68d010e0b6c14e90251f6d368e0418049014127163468b1b0c262c5a322cc47163206d44e242eb9f5202ac3228fb71f120bac66b8d5f1aee033c22c8a3119660fdc6c1cd7b146718ac7f84a31806e1c9403482690db6004c363876107990bae7c386451f6e3ea4055868d05d6360c7c08da3055228c451b86131465368e66a8ce3194a368422c87249b07036406a80cf19a232947908da285d70bac06e80cf19cd19167d48f87015619148128fdd2056360c7ed82ea9b07360c798c45d1f29360e346902d1b06036406a8cad195632ec79885e3188940b622a84591b4d360e34686d31ace34ac6d38da10bc61ca458b8c450d9a06dc81346d39b06368439687250da632ec3b490209b071a346908d690bc60e5458b8c45079a06dc36ac76b01661b5437c47258e4a1cb436386d30db61da46c1502b9f5240940418f870156357c6bb8cb308b203547f080e5205603147ca8d79072a0f343b087690d8e1b4c36d872d00d20014134502b9f0e348c7ee805d071a031c194846104d635fc39481ff20531b34813c6f301654096041868d05b60a7415c82849fc33f6c7ee8d231aee35ec65984590c56311c58c81b71b6b02cc37786f30d8e1b3436d87651b073f84034464581063ea47c380ab01be01dc6c18f8107ee36d432250198166401e1e686f3125f1f643b2464580ee24bc35286510c8a0a0418f8c83069a29e26dac05d0d1a193c323862b1b5235ec22c82db07f236d415084e3005a058a7c0c3f705d531f639687a30ed10bae03f8f8105d6368439287290d8e1b3439c86f318fa18ac6d48d2f1b6e11640ff80b298fb1a3463e8b1905160ba2175c07f0d1a35ac6908d6f089e18ac0ff8c7d163202cc14582ea9f0301fc3468f81089e18ac63e8c4716320a2c17487390d8e1bbc39280b31b4206dc6904f819ad636a46d08459200d360e06f80831f5202ac05780d901ba360c7c083f71ad636a46d090078e5a1b4c3b483cd079e0e5425d8daf08ca15e27c0c05d1b6a118479080c705b634f26dac05d1af635ac6d482db071a031c194846504d636bc39683950da61da41e64d8381ba020c3468da31b6a360c1fb8d7b1ad6)) (q (ReplayFast.packedGroup 6 0x328434182db20c60b4c6c98d691b0e1afc3158621164a188c7fe835506a2173c2e585fb1e31429e2918daf01ae116c0ff807d214e42d46bc80b30de61bd43ec87c50e521d64880805f223e3ea46c9511f9b5e0d5c35f8845018e447c07691239b0e44863158b24a23f36bc351869f0b4a35242c08b0ea20335a48588d93071a0ca47c250b183fe42c285ac68d010e4402853c5231b5e035c22d81ff00fa11a41e390b51af202cc37986f50fb21f1438187290eb2447c873838d06523e146b48337214e43b288fc5231b5e0d5c35f911d164a18ac13d8d86a23b0d5c0ff86bf070a148c88dc32b1ad142d606180bf0a46116c0ff807d0d1a418c1508d69005a08ac11e8d59016600ec37786f30fce1f6436d872900ca099c0b5832902c20e3487683311b25408622490209abb1a34150823d216a357288cc4572031445e06a80cb19b1445629181ff00fa43dc81c80cb006e115c85b511384623e2a888cfad1b0d443e1c58d72a2071a3404382a10046440a886cd871af21a9435080e519ca0b3485dc2a92175440e35286a10d1a021c14e82a1018e08f4881510b8796019c884c4bb02d6058a883c025018d44161c58d92a20703941684fb380fa035c7d95101854208f46ac90b5816600ec85a50ff9fb601a287ec68d0bc62b9a87dc64f0c8e0f1c2768d731a1a35fc26386bf182543e66758f311b6d42f66cd8d9519be148c85e50f79afe335c6bd85231e6235e287acd47205a113c0e587c0a1e7344468a90c5219d425635f9094a1e31afc5b450ef8df202ca869c53906ae1a0c34685e30a4614948628b2105220a4c2048ca30d7a0dbc86950ed9a36148c68a50eb88aa3452874c4552071439e3468d911b363d442918d92a1cb40e42918d7ea1c7185c58250619fba438c58481bf01f64182871c3571a1a35fc35f84c70ad94386210841aa1bf34f40e48cf6a1bb05bc03350db884211ba86cc16f02a1435e0b98150898b131478c50d5807601a2869c239046e181c78c50d1a0861862867c5e3081943361a88f18a1971afc29189b0a1931bbc3f386db209d431e1b78f18a18b0d5c0088013037e101414950c38d7e0e0257fc4c70d7e2bfa860cf511b6541160b99044a17f1bbc05946df8dbe1f6439e82eca17b3cc46c950bb86ae276a7bec0b31efa0bb285ccf511b21400e8018db2a16f02cc85ac6ef0fce1b6c03450b380fa359466a803d03960242858c6bf06ae0e02857c3e509cd3e2e7c58268a15b1e8c3968268a15705e47cf508f8d1a115422c908ea153178c6b947d38fde1f4c32150a782f241da175c08f05d61cb2852c23106ae0a8c14650a3951a2da41bd8adea1430d5c1bf509f9fb61cf284ecfcf00d9426e25d857b0ae5426601d8064a12f05cc0698f9e90df1a8c323869f0d1a193c03f807b010234f466b8d7920723d4479884c709da16946bd858110dd42562f18db2a12700f40335091865a364a7ffc58108e93e7e7ff87a30e5a099c00780051f3d3ffe37187071ffd1f363e6826aa11f35247a88d4687071afc1c1508d81660e0c37a908b8f8a1d62844c4530165421e6c083311a1d3ec600a80b31f621b2239bc7a30e6d353611e8d4ca10b1d941e5508380ba133c0b1508185a6357a3b5c75d0ed541fe041868d056a0a7237ecf890165047601c80d30392019c37e811ca0fb35c41ab8d80a0f7021c8314d4d8d1a021c158829e82ef05dc6a650798196023c0338fdb0dd541de07d814ea0eb0d5c14650738a66122c2ab8528a0e301fc146505ba0b602ca837c18502f633b2836c6a50d421a3416882cf20d70b4c15050638d1a418a834c7fd0e9b1fbc3a6504581a607d4108814f1fe61c6a0e0c6a5010a07043518f7701fe07c40458f87208a33b40bf8d06a0cf18ac5c450658eca0f32376c6510c8e0cf2175c7a30dd90afe04180e3057e0baa831c24305b20a82368c7a30da1418635f8d1aa0bf1a743ee87ef0fd93dee7bd8066a0bb3eac10a505b8f8a1bd20bbc1771a0e062c654417782f605dc6564d4d9a3235340b98cc0a0b30e541e546d98db21e1a3cac7ef0f291f7e3f087dea0af1bdc059504d9a4e3e1c68847838fde1e0a825c68d15ce1a34825904ca0ab1a34573505388aa364a828c0850d1a0a7c0168f76a09f00f4034504d8d1a2a52825c37b1715077e04280370072337c67d80ff03be070a824c38b05ae02aa823c2f906f60d72822c17302de33c40ee8cc68ff31fec3fc8f6c8dfb1bf43f486dca087348c2f18d2c9e4b3c946555041800a01a281fc0df1b453f9e7f3903f198e0724665503f83a2072c6774fe799e234740e78cd099e733cc0b68d0885c70b8c68281f31a0d18767f386f50e5602cc30e826ca07b0a3c0598fb10e651cc63f38730a077116422a844f088e1f0481683e31b5d40e63468d791ea235da81bc68d08361f042108037012140d611885d104d940ce7c2826b0ba235da817c7d90e5140766868cf71966406e0b7814e9ff303540678ca49fe31c6c7edc7d90dbd3f262f18d689f8f1a3422a84591ad23d446b34fc581663fb40ab4fb78976131c2bc8d6e9f1f0374059474b8ff61d2a7c0c0ef1e5316641144c9f865e2b323e0c68d01123d4420d8ce3086a36a2363c0d901aa32b230cc68d17023fc430a8b8a85c707d40fd8d1c815702ac7c742ab80720192055cfcd01550a266b485d11b4d) (ReplayFast.packedGroup 6 0x1bbc3f386e7066601f434682d320fe0a741508ceb054608ac01b8399a14e023c1ff838183660052199c38106660e644e7851d0196035c7d490bc8a3b0ccc1c08399139e022422d81ff00fa1a3405986ef0de61bdc3f387d90f461b9c3bc87650f8e14747d48d8121ce13146ca861f217911fe154847e898b13143158d650c41147622d807d03fe0ccc1c08399139e02cc37987d90eca1bbc3f3877905aa191428e8fb320533eb46ca4fb38d1a3d448888b21223a3596044868d0d9a184481946cd81121a34366451d85aa191403e81ff0a3a14841ac83531aca0b543468f51205202cc37787e70ef21bcc3ec876505aa3ecc044868d1b6a17342e48627206711d4238855708420f2c1c7841c8c4f1a0c34686110c4e3c6432d8c8c9f6719148888d65871636524e7c1ff00fa0d5c6b282d52192273a6b2c9cf01ae022402f80c9018e117406a827b1b11273e22d80b30dea1f143ac90c2938711f406346cd879a0f3c1c7855721b6107230fc2a908ba11fe87090a687330ccc1c0839908fe187c06a80cb01ae42f416b89ce8c3f0e04199839908fe022434680c5083e0e841c78f5108b607fc03e80b30dde1f9c36d86cd223217448278d6488ff0d5c34689c287330e047d9839901aa032c06b90bd1f5a273a1ccc3331f661a341c08f510112116c0ff807d01661bbc37987e70fb21b9c3bc872907321b3423f861f20663cc4219845d0836107c2108025071e031c83280ef0ba242cc69d461f88b601f40ff80b30de61f64394861f0ba2368230fc07d0d1a3584315861f191511fe394876501121a342ad84c52066117420d841f004a0e3c063906508fe185c30a8c608d9b36443668d668733116c03e81ff06663ecc05986f30fb21ca43b286ef0fce1de434683811ea21914883911107322c6c88a911d9f5a364288ac5d11f5a358a1ccc07d03fe02cc28e852106b20d4c1cc9100a2231a347a884c52051441e8198da887330e6481451018716358a1ccc6f70f461f1c37987d90e521d9434182310ba20e641368c9d21630ca41c6464581121a3432250339ad6365411885d1071a0ca41365029871636427d9c68d06660d5c4e1c6bf2161210e1d080e30889191622e80f1220e107a262c0890d1a15842ad83cb08de0e3c210841c86670ccc26285cfa0f63ea46b944c58666116c0ff807d098a173c16d82d321ce358c6c085d101aa36d22e7c4c5070244343468089054200c420e8421083e117414e82a31ea2116c0ff807d01661bbc3f386e70ef2429c2e78437013e210c2ad87bf0c8a11cc6b585d11b511efe34686130c2a27140da89c2898b0ccc34683811ea2116c0ff807d1abe35cc3df910d205213123dfd0e50702022434680c50836107c210838f1f664452262c729071a0ca481943338702022422d81ff00fa1a343df80c5083e0e84199907b05aa35d46b8803d01aa42da199c38101121a343df80c5083e00c426282d3053e0ccc864c0d501ae273e88b8f311b110cce151868d0702022420f83a108361474290845b03fe1afc421846b1e6242c403e80b30dde1f9c373868d0112106c2108683036a0d541a88095206e33546488cd90ba20cca421c6a30d421a34222809f22021a3442144c58702022434687bf018a107c1c7841b084243947d984c5019643da3dfc38108b607fc03e910d139e41ec87280b30f7e10cc8648d748f7f1474290852320f635ec35f87bf04f644846b847bfa0f635ec22d807d03fe02cc37b87a30f8e1bcc3ec87650dde1f9c3bc86bf19321a0c346835506a20e642e485cd0c861f5c3e787bf04f635c43158c8b08e217e42f243998c4a0e64311510d81121a3406480d50196035c87b82a10046031c22e8d8920fe339a4e7c68d07023d44044845b03fe01f435f84c5053a0a84018841d139e44060da90b196422c6c3088b24a14f00dc04949cf88420a8c05986ef0fce1b9c34680950b9e027c421c9d3139e18444e445cf99aa338c2e5c5d11b69131635f845b00fa07fc05986f70f461f1c37987d90eca1a3428e85210d06439464c8d5f0ba2320458d862306aa0d441ccc5f5079a0f3c1cc84c48703148c22d81ff00fa173c2e58d790702364c16e90b1223d0e0629185cb1af2173c22d81ff00fa0d5c35f884305aa361c06a80b30dea1f143ac83809087148c35f85cb1af20d5c6b4832b06f21944323833d1509172e2e780bd0a46116c0ff807d05b6418c1698d931ad2361c35f80d501661bd43e287590b960cac1c245cb88b601f40ff85cf0a460b4c6c380d5017a418c6b482db1b261afc2e58ca10a3a1484341835506a20ccc1f08288866702cc37b87a30f8e1bcc3ec87291f1609ac3118235066618a478c45cf8b96148c22d81ff00fa429c6bc85cf1086364c85880b30de61bd43ec87c50e521d647d49100a163035488848439af20d5c35f88451086031c078910c8b9f148c8538d790b96116c0ff807d08be42c405980d51b0e3eb46c983570d7e09ec2e750b18a46429c6bc86f30fb21ca48588d93071a0ca47c28fa91ad142c637a87c50eb242c2853c52308b607fc03e90b501aa032c6c3907f19c9172e291851d0a42116c0ff807d1b5e035c85380b30dea1f143ac85cb1af244746c982dd223f1b346b4511d8a4636bc1ab86bf223a0b5489145cf85122c6a2e5c45b00fa07fc6d780d701661bdc3d187c7017a))) (q (q (ReplayFast.packedGroup 6 0x362467383950a3a35ec1ab85e3164208dc3f48763079a185458e42378e161ccc3b7823684731a3430f8d6a836718a41ab823903663244119868d08ca3d440d686a50d46113c3e08da901163c8487a81ed12ce1efc4b54c9188b206ce119823908ca15d42bd857909760224346841f07420e3c20d84211ea218a40fe807d01661bbc37987e70fb21b9c3bc87650e060f2c6ce803d036636d41998d8508de1f04154809286670224346841f0742009420d86a105aa191406380e31e5906ce11c80890d1a08cc232841f07423d442ba841b08420e3c2bc84bb0c5201f40fe80b30dde1f9c3bc86f30fb21d941e58d9d007a1bc43f486c90dce15ec1188015036611bc81b423983fa08cc11c84470af215d425d857b066632446d38f99099a34546d880fb02f6054437f87e70e2e113c6d78f21042e3522648c62904720d5c20190548667111c2ba857b03fa11442258daf1e4216346a48db1031601b47f88216847318a40fe823300fa02cc37886f30fd21f6438587330ede1c0c11c82371b4e3e642338d150af203ec25d84cd02a205ec6d842a7a056345a148c1fd00fa0cca11cc62900fa07f405986f30fb21d9437887e90ede1ccc3858357046615543418237194208e42bc84bb07961ccc385807d0022004c1cb81b905260a3429c836f0bae3c6a11cc62900fa07f405986f10fd21c2c399876f046e328464b86f30fb21d9437787e70ef21b6c1ab82330aaa11846d7904105260a3413d8d87139e0a9c31583cd08e20e5c78e423786ae07f403e86830d1a149428f90c50bc61024149884105222c842108607001e08bc11c823705461af40dc81c706de023478c8c91192a013c0544c97878e18a403e81fd01661bc43f4876f0e661c2c64b8d691aa30a248894c9786ae07f403e86830d1a149428f90c50bc610241498b170522181c0078231047208dc2e681b9192e431a51ec57b08e919e61e5909b08dd18a60fe823300fa1a3431480891ea2119420d841f084200c41d086791aa20a8414f82d3054611646c28d9d089e00f43e08a3d05c93546044868d08ca15d420d83fd2072112c23d8d7a8cf311942bc84bb01121a3420f838f004a00c47a8867920c60a8416980b30de61f643b283cb1aa2359a33cc46501121a3420f838f07fa40e436a8cd28c5307f4119862908b240b4227845521d23e646d7808720c643ac7908fc70662425c6a4462983fa08cc03e80b30dde1bcc3f387d90ef21d94381862920f635e433c8d771f32119c686857901f612ec266815102f635f233cd07b072a334c230827b1af635c4315847521360f2a314c1fd04660ffc1c08629046607f403e80b30de61f6438186791b6b359c7cc84671a1615e407d84bb099a05440bd8d6c8cf3021c05986f30fb21c0c37787e70e720de43468679018203142bc84bb1aa23e642668d8b1b6a3f0414f4db58de61f6439486ef0fce1b6c115823d04ce0cc486a8d089b17421c6c58d0f02f605526a8c0870de61f6439486ef0fce1ce436d868d1b0a0b94151829f005a08ac11e82671aae0ca419890991a2605ac0b04679810e1a94351869f0d421a3414e82a10546008c11e82d10cf2119c2bc8575018e440c26680e10b5119e637787e70e720b946c24629810e01f40fe80b30de61f6439487650dde1f9c36d868d078e0e646b4828904d209ac1158013000a0ca419882a107a2019468a80c1097619e21ccc07d01661bcc3ec8765072a0e6431480c519a715e425d83ca8c53021c37787e70db61a34150823d21aa35421ccc395010e02cc37987d90eca1a342e883d1097615e406282a104563e2a1c0c08700fa02cc119868d05a6353428e829d05420a8c011822b070211fc1cc8da688ff1a8c34f84670af215d406384cd01e203b42d443998de21fa436486ef0fce1b9c03e8d5719c600ec1cc438180fa02cc37887e90d921bbc3f386e708fe00ec41f8d6919aa0e541c0447f8de21fa436486ef0fce1b9c03e8d5919a60e5401b83818702023a1ffc07d03fa02cc37987d90eca35e46af847f1aee3e6423383ff1a1911fe1ca85d107a2408425d8d7b08c215e21ffc57901f60cc425d8fc4866703ec1988fc484670ccc119862908fe0ffa41fc5d11f1511fe41f807d03fa0d5c23f483f8196035c87c447f8d1a3d446d68459011202cc37787e70dce20fc6c68db5139e36dc798845d08fe33aa4e7c68d0c562c9430b8b1c907f1a347a88dad08b202cc37787e70db61bcc3ec87650e5209ec6d684591ade08c42e8826d107e0f341e783290662001c25d8d1b00ce19e60b581668c530ccc34682331ea236b422c808900fa35fc8318d6f0ba219e47e68d9b03fa18a233cc3331afe08cc06a910d05a63632314c68d1ea236d46d64233866636cc11980d5019636346758fad1b3614746bf85e306ae09ec06b8db707c218866b7868d1b5a187e2e88b168a3b0b4c83f4233866636cc11983ffa092366a119c33308aa01f40fe80b30de21fa438587330ede08cc83d8d7f0bc60d5c8698293001e06e2119c33308aa01f40fe80b30de21fa43998d6f046635fc2f1835704620a4a119c3331ade115403e81fd0166147c2928ca307fe36347be862b0c5236dc11983e11b5908d62ef8f188467115403e81fd01661bcc3ec87290eca1a0c1ca85d11f160f4413589c5046608d433c90cc87ff021c37887e90d92) (ReplayFast.packedGroup 6 0x108421184271b3a338c28e80511aee42940524007836601f4346844b0466001c6cd8d6303fe17440598c4b188a1bbc37986130fce1f643bc876508ea157c57740078466112c0d9807d035a1944323868d03fa02cc37886f30dea1fa43ec87c50e161d943d08aef0976001c07683c90112107c012802f018e0b4c171906087931bcc3ec87650de21fa43b783c7089606cc03e83c9079a0a242e884071abb433c2138cd39abe147466a43c9872a0f246d98c918d7e312a003c44b0de61f643b28aef0de21fa43b7870b0dde1f9c3bc86db03fa06cc34680070112106c20f8421071e11c47eb83cc800f11ac34f86a30b4a112c1e381b300fa001c1e682890ba210346b78d3b0c223ffa003c1b300fa001c00883950792019c0dd8d49041a30ca577c3c715de0f2a119c44b036601f434682331b36358c0ff85d10166312c62286ef0de6184c3f387d90ef21d9423a855f079d0cce66f851d1ae508ce22583c708d601f40fe846901661bbc37886f30fce1fa43ec86db0e161d9464884bb19a608cc199816b0322019c0038039079a174467a4233818606cc1194cd380fa07f405986f50f8a1e8437887e90e16031405f81b3035a1a348308d5d0542131c115883f1a15324637987d90eca1bc43f4870b0dde1f9c3bc86db03fa02ec05f844b036601f434683cb079e0e3c0038011083a019c0dd842102d6071c237857b041a17441118d3a8667030c3288647067a059a119c6510c8e08cc171c33d02d108ce0fe80c5017e01f4346802d01ea03f415081bf03760d5c86f41b3846606cc17180d301aa035c20b8fad19290b8e171833301552c8607d90d686673eb4171c2e303661a346c883331ea2414a578c50d09d1273e3bc84748b9336447cc84cd1a22365c07d81fb02f60e060598fed02a10cce1718233070215e40d9807d1b223e642668d111b2e07ec0bd909c85c708cc1c08579097615d40d9807d06660b8c7d484590b92105c0f9818b0f8302cc37786f30fce1f6436d876500ce001c1e542e386660b8c1c081b3046601f422c85cd0eca1f6437980b303e602ac20b46f988f6106a2e4cd950b1a365a2cec0b30dde1bcc3f387d90db61d941e58425800e01a220bcd951e423512199c2e304660e042ba857b0af212ec0d9807d08960ccc7d48d810c5611d43be877f0fb21d743b286f9079e02cc0db89ce8667112c1718233070215d42bd8579097601f419981b701661b4c20b43338f821672171c3c704660e042ba8579036601f4323864f0b920ccc16a842515e240b417180b31922364c5908dae85c706b40f982e31a8a0cdc1c64c91872a12ec37987d921092c862c6838d066e13a2313c50d0b5110962e48233070215d419981b3084a189a2e4c381036608cc03e84590b9217343b287d90de602cc0f98af11f5a3512578cf212051173622c83c70af212ec2e68aef871e0e544e28289079d271634685cf8112107a2e6c45919a517260d99115070208cc2bc84bb0aea15ec212841708b201f42e4859d88b227141e7859d08e9105e22c83c70d1a1bbc37987e70fb21de43b2846f07960f3c210838f082e0a22212c38108b208cc2ba857b0af212ec03e839507961d843b287e70fb21de4379847508de100421285c9836e02ca212c68d164218543bd4381836608cc23383811b2202ac1198467070206cc88e4381836608cc23083811b2a02ac1c0823308c206cc8144381836608cc23284470aaa01f4341868d070217242e78fa91b2632746c0851f0bc618ac58e8c8b036e0d4c05986ef0de61f9c3ec87790eca11c481084250b9a1b02369c6f30fb21d9437787e70ef20e5481083cb0ba212ec6b085730c5628f22e4c1b3046611942e486279f5a364a2e4c5c921fa0e022e4c23308ca03140d99105088e01f41198381036e02cc37987d90eca1bbc3f3877906a60d64292851f072a40841e585c90b9a12ec2b9857b08ea185431345cf84660e042328467088e01f40d680630b9e2bbc14486d295df06cc062868d0bc62c5c2e891008b9f06cc119838108ca111c062807d036e02cc37987d90eca1ca488082310ba2408413690b11b250e060d985cf046611841c0846508ce111c06280bf035a1a34375829d05460e640db877b0f8317444e78d608ef7271458c439980fa0e647f18d868dd7018c6b88d5f0ba23f821c0c0c503660e0483d910e870306cc119846508c203141c09105086e1bac28e8fad1ae51bae0d98fad19bd10de35186a10116109c220868d15e22bd430b8aee870306cc1198447018a01f40db81b50dd610dc1c0851d221d0e061198465088e0e0466b46eb8466119422383811af110de01b8395084e024437586e90fb21fa43b2877b0cf106ce11986510c8e1a341bc81b30192034c06a80cb01ae325464883571efa020c21b86291f661f047f88f211a92351c69d8f99068a3f046834ff186f2155432886470d1a36bc81582a71ad60d147e0c331192f178c541462988c2119c6d44437846606cc06980cb01ae3df404180d5192a32441ab80c900c61a341e386290aea3ecc64b8f310836352c21b858f07f53ece02f82d5018d18a611984650c513df66738f2119a1325e34682391e42352469d85e30c3d08e66d785e30471325669f8f211b1132463df8f211a7a147466847bf99ce14746bd46298366035c06580d5015e08cc34684611b5e)) (q (ReplayFast.packedGroup 6 0x1c055823286a718ac176423383660e5c11942558c561afc62a4233800e0d4c0d9807d0d1a36046c2825503fa3d4404390631b0e02cc6b086f30fb21c0c1cc85cb1b1a1afc11983fe8b9715e426e84bb099a362a1ffc1fd00fa02cc37b87a30f8e1bd43e287a10de21fa43b781b30ada1afc25d85690c4611b41ff84068733001c04390631ac207f40d9807d0d1a031423382a11b1a08ac35f82331f150d4e00381b30d1a0d4c7d483970b9635842e88f9518890d4e00381b306a641ec1cb825486a7001c1a981b300fa0e6405981fd072e36021ccc6f30fb21d9457784bb0af20d641cbc62b0b950d666c08d611b1a004635f85d11895000e03e800701661bcc3ec87650de21fa438586ef0fce1b6c14381b320fa20e40df80f50022000c07d83cb00ce44246874353800e06cc346839920f63ea412a835303fa05dc6b984650c56364c2f18c4c86a706cc003839920f63ea412a807d0d061a3405986ef0de21bcc3f387e90fb21b6c3bc870b0eca18a4369835706b20d4c64e862b18aa313423a84710bc2175c30b853d079a0f3c33983971e311b4e0d9807d1af90956346907d04a918a63468d731ae218ac62a8c4d0d7e185c6bf902108ca35e2212cd8d098e343a1ccc00703660e640fe85cb0c5610946c045cb8d1a31546268617188d10966b084250ba21c921ccc0070156001c1cc807d01660f1c31485cb1ade358c23283570da60a243bd46298366172c2058d628b9701f42e545c9881636021ccc0070d1a031405f81ad08d618a414e82a1054600c41e3807d01661bbc3f387790b921b9c1cc84688dcf1a3420e84210d7718ac2384629878e1baa2e4c5cb1ac11096062838d065202fc8088d6088170d5c35f8b08879335ec22f8d76873b15e4578857487370e5486742e386ae095658390e31611001e13d800682ef07f40ff8d9a800f3eb400340258f9a02ca003c1b30d1a0094003905304aa42e2003c007004a36540d9807d02ee366c20b846103e615e412a84bb016636443798f990fb234443818b2082ef001c0128d9501e232746b181b300fa1a0c34681ff02ee02cc37887e90e161ccc3b782551b2201847a88d9305c6031c1698d730462178c8678b0718a20a3c205801107360e741ac83530d76181c0dd85451e310b8e3468087215221ea12acd630d1a09520bbc007004a36546b1807d08ba117c6c98d91072a174480c4025800e06cc32886470d1a00940bb8459054e3d447cc834521d63f1c1988ac10c362afa153c4470aea1a348168da901121be20bbc68d08b6116422a90c105c500960fe800700fa00941e480b30de61f643b287030b9a36d40128007079207f403e80b30de61f643b285cd0dde1f9c38b86db0aea15ec2bc84bb0aaa018c14882a71e4216342128f991a0e05dc10b44259a8e36ac0c582132132071c0e58d57057e338a1e4c1b308c218a46b585d116c1009600381b3004a0f246b78d6b0d7e03c4584887d10fe031c1ab9080879307f403e8007004a02cc37a87c50f421bc43f4876f03661a341e48f51084a0d5c5839095161110963468f51078e01840fe807d0b92109481c82d3216917266db8d7f01e23572212c06103fa06cc35f856d10fe15a421280c705a635ec2bd84bb036601f41ff84070842120a212c1ad0d4a1a8c07880e301da1efc6a581ed0396432a1ffc061071e0f5a1e4c1b30d1a0b8c12ac5d1188a312c3098c46804b07f400381b300fa1a3405f80c501661bbc3f386e70db61c7c01283c908be36dc35f8b0906ae35ec3df8d4d05420a7401b8d5b003a00b411582a321320954047816b060e04540e381411a0100960fe807d01661bd43e287a1036600946b78d6b0ada12fc1f98d6c804b07f403e80b30de61f6439480c5017e06cc34685d1160a312c1ab837b0d7e35fc7ba826c800f113c0128d63000e06cc03e83ff0af215d425d857b0b921a3457785d10ec2312c62287e70c26273a1ffc1b300fa119c2328d911b2617441ca90211efa1d8c3f4876e804b113c0fe800708d606cc03e86a30d3e1a3401285790aea12ec05986f10de61fa43ec870b0e661dbc3b2870315de10946da80611ea23e64266829121e616a41ff80ed1abb021c16980c6884b15e425d807d03fa02cc37987d90eca2bbc37887e90ede1bbc3f387790db615d42bd868d08de10842128da70cf3022420d4425836601f42128427219e338c28e8d76804b07f400381b300fa119c23280b30dde1bc437987e70fd21f643bc876f0eca00946b38d69072a357433c402580fa07f405986f10fd21dbc39986ef0fce1b6c2338465036635d46d38025084a101a6bac07d03fa172a003c1b300fa1a340038d9d1aea366c6c881ff1ea2364c05986f10fd21dbc6c78f7c9b3b1a342268449200535d600381b305c601f40fe8d750165365e195826c9aeb1bc43f4870b0dde1f9c36d81fd036601f46cb8d7506ae35f60df800300d135d63468f510dea1f143d086f10fd21dbc0fe81b300fa367435f85690afa35d416990b5080e11b462a4d75a07235f420383db084635d2119c23318a13f5e05986ef0fce1b6c03480051f153df686784071ae6109c28e8cde9b1f1a347a88d9307260f746c74d9d9b6635fc203851d084e33aa2b6c6bf0ad9365e37787e70db610921e4c1b305c71a346d686bf18a2312c119c61118a9009605d80bf00fa) (ReplayFast.packedGroup 6 0x1bbc37886f30fce1fa43ec86db0d921c0c394811f07921b366858cf51f6e43621e4c085038a03fc07a8f870462005401c8ced06623e1208fc085038a03fc7c3811e86b31bb408fccf70dce3432003c0030c321a340038d27209a02140e281df005e03fc67d816f023e01fc2f18d93083e111c22e84650dda366c1018fd0823f001c2e482d31ae5001e35186a10d1a0d64003907b05aa1b341e4864508d6022420d841f10863eca003c35900061a34003811f01123d4420f8d2b005e071208fc00706b2186432886470daa02147c38fa7038a1b341a281c701ea03fc16987050af212ec43d85e31ad2369c68a8cff099a0cc401c816f1b62054c37f87e70df6047c24e83dd1b3d21ee7c38d791a1a08043e6470585a602140e280ff01ea3e1c001861903661f3481c85e11ad2345467f82310d7e0cc40b7814f0e0a1f143958ad50c2209b23e6c085038a03fc07a8f870c32020422a85e31abe33dc686816f0662053c38287c50dea02cc06980cb1a7a077466b46d580061a34695864500c2021c169829d05e2031a003c35900061a34003857909761b541fe8089083e00c4017838f1eee3484173845907a21da43d1872d20d6000c6d08d228dab0d640038579097615d41e386470c9e1b547c38af08dab0f1c81680031a4234b432285d1072a35341e88d1f0ed208b4856400786b2000c34681b3000e0ff4044841f005e0e3c7bb8d3705ce116435f83cd111a1d943ec86f30166032c3768f311995001e32383c706b21864328864f000e1b547c386cd068a13b416986f90bc60a246d98d150d7e1f3236ac0031a5e348469b864501e21afc2e8808705a6222c0634007878e40b400181b306b21864328864701ae001c0428f87038a1b341a280f501fe0b4c37c887b00fe02cc37987d90eca2bbc2638fde800f035c1e3902d0006348469685d1000d1b3635286a30da9191600190d086b309ec1ac43c980061864697864520850d660018359107e06cc06280bf0c321a343668a311f0e071401680f501fe0a841e485e3157e3d443228da8957f0b8c376845f1b4d28c6697845f1a5520fe06280bf00061864346846108ca34bc6d781c50bc600b41508d7a8d9b191c1e38359018a000c32786cd0c8a34bc6b58db70ba23e1c35f8d1709da1f362638c268d9b000c0d980c5017e186432886470d1a1b347c381c5068a00b407a80ff05420b8c06980cb0df2178c6a481dd19c91be66bf88390f991b3622380c5017e000c30c868d1a4234b482180810a3a0a84665822b019620fa1acc0c5018602fc00186cd06b206cc55f86f914612afe00186cd06b206cc55f4359818a030c05f861908fe11941ac85e31b4d2afe06b8447018a02fc3468a311f0e071401680f501fe0a8417183fd1ea240e46b38d1319fa01fc198816f1fd10b8e223861905c601fc05986f30fb21c0c2f18d691a2a21f467f42e3888e031405f806305c6357c6868081066202cc7f6901c9463035c22380c5017e000c30c868d1a563d448218d2d1a9a147414e80811a3e332c15180b30076109c7c480928f7f345467f807f007205bc7e846cd8f7e09ec30ec0c50d1a02fc0e2802d054203fc07a8f870c32194432383450d9a119430e89cf8402345443fc5e31a19187630c861d107217447e4487d8662406a30ec0d7088e031405f80071ad20b8c68a8cff046201fc30e46cd9f0e19443238345078e031434680bf038a00b415080ff01ea00bc06b846b088e000c30c864f036611a4276841d084221ec36690fb00fe02cc37787e70ef211c423786111896157c606487b800606cc6bf8d6f1a36340c03f85d104621876198816f0c3a2b42366c0d70c321b3441c807f01661bbc37987e70fb21de43b28d64907317446af46cd81ae1f3403f86cc8f9b357c68686bf06622b423dfc27b0006035c22386191a4217443e6904308ca34dc3df8c908f9b000c28e8a3119951efe0018d210ba20f1c06b846b088e06cc2348d370d7e2234366c0b30dde1bcc3f387d90ef21d9436646f99f0e071401686f88edf131c86c46f98ca2191c19f82728dab02147d381c5004203fc36a80c68ddb000c06980cb01ae352c67381dd1a5d1bae26390d91a011b9e01c90dc8dab038c07681f08da70f2c311cfb50db51726001868d1a4e35cc042823286b3000c3468d2b046635da171c0030d1a34b46bc8233a02a07120d9c201040a346c7c38d36800f020436a90208007000c0558fad0007000c06b80d501a606cc1198007192a17246c6400784f608cc0d9800301aa032c06b80070d1a1b4c66f8f311b26178c5b142a79ac61a346c885d1188908ce00180d50466035c0698c950366032c0039117010635c48318359202508ce00180cb066609ec36940078d1a36246ca82e30f7d000e00380ab0366188c1ff800308b608cc34690531b363d4422c82a68da706cc314c6ed2145188e001823303661944323868d08b6116422a90e9010e418c2f082a71ea23e641a290a31b25178634690028007001c05580028b9712ec2bc40038466172c03e800301661bbc3f3873903661a345b18b690c260bb22e6c29f05463ff22e5c1fd03e6105c0bb43ff86ae2b7a001c007015608cc0038d892026001c6c081fd00fa02cc37987d90eca08cc0d983ff20f6000a1ffcd8906b211842e64003800635c2119c44f04650e66346900c8467)))) (q (q (q (ReplayFast.packedGroup 6 0x5be0d986510c8e001c1a2868d02de364c6b18d911a2217442f18c9e82df191c0d990d10ca2001c1a2835702de35a468a828906622a020b7c1b321a219443238007068a05bc155846103bd0aae323864f0739077e1ab81df05ce0aac53f42e785ce0ba61968d0a85cf1a341988d1310fe187a155c6a30d421a34541840114fa09561f8843a83bf000c3468cb11f8232a20b7c3570ca2191c1a290a30a4605ba0d9d0d10ca2191c0038345000632cc6b98d791abe3434198845503be0f1c12a84670af212ec14883e3000632cc02d86a30d4235ec0688cd7010611fc0d983df087506ce024808301d206ca12acd7f21ca1afc56041df99321a0c3468d7710722a0455e8ad1159a07061aa83510a4a147c35e80918bbe175478c4007800e4344141809083670bbc052418587ee11a20b7c5e30c410246001868d196232dc65d83570bc62c1c7928f990c3e32e2032c1970a1a08a201cc5230c51001e00182831965000e00380ab0005001e7d6800380061a3400380391a4e360482680851f0e07141e4802f01ea03fc0328d931ea2107c20e8d91018a111c22e8465084217246cd807f04060ba405940658102000c01c904d1a4e02140e280ff19f605bc7d381c7000e0f240ef82ab0dba1fa43748065040607d46cd8d45082e077466f8427012101960038039000641346938085038a03fc67d816f07920aac36d87e70dfe1bbc04080f5016605442238453097615e46cd4039800e000c346806501123d440c2805f20f600e405680b103ee06cc23285790aea271420d86ed09760e3c2108f871a4a34ac68e8593079634bc3b085970d7500e63468f5101120ff400186470c9e00e41cc8d2b207203547c381c500fe00bc20f841d088e11742328421016636a42f084ed0dde18ac12a86bf0fce30bc3bc855708e500e63468f510112191c32782e703823e9c0e283c9005e03d407f841f083a111c22e8465084213b401c82e9016601fc03d8d0d1afe335c0ee886e85d31bbc37987e70fb21de438186bb1a2e1bac6db4039838e18646c68d0f084a33e46b886bf15fe00e40b7807f051641e450b809f19b107060018d251a0a3f7406a845901661bbc37986f70fce1f643d187790eca1f1c0e089c5071e0f2c25d84c70af234da173c0031f0e34947ee80d508b202cc37786f30dee1f9c3ec87a30db61de43b287c703822714017838f074234a401e910a8383000c22c8d2501aa11742328d2f1a6e131412a41858d1a01947a88003030a02b405881b308ca15e44e286ed09760e3c1d08f871a5234ac01e86d300d10616003868d00ca3d4404483fd000606141cc8d2b1ace03547c381c501fe1bea0c2c00700ca1a347a880890ca2191c32781851f0e07141a2802f083e187422e84651a2e35ac6db84ed06621afc2638aba830b0ff40018d251a420b9c22c80d51fae1c9408fc00b04d1019630c806520f619147c389cf00ca41ec3228085038a03fc00383c91f0e186408f8063030a369c68a8cff1af200e40b7807f1ef602cc223844f08b6186c6d78db31e4215e426681a311e50616032907b0c8a02140e280ff000e0f247c38081030a115405941858c3241ec43f86ef0fce1b6c2f186e719ed019608f800700061a8c3508065010a3e1c7d381c501fe061410081f70366343c6898d151a0e119c2bc85751e420774266821b1a2e11046648d190c56109c83788f8830b001c08f8065010a071407f83c91f0e1c14003811f00ca1f3422a9051010202140e280ff01ea0f247c380b30de61f64381818501023f0a0c2cd0f19f221f46b04065800619146928d2d1a563484040845500ca08040d98f991a09019606a80870006186434680b30dde1bcc3f387d90db61ce439480651a0a0cc401282670c2208ac2e6406581aa021c001868d00ca00b407e829f054233bc15180b905560ba40b5817f030a18ac68e8d351e5234ba032c061010e000c0e0909900ca347c01a803d047a00cc1cf8d28838301840b5816106524104133411f800e186408f907b0c8a3e1c1e489cf0c8a02140e280ff1f0e0f1c81686cd03821efc6bc41c1810a071407a8f87078e1864323864f010221fc05986f30fb21c0c1ac85790aea12ec274858f038205421acc08101661bbc3f386db0c323e1c04281c501fe11842f183588d9b191404281c501fe03d47c383c7205a1864366808101661bcc3ec870310fe178c67b876f1afd1b366bc8d1519fe36cc03f816f098e0e02171cd870bc635c208fc3c7000e000c43d8f87023e06cc376861d107d047e003887b010a071407f80f5005a191c7c383c9078e193c171839d000e21ec0428f870792071401680f501fe0b8c1e3902d10e202cc37987d90e061b34003887b1f0e21c404281c501ea1944323834507920f1c816811f0df23f0c82848718c9e191c1e384ed010234546d98289098e21c237ccd87210e343c21280811f89047e43d80851f0e0f240e2802d01ea03fc17183c7205a047c37c807f1aa10b8e34680c505420b8a43dc3c7205a000c6928d2d1a42174443d81f7036634747908d2f0ef618ac1be8c8490f7174404080031a4a0354421c32b00491bee68986fb19f91c166b48d1519fe1bee198816f1f3d1bb600186470c9e08040fb81b31a0e15e42ba86d58b1e13a21e4c0d301aa402488b411f872a11440408085038a03fc07a8f870166) (ReplayFast.packedGroup 6 0x36411a8cb11f8e08e42ba85790a1a16a47d5822a847311845198d6a846b036404381fd00fa1a8c34f845501661bbc3f38717046a08dc2ba85790456189a11bc0870d1a03147e1829c846b07f403e80d908aa02cc37987d90eca000c11a857909760a446548f99201632e211ac08700061a340628461053a0a8c7f2422b8af6037c0248215038e11ec05141bf8aaa07f403e86a50d4607b40b780c50aea15e42bd84bb037e34ec8478cd1019e02cc14886f31a0e1f647cc87652016351a0dfc1fd00fa03641158cd5039606fa115c1fd00fa06fc0e58455052202cc66486f3204a1f641ca85d10eca0f420dfc68d078d024611581bf05d218a40fe807d01b2115405986f30fb21d9401c83e70a3e149465184550d061a346d683950ba20f445728b87170219cc1aa8351012108ae0018f2521e2330a0dfc0391a9d06f634f81fd00fa000c3518cb51ac234fc80780391b1a06f40df85750af214342d4822b07c6191c3278d8509d2174480f8c7d1b2d08ae043868d045608b414f82b91aa506fe23084671b12361414483950ba2401a0dec1fd00fa336406680b30de61f643b2816f018a15e425d82911a1e3e6480b416f810e1a94350868d1f720a72008c00703fa01f416f82e302de0a9c02d80110106037c063844708c2119c6c183570472095437887e90e161ccc0de800f046e06fa0dec0df0092020c35186a1051a0a8c0de401182de001c00884610aea15ec1ff4011800e1a7c35286a303da08d41ab8adf02de1944323801106ae07f403e844708ce08dc3f486f1051208e611c8da8846b1a9435082cd0d061a3464c8d3d19ae072c1e489731276256c4c0897b0a6614942fd836706aa1af411a42a7800606ce3468cb3030b178c1ab8ae682df001c0c282a707320ccc0d9816f1add0b8e34682e320fa2b9a153c2a705d106166af82a70309102e06e844d01650ffe35286a30d420b340f683c907fe102c1ab8adf0d461a843468ae708022b6420dc3eb0885102e00190bb19490ffe1ab8d3f19b2072c4ad43c983fa01f43468d7119ae34f40e580cf078f08544bd89730e3a100c82d439d8dea02ca153c00703fa01f43468399073a0d5c1e386290a46353c06c8ae7080602cc37a87c50eb20a9a1e3c0391b190e76045846b21ee18a21ccc6a50d461a8416681ed07320d5c1ce8adf0a4642ec675439d9a7e33646c681cb0a4625821ccccd71a7a35fc0e5852312e50cce0018cb31e4a0ffa174c0391add0a9e19590a084ab11247c741bd84aa02920d9c0df03fa01f40c2835704620a9c37887e90e161ccc14682a31b4606cc0e381bd037203ec87642a7851236246a58db701b24222144c4490166037406d8d3e8367012406f808300b61a9435186470d42193c6d180a503d610ec07e819307de0f7c7e541858d3e1a8c2d28d3d1afe35ec291858116b900462ba85790b52133c1a2801082df148c20540238a3216a2008c6a50d461a8422081ed02de0d5c0088185066235ac69d802319a906166838d17004633220b7cd7b1a7a357c66b8d0d084e072c19889528047072c213895c80231a345418a7f080229f2003c003002232ac1f38007010e1a3416982a10046000c0088cab01d2031c6908d2d1a4e147435186510c8e1a8469585d102de0d146828331030a2b4422086bf08c234da0b7c647002234846968d27000e1a3404382d30542008c28e86a30ca21a841538359067a110419583988023000c0088cb707ce001c1438011066635346aa80411ac6414c6c9807d0d1a021c16982a1045636441ca85d102de344407d81fb002a1b243f486f10ec602cc7ec80d1019a105c6cd416f9ac636442e88647000632dc00382870666364c346808705a60a8401680230a3a1a9435186510d4206cc19e835902c211046ca8193032e109c0f78fe71315004603e80070d1a021c16982a100460a74151851d1a9a07f4008819b07ce000c0b78cba833703c422f80c682df11540b7401183fa01f4003868d010e0b4c15080230a3a1a8c32886470d4240b40cd8345002215541ac844105d232846b48d15051236bc6728331157a2b345408a9f01a20d44148848b1e390ba635086a30a3a11041cc82e90d421a8c22083311a2e33246898427086e17441bd8bcc87331474143868d030a0e7466983991ad50616346818515790e7634685d11b52338c1ccc4271542185c5534185959a100454f4011800e1a3404382d30542008c6a6851d053a0a8c03e81fd002203a40c280c683bf0d541a886bd1e3100468168003197605bc1ac80108337191c81680070d1a021c16982a1005a008c14e82a30a3a353414386a50d46194435082a706b211040ef80e9018e0cf40b081690326066c0cb856f03de3f9c4a8832b19a635b46b58d3b0b06261c213911a86b303c4173c461018d0a9e003868d010e0b4c15081b30023000c6588cb91e4a004466141df800605bc65d41b3805a008c32886470c9e0cf40b081690336138a0b7c003197a32bc6528041084e0344049c6fd0125001e346800721a207f40fd81771b26358c6b98d111f32178c6c882a70ba206dc58b4007800e43440d9816f03be000c1f38cb683bf194432383450d1a0d5c0ef8d691a2a08c407d8331150a2a0c35f86171b6609b423385790e5a12ec3d1870702ad077e3288647068a077c155c32b05d1077e1ab868d192d)) (q (ReplayFast.packedGroup 6 0x100e3f8869c87ff1f5c32143d78fa2190a00ac6cf00290f263648014878f1b1400a439986ae07f41bf439781f63efa1aac68920e50d460438f588667022420c40a9810602a2052c08301490c8e3328322864b199419243278d1a17aa139c05f04e50a8604382a08537021c14d429d810e0a72190c0871e2d0a7e043829e863f198c25942ed8d1a17ba0b3c05d02cd05a602e81688147020c05140a181060282053c083014d059602e816482c701740b142eb8cc612e2174c66309690b8e33184b085bf198c25b42b98d1a17b2155c68d0be10a9e34685e885231994190428d8cca0c9a144c665063d070e04281c284f3017c78040038006330212ac003195908e60018ca4846f000c6554235800632da119c05d03223e92115c5b30065085607e816180ba05820f4c6c30d71079e0f486b703cd084606c82e481670cac05941df9fee1cca0eec32f1f0907162c98f328383163c11241bf80c20f5a0dec7a30eb506de06a90aa816707f485080b31f0906ce1978f9e81671ca43ec875681230cac1968e7280231d743b9400780061a9432886470d42001c7c38011067e18640488cbb1a2a424453d80b320f635e414589d904ea0b22059c0071f0e024468a90911b2608040018cbb010a02cc6a48fa7038a076c07a8cff0e8e0a046ac40b3812200446c38d690ca2191c0038f87067e34548488d93153629ec41882010c3203640598d7920a20a8c30d8fee81673e141458f828123186404881b7000e02cc0ee809119be3e9c0ed8cfb007e06b482680111b02000c65b8085038a00b40e380811ac60cbc0d98d7320a20a0483641b3819e3e1415482ea8123001c7c38011016607747d381db0ca2191c19f86192146100c20081b3037e06f4108832d012106fe35286a120f60b340408d0f19da3324686803f019e0aa44fc89db06fa024a0d9c0070ca2191c7c3833f0c32004405981bd03ba1a8c35082ab03be0242059c0070ca2191c7c3833f0c3200440598d451b0206cc6b181b7a0f642a20d9c1ad209a07d40408619065e2a3453d84031fde0a8c14590511ae502ce0038011036e020432886471f0e0cfc30c90a3080606cc83d8275037e3ddc10086510c8e3e1c19f861901ea03fc10a80b31a72070467840b384020cb405942158402354c67c81c1865a1d1a0dfc081037d06ce0038011036e0a040e040b381b23dfc0598a7b0de60a2c3ec8cf70e0606ca108c6a30d42077e20d844083833e1c3288647068a020430c90a3080610140df8085038a03d407f81c11a7634e46788331045a011413380150da21cb20e0c085038a03fc7d381c704023e1c0e080d901663dfc37782a30fce414438b821102da33cc1528cf68383358467c8d53210e08b47d181b2837f3e1c6838d0f1a1207dc06c8f7f05460a948288d0c836f000c65b81b7037b02047d381db038e07747c38003196a32a47fc8ca5194e080401f81bd011e1ba43f486f104aa02cc65e84531e42330a0dec00305460aa48288cb2836f3e1c0018cb50d8e32a46568201036e329c07b816d00063e1c65480811f4e071c108871b0e3a1f643e287030dea054405984bb088e114c2bc8cc2836f03fc7bb41b381ee05b40a74177805e0f12048c091214500460038283002105be07b87468123100454340118c320214001868d1976178c65982d30465001e0018007002209f4655403980620f12008c03902de00e46c9800720f635cc00885e31b021a348338d948073001c83d868d00720242032c159021d00e6003827d007100460038003002201940018cbb04f2001a032c00704f200e6001907b0365004613c8cb6800f004400380391a4a28cc697403980060fdc6554011800e000c03e8011196e364c6b18d810072081c8298065082e0374315817704aa1bbc37987e70fb21de438181bd02d6065c688832f20ed05de6b181fb1a223e646c883970ba206dc3bd40659b02358c32886471b36148c19e806502df000c1fb8cb680cb366c0bb8003196e039c03e8d9508161bc437987e90fb21c2c38180651a2203ec19781bb029e071c0b5822080cb039c02d86a30d3e065c0b3822900ca167a01cc011000e36040018cb700fa35140f980d920a602cc37787e70e720bb431583f71b29004603e8007000607f400880391e4205bc65d8d871b5e113c06e862b01661bbc37987e70fb21de438181bd02d6065c68a911b20ed06f60738a3d045105be003801100723c84328864702de0cf40df862b037a35aa0dfcae9171e0dec54b41bda096184c1958a9a82df19443238d61193605ba01cc6510c8e00e46d986bf067a446c54d40398ca2191c01c8d6f194605be19e832b2146147c292868303be412a008c69f000e07f403e80030d46004465d8d871a9203640de8087037e36cc0b7808b038215d42bc850d0b5208ac38e87c50dea40ec05941c1888e08da0b7cd871a92036403e86a50d461a3467281ed02de072c062898112f615d430d857b20b906fe0018cbb1a9207f403e845b0d7e02cc5b48aed0dde06d43f38717042a16042bf8daf07ea36c20dec68d012335e41ab8ae715da184c5744011800e00440de8091037e08d46498d3b0ca2191c34181c11f320d1468390a320960cc4292851f03bf177c2ea8a7b03be2a6a0e0cc931a761a0c3468d470ba22d845728b8703822e0211ac08703fa01f400186a30d3e) (ReplayFast.packedGroup 6 0xbe4044808300f20214399835d1c7638543a8803f03a21474746884b1e7212246e8852910d2032c03384530aca3f3a553caa71d192b062998083010a122427e84a11d1e074470b4861817a0e1c4308ac1159a0dc4410860510ad2b06013816110c21ab4560486195fe1aa44304aff8112001c3628aff004e058435c85f315832b0409b8acc9583214411981110d8a20dc41988170cb61a2c1b48539109612245828ac10f0d2c162d188690aaa0dec3134aff804e0064332866302912186044808710d2218415c861310b92bc674f8eb3039638ba55fc37b10d11b1641b802702c205a40418085157e219458286c515e21aac3568afe960b020c04286b30d6a2bfe0f6823303dd2bc604480071ec6021c0428acd0cca0dcc09782910d722bbc32a855105da2b04423885110ba100476e8ef506ae3a92577c083010a152c10d81ec959b20cc1a488289583215427e884a8db31b642504abf810602140ca819903cd1e1e3c38402957b1f4424f4abb8cb61a043ee87b3082e18e42e04aa79c76074470a4aa18392072c6fe4a85839e386a540c55b107529fe0ae848d05c60f74274424b8bf60a2c205874b06b50926124824b0cb129f63ca87a70b0d28f603f905694671f541ba80a29463163c2bb49cf81e2120a4e2c4552015262e07d838092bb04cc146456b8afa15aa446c0e3056a0292445c0ed018d21fe16982b1047a0a6a43ec5fd0d311fe63fc87da90f70f4c019483f80ba20fa438c427084637fa39cc739079521be703817b1bdd20fe03084e4907303bc0708e049063122478e47fb8a3e10623fbc08705b6031a3fac609064d1fce02b803283bf0b940ef9070851f08bc152828e8fe304140b447ef85f60dcc14847ed9e1a3d823f5c551013e07c23f4c32d1ce91a662d685c08d2b121c27884a08d271a6434a86930b5a3faa3f3c12f05211f862a382e2829703fc0e141458296006c0a247d981ca120a3ebc4050dae18b23eac0e501491f4625c84188f9f156c3e6c5330b0d1f1e3c187b30b7e18f424f47c585f61e923dfc67b067d1eee24682e88f6f01dc0d547b5891a0c7a3d6c2fb06451eae28982e28f4b19ec0ae833e8f471e143a747a1896e10623ccc67b02ba1e4628884e68f1b19ec0ae850b09cd1e2e3cb87878f0a12823bfc46d0bfe10ba3bdc13b05bd1dde27e84a1093e04441d981f1088a081c23585888ec314d43b0421d843a031a3bac131063d1dce08d81d68edf144c2cf470f8e961c3a3b6c40b05ee1d2c1af4765a0be1a023b1c2f706bd1ca609e828c81231ca4048832f1d9d1d86244852c823f1da44978f91023e409a3afc08301c2031a3aec6b50d6e10ea3adc05101450e161ab83848eb319e42e783a11e591d5e3ac81fb0ead1d663ac8e6504063a823acc20103fa081473446f381de1bca3abc1ff03fa3a023a9c0d7019603547144623879a188c03442e781de0b9a3a3c4c70c523d140ab437fa0ae06f41bf47458a9607c239cc62300cd1cce74e8e4f039e38b2396c04901451ca60488e7c8e4704140e147218c1a110a374c32d029d169e28c85a18b4e1aac2d0408f811e1ba4109471d8216070a267c16102d2133c0d5422b8b6a08aa38bc54f0d711c56076822087530eac1d486588e270dcc144470b828e153c0f647058bde1e5c293470385ae0bca37fc22d21323e6c13346fd85f60a2237dc467037d11d6372847308e91be630482ec8def017406346f5806e019a379c593044d1bc62a686b883730d5c0fe81b88bc30b5c1ac4257845e0a3c2f082568ddf050c0a5810105111bb6284848d1ee51bae07e81688dd31b2c38c46e780260f3200acf4300290b1616282c30d711b8e26381568dbb0e7c0df46d389ba06fa368c4bb037d0b2e11f8262858f0b2c35a82c68d9f013c07082c303c7078c05046cd85722d12364c6090d711b1e01681070522098a111c0ef04451b1605e838687470e941d186588d8307fc2ef439780ce3e741cb45e18bc21cd235ec0cf00820abc34e46bb9f221b8c03446a182d601b21a1c1630cf60cf219dc33b0c9a0d0a34fcc7d07991a7603d8ffa812701ec04946838d0a1b02323c1f51fa5191603f90748c87035c237439b81020e6a2b6c45b0ad918a62298fd8823b03e408e46278d0a40c2310c07b20f1066e030819a8c3f1a2c823461d8d0a3d922f2c6870bc914ae344852a8a4f1a2429345c38cba170a2e2c65d0b8906e603e81b8851f01fc14741bb80fa06ea047c07b011d10260408408880f0204203409580f6025218ac6610629128e32f84a2894f197c25344a58cbe1292250c65f09410a4e03f8292881b0204206435b8d160d6a296c6890a5914a634485288c331a2478843618d160d821afc68b06bd0d76345835c893f197c24f45f19e0e25f22e3c65d0b8d16fe32e85be8b8319742e045ef8fc21f522f6c7e10f1517ae3f087b4882f1fbc20b45e98fde1dd22f0c7d90e45177e3f390be878f1f9c1e345cd8fce1db22e4c75f0ea5165e3af87448a4b1d7c38a451f8f5a1eaa28ec7ad0f3113163d6878c89731eb43c344b78f5a1c4a25ac7cf0eed12ce3e787b687af1fec1eb44b18ff61eea23fc75d0f4911ce3ae877e88d31e8c3e344378f8a1e82212c7c50f21107e3e2871c87931fa41e4441d8fd21c8220dc7f70d3910663fa869c882f1fb434e440b8fd61a72202c7f30d39))) (q (q (ReplayFast.packedGroup 6 0x327630284168f7332743dc4e0f8912121c6084d9f9b3e25126d9c36d1b6536c62a18db0975b14d42a08bac9c170dac1298f3c9bd3180c1db8a3c9b93044418a4dc3840e16826e0c3b70f8d369e1b58da6975714d42a0853b175536fe07080a09b6f17ec4f74db58bd61a62253c4a70f712af627e8a74947b197c55e40f781ee28f26d9c36b127536c629d89749b5f19ec0ae84e69b5b29e45304dab809e02a2664c3ad199136a627984fd1829369e1298d889b2b17dc6ca4da3876e34426cfc36f13ad367620185eb1a212efe1b589e894032efc302860314012efe5158607177d36562fd85f913fd261e59f853f12dd260e4c38d95130614f44cb4d958a7e15145cb49878a8214ec2a18986930b26146ca4d9b934215145d04d95965215144b74d79969235e45274d9392fe35566aa89449b2317dc5984d8f9a223c5465a49898bf217dc4c444a78972129a6c6c66d16b5362e1a48a9a8fa31f4425349a589e626926c4c6870b5e17dc6c3c2410b8136161f98cf69b070d344734d818ce615843414d7f8b9e11742224d4d9a9a25da2c3c5870f531ea43404d7d90c60d244174d7b869a23826bcc349151135de1a688e4951b0d245464d75869a23b26a5c49300651dde2a887dd0fca1e0c28f87769a8b35146a54d73894a12e43dc4d718a1e138a6b7c6530c92138a6b6c47b0b3d35ae657848909fa1e2a6b4c7a103b1359e2d685fd154d35965c486151701358e1b6897c9ac30db44c04a798c26185c53c4caf891232ba24bc4970cb1357e24a8658982f158460b4d5b8236046444a4c6398c6156c62747258e4a06a23b1c3650ec5356627984a109721f9465a4d578fca1a026aac34912a1354e32d865f14d1354634284170fba32d26a7c7dd0d01353610688e89a97291c1b489449a93293c1b6896e9a8f090c16c82a091fb13dc47e476d86ca1a2c3b64d4586ca0db44ad4cad86922a5258bc5431959023e066808e8d8f03f4363469d819e1a72583cb17160d0d4e06e83528ad711342b5473b8a161cea3a3c2030e8d347e1b48d1e9a7f03b41144aff8a6a2bfa65cc66319711ba616b888a8adb0804374439b88a20e6a0bfc2050ad904760bf811c8f57151c3d544078892101a67bc55119ed1f9e1b987e68d2b14ec34a4a3381ca28ca190c2d9064134f60cc8f469a7717443114d3988ca19e23e0c50905c51ce63e08001001a1ce20f1c0e103c534de32b83408e4b059c37581aa814f039405346238c461c9269ac17900d534be118826c9a5b0d9445c4d2b80a60522694cadb06d225ba5e7c36912e1261629a898497832a145e085ff0bfa2efa5e0ca8518e2180c5e74a858bea17e42fb8bc0930b150c2a0898490d321a474f41d183a22a147474d278a8e0c7a692c5fd10fa17042d78bc6979730041db8bca8c4300dc310472d81be1cb2691c04b01fa064c0a14d2181a2113c0494d1f8a723dba203c3930846101a68ec10d1eed346e0c480d300cd346623285749a2f18242d98413054d345611d82729a270144050441d9f26107417244f989ea13e427d8bf29a23180c2df42698ba209a2687c55103e134362a682de9a1714d4244849e8ff71fec2c44d098b1a15c251ec1f501b20e0239bd0710e6e28f20e8c1d10392385a1a2c67b0689341e2b3847f0e1129fe11682668e7719ec53f441d883a1cea682c0410125340e6f484291b7d2b3629a8acc9a030f5c3ed4cff8b5e17dc2e04cfd8ca619242744cfb8b5a16fa67cc0371fa133de306809f0889262e0fd898a99eb094c30285c68c47004c002862299e714cc3414cf18bfa3282677c487093d33b6030805d091a13a2675c17d1b91339e0ba8dc099cb37240b88dc299c706240c181791c69337e1368fa102ad1fae1ba87ea99b33e740aa41b382f206ca392c72504d1335e116826899ab43fc3be4cd387420cca668c1fb01f6055a665c20320ad33261d78658998708040ab4cc18a1a167c41f8f0e997b1f743d985be995b02341b78cac997719ac3404cb9891a19ec32c4cb78b5e16fa65ac6690d0132ce33d84e299630bfc0958324995f14cc2ad8526859b0dd4306809f059932b60ec8711094905de00d817699570ecc1744c518a92314255fc5f9157d32a62d6865d1e31329e6538e0f0846382a653c42708523a12652c3f105c5328e1ca8fb099431fec2c34c9f88f616a2628c089010618246284c9d8972127a64dc077034d32662008efe992f15442204c958aaa189a649c517063d32460da835c98fb01dc0d44c5188f61102623c5450a7221aa590c5470a0e1ed258bc2ad054a389a583ce1d05523af2582c5af0b812bfe27f8acd89121282560c48709ea128255fc5af051610042f2470b8106009c00c80850e16079a03cc07910c91b161b886c4954f101425985be80f301e441b8733957e20ca125c68b06ce092a03cc07910651b1612e82ce80f31b1440b80bd070e1ccc362883700f22142550c083010a21864308aa680f30da417c8531004e05840448083010a06d470a8e9d06ba1d3c3c28acd1542151c2a480791096211c088848908521292550c083010a385405a822710aa3a340e88e3b032a04dc560884a8e67009c0b087330a2205a2399c73310a121a672981cf1c5d21865508e3f039e3862399c02702d221843da86c5106e02f41c3883300f3009c0b0816b157e205c0da853906d2) (ReplayFast.packedGroup 6 0x22ca50ac5030a02281a454c8a9142940a678282e2a04b1adc18f4acf8a322b3a80fc369082d3d7e02b82ae8fb310d43ec4d7d9ebe14a2429c08705b2031a426c45120b11b8e10186e29093039422e84350146007c199482581aa01a2400c6e100cd16e62dc82568fdb1fb4429886309ee13f4412884d109219ec40047ed90c620943f688531afa21342af88669afb19ec6be47ed80be01744128349105e0cec3f68866a03b1164116869e8eeb153c3ba501b836a0d52649c54f1925406617b836506b93b361968ecc9003030c1a4834d1002142c2ba883e9b3b16b43018d9ca02f05240d34fcb8d160bdc1eb4fb985ea0f5a78ac6991e2a32ea36cc6d90d0135866b08a60870b07f41c241b7865e06da6d9c09f1f7136c61b98fca930f36c44c34d9f9b66367a65bc5f7196d40563428eba99e31974678443f83ee0dfa21ec43f0d6610f234fc5d10d3e09a24c5c07d1315327632e8c9ca02719b427d8680a0230dc412e8288a01f0dc435c500d85fe0a42388c5390912045c25087111a3d402e03b815d0a22069a3fcc7f9196940262ad861c9c3f02140418e1ea00f020c04484429abf28746af50038cf60d1a7ffc159068120ce1a488329ffb05746d786570f7d037e06f80a49d7f3afc596854116793fbe03c81a89c5331c452a43479c520d1a77fc6550c920cfa61cc26f049930462488f768e17153c78081310e15051e02a814694e729cc6088c389daf124c1d84d0b8cf6342a657c131043614540f38d1d063d2e765ce8cae9d7f14d429b8b289d771a243458b089c3f02d477f42af81123fba156c2af1dae38ac1568ebe855f387c15282af1c49387e70f82a91d753fee4f4853b13d93fe60978228853b0b4c14e4ff785a60c9a7f8c10502c13fbe1d080329fdb0eb41994feb85be3f9e32b82909fcb058c1a04fe39ec2187448a4d538cc2354a1a1c343067503de040845501ed3f861a081090cb1357e33d8d5e9fbf049c0194fb785fa0bfc01947ed8cd232d41bc87ec943b0c047ef44d380be03047db44cb89a6132c32c4a17944e28742ab8a169fbf0c0c0194fdd95d60dec54c4c118abe30427ecca950c2e2a4a6d6cdad14b52d664718b589faf19ec24a83030cb13f4e2a78f05006604a418f4c97813e325a7e7c15d06753f2e097828c9f93195c19e4fc791e62e441a68a608edb19843b64acf8436168248ac671159d242e56886809213242448a85611215247648e855712253f0e56d837b15113f065b3855b16e53efe08081030cb13e3e3348f8e9f7315443904fb780ba0e2c19d4a0594a6158452848e39f6e13cc7db850111c51d6610d815d18f9103e79b8759081e3cea454ca0509e614044544a05940a13ec4534fb7967613ec4704fab891214d45d54a15941e285427a88b296b32d245ac84f511e13e960b084e89f4732d46c686809f3f19a43378ad49c9f1fc40f54e299c9e38a22f2c28707fa17927cdc21b0b513d6e2b08f5a953b14d42a08a9c973f2fa429b8b9e9f333d541444f2389123c8a7adc48b1eb53e562868c9e97572eac2054f8f8ce619d455c4f89817615e27c1cf830a6a14dc5d04f8397d615045d94c1590fa2e12011c47b0045247e48f84fb18293dfe27b850312192f6627b8bd8992704c46494f7d89e630727bdc4fb124d3dd61de82de9ee319042944f6f89ee2942714ce2911713d9627b84fd14090d1e1a38a5e960b17dc5824f598a121ed27aac25b04c200ca6c5cd8b14c13d1e33d8f70947718142fb8a3a9e8b3e5c34c4a8d951a294a582c6811e2a2c12799c50109e6242a798c7b30f062c1479884a09a1f0e7421b85668137026c6874f318222093c19247fb88da1fea349c24f05110c261848692945736dc5154e859d0a2982607c55b0abe303a484c55b0abe2422794c687048232da4e1c3bf1cf911de23b89c29b4f19746d34f25875206fa6c4c65d1b113c8e2438b4c9e2f139c27484670ae93c4e05d85769e2314044734d0b892619625f1c45d0cf12eae3c98528973b1e5c3c28d0a947b2e5c02881ee94172eac51e49fb93f6181c2fc8a0a93f72e742fd89fa976f122430c4b9783d607bc07080a4868b05741a24b9589123c4a51eca3d0a7a14cc5ca4a3d972e14dc5f14a218c6a28f24feca210bf217ec4fe4a21976e181c5104d018cb619ac2d88d0119753c36337866b15613c1e1198f2295a319a4337866b15a13bde2008a4c8e1702d4114870a9d633ac477c85831d693ac62bf857d1d6116067598ef70b023bea780c085010607ba545c66f0cda2a2a77fc22903d93b3e27b850311c53af63448687189d2d8e344868716c50d1e7278a99068e23c26bfcd7f08851f06246854f0f813a7624687c09d0b0dac4fc4a019b2a280251cca390bf617d451f4e7d8a9e04c428b82ea98e32dcc1a48a8e947332243008a3a945728e430085fd145528e66388605147126ae29f8533135539d61b589f09ce718fc18a4e69809a038c0504a738ac2156c60d494b9cd2252c29c8a729cd314cc29f8948977b2ef4299853d1769393e1a4834d11852ef65de8537187538fe78a86809c7725cc29989748ecb196c3b24e358a7214fc5ae4bcd8cd219ac5e64e2d869a23a26dbc5f71b6d38a61a58a449c4f389c4c7853d1371389e2a2853f1775386670c8b2f0a8a25d270cc53d0a7e25b25cdcbe70a6e2e6a70acf551969)) (q (ReplayFast.packedGroup 6 0x382429186bf182612fc87541bda11a38040828df120ee0cdc6fe832903fa01f40108027005a116482b81bd0e82433c7029109018e20e40788df31bf608441518399053637e2884ce0503fa11841c18e08a11b04146f89077066e37f40fe815f065201f401781bf088e117c2338e051c12035c35f908ca20f15f422680d708e6440423746439b7215f422680d707ba190c6ff51058afa035c0c790930dca11cc87d857d089a035c321d0930dca11cc8808642a20715f422680d70bbe1de432190fb220310842754cd1898e1744668419b889e116422a8e051c02380c044819aa1ff113c81350fd8ba243e287dc0d708d6380c214844908dd3e060cc8f80a1f309ec6fb50f79f2234ba87acf430dc2439a879d0931bfd439e84990ec81af035c87350f187ce36e2876c3dd1bfd43ae1f98e06a1d30354873d0ab1b71439606a906705460a941908df8a1c73d0c370806ca1c309dc6fa50df82f236e286ec44d216d436e21b8766a1b305e46f750d784f637ea86ac32d1bdd42ae1f390ab1c01003e100833119be409c7e2902f001e09b266fc0090016337a1a9c2dd06a637da869c2d505ae37dc6fe8231066233461368fa119a11fc66f783371bf9191e32385df1bde07cc0fb8df11bfa0cdc3f850d182d605cc0b08deea19f09ec13e90cd8dbe36e20d9c1b31bed03a602d80e9018d432e0e381c2a19301fc81350c3a182057486190c787c23812862c3e11c01430e22584491c023e2c70150c188b238023f9c3a30fe542fe02f8cc7198a42640338df5006a08ec01e8033074637fa85ec16b031e420c70350aba1560fc41c88dfea177035c03443ad88ca0eb285cc07f222542d61a990b387ee38121a9d0b30e7a0d4a859c5d108b224bc81783cd2163004c13450ad81ba417236fcdfb01ba41746fb862b04ee37d401d86df00d142ae13e82811bee40746fa50a98ba20e4422c83d0a14f0dd41a850a3889e035c315847500d91b5636a84ec9137226444d84fd113d237e46f8a4d069a2cda6abcd572146275a63ec51118f942965b584fd1681428e6ab8367148d2766548837b15c5136e4ec89db06f627e226ac4d509b60912675cceb1bae05e47364ceb831e33aa850cfdd1721427e7ee909d9f8613f4547837b15c1289e5a58b7509fa2e42508ca43144e13f4508509b89fa295427e811b12e9425e5a4897f0236297a512c9e913da13f44fb48a7914e289272dca1d0f7d139e33d84e69aaf0dac1b289da9a5b154421d4cd59a5a2352214ccd51cb610a47024cd5885a108c70144c981ae335467244c5899213146ab4c6d979631b284ac7011b4a191281bc04d0291339e02a814899cb108c81b478b89121e2c2934ce399c6339c67250178032405a711c13d1c453ec608d84a49c470dcc2a78f009c2704bc78047fb8a7a1fea43bc0b5044d1626236858890db121c27984a09083122408b84a08d8b020c04386c48e7f214440b88210e7e20dc145885c8e7f211c0448083010e02140468e231c2610040da884083a3074439f483b8d121a2c41d486b90ee21b4299886a90ef14dc29e8876900f201c1a6882899470ecc74e488f8106021c35486ad059d06c62288ca2835f06bc0d88fb091131ad478048879112221c309888e9c7f022404382aa9c77123428384e88427072c1094e358e96406261dc25d1b6130d6092815b0a16069a2fcc6870bf2151420b4b0192fa260430a8978936b38fc65b4963934214ec4dc496192c62c0429f896092c714e42998962936326c429f8c3a81c738d471d40a3859e038c05149ab935626d429c8c34a1230dbc29f8416a11f14443db508782ba421a844c3b7196d421e28881a4a103249423688fa99d318846744f9787aa13a26dac22d04d90c4618883131b6a100a357cf970b7d1a9e35786a72102031a3adc4390eb542161398284954f16b45534f298bee3ca2840c56f198141fe5f78503120541f627e85011241253e4d08119129d41e627e8501124541de0168272a0eb120410f85a8923b242448e8926a0e70bc416847178cc60dd438b43ad875a173a7f0c66306823f8465c8162a0e31f1c6a7506f809a02a26afcd5f006541b606a839ca0d71acc35a81eca0cf413484c5029891a3d5e33d815d09d11f5633685571ead037e2a790288093012406f404f809e1f523c6c48d0f19419659085470a0e015417150638a9e0b7a830c61512713096612893109ea30027e4c64b1f91417e5c38ae506f62a4a82ec4591a75416e0658068a0b3153417550558b3e03bc2d1481f8cbe150c20b481b903e206c30a88188e7f381c71e81cb1c811a7e22c822d07221a7a20fc41f0e7d414e0ba8189031a3732828c0fb02a10aa615482e4a09f019c826d09f05c9412e0fb8e64846f3e9c11b50498a26349a084c10902d13b3617c835c99cf06041038ce319cd077e11782a503bd0c16018802f060a0e8a758c32f1d9916067588580857f0afc15a824c9e9b012c7a64f8b88c60e9c0df400d801a004c7c5504796ea23cc10689808b0b116c22785848c4b116c31245b98bb616e2821c0fd02c941065438349149940ee0ae81a8a07304dc14647cd8aae1f3201cc0570072098a81bc44908e140ce7db803302460a426acc4871ab140c62fe902d8cba2aec31986311b0d40ae09e87ee942b195c32684e6914f285445684fd114d28965078a2509fe) (q (ReplayFast.packedGroup 6 0x9a466f8fc4820f004c70080111bde03d416982d71bf237f419881070dc506e61c38dfc823f05d41c0400da1d200446f782030026380426385d1023e00341e84105837237dc0088def03f6004c70085d108b20a4c0de8dfb21d209b419881051bf906f614980c5002638040dc8df70ba200446f782d305ae37e46fe823121a60cc466884bb098609b47048e0701ae06f2149c0131c0206e46fb85d1002237bc149832f04d10a4e0088def037237dc197826d8026380422c80111bde07ec03e90ef0ed6415c7c881b91bee17441364269802638040088def01ea008401380c901ae031c702846108ba38243a38e02837306e4114d0e921ad06e611480111bde09a416c82dd1bf237f419681b884d301f40088def03f608a41ce8f430026380407a802d04e60ca48678fc50dc6381425d84c31c12381c2308d088453004c86041c18b1e08a20dec5770b1a38120dcc0131c0200446f7807d03f603d47e284c31c0e131c7048fe902d63ebc7dd81b906ae071c21f81c11be506ee008832f1bdd041616b82db1bf637e487490b881d300446f78021004e03a2009c013218d03a62f080f11bfa3ecc1988df6802700bc00981bf002237bc010802708d6035c0748e09099a0f9c6dc886f020a02c40fa82011be637f43748dfb07ba37fc84986e508e618ac238842109d610a20a9c03d01ae132423891011c0504160178013037e03a470484cd00220f9c6dc886f01ae12ec6f780f521ea0542074c0d7002237bc101844d21e200bc00981bf097600446f780f501d20544082838081d3004486c401380260ca40088def005a0314139832f1bed004e0088def01ea004c223846708c6117c7048e031c0a080c04080d71f8a1304057c3e51c0d004e00881531e861b841f38db9015e37dc0098dfb01d2066e87490e68027004c16a819a815f0f9c6dc81531e861b843838f9102fe06ec6fd80af002506ee00883e507ba21bc879417f904a00141334153802237bc0bf82031c1242ac6dc839b002237bc07a84bb099a21bc0a9417f802237bc07a814f2156437a074c3e510dd004e0088def01ea00bc07482d705a637f46fc820100fe004c0bf9026820f3e8469740e9802237bc07a8021004e031c07480c901da36e46f9817303ea053c7f481059e860004400402580224352009cff30da2055a008c0250e4e00440098dfb05aa37dc16b8dfd05a637e40828e01065640d2082c107020a37c403e8025070a3ebc0bfc0d7218d00960828df10022004c6fd82d71bfa0b4c6fc835705aa37dc11880c5005e369414985d30bc60e62009c0131bee04146f8801105ba37f416c8df906ae43a40ef90e0802743a40bf8e0908b6004c6dc90b507ce3802009c107020a37c403e9027125e415c7c881bb1c02174413480250026001419483d11fa212ec0b581668377041c0828df100fa42dc01e90ec82ff05fc2278459037505fe8748107002204146f8807d005e415c7c8817f1bfa041c0828df100fa0044062802f0da638042e8884282ff031416d8df9046209a43698e00820f004406281051be200bc05681ff03fa38246fe90ab05ba36e46fb86d320ba3802008c1051be200bc00881bd1c02041c0ff86d31c11041e0de8e0102fe380c0828df100fa041c7c584d11ea60f741f083e71c0e38246ff8e05220636e20dec0270042004406381bd1bee0324108d0ab20ba36e20bfc17f1bfa08440af838c842308447008011073700bc0df4211837a37dc2e882108733173c7014211804e008400880c7019206f46fb84512156188c6dc4011880e0e646fc8447020a37c403e839b1c02119c2318e091c0607fc29185e321de0044108439b837a37dc20383991bf208c422381051be209a42e8872f21721dac0ff839b1c120e542328e02880f06f46fb81051be2035c702845f08c211747008e091c06174429184071b7203540698dfb1be63e0470384bf181a056c23c8d3e880f035c8594399888e06f46fb81051be20e640ff8e0908ce42ac7008d3b1b710e6622381bd1bee04146f8807d20ae409c7c8892f0732118c70085d121620e6e22383cc873304146f881bd1bee00b41508e03088e01f48778011204e24bc2e982110a46382423390231c010846223840d072a0e4c8768e008377431c700417f820a37c40fe81bd1bee03d40108027005a084406480d7018e381422f846108ba38047048e030ba21afc291817f097e381c0dd87c30ee218941cd85d3054237e20ddc0d71c0a1184704845d1c06148c057870d086e06ec2b481c70af6083c69e8df282ff271486d817e842304146f881fd037a37dc03e838520ae0e748138f91086e24bc10884bb073238042e883d10026365a1ccc4bb020a37c40fe8021004e13742688e091c0e1afc0bf856b0a463814701847709d508460828df100fa07f40de8df7070a43bc008905708d23e441cc8e09042217447008f8b07c2380c1ee8e050a46101c6ff42118d7e06f46fb802d0c4a174c1508df91a5e0ca41084399837a37dc0828df100fa07f41c29027125e415c7c8802f0df638042e8832b04db1b9c1364385820e041422d845908aa38247008e031ea63e2a108c1051be206f46fb802d054237e419581fd00fa0d5c6978a830e5640bc84590270c360e120ded08d1c0241dc19b8dfd02be04146f88021004e06f406480d7018e381422e84611c06) (ReplayFast.packedGroup 6 0x340b1816b000a032417080f3043e01b43728473001e15f47a48e08802313dc27e8b3a801f0f746ff8f8b21f5002e07681aa800b42ac6dc800d004a004470080af1c0a002c00284671c1207e41018df31bde003c082803b1c0e15f4851400f80160044700800508ce38241018def215636e4006816b031e058c2688e06800b002c8558db9000a37bc10181f51c1237cc08580111c02003c6fb800b000a37bc1008dfd00c21fdc6fc81530db63ef40ee4005820a02bc7028069002238040078df7215636e4006816902c60ca40b581530db63ef4133826b000a3e2c36e8e03045237fa0a9d0ab1b720094874806c820b002c0578e05002238048558db9004a003c6fb90e902a637bc1018e09099a381c437806d07ba04120a9c0af1c0a01a40088e01001e37dc01290e9215636e426884dd1c0e38240c7857d0c860434701877d08de0f74438400b815e381403480111c020184012800f1bee42ac6dc90e902a637e40db8dff007a035c85b86db0102002c7de8e0304ce118c3fb832b1bf906de00883dd1c01054e034802521d201fc81390ab1b7200940078df7015e38147ed80d71bfe004470083db0219035e01e90ba815f004486240698022380422790c6807706640b14011804a003c6fb90ab1b7243a482e400f802200940078e050c56113c16c8df900fe0b746fe80bd00be43a48558db9007637d411d80d71c0201a4056c1531c1101a68558db9001a081486e85df006a1de40db400f8022009416c8df900fe0b746fe90e9215636e41f083e91c0237fc22c8391007a01a485b86db040a07dc7da800f1c1237cc1e58e030b2612ec083403b80760a9482680688023017c0578e051fea380c05680111c0102b605790c6802302bc702805f004a42ac6dc80111c1211844298df90bc602b4870401188a2020401290e9215636e400890b7037700ec8704011a15636e40068155040a080c6fe8def0022058436d86a0815f02bc700802501af0b8485590cc815f009487490ab1b7209dc0a98df51c1200ec226862b038a02ba012c0d71c0a37ec0de802481af37ec1f08025a1f2380401283e91bfe0e4480e80c384fe37d2012c0251c0a035c0dd8df9010e3ecc0618df6837706ec7018e011c0a43e40e090210ed23e446d041bb9c02381422590ab1b72035c01281c101123ecc3118df6818707048558db905a63574179805d056237bc6fa832f0375009670081c1018a030c05f90ab1b7209fc13d8df51bee00ec66b872f1f7a1dac36d8d1b1be642ec702835908ba38247018629138a00946f741c184f637dc0e085d11c01070686381bd838206f2114c46b085213241c990bb0c221b6c2e68408837b01848558db904fe37d401d827b1bee08b40068d5d1bf242ec36d8fbd04ce07741948def02d213740de4211a1a237ca0e2c57d08ea42ea0e0c467037b38241ee8dff07ca381c85591051b7106ee6da803b0d7506de019839f074e37fc6728e02833743a410b4155840608143f8415384f60f942338cc7198a37ec0db81bf0976137426a8def10de066c36d86e51fb63f5423981bb04e60ca40aa80b10c56054c87641bb81ae0b7416c8dfd1bf2080403f90fe836f0e7c6ff803d074e380c31584c882af133c704411f819201a2086d0e9001a3f6c817806d02fe05ac437832902c104166ff803d0c56132470180e98dca11cc7c583dd1bfe441c70484dd1bde18ac0db80b102a502b601d90e920ba01a46fb86db00be1cc4147905d1bf2214c6fb4025801a12ec25f81630332381a009c2791a2a37e46fa807f00763f42008c731002600446fc401388aa435c12182dd0102003417090e904ee09e419b8def0bbe07ec6f881c306a2429c150860b05a100462f190d7051e4382007c39508aa3ed41e685d11bee213425d808121fa09dc6fd86df1bea43a470285df0c8e37cc7da82051c12213425d81c4801b00bc0098e01001a111c22b8451089638247018e05066611ec68c400d801e003470480131c0204146fb80250421003e08681051bee004c70080111bde02b42e8800f1bfa0b5c16d8dfb1bf20d4c6d08e050e5e1dac4e290a91c0610cc6ff40ad818a04340828df7001a38240098e01002237bc07a80ad01ae43a47028dfb01d20b4c0ab8df90e0e174487b410d801a38240098e01002237bc25d84c31c0e043406b80251c0a0314684410d8026380408282111bed04160068e09020a0b646fc807f05aa37ec87480111bde0b746fe8201018a03d40868df30b96047a086c105002237bc062800d1c12004c700810d0976130c5188e06821b42ac6dc810505aa37ec87480111bde0b746fe820105b237e403f80b9001a382407a8381021705ac0e0886e820b041400990cf1c01041e2328570820b00347048025002638040088def0042009c70282e708c237cc06381f501d636e40b981050976130c6848e06820b004c39c8e00804b008401380c901ae031c2308e04801b00940828329005a00346fb82dd04e504160068df7004a0b740088def0406004c70084c7020a37c4086810b01ea00b46638cc504523f1403f80811bf2380c6a382730bce0ce432c4025801a37dc1148dfd0026380407a80111bde00943718ff3001a37dc10184c7020a37c4085802d1f8a43246fc82d904e61efc35f8874801b06ec0068dfb002638042e88107002237bc10184c701ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3943ad44cd9eda3f8a264c65b1aa112fe2a58cae88eb19cc7ad44738a7635aa238c36d0ee511be00d86c688d3201c43244678cd23632011c549004511962a48f9488c714f43bf4461951a2d9a22cc0531ecd084e066821285ab0b54445445783f64142227c64b1a6d113629e83b709fa41c2223c137016d110e29e8588887f0b84235862c839b0d540e687cc886b1d943408639197910ce09a83c105d110a632f878682130424375831e881b0eec1714409826206aa203c5150ee90f6e29c81b517550f462a08dc08367197c0d943cf822e1b621e6c5191ad90e7628a878d1642123419f87e08737143c2724399876e121c08b8b168723046c2a181d4871b31540da89d2870f297454b834917190e161c28c830c2e32221c2c6130c2a31fa1c1cd8b17210e066438c8f0c2232321b2c07b019633e20fcc1f903ee1fe21adc9770bfa25f21a9c54d05c50d4603f903c867f167c78385a2867313a407e8fa4866f0bdc1b28314866b15546d7433189363c62173c68b05f21f4a16cc24f1b610b4e08a811912dd066e0cd85b71eba00740a042b189ce32cc0af887a854b3db43fe874d0f2a3dc41ae42a192760d9c4ad429f86de0da44f142938cbe1f42147cde5084e378a136cca71d0509ae00e802d028509a605c822084cf1a2c80f41b189d606c41fd41df86ae077a0d8c45d0665020604081b084cb100c31c85be848b040c6a5423b8a8e04dc18f8657091e12447aa832284630da43d08d1e845314cc2ad8a7d0a5108465398c68840700c468b829e83bb13f43b241c585f604cc19141c18c6a18c42a18786837b0bec7a341bb8cd22da20dcc21f0b4d06ce2a181b2836f0bec80841b3822e1e1a0cdc02f003e05020c5c18b132a0454531418b822e04644a4415389f2054c280850317ad05fe22e84350cf105ce83e907e82af022423280c682a713e40a98c1a82ab11ec796415389f213fc5ef414f8aae11b45d4411f8aae30ba086cc0d0abe30ca085cc37181e3152083c107124a241c2788910820f041c7998900820f13f447e4105820a39bc0bc8dd8820b06240ba8dce81d3192c32b833e81af33346678d688187414c67540b78a161ed2058c665201d02be1df9058815b0a2c17c837b06ce0d6a01dc4f3090e0edc2a0849e804b393c0d0401392c6150c29f8bf2801f1aac354843b08860394050400d8d12197c7d5400b8c1a325a004c6550c920cf2002c8c311e60dec46a4001801637bc00280c9215636e400080b1001a002441c400d800242ac006800501e61164862400d800202c40058def000a03248558db901e23814004c1b308b238048558db9089a02b2000c0011ef20012000c00b1bde001406490ab1b7237f40008dfb01da37cc0b980091bee0cc40074001800a03248558db9001637bc6fe82010002409c81785df0db600246fb833102fd00268558db90376002c6f78dfd040242ac6dc800501924014000c0131bfa002c6f78005016e42ac6dc800d00fe020400080091bf2380c0128df5047a3d7c6ff803b0db63f540bc856c8077001406490ab1b72003406b806710720842012cdfd215636e40058def02f242ac6dc8009001637bc100800501920cb40574013801637bc6fe8201000a032405b90ab1b72003419480131bee009403f8081001237e47018243007637fc7af8df5018620e46f98173015d030e006807f1bf2090c0408e03000a02dc7af8df500120004194800b1bde080406490ab1b7211ac13d80f3015e21bc06186db1faa330c25d83db1c021b8c704858f020d030e8558db9023e0012057c14f1f3a426201dc02500fa37c40048329001637bc1008005215636e4006803b107237cc865904480770ca40058def215636e401d8fd502f2053a01dd0ab1b721b6c06b4025801637bc10090ab1b720ca413d90011bf5004e00582650675002e00290ab1b72004c0768df3031200ec6fb80251f7a002c1948f851bf2004c43f8a7f1be900ee13d8012801700340b08005002603b400590ab0076001400980ed1be603c4702800b097603248558db9001a112c39c81f902ad00ee0d584d11c01009636d8005002603b46f980c9215636e40c4806c8027002c0128e0109ba38242688e07215636e46fd80131bee0014064810d0e361df401d8e05089a15f423783dd10e237fc70180e901ad00ee00580251c02137470484d11c0e37ec8558db9000a03bc6f9818b03f215fc0cd4025802637dc8558db9000a032482e4013801612ec00280c9016a42ac6dc800d0026058433d8335004a380401d86db217e42f40c48e091be6115c0aa88390b3a000485d403b9bf6004c3aa800d02c20cdc6fe832904ee37d401d8e07210638240aa8382807742ac6dc818f21c900968558db91bf6002c2688e07031e439487040138016001405c8cc7198a05740098e0109b213840124013801605740b5803b1c12001405c8013037101a622b8fb5079d004e22b8005019202e48558db9040a004a01dc00b000a02e46638cc509ae137c012c24504e5002e0068163004a37ec0058df721c205ac85590e51b71002e0058e010ba242ac6dc800b1c0200340b48163218600140648622804b00340b4816302d60ca413d8df7000a03248558db9001f1bfc061400b87ca00340b180052156002c41c81aa801700340b180052156003c0058dfa801f42ac6dc8e0708d6) (ReplayFast.packedGroup 6 0x5b638087091b4a11fc322816d1df5061601f80010a1e00540b5857b0976061427280e71f5a01fe7738ee500fe39e201fc0010a1e005401f857d030b05741c440b39dbe39dc03fc1ff031500fe000850f0d6e1ab400a85a302d615ec25d837506e20a8c01f884905760b0c03f81fd016603dc0c981851dbe062c73b41939d9239c40c5c52308a6341c22b418582d612ec11786450e6a3fcc22b8e8b0a463ff423040f79dba3b1c744822f212a115a059c4bb02ba08cc0cb80b31bd63b7476380d503bd02ce0fe80f701aa023c7308edf1d9208bc20e407f9df63bd476c81ff0a46114c2b3879f086e3fcc03f84571bbe3ce473f403f80021ab428786b7002a168c0d6816b0af612ec151803f1df607fc0598e7f09ca115c07387091dea11fc0b6c52308a6159a059ce2f02d60574119819710d218846ef403f80021ab428786b7002a168c0b584bb06e20a8c01f80cf1ffa02cc0c2816d0466065c07b84610a4618840e78e60830b115c383874105c905b60758e8a81ef37b4075c52308c102ce35680010a1e033c0fe82e10d6e005441f85a320aa05ac25d8371054603ac0ad8079032e03dc059845d1fea05b41c7838308c20b9439e892f1fb61bd46f68de70ac60f2a0b6c0010a1e20fc2e78295058e040612c825f006502ce00086ad002a02ca07bcefd1bd60e0c23080f58ac60d92075c0010a1e00540b584bb06e213940738e89070611844c585631df9039e35680b3879a13aa047c07d0a46114c687403f9c663ff435f8382802b044c000850f02d615ec151856f0b2600fc00a81f3011e02cc06c8e2a81670acc0788e251f5a38bc1ab80b3106e03da047c0010a1e044c2c9837506e21ab404780230e59036606c82e5083e085a00ac07d02d612ec1ba83710546386c42482bb0586039475c8ead1d563adc11780470726023c0739037032603d4736801508ad039e03e8e4101f23e4c1e3871e811f06a40d5815b206d02060408980807f164c2b7855502260004287857b02d612ec1ba8371007e06940d4805b009603ac0a48027005e0404063809501ce115c383874106e2354c80a8363054635e423082ef011e3abc06782e4812b19ec7c68e5a807f0dc46a9808b202a06b40b583750d6e0d8c151815d02b601e46bc84610a6a1224047803f039e074427c878719ce0ff421587210b1900fe02e837506e20a8c3108dd7032603ac72080c7007e0bbc34e8eae811f122429a81cb03e60334109808f0e3200fc3c386cb09f210ac04a41138002143c1ba83710d621a94356848d16420e742b2812501ca044c02e815d09be01e4182856908b209240a2c2c705de0d62089c50f0aca1ab41ce859307d606a207bcfb31c41039e1c48e7f1cda0e0c0e5895b01030dec4a8400180020dd41b8850d1642133c0a080fd0aca0f748018e3a800314bc286837506e21adc35682a3028a18ac2b78fa701ce13740408e3d1cb201f400085a903a2390442482bb05860b0407281f31cba391c7218e4b1cae11441ca822f008e03640d7873680030dd47d38e3d00ba0a8c134859304423ce43af838b1cbe03246e388690002112c01b81fd030a024c2108e5c81030dd47d38371089203dc0da8ea30102081c2e8408186e20dd422480f7036a3e9c0a286b70d5a16a40e8884905760b0c1608e8f1d4a3a6c74c8e9301b20114117816d0412044c040416d8ba622e207bc18b11fe046c45e40e786ea3e9c1b881450a5e143425d86b70d5a1ad407383891ef20e2c7e682d7065208842d481d110920ae40b6844901ee06d40e4818b12323ab42f18eb882db390471e8e391c96397403e81f301f6036422a8fc481cf0dd43158fa70ade0dc40a2852f0a1a1adc35682a302da16a410382210192039c0708869084e174622485d1022a174a2e8ca5311721c4452744498c86174445b44279c7a397c6e3800103fa00dc0c28e5d1a421086210842d19a6395a0c2c427089105b61ba8fa706e2051425d86b51e42074442482bb05820ae40b68e3d1ca639740c28e4682db03dc0e48eb31d723ab41ab85e30c86236a07bce8f1cce3a9474d816d01ed18ae1ba850d0c55190e08a81171491159624687e088931124049452f86ea0dc42f0452d86f238d2105c5e10d0a354c1b1852f16ce2d243128aeb11e214d40da84890abe1c443c387810f12082410587930a4a165c296852908e20cdc229842b1a0914be2f086851aa60d8c1a688e511c2235429a81b50912046c25087870f021e243c985250b2e14b4294852f1a3e11c419b85650856010406680928c571adc3568629a0aa08842d146258c4a253c08b811514d11896483889f02362302311ca470c3e291230dc53d0a8a26da2f3cc6509fe301a2f0c945112a0d344bf45df9686185c5a245d3823623822e8c5d112be046444945d18236045446b45cd86922baa2e5c5550c3e41a430e45a796f617dc5c4459d813a05022c7c8f70bfa23e22c6d041166d16263f68cec8afb0f842724571a15e13b22b6c9d916fd15ae5398c568ad3049409a8032842707cc109439d8a8e0e721e8c60307a10e461b683908abf14d442043cd8a920f3227cc5350f150aa606782a880ff01fc83644819c461c2a238c54308e110ce28b8432837312040dc44e78a9a3dd20c9c1931e99136601b905a89af142c81444d588ba1f62268c05f10a5133e246906481cb)) (q (ReplayFast.packedGroup 6 0x30471d8f4f0b5203940a240c187ba1592059c3a5005216da037c36306e20dd400a800109de15945298a5f0cb6251429c83b3202a296452e8d6714ad018e1ee8cfc80c30e7c26b4015802a017e5a38b4b008718545a14015800213bc00a86b70d5a0dd43148001002a13bc35683cd00c2057435686b7000213bc2cf847920aa018403c86f70d6a010c14a805f06660ebc193405f8d6a018c15340438d5a1adc00084ef0b3e11e41b88375008619e402f806387c235ba02fc37506e2017a030c6ad0d6e15f42cf405f8a6a1a2432f86b70d5a168c10386b506c60a9c5e08419096e14740308b01036a017a030caed15d21854572405f87221d8477b8a5a808713bc35b86ad10a2010c660846102ba033c6d7404389de18a200ac00106ea0dc41518555002a010c4728b3d0a022d9a021c043149e23841a68b48808740542f0836300be010c46a850115d5010e24485350cbe06d429487970f361d0c3c285250b9201843348501001a22e417b811b08e21d8c18a85ef094a010c2dc40618c4a23c40c68d1e80bf23cc2808b90802b15541ba8363002a017c4c08aed16d22d2c0da847b16722e3c2ff800c80bf017c5b2861516c1017e1ba805f0a7214d44b7405f81820dc4037815d0cf6155400084ef06ea1ad40318485091213a4527896f036a018429583fd00be1db414385e30d99017e1fe884b00de0004277805f002a1ad42ea80b3168901861b88a4f00de03046a9815d0cf6005480a856f000213bc1ba86b506c61e6c28e85c908321d8c14385d7168a0ae41ec884902aa0182031c0c106e2354c80a855506ea1ad41b180631692293c4b7866905ee06d41ed85290f2e1e6c2f785c90b561d8c14385db064e2d12031c0c106e201bc6a9800109de017c0ae867b002a40542aa837506c60a8c031897d14ba06d41ed82f7023614a423d87970f362cd43a185250b923c74301831508e21d8c020825680c740542b78555000213bc23d806100c617fc2fe8b3080c711ec1ba86b506c60f6c40b8063016702cc78740c186e201bc6a9800109de017c0ae867b002a15bc2aa86b506c620dc56f8adb091211ec7878ad900c23c7457380b3852a0ae2037d0150aaa0dd41b882a300de0e0a03fc543036a1224059406f86c6354c2308d7900f6364c29a8489036a14a43cb879b0e8614942e4861f0c461d8c54c82f7023611c4334831507b617bc02085b8802b0dc400a83830d5a005400084ef0d6e16a4103837506e201bc03f40b39afa3b3203fc36315d625fc52f8b6716922a640da83910e1e187a037c2070aaa0dd41b8836308c235e403d8d550a6a12240da82a50a520dec3cd8a450a4a0e42031c97312f620c44b6401586e21ab46a9800109de017c0ae86b70b52087c2b785550d6a0d8c00a838b0ebe031c0ab8eff0882021c428884b108e0bb42448f1d10b9005600084ef0d6e1ab42d4856f043e01fc0ae81a700be19ec067806f0da90006000850f00c6017c00a406189d63fb4274405f82ba19ec02f8061018213a41c586570689005600086ad0d6e143c00a859f0b5215bc10f8063012a01fc0ae867b034e02cc03780d189d2033e07482dd089d01be1e9815d00de0202059c15d0cf60e2c07483e70da902562878565011f0f7426b4081817a287404a407f89a60dd41b8807f1f5a0e2c7e682dd1e8e0c0c81b8d2b058d01fe0ae837506e21ac43528eff1f9e3f5c2688149206e34ac00c82d5058d018e1ba837108c2018c03d81b51b2501ee53d85cd148d019e040895a80c71ab4000850f0d6e00541ba8fa702d61ac43528ea700c60b1415e82b71c2e3a6c74c80d105521cf47ed86f500ee374a031c0010a1e1ab41ba8fa7002a3a9c35b85a9043e167c2b782a31d26018c74c82b309a23a6c1428e9701ba0674116841d1c79018e000850f06ea3e9c74986ad002a3a9c35b85a902d60a8c11780631c2e0b0474d80dd083a419c71e819d1ba5018e000850f0d5a0e241ba8fa71d3e3a4c1b886b7002a3a9c230859f0aaa16a40b584bb06c60a8c0688041070e01ec0068d79164206740c88dd31cce019c196803f8402336200ac37500023e9c28783710d621a941b182a3022600546988d33007e0acc16082bd1d32385c749804100c611846bc853509120e0c1c3807b0f0e102c189874b0c4501ee2fe85f504ad018e287815d00c606a40d28fad00961efc181814880c70574379883f09ca3cd47fe845f1fae1ba41f19016807f0054089837500023e9c2878e9b007e0dd41b882a300c60fdc6e9406382ba05ac03180d520ce40ec0d38e930de634ac24a8dae807f000428780150af60e241ba8fa71d3605ac1b8803f08c20e0c74f816b06ea0a8c03f8e8f0de63ce40ce8ea90eae399c71e856300f60cb470b816f05863a4a03dc07b019e0b943a08cca80ff07dc06c403f86ea3e9c74d8dd301aa0a8c01b82c320ce3a4a01bcfa71d36385c6e980cf006e413a00ac0010a1e05ac1ba83710d6e1ab400a85a3007e061403f815d032e02cc0478ee71dc23b946ee8205109211841c180f51c5502ce000850f002a01fc0ae803f06e2023c0758ee6811f1ab400086b7002a01fc0ae807905de330203fc185007e0004287801502d615ec25d82a309ca039c03f82b305820af405983e3011d02ce07b8ef4811f06b43ab80b3032608bc0b684571d1638446e680cb011d) (ReplayFast.packedGroup 6 0x64e5ee8c65185a13c4603419184de0a120bdc60b0b6a0a5c193415182f6438c0a8418d831a07ec0fa82011d1906360c681f303fa39aa0c6d04b1cc5062e13c8326830b05e40b88dc4830738dc0c18dca83030dc412e828c82df186c4c6853f177101f603e86c082db198c37841579b36150c2a0898e828b29c42798a6a823328fc52186151469045608a811911a213cc464411989ea140455c4115918e2aa427d8ab28227302c27f8c68821f1acc3548f9a81ef0e141c040f58a820edc2538da281db1104689843a81d7027c3068d7e81cf039c5e186071459039e302860314050396302860313cd038614b85b51871018614b824c80b712442ce40378a2e02ba010c2970b6a093200ac6710ab63d82006c3f70889000600a800116e600545b38015171a00540068b49170a1adc1ba86890002038c030866106c62df46518d66801b003427f8061002a00041ba8aeb12fe23c40da8021006e2edc3cd852500b60e42010c01515d601841ba897f036a12641b89097004240640008fdd144d0036030801500020dd41b882a3001a2bac0da897e801b038c24484990cc20d8c575897f212e0084566800d0ec61e043c487930a4a165c294876107220cdc2ac855d0bba083c117835081bb17f465440d9841a13fc38840d58d121a2c52540d18cba17f413340c18cba3ca2030c371002a297a02ec74d0f2a0d743208618806f3f045c840218e9e1d443c284b70a3a2b341c8857f176d003624481b50d1600343c3857f04610056000837501c60174010868b002a00dc32d83710d6e1ac43528363069203042848e9d1eb20eec376858900c20d1c2308833152225445438125036a180c080826708321db43e484b7050e075c04582c705c20e1c066c46d0c59018628485890dda3a741dd8f5907820d34071868b0cb601842f084691c5a23940a088df036a287407e86030f7e14b420540618a12162474e806109ae21dc1ef903a8183017400a834d00020dd407180210d1600dc32d8371018203344b78d7911c22d040498207046217f45a340cd818200541a4800106ea038c010868b006e196c1b883630546122427e80cd0f0e1e2429280d1040e03540498a910bfa2a5a06ac20b1f8d03461ba8d1f06b5030600a834d00020dd407180210d1600dc32d837106c62a345af8b3d11ca13f403b85112076081c06085fd16c903063c38ca1090a0cd202ec00116d6000402e85fd16e1017600a8021006e00041ba80e30d16196c1a68c7116ba25d4473823100b7144403b8207207500860008ae115ca00dc0108adb09fa2b7c06684b90fca32ea010c375002a0dc435b86b10d4a0d241a68a7b106a20dc03088d4802b03041b88001006e00545238a5514a6140c1068d1f0a4a1ebc3e78a60802b0dc400a88b8802f1adc7ac401580020dc41ba80171052005200bc0170042016c02e8f2b034206a42858148802b0dc452380c100020dc41ba894b006e1adc35886a506c6144452a8a53036a03440308a4f019a1e043c487930a4a2edc0ea8555040e1e6424a801481a303041b88a53036a000452a868b06ea252c01b865b0d6a0d8c522866f05f203546bc848909fa03343c387810f261d2c1eb876106be16ac2ec83fd050e034206ac3710182294c0da868b00020dd44a5865b06c61bb45268a570c06106c2e486230705033627e8acc80c3123405b8e9d08660eec0308569143a091c7a340c186e20dd44a2409382ba31f201bc00106ea0dc406080cd006e0354049894481ab04440c380d909fa402c45d409381aa024a06cd00b117d03560c08207006e0dc40608111210e22e2049c0cd06e20004060809314aa294c52781b5091208a453040d185da296a01bc371018200dc52240cf943a00cc2da8cb8818300dc1ba80c10236254408d8119112a044480540c18182033635b81111eb103061ba803702220b4c544900b11c1024e1ba86b706e2024a01bc6b706e20dd401b80938222256c523811b022a2b6c05b88d4806f0444000837506e20a8c049909b06520d1c23083490696144403b908f128a089c07081b501da00da049c32902220dc435b8092816735dc5294093868e02dc6bc408f87fa0ae203dcaa1103901be017801f0291018e32a865302be043a025c67b01a100560ae81a52076012c0a44001800213bc1ba83710d621a9400a84cf16421594031806f106a20dc030807a80df018c1b186ad0d4a1ac435b837106ea0004277801501660dc4047806f0705023e031800109de00542b28b21099e0dd41b886b10d4a3f5c047814080df01bc1a4800100c60d8c35686b706e20dd42778015202a2c840888565091a1ad4151882f067e20cc2308951018215540da82a506fa024c3b18287019a14942cb8d1f03ae0cdc103808b049e05142d440cd8cc21e6c20d852b0bba0ff41538cac812706d4330874f0ea217243a184b70a3a106c19b8d1f03ae14ac2158041019a115404940b38aca2c84267848d12fe2d9c4328b9110c606d4030833f15323f742e540619fae32e40a080611439018e037837106ea005459084cf0caa02cc03140c188c214e44a840b3804e02f4432814107161e944194063816616d400a800109de19246768565074a2c84267803301fa018a059c015000213bc3248ced0aca0e9435686a50d621adc1b883751642133c24680b30b6e066c124823f073a))) (q (q (ReplayFast.packedGroup 6 0x121c7dc822c8e2327a41b7896e8e1f26041b789f88e1b27cc1b7897a8e171c241968d288e132b641b4896c8e0f0ee40aa40978c1a025c839470180aa0f1237fc0b5017a0bca37ac6570922123c1ab83228de315b430284da8dd71ac43d546e99f862d2a268c4d1168d1b9e5b884fd168d02b64b389cb12ae250405689d28dc7288c6308ac318ce02b458546df817a0e2a369c613101d1b464d885330a7226ea366c9770a722d7a365c43f06ae0a32363c34b11d9191e32388e0822b0d2c08a42f78cb6105c3ee8cb50eca18d433788d3156a0bdc4ac46c19676207c4b841df83be2cea320c37d0c811afe54587648d77196c20185eb082e1f7434086330c6a19bc35d8a891b461e1c462811712a51aee3378635155e232c17b89548b2f388c2cb46b187820eec21f834520911a9e298886b05c60bac247843e8d4339d452c469f977e293a34ec99f06de2832339cae306d225da32fcf7f123d191e27e8f108c8b29d429d8a648c8723d427d8b928c830e1401682c6898714d4261462b826e2c82312c1652086124469343db891615841ed462385ea3c62310c541112d187e53284f314d9186e30d853b0a8626ca30dcbef0a7e266a30cc11b10d9181e1b484208bc72fdc2798c1e8bbb29641b689788bb706ac07e81a88bb310fc148440d8a2e0c7c28b840d0739075e0eb84fd1ef9175e5ad84f3169517565d68b990a6e2f922e8c6350cde19ac78685d1153d174e1db8b4288a336a422845d19bd22b1a086c10d0ab6305a2e6c03b16a5172e5a1850111d514ae29589768b7316e449f836913bd16e61b7836712c9168e549834914b1168655e8a648b3b0d9c5704597827a0dcc123858d852216261e083bb06f915fe1a58569953a2a22160c56904c2096c160457d8cae0bfc7d2456986e61c4c146813906f90b061b9837d05820a422b2c565134615044c845658a8615145d1455d8aba0d2c2b1c8950a8623822aec9510a862a221afc34b12a108c617e823085170d2c47541b585f20a2c0da835e8a5f14bc54b45598ab2263429b89ac8ab3151429c8bb08a5f0d2c477438d871a2c92296c523152114ae1b789ee8a5327d41b38ae8893f18ec24f4523869623a228ec34b1591141e1a48a5689e314d45af41f1809207c226fcfbf02850e6e0ae839a89bb0d1417144d3966a181c4fa44d189e62d5a263d07917e2140c48244c38a822ec2260c0b9018a120a25fcd7b149d129e2888f9683af2fd427b8be0802300440eb449993fa13f44fd4495934a265a23fcf8b087911e605d822688ef23ac1a68a5888e3227447b808d115d11862308bdb09f6240a230c50109e6243a22fc9ef06ce2b8a22ec9f106ce2b9222cc50309ee243a22ac3bb07010a86150836906de276a229c9c1145e02345e2445197b22fb221fc13f087d113e2a683c3063e0b8c1de839c878715342478345073a0f0c175444d85821fba225c44b183a140c489444b89ee3dea204c21b0811109e34584268893153c32b835b07821dea067c68d019d11062868758887f04ac01941b3890e06ca0dccf89037110e61818ffe83eb04a40fa44378bfe1fea219cb790c262dfa0e2c261038910b607f8142801f104c00743cf8a020f3a02ec36906f640242ad81b500ba1ff211dc515047510ae2838564884f0d9c64e44238ab633ca210c1b50a72102c3a5861e867f152419f441f9dd63b4c762869f1de1035e04680d6883b0dcc39444078d660b42178c22b0c1d0bbe17782f1018d0f8e05c822687bf02ec11043cd8a9e0c7c24881ee879707440bc828f851e340c211842d1b7907be7bb81ee878f10fc67b43af8a661f521cfc169034d0b761ba82dc864b0fc41424025850200920f3c26f006501462a784bf080e04c428a821b041616a402884391a3a079a118c26b064907d611881f483fb08c40fe41538462054a067c231019d04061188100873b08c42b440818462020211dc231047509161188244856308c4158439584621fca1c9c2311ebd0e4611886a681bf08c406f4385846240ca157c231055d0e061188fd286fb08c47db435b846228721acc23108ed0d5e1188f5486a708c4445435184621fda1a3c2310dd10876118821c818f08c40634033846200ca1a2c2311e090cfe30680b0866f093c67f43358a820edc12486330c6a1ee4688432d87a2353a182c24f02221eb217bc50103650b960da855f0f463b3216ec60d013e0b3a16ac2f90cde17ba115c23104550b1e1188f98858b1a2478d42c3877a0d4a160c23102723f7a147c28f1b750af6318863b0db10aee2438428856f0da403f42b3891206ca154c6571a4d0a9632b82de83cf07ac51981e684db0dd404f860d05a1095e3438d008493180c22642298a8608a2123c13d06e63f9c831423f9d6239ea118c85910be1854433422f8a8e1dba116c5f71e6108a62798cee842f19746b3421386ce0da44a1420f9d2a0cbc732420b8a9e0baa104c3030f4908167b28a1309e6281a100c5790b4107f633d84e919fa193c32b815283f7197432f8bf883ef144c2a382ea83eb3c1416f41539a16357a083c153020d07ce0f984c709823bc20f9cef309863bea0efc48b1679075e5a784f3167d075629c8b3c83a3329c1368e0d085a3a1a0d7c60d02a906967b983bf08f60f3424786fb07f50676526836d12d9066e477834d14b9065e342868b164d) (ReplayFast.packedGroup 6 0x2b8410b840309360b5211dc5f7000219bc0f5c65b0d021f740f5823a84cf2d943098b6883d71f74244897304ce2b7a0e9c54d088d06d61d9839e809305a40da8257078e074c02482e7140218ac343865b03d6101425983ad066e10043098b3883d717c40d1c6130e1d0126287821b0a9604bc1b9874503d601247c381a2880342241a4cb7f0c2e2dda19bc5df16950b9e1e3862b1309074e1a4833703a61a1c33783c70cb62a1461d898505ce100c2f59011075a0bd421985af01823c6424d874e8693074c19b8ebf150a1a1c32d83490806293c5268a570bd6422219bc4011e12184c19b4401878e30ec12b43ad968e2dec8448b34866f2e3c3088b8684af0e0c309838683a7074c0da816908560ecc1e38f630c56095a16cc5450a6e25ca12bc3492082141c4a285450181074e0da8169078e3d8c31581d31ac109266b18a5c83a70d2453c41b583a6095c12482a11c3236540da82d9165e0cdc59f42d983a606d427e8750836b095c6ca82491c320f1c0b481d305420b644ba89ed0d0e196c20d85c903690b666ca84ef0d0e196c1a4841b080a149425a82d9026e111c3dd86b70e7e163216ccd95128a29344eb808d05b20ecc0608a5685b313bc3dd811114a607642008583085d09260e98257078e05a47b182d90932092459f8b2f0a820b6419bc6870cb6100c2f5908921490926343865b09fa0924594812f0a7a100c2f5833685b31cac27e859c84af169c16c825702d200040e986870cde196c70c83ad214a17dc2d780c11b12100c127828905ea17bc24d8750875b0eb41e345a785b2095c0e983c7075a34a427e871e875b04dc0c042d986922964308838684af0f1c61d83c702d23d8c0e982499c5213f46bc41d38d0e19bc1e381d3049228ac12b8b6b166214f422f876484af19bc12b8e1905420b9a12bc66f05b22c12124c66f04923864173824902d2074c1e386730cde1a043ee8b05049e1c2c28582568493074c61d83c683a7074c3378e290a0e35e4124904083a705a433783c71ec638640e982e78d0e196c34087650fba16c44c441d3878e05a47b1866f033a1a043ee87e50bd2147c1a48e29151a251452e84010886074c231425786e2196c09b87270bc908b629a897282d308b4343866f075a05a41738b5112ee2d0424384f30a862ddc5bd85f504ae1d9417a90110a550b9e0b483ad045a19bc32d85fb0ea20b9c3ee868109e62d5c3088b5285cf16bc2fb86870b4e17e4243836305ce207c4ad45fb8b5e17dc343865b06e21d442fc87dd0d0213cc4b890110a861c6c17a8331018117e62fb86870476121c38d86c0847716bc34387b30fa633fc17a869283bf3e2c1fd41cd9e46077a0b4c3ad02d219bc1e3865b0a2a151c09b831f05d6121432b83b305220dc451585f905f2073442b823a8bf320dc11d43ad870e18442d141cd8d0e16bc3574169845a07343378687078e196c0b48011130e1a043ee87db075a28ac2fc85fa875b004434087dd130e0eb45a88b5712e2034456e43ad8d021f743c189870d0e196c1d685f5082e0604088886d1a5117e620b83630e2214aa0b4c1370a2e060464d810902d21adc2378cb08b631a1c20b85f91b21073611683491c5225142d883870692294433786810fba1e543f2851f0d0e14fc2fa8765039a2a322f2c5af0d0e1ecc3e98cb7090a32aa2d8cf6f14a908b61e3822d0436146403b872480a31ab4028439f849e09b2116c66f073e08b434383c70cb62cfc5a78e29090e04bc1b98291051a060417a824f16da28ac5b585b11e8908b61cf80110cde0f1c34087dd0f661e0c116875f0d0e19bc19b81dd0bee1d646db43379af22d041b98337051908b6337839f00221a043ee87bd0f660f1c11687610eb633fc2f2824f1b62355a116c66f073e004434087dd045a1d745a8422d878e0e7c3b1869b06c619bc00886810fba1e0c3ed83490d0e196c34a81110eb608b436347639af204bc0c0872a8b3b16744f647618f061d7e088812f0692293c34a8a508ebb2cac1e88b3a873f0f1c098875d09de1dd42488077073d1d761e381310cde1a043ee87950eba082c1d989b513862cc45b58b5119322d7a3aec517078d1d6e22f87598302141a3abc63d0db10b4e6ad82d311c11d5667b82af00151b1e5288a4d0076293a1e3c6c70eaa2a52136c3c704d91d563638a970c262a6a00acaad15622ad400a8aaa8e973f6454d46c78e961b1a3a8cb470e9f18445a1434d914a0d344eb474b851618442974747899223ca3a0c9e706ce2b620dacb5d036a2b8239ec64d0afa0f4c1be45e58bee1792393c2f50511179658285af136a093c1d985e48c43150c31045a78e4e1b021d6c6870cb62d1c5b885a7075a0d8c0ee43ad8fb61f743438b4716e214ec1168b7a845f11ec3d586ad0eba0eb411745fb93d625c45a785fb21211ce66a68b6a8cc319847e544098a2a102219ac4fd06690ebe27b83ae8e6f17f467d42d785ae3c9a0fdc65b03f5139e24784e686231984188462f8a761dda132c65d04c9070631781c083bb14ec0ee446188c2309239ac5a31709179616e85e51b651cc64a8820d151d125624a84fd09ee264a397c0550ddd1cae4f4836715b51c4611687108e531c9c27d889506de2292393c9eb06de25c2116c5af04591c8644a836911a91c7e4ba836915c11c6e5e78adc8e33267443689a6845b)) (q (ReplayFast.packedGroup 6 0x5e46ea437d86fa080c22845238cba361a1decaf1112905b649585231195003e34683bd001e05b236cc32b11851b5600286d086bf0d7c4bf46d18ae6247477d46c785e64212355ce0f085118be0df83fa873328fc1cc893681b318042fe88af13ba282450c8a1f01b224f22e7c5cf0bb11256458894113c2283451180d91435114632a85b906f90dbe344868b160508166c48f3d1a4a1a641db8bfc83af12540eb8451040a0dbc3428f3e8a5716cc193416f89a62a2c295816e8be30a6c19342e598ae2b5c1728c0a800f18bc003455989a617c42ac8f3d11050e665e88c0713a231dc1cc8c2c8a571a043b287dd0f6614aa307c6ab1271088e23d860f04451b0623085f88d571a0c33a891480ff17c43138b2513a63154604807f15a91a767c786828d3730c45ea8c7b18160e644ea46938426227c2d8891b11a2241c03f88dc85cb27541728b268d0f143439e467185020fea323ce3f02a518be13f80aa8b73104c37c452b8a5621f42dc462b9246249c30a8920855716cc155460787fa104c3038c65180e31dc5e88c53191e0edc5ce46078c460a7c22187a70f661e0c303429f97aa2ecc14f8ba08c472fcc5dd8c5b01ea3172303c5f90c0e21f449546078bf221f46208c5b15fe2fe22f2ca0b202a242c13387dd0fb61ecc3c18f0b0bca181c3118a2f06ce2c522f2c5e50c560d9c34c8b1889ff24c460084ff18b9179e2f389368c572fdc5668c3e85671a1430a89c712623004624836f0565108e4e88c8318a6323c632836f0ce2108a28ec98715a2242c3ee87db0f661e0c785851d0c0e188c3178bfa8c4717f4323460795a2185431186010bfa28a228ec90b0fba1ecc568851d0c5631e43028a408a3b1e0c4c386850ff215542768649054e0ff42f286070eca327428e85d88ce72f4463b8c8301ea301a323c87d0b821d5c6014643876e301a317cacd188518ae642869918f1188e30a80150db22b3431e85c11879005600a8bef20122f9a303c36f0d3a2b344d645fb898e24da1fac6ab0d5240fc1fa83ef088917e66248acd180117de17b84c90d162c52269c4d30c0217fc2fe89fe811f023c515459d8b3a31ea2abd015130e17c417b85ee811f17cc0478210821b04346258557184d17d60868c5e8bdf27446038c53164624dc06c8c648ad717cc1938a2a88e718043028c76842311cc2ec85de834729cc108856b0aae30c2056ca2b01ee2d8c48581a30fba26ac368874d0c261b8c29f80ac8bdb193432b857088e7173c2f285fd1432287c5178a0908e628b22f2ca411446283414f8a1a8bbf228444888a3115a22ac02e88b48bb3180430289288b9f180430289bd18b22c445fb80d9187d068e35f85f103461c3223ac6270895053e80a85d90426173c23a862d21020414108856b14e6053a23ac7c90f9632742f68c2118f6310456584751255176635f85f10b720dbc1b3861512d513e632686570aea13b2119c2330da90a7e2ad84f88427084c14f89688b3b26fc6208b130c0e2b2a271cc8d15a61c34631859c82df05bc2f88764832b13b40ca84e282a308cc806816081f703ec0a845d19eee41aa2d3ccd3054d141e28380890742169a2e7c937023e04122d8c9111236158449c45a786fa17622c8cfe705d10cbe04484130c8101b63a9806c85730c9c15c80890455088e2c882228657169c197832b1cfd169e3f48ed28b3b27346028b1f00fe313a2c6c36907b5160e017801f02851496377828c8a0f015402b828c823f30b46298561191d042e08f810a829b24940a68ac489e3150c29a89ae856f26fc5898acb056e3102085cc1918ce1584085411f981e047c08544c385120a440298f2e85cb0da417244b58a861a2c1b4842889331cbc14640f58b5a03d2223c6430a8a226427d899288672fa429c899e885f130c5cf43c7878e2d0216ac07708f60b52207c9810a722da2200cb4d09e62cf21ffcba509e62e621e3c4f316a10b6616c8b2d0a7225b21d6c3ad129214d44a343ad8a8614e453141d583aa25ba1cfc4f1168108be1df822e838307043b243498cda13dc3b243318c8e140c2808b3e85cf196c198876483c70a2419186b50d5a04cc0aa81e300450b561fd860d1f1610ea133c5d10ec90126024874a84cb1a645c042578fba1f7c3d98264809301246b28b8a83d715546e141d38b7e18f4252417f89e60cb20b4c4870c5d01260f583c702d2012412b81d30cde05fc133875105aa10cc5bd42d58a920f1c28782a114560b5435a86ad08f616a42cf821f0ade103c07680a1003e173a16ac22d0b5e1a1c32d8d890eca093c16a86230511099e0bf81eb14560f1c0b4804904ae074c343866f130e0a843b286e70c2208ee5b684fd168505fe12b8373009215441e3812f1e0205a43f3865505fe0b042a8851100ee0ee41e983fb1dae05fc0f741eb86920f1c12b81690092074c61d875103d608b62a1822c83d7095c1e3804902d2000461d823b0cde074c3a8847b073e16bc343865b03d60b5413383ff09660b9a1cfc2f520210b9e2d785490c1a00043438cff196e093c1d982890876195c17a864d07fa3d4438285551ae10b56244849b15be25cc1b480c083d717dc0f5423b878e05a402482571876074c343866f130e08ec5bd90a50ce617d43b2423b878e05a4024825703a630ec4c387510d0e17dc2d7823b0cb613f45b88b6d0e3e) (ReplayFast.packedGroup 6 0x18ec1e74231807a08c42b18236888f18842b28157088e1fe211bc289007a1264047828d0a4a013411882f5046e13fc26984c7000a0a8480a869316b21afa263c231000a00f4144849903f61494146804d05ea0a84047850d042a28542aa90150ac608dc27f84d3082e1ff426688f2846300f4118852500e21144146804d09320e2404784c7208605d4150806709b615b48508605009213fc4c2811489ff11ec3048f2c822b428454581150d0a18ec1e78b4a822b045435f44c78a4a01c4118828d0a1a0854061845184d23c9c84243b1844a114200ac01518050e5e385817482e714040b98503098e18545fa420d841a2dca089c4ff022618542f342f786561cc475942a9a1421ba428082a100ce136c2b690a10dd218142a18211822e04120e4c4c300f211bc39e8164811f0e5c130825d04b600f4140827704fe023a0e1c2bd17f5053e30285fd13e9023e1278389054214ac00286f908ea05b4079808f05220bfc0b0832b000a18ac0b6838908ea0a8428d83b10bda15540e182a9041e004c44f8937039233c2047c24f054214ac002838908ea05b407986f90636130c047832a81e7229c2fd889b0bb203cc2d686150a4614fc49340f382e624c2047c11102da0e24002847505421b0c33284ef0b1203cc05080b90536023c1088531029e004a047c111011d084629182f70b5a24c2079c3f302da089407983ed0a360f941f984ef0286040c0888389000a11d415086c303f608943328589087a0ff42ab86c90ae2182423885550a3a14c4108860e8aaf13bc33389870bbe08442ab8abb056624e22c4c98309a61aec47d893101ea241a295c2250a560a4467182ff02c114ae11281110636130c06184ef0445114632e87391a81101e5ad81b316950f665ab83d90d0a1a2c59243d983662d1a1cbc03d0a4a0a34144849907b201c43288397080e23c41c4800508ea1c84361804915a214b430580b10a620cc47628eeb0b7a1d92203c28d044a1b8a1cbc03d0a4a0a24038822509de146c22885ed0aaa0e5c1c4840702e912b62ff85fd178511d61128685208e350a228c2150519101e033856d2142417c374890b0a861f743c1855f16ca034430a8b0887b301c402683890c9a195c0888225042a1c741d880c3000a0ef478b810687630894277851b0bda15541118397800a0bc647882a98ff223ca12ac5751e960314363422385420e240ba820180ce136c2b690a10c0a1ba42a18105857a0702056c3450dd500f601e851302fa02b4130825d04b60a04289824f06360414312867d0446030c1008345046a012440942018a26151c17186eb07d202fc10042358ca638fc1a242238cca0f7c11186b1016a0882111c5130fc2193c32983451e4a38fc11183fa820b144c376848d08561bac1d983dd016a01e441d855919fa08840618e3f0da6205201ec0ad050208d4056826104ba096c12a8291025608941c482a1020a10fc1a282c3077636ac26986a70296405417881650ae6030c00285df123a0aa464e8eed1d423ad46f08e810ffa411c069803d0c3a0e5a178c3bb05c61acc16183d307f60ce4260864905360ec42958be284ab0c6c08285890b2108d61fc850904aa0a4425684a9025602b4082825d0d86089413086650cfa08d42388272846b36ac11a86b905e2196212ac2550b120fbc0824255815a097428482ff02ca0c6c32b82251fd63434298901509a60a8427783f919c60952056c2891962195c32682fd015a114420385470f561bac05a80bf111e088431485a90af20f647d24407851a0a2409f80ad0e1a410c22886571ee611d439683f10506101c1714475844a195c7b9838905fa04140618589000a1c842c786a7123a1b4423a88f088a30a2417e865708a21eac37580b5017a0fc43634451851202b414684510cae3dcc32682fd09a61c12386c64d0cae1cf403c8f168e0b08947b9813f01520a841c483e707e20fdc14183390d4e410c0a585730ad616042bb814d089611d435e8908829b15cc60d81a3029a3a0235ec4fb169d15de7628e2f1dc22bc435e456b800a428438284fb0696140c55b4451844a195c7b9813f01520e24082873d0dc6052c2b9891d000a3a8475a8e3103962252082c389020902b6144828d0a2612b405686510d8602c43058273809203da056c3f9051a1424821851305120bf432a813f08a202d405c8f13053615ac27782fd04e60a1417080ac88a319941448651051a12b428986c30d7217cc09f80a105421424821822509de0e2417e86c7017a03142bb80ad05c20a14190870d02ea1142386d0a10e0a053e2388048815b0a841128389015a0df470c8705029e05d42ef470b88de0582382d01521420b6435f46f9919e233430a88d28ddf30141258afa8b1f163c2ff860312510dee2fe860315462f4c1bd8af28d931994377814301420c6c0818f5d046a1962238c68d0d910aa680a8471121a227446c892d122e336c1ed418f87962cda0bec2a9052105e60be8e7f02f2377a0bec17d031e372a12ac6bf11e1041603c80bf044a15d412a8175020a1ccc41e8a8110890956401880b102a20143ff805d101108e603c8083010a338c00288610ffd06266ef81891d6508de02480051166237449589350cba092a11ac389046a08dc12a82390396019a371c215018511462ef891d160e3b6a0bac451031205d46e544519cd6)))) (q (q (q (ReplayFast.packedGroup 6 0x12b431686150b3a1f244ea80d1164d011e0e9804703ab0e8415341d3874e0a9a023c279071e14642bd838902d60fec235858b1ae2107c02381cf9dd23b0480e8eca808f0e240ea81d3202a07ec0e78f0308b61f5c2f185ad008d075603483ff0bfe178a0e9cd2909e61c6a023cad1202a0e240be82e7008d073e5a984f31685019e80a81fb05ea019c2b690a106f62614374905f15a201ec2d6870906d20edc56f84890d5d028e05182c8839700f402480410396183480882730caa0cbc15341cb84e600f4020860b04ba40e480886510d86154c05840698bfa180c59a4041807a0104034811504e5072603385430dd1070e2d68bfc822b01241978c510c8216cc08a419f89e22fac29c89a0832b08b40ea406980d201ae5bf8b7b0c2a2dda034c03d008201a44c284d3007a0124054804100d20a841c4806b049e01fc065817d8cba100c2f58f3d0a461a64319863f17961d940be8b4280ff417c2d690150a4501ae020803d0cba134c02480a900d20a84146828902220bd480a814b080617ac3c2807f00d6074c0bec49b076e05f46548b3282fb2f345e58677154901ae150901500ee01ec32e840b1e16100c2f5857b071205ac5448b4b099a19d422d806b008e33ec5a1406b9c3a3a446ed81ff06c9011e32e85bb008e3c6425e85050f1e10943ce86e100d637440ff85210acd01fe13385f90ce618546058acd18ad01ee32e84030bd6428482f86e915a216b41738cfa80d3145409b817c809309844ae404180f60a84020824f03f601a40248ebd0026428403f8a3b080617ac67f84e280d301a401e804104c2096c1978609022a19542d98291070a048c0c7c087057101fe5898acb18e60be40e74069808201ec127806905424284073819703f616744c184030bd604642118f3f10fa2f2a034c03d00ee0104130825b0386065403d804109a60e246d5818f01960a8403490a51306099a034c07b008200f403b84d303860e246d5818f0196260c12782a100d207ec2058f0b080617ac34c8b6d09fa0052034c0cb03f6260c26984030fbe38bc6ef819f206232ec26c84bb07a601fc36d80691de1070e1c480411b56063c03d803d054213bc288819f9516032c4c184d30ec9063e03d89830082093c150818e832b0e1443b8fee831f1bc42b6818f0d0a1a2c5a58af5066a2c3a0c7c56d03f6100c2f5869920bd032e342868b19ba25ac57a808d13c901f68188f9f1575010602080f70082428403d8013007a07ec0cf82890caa0a3409982a10712063c05484d300fa15cc0d18efb0d3a38c45088bd5011a2752020c07b007a07ec03b819f05121954146813302220a840b58049031e260c05484d30e3a070c020801100fb01dc14482fd0caa193432b828d026638fc12a864107a60652020d0150542134c201878507123b1474f8e2f1bbe010403580cb0db60724229862708b601f20e4d01503920a4c56683b71659072680a8a890cde1d920e1c1c3213a289a0e1d01503f6105c3ee8cbb20bd067e144803d051a04cc088807b09de067c288865505ea0a840fd824b002642840cb81c3031e28e435581c8838742840cb801303f60a841c480a909a6106c2e481c3034615cc718869d1d6a072c4ea424b8caa0a840248a8b031e260c26990150ec9073e589824b145907263778a0e83870d74575418f865e045630482a680f70a841c4803d026e40e4148825b05fe0454850807b0d96139c6d58e2701ce1c740c7850b077616420c7c1a30ae636647508e551c62073c4d489d51b0226ba03dc87700f5045601e81372072096c02485170522195432b831f0b221acc28382a6811f1a1455d81c2807b023c01e81c9202209740c084990a4a160c0fd804d00e206bc08a87210b1e063c0cb88dd11a224e444f84211235063e0d780490c160e645ac858f0e4226143a34115811e00f40e4825d09320604292804d035e01c42c190110712045485083cf208605e40ba83df0b320ccc0c743cf85fe14340b08178822b023c01e81c904ba12640c08525009a06bc0388583022240441c480490c160e6482183cf02f215b44c28b5902290f3e04781c90302404401e825d0932160c2928071009a06bc024860b0732410c328838907b205d44c283ce87b3166c2ca80b0879f023c0e480490c1640442778181007a097424c85830a4a01c402681af073204442b6811586f6019c08a905f1a5203d438443998caa14340d8c1b1054d07260e48236872f0e5c2ae89070a86227a1cbc2a111e22d64477903102d908de11b828b926e418449842378df214bc118c28b0c2a23ca0e4c231049e0e2401e81c9046e0e5c1cc804906be150c5a4439987320f3c2988399011e00f4332840702ae11c41fa83d8880f00f42ae4397807a07241508397009228e45ac8ebd080e11bc3098c2b139a06cc602446f985a301c0d989d0880f30c460581b313a90e662378164872f00f40478389046207241278261046e101c1508281072e081c0a88dbf02f213bc1f684ff098e046434d83990c2a2e12263ca8b157617da203c2610cca134c2a48c5108e20df4261828107b30e5c2cd8178846f0a8403384db0ada42843028b59046e1a442a18fc3080d08de81883d8839300f41188261049e0e24047850d039208dc1e7c28102f108de0fd82a100ce136c2b690a120be1814335869909660d2c2ae84051512) (ReplayFast.packedGroup 6 0x1adc3528665021a048c0c185b5009e0a9c15c807906420a647f682851e4e19644e781a909c20fea086c26b028603c407e810301f7192478b40d38dd2428410084fd213e2dd2006c151002a0c7435a838906e20dcc35b83631d3a04fc09b82e3044a410c329848f046a052c0698075027a003481f8573044a0fdc2c0857711ce1af40a6400da07e003408640d3871206342b980c3009e0014042891d037e3ad47408ea11bc2034c0f980fa82a3005418e83190d6a0dc41b986a50cca05440b0851b0cfa01dc0c2c1230266060c01885b5092d060e02e80f082c30444288826b0306050c03880f10ca608540b041838a2209ac08880fd02060fe40b04179855200120b0c511044a13bc07883e50c92088c27680050aaa0bc20a8c3190d4a1ad43328509027e04ac254867d00ba196209ecff705e504be09f84dc821b134c2b5410b8646195417e80f18be23fdc0c5828480f30c9c19080790509034602785a6818b0a9419140a58dea0b7a051c10b005e180450b4091846a0b7a042c3890da901e67fb806c80e70bdc36c406d9cd20bcc078844480bb063c115404f818a02ec19382f304860a1201ec3a91e823c9200ac01504e500960c28182802b00f40128291027a049c38982610fce404400a804f02ca01b4160808918a20f1402e406d8fce19f409e871303f6044412790110d1a19941d18cc90396405426980d11f06046403d8419080a12e42598b7d00da1a64230406d971a21f42fc405d822201742698389050209dc0368179025e0a2a036c11100ba0e2427783f300e605d40f0806c80e70a2c37c8073046210ba036c4d3202a0f2c3a0806d1f062e9c15d8ba080db15fc039404f807a0094148813d02221f9c1c480150a96013c1608085010601e46288e3f03da194c32482330a1a017403683e702f101b640888150c2a203202ed0a115a20172027c03d004a0a4409e812702221c4c3f390110d1a005433284930b661964333850d07a6028c02e804f0ce20e8401e80150d1a009480887130fce0a44093804f09760e242a5827f050209dc15386a90b5205840f081db02f21be4048820f047e21343b3876b1e861b9422b806d1b95013e2a58665009e029427285930ba2162a052cff102a207b202ed0a10dd20014280805c804b005401e810d004a00f432a8e3f058200542a5801f014a195401e8e3f0582073c30581d3002a028c20e828d022204341c481ad07f20fc413e81ef214207920f7c38915a22d6402e841e835b195401e8e3f0582073c305868d002a028c20e828d02220bfc086816505ea0e240d690a111e205e41ec8174835b182c0b2801f1c7e0e242a58ad116b2242c02e87dd0e9a0a9c15c8415050e09e414a8285043a0ad40f68175035a0d8446a41cf807a005432a8e3f0582028c20e810d0712034485081cf07f20fc41f3827d03cb2d6420f41cf807a107400a86551c7e0b04051810d01a23e0c85084d303f60bfc0b28389039e13bc454817900f616c430741cf807a0054086841d051a044432a8e3f0582028c068867303032e1430a8b9081a3134c5ac90151d7e0342097cb59202a0e24068832b0ad1043601e86551c7e0b0400f80150a9602946d8803d002a195471f82c1003e1a1a052c31b04ba0bfc1be8f77172d028e1dc8609082611ec696407b86ce2baa02ec68100f61f72012c54b025e36c410d8024805f042c30a805c802b00f400a82c1010e006401381d50d660ae41394015802a345c1394015807a00541d581cf04e6007c017803101450056139801f005e00c401e85b3002a028e15382ab0d66182c14d80b9014a028a058ce491ca2371472290ad1c99028e7bb81ef1ff207b2039c4d3202a034200ac03d07421b0c123841507fa1a341c7838900e609740c0860b021a0444058827903ca0b4414189cf07f613bc00a90a10ce6188c14f846d1dde3b4480e8ec2802b242c3ee87db1e1601ec00a890b0fba1e0c5688acd01460cb461f8c3d0c2a310a051cbb1175e18545da4015968e005430a8b4a80f71e0c2b686e907a22b345964073807a0e841238a0b202a0e2426980a300e61f9c6d8807705ea09fc13b867109de144403d857301a2068c7798ed51dc637848568ef881a32b4448587650fba117c39583d10e8101ce01e80a30742134c1238a0b202a007c015838900e619c41fd828904fa0bd439e810700f6107a051c4150b6600bc01884d50982120c2f880ef0ba101ce01e81ff0742091c28d84ef09a6282c20a83fd0b661a343328713052201cc265824f0222199c05185e501a2081c30341ff807a0e84123851b082a00bc0b084f883ab384c70f41cf81120e9c16041cb8c1215448038db3023f0b042d9808f840616e203dc56d21421ba403d8ad1011d043616781e50161028e37880a281a3282c26984ef049e0e241fc80a30bca05d414540a38ada4284374807f011f0cb43a0407399921a3433c406780e6087c0d4405d821a17d2024cc0920622fea023c08f0ec9010657c8bed13322fec5f2805d155d00f602090110ca2097401e80490396011c19f8549111e190403b851908f60ee41fd83d305a9011e139803d039601dc020825d2072060480886550c9a0bd4328865707120124332860b0d8a028c320814b00ce09e414282e1130a074c02381d504f20e3c28c83fb08d6162c6b881cf202a07ec6368f03023e)) (q (ReplayFast.packedGroup 6 0x1f6478820d12fd01ee13683b30e6d01e61db8d731b4501d65c28b37076e359a039c09f077206ba027c3bb087d01062398a3f0bfa28b200ac07b13ed003680380a4800b09cc00a80050082146403b804f034e06ac35b8073001a1ab435a808504b6098436780a302ee056c23d8f370b3e10442bc404f802a001402080250d6e01dc039800d06e21ad418e8055024609cc0c1805d006204f41e2828504f21fd2020c0150d6e001403b8073001a0ecc1c4837106e61ad41b18273009e093c18e825b04c201fc051802700f206ac0d3847907c61bdc0ad8d1501921b7480a898700ea064c0eb8f3f03460adc020407987da0032027c01506c60dcc1b886b7000a01dc0398273001a1ad4042811100aa048c06981fb07660e240c1805d0062013c1e283e907da1fd480a898706420a641428f270aea16045b58079080617ac67d8b6c80f318142fe8a2280eb377c769905d1de101ce09b80b70a2e04240d340258a321adc3569074800b09cc03c80150d5a1adc1b9800d000a01d41b886b506c601f4127831d04b6098418b807f014e028c0bb80250d5a1adc23d859f06c6093c03f838908ca1b3c13487151f4e3d4c68a80b1046e061c03940a387260174153407d80f2005435686b706e60034002807506e2021402a858304d60f141f68451193d01e6139800d0782001400a8079063a096c11a904880f300341e083bf002a1ab435b8373000a01d41b886b5010a04ac02e80d1030501d603a83ef07d6028a002c273000a00541c4837106e605e403c807d046e08940548073207e0622054c1730225021600683f1010901f603c8005001a0fbc03e851a80f300541b98371000a05e4006838900f20fb405481070da102a60068015063a00141b9826b07da01540a1810301fa0dc435a83f101f603c203cc01506e600140068055028603f41b88179044a01e2002c273002a0dcc006822507121adc00283f107da08e437a831e800b00541b1837306e200341d983bf09a600141e082250d4a1ad43328319025612bc25582150152017432c867d1c320e241d983bf09a6001423a83b1080617ac0b683b307ba33ec2728931192a24ca054c00d00f30e241f88174800b42840028e190ada095c1a5890b0a062a3a006c273001a005435a838906e20dcc35b836300f2093c18e801d00fe02e481f80a88173005403c86b7063a007400680b906e60e241b8831d0a321edc36783630d6a093c03f80a982aa02a205cc01506c60dcc1b88079049e1adc18e801d00fe009400a86b706e60dc40068079063a00741b180b90d5a1ad40aa86cf08c902e6127807f071236ac054c4d3019626140be806a814f1434012c167004901e6006801506e61adc3568079014e021203cc00d002a0dcc35b86ad00f2029e03b807507f20fdc051c2210b5101e600a8319001a1ad41b883730d6e1ab41b180a300f2029c091813303c6060c01885b5009e0ccc15340a78712410c1358451029602a42d480c308f600140538b59077902a682181fb02220e2427783f3040216940ba8555015201340aa84d3017102a62aa80a902aa3e2405040a983f6134c05480b98196111c35f860e80f30054006837106e61adc35a8513027e04ac3f081830ca6123c02782a700f20cca051c015063200341b883730d6e1ab435a842b0a1a028c091813303c6060c01885b50361028e286826b08a203c42d486530c920f8419c40739ca605c41af8e7f1fe221a2012c24f071200941cb400d84e600541c4837106e61adc006801d014602e403b822502f20a0419180c505fe09f4083816500e5031603b83230c9a0f9c2be40b98146005435b800d003a0e241b883730d4a0d8c3328085049e0c5c03f80b90cfa03143db81a710ee11e41f186f71e4a03bc33840c5844a041c06c40b9801a0214130825b014600541b883730d6a02e43db81a710ee0f8c0ad822b0be102e600a836306e60dc435b800d003a0214127807f01460e24112847501b202e406180f302d902e600a83710d6e003400e8085049e0d8c1b9807f017216ac062838908ea07ec4c38523071211d4296859c81b3062411b40b99fe200541b9836306e21ad435b800d003a0214127807f07120894130825b0be202e40508861160103162e780d90929028e00a86b50d6e003400e838906e20dcc1b184ef018a146c03b8085049e096c03f80a303420f8c36785f10b560fcc22284d31306032c0b7852316f9028e28d84ef060e1c8c0cc9015130e15cc08581a301461afa085ce551d6a3a8408e8de080ff15b437881c900fd031600a86b7001a00741fc807d802a0dcc1b8851102f213bc1b18085049e08dc03e85ef05ca046406c82b280fb261c296807d2062173c24a4085802a0dc435a810a803b031416f825b04c208d2006c01507120dc41b983630222054400680d3003a021481f807100ee10b41128107077a2bc41af4085803a19f40068151002a0c7418c837106e61a9435a8665030a089482181070186021200ec01506e600340a8801d1a4604341f38cfc821b00541b9801d00e2003403b842d1a4601d41b183710d6a04440698151063a0e2435b86a50cca137c09e866700ee089481f81fb07ee0f9c22284e50aee134c4c185550d06289a00ec01506e21ad40a8831d021a007409980f10ca6192410a8f16821b00340a88015063a0c6435a837106e6) (ReplayFast.packedGroup 6 0x29c007403b8f8a06f4138838a802f0bec389801680570e2c1a1400f8456023c0194007800a0bec01d8047001e13bc004825b00ca028c01580890b6e001c65c40a389de123403f831d04b604ac33d82fb0cca10fc0518507000e0e52051c48d0cf613bc17d866508560b8c3518cb9075235bc048cf1f0ce10196002800f09de00ec0238009049e123403f812b027e40ac17d868d1972017411585f30d66182441d82e305420ecc2ac881b188e3cf4442861511010026246807f025604fc17d86fd0d6a1a9435b8cb905c601741d285b704de00241924047808e001417d80650122009c36f8277068502460488a2b00ca098412d824f001e011c002803b20561ca4277834500fe10fc1618b6301450246032826104b6003c0238005007613bc11a807f0256029c027803b00ca098412d8235001e13bc002807f008e04ac053843f0586134c127902b0e521f84353865f08961a1404840a78dbe38fc0b18efe8147013c27787e10d4e197c048c5230b5a029a03fd0251ed101960078047000a00ec815872909de0bec3d686fd02561ab435b809116c6028c03f80bf00ca1b7c0b1857901d218a41718f730cbe221c1d9886b042d028e13780091fca0a143258ca480ff001400784ef00761eb437e86b700fd024600286fd0d6e1ad401d87ad025604fc023800f09de0bec02e808504de09347e68342810b04fc095805d1c7e01fe027812e80cb21cc27d8810808f001401d902b001e13bc17d81c5026e3da419186b50d6e093c12d82eb063e124437a82af10ae13bc18f8653010e0bb4515883b05d60ecc1508f3d006e0b6200bc2fb067a1eb47d680168077003c03f8005038a003c27782fb0cca00ec33d87c5037a057402386df1ef21c0c13781fd006602ac1d4403b810a02fc2bc80b50112003c0028f6b002213bc01d854908f603b4354859e807700140078065078e0a84515803b049e1eb408880a2810b001400780651ed60f1c00882a1145613bc042824f007607147b581b90122028405b403b96c6065401d8d890a463cf424e81c2816f11ec1dc847f0ce100ee5b1865b0076065412082048123096c0e2864100660c740484085800a003c0328f6b078e00440e28a2b05f61eb437e80850222048c01986b50372028c050870681470a8401d80a30b5e16b45c0403b96c6196c05b840308161e143c9803b0186185c32d80b708061e14626871918520f6c58e40c399163154604838d172a2f4a051c2a116c6196c2eb8195080617ac19b86130c2a368c5e3409182b2326a042c26f0146002614e8fad0012093201dcbc9184600ec5ff404785f6048c023832280cb003c032807f8b9601fc30a808480ff23cc2808b4a8037006c0af87bf01020e2a032c68d000a0bec33281c500fe096c032812301221f1432386df04550246032807f063a093c0028f6b001e004408a819509a64054150865b080617ac1e38f3d0d32174c599406580fe096c1278005038a3dac00784ef1ed21ad4032809100ba38fc1ab808f054e0ff40ca84d3202a0a8432d8403081617ac3c983c70802073434c8527170e15845a9407f800a07147b5800f0f5a1bf409186b500ca017405285f104de01fa052c2711fee028e03b82848123056402381a70c9209d42f8833b05b60c9a03fc011004b01dc01282f30509011e0ac843904ea069a00bc3411a460a12007c005008e40ac051824f04b609840078a2b0186103c36686690149003e127902b05f61a3400b831d025601fc0078cb900ba182416c400f8a621a5c09584670d021f743d986cd05b2182400780c50065005e127902b1ed21adc04883b3002e119c34087dd0f6601fc34b85c70d9901fe03f80c281470014023902b054203445b18a2b0192028c071822f0df903160629007076633ea051c0a30ec9032615082d914562d8c32d8765081613243358bcd096203246408b1b18962afc51b40d1800a1bf435286b5008e1eb4095813f20560bec02e8cb91c7e036426980d081b31bf435b86a50d6a1eb409b902b05f6023c21f826f1fc209343258299077e3dcc03680d387f20a12068c46705b21a043ee82a10cb6105c2648eba819716b405c40c5903214e443c40b98b8212cc3f18fa280933f841378344808f01240028047145602a42694047800a0bec0248713049e1fbc088804701720314054c2fb0e26096c3f78139024e02a43048c5100ba023c22640c998de31e43088c74814b1a0458287dd0f660992023c0a508be011a062c39f018a19ac0dd8535168503163408b050fba1ecc34c8c450a6a2ff205cc0c301723c542ea40c3814a117c1b787650cd62dda052c0a50c6618c4335845d0a4502963408abb0fba1ecc05240b9973614d42a08bae814b14a422f887d08b9012603f8048808f132402340a3899219ac5c340498172001415081950cb602943ee8cbb0d0218c420187850145011e02380490c6218d421440b980fe065480a82a1000a196c20d84c90eca172431b84670cd606ec3e28b1b13920de464840a58f661e0c20b86390d160dbc2e083050149019634681c505f619940de8fa704de191c02e86530246019205bc4330a8614d44d640b183be10ea054c3730aa2075408f40a788b22db2052c6890c76128457b40a396c22d0c475855f12f102164778501168d003e304800e80ff01fc300860516f501fe4fa85fd13dd))) (q (q (ReplayFast.packedGroup 6 0x4ec0f38fe0809301dc204403d807a144c2a380050dda0efc7b980af035e0b5402d403d8092151c002800d05b2096412f80b71a8a00f205bc73b00dd00f612780650c0600f405ac3b3202a3cf201ec5130cc61eac338864b0c9e195c248803c809300141f4847b0f5607dc325864f0ca6195c248848f015a39f409d8469009102b6006810104ee02f41c5833c8153145c09883cc801731440028cf700161044056809f06ea15443f580a903d902b610e82ef052a0b32055c04f0aa20efc7b980af015604ec16e8297068902ae12c825f03ea0402054c0ff028d029e1f68d84814b33a465f409b825a026a051c0050705023e30a8248801b0034035407d84de3d1a006c00d06c601f437e8d45001901fe336817e80eb29441b6897080db2cac59c8d5916510036006806596722ccc30a8b34801b003470c8005001a01b4032860300ea19fc03f84f716b501fe52a8b4f16da01fc3448b5c80ff16b4291830b1952122c5ae407580da01943018ebb08ce1d92032c07d001a01fc049807720160f8c23c887700ca135c61a813507a60d4c0c8803280cb00340368a2700fa01fc0068093040e180c0328b3f00ea2d1a036c06d0c061a14047834916a618545ab408f801a180c32d868512ea2d3c570858d16b9021652a834914a101b603e807f001a007400686030992196c34284030f0a17ac047806d014901fe002806f80fe3f1a01fc03f0ec901766c18a54802f22e42818a54801b0b6403e8017001a017404a865b0c062e1c5c7806f0c222e2a037cb870a2a02a41d98ebb154d017600b80051f8d00fe34480b2801b005c32d800c806b00143018467006a293c5a185ad168e073459e86890a460c2c06e40358c06196c03284f314a225c402e8b52801b3aec5a5800d170d005e00282d900fa005c01a8603007e025432d84c909de19a40538b830c262e0201fc02b0c26066a01ac07d002e1a14301865b130a100c2f580ab0146261403b816b099213bc19484bb02ba0214049900b06062854379806f0e0240dc0a485551a720a3c0e880350c4e00fc69a40ab897e422401540a980ee151c17181f70372192c3298657091e38fc1ce826f004a0a14381833c802f0b6400b807f0c0601f426484ef0cd21a1432d8095014e2d4c57289790b1a2d82053c685080617ac20585470b5a2a9c34c83b305c612141eb830b128a291c529858d14a101fe23b86150335005e03f807d130a02443058603099213bc05180850cae195400b8f568147028c052cb430c2a2d1a051c6850c06196c2018785001a1732048c6850cb612fc0068476810b3d1c7d487a480ff261403f86850cb602144f4800d13e1021634286030cb6100c3a1808f04a602147398522811f293c0068a58810b1a1408d8311168501fe34286030cb6100c2f5896f128a24ec1db8cf480fb00141c18005070e18542d1407984a640b203ac65b086e110c31887a880bb16b4006811b00b901b627e83b71b4625d431e8fb080cb0edc00d4063800a18542d0406184a633d429183b30c7e37240fb405d8c7601e202ac6910579013e24782c2809b14540d2404789ea06ca020c005059500ee346860b0e2e223c066853d08da0b84168817b011602642318431068a0ff41d982a720c604a4115402b9aea296a012c26f00c1006e32d801b0fba1a043188a2080371e0c00d401d891a142c33d815d1e2d006e24f8416802f13ac15340158cda1312009cae915ca1cdc571400f9792180c635400d876e3672004c01f0df5001e2a880ea800b001c07b800d000a06dc0548008801b001c07b800505f60024304800d0076003c009801704c2005200bc00500121824006800f0cf600ec009801704e20bec37e86b7002a006402a804d06b2111200ac5830036050a009c68d05f632e4095813f00b9003e00280090c121a3417d86650f5a096c130864700ba3e9c031400d8012182400281b70542001c0cb800d0222003c02081fb002a048c099805d1c7e028c047864106ae1adc052802500ee0a1403683b30026100c20587850f2600ac027801d008d00560fd804102220a840cb819f171a100c5c887850c2a1b02007c0090c1200140db8137025604fc053805d001e096c06c400d801a001c00281b70f5a010412782a1002900360028009077e0032027c9a113521a544dc404797be2fac80d8bf280572bec57e86951619007670784a4801b15347b486b5001900560fd819716fa067c5c682411829002600e800906e6001c00281b70fde1bf42698111049e005480a8f83008d00762cb8009800a06dc00480070055005e00282fb002e0d0418e84c28013001400e82fb000e1234284807f025604fc43280091d3a10ac35b86fd058e096c1e98091056100262848005091a01fc0db804f04b6002200ec007003a03da023c1fb080a12cc5be807518da21f403e401d800a001c0db801d00570a8480a815700c900760038005036e007409b813f0256029c11580e720de0444015825b015a011a015c137025600140db82fb0dfa1ad435b80a3005617c40428ff701a500ae1268299005500760028f690f5a1adc12d8261003a08d41f6807e814709bc13885f080fb190c5e840758832101425c84b30b8a18f42d684a5180101960fd80651719011e1128e270426011c4fb406596fa01d45a4404792fe2cdc03e80d6800f001c0db8004801f) (ReplayFast.packedGroup 6 0x275c1a78a4f0b5a1a5430287490062170402283b504a20f2407c835514a5007e23380110d021f743c1865d003e1a3c30289e913da27c44f586950b5a121c18687d2803f1a043ee87b3003e1a642e086a116862db431c81dc803f007c1298ffa80631ecc67d86450f8d00be2e3802f0b7d003e000814f001e367c003854d0a2e00dc1df8077089e013c7b9813504de12143298fc908ce00c438180a1050a093c11e87f51afe1aa4026803b015a16bc67f8d890f62252c3308960807740b458289aa806302ec23e862e801f270c003c005001e0004018800709a2175c009c04309e6004a003c46701ca3e8c3ee87b3000e007c52783d1149900c60078ebe805f18f41298313094627a200fc30f04a600d44f4400f800a003c000802f0062367c072801f022200341278d9f01ca197416c90150806148c3a1863f0b5a0c5452c40318a8e086c09881f1081100be007800100a20dda00fc00d049e07dc16c80b4801f001400f86b70002003c0068e7d0782012428b807704de0a14098877503560b5c7e4401f8002007c007c24f001d007e00681310a9e39f46498c111479003e03b85170002134c13b803b0356007c73e8c9307663f2400783790f6240547858031005e3db2018ce85177a3cf200fc00109a6367c70c8479044e03bc018801f00ae06fc338403184c600c40df80b507f500ee00084d3022204c46cf8e1901090096376800c80173b3c02e40078d322ccc1968b428007405407184168003000c0008007000a009401d84bf033611dc01e805d08f6002c7e38613005500f62fe853b09fa32ec3ee87e30f661f1c36b81b50d3100ee30685512016024c090812d043200f4014900707d21d52012c005004a110425f847711be15041db85ad1f8e363c048850119a9009600280252016024c0968219007a211c80581110076212c07a885a807b14440ae803d0cf6031c253838b01d100f604083d3009500ee373823b0c2a289a001c001000e00140018467097e066c23b88e3065a17f434085ad0172237c3ee87e3049e1ecc36b807a800701dc0008375000e119c00185f30bfa01a42688551013e029c340803d16e22d1c0b48b56800701dc0008375000e0014001853100ca183404f80a7007600f6577821b08f601cc16a8f370bb6026c01e403b88ce004434087dd0fc61ecc36b803b0c8a017c34c8cfb0a76093c1d9826d14ed00ee3ee87b30fb61a4432e803b0a762db45a785ad0d32121c18583d680771f8c36b87dd0f662d0c01d8b4680cb000c0038ebe80bf299c532803b8d3206d467d400380ee00041ba80030a32152c577821b0bb606ac096803b0c1a027c23d807305aa3cdc01ec755159e01c41ad80e11e7500ee28c80770002086c0d5811108ce001c036805f065a13442eb804300fe004e30a8b52800701dc0b5800106ea071c00382a30022004c2a8860d013e029c052800303d100d63b2902d06260152009c46700221a043ee875d00be01fc0324001802600d40038005007a01bc000860d0126087c010827b04ee09c413782d10592020c04e907b0075008603b80211f9e3eb4142403d802600d40038005007a01ba02cc2d306da041201ec0010c1a0014049900b10ee11e401e827b04ee0b441648097206e0d44104403d812601dc0108fcf068e0a12009c035000e0014233803d0a92004c34b85fd0336146416a83b309a21a043ee878300b229bc4a6822914cd004e0028007002612fc2f088e31f8e150c6a284c8802700140038035007a1524233851905aa0ecc00981950cba01d40a2861f0d0a023c553407588ce175c34281cd00ea1774187830880eb19742018aa70f0a2d4c4bc86191685004e34087dd0f6633ec2df85c70bba18f421a83ad0626004c4bc84b5168501c63068259072604040418f36807b0014003801108ce1a043ee87b30f0601d401e800500221a043ee878300e201d64c385fd00b22972038c9871a8a004434087dd0f061d9434580d506262b74570869515b501664be8b570c322d1a01ec6990bba186c8164035800e003413b80348077143406383910ade0f541588d6f0cae054a01ac00d049e00140348985006a008423b85ad1f8e1a146a28522806b00144c2803b006a019201dc19d1a9201fc03a4025897e237c19a805c804319ec002900b087234aa003c0250a9e008430680a7077e013c80380ab000d0086012803d01520dd4002848100d2066c23b88df0b5a19ac02e802109de142434080b90fba1f8c12785e90dae00ec057402180b2001405b83010041016604c825f00e20f0409d8058816f115406f40a98a9e0dd403b8e7d0a2e324c09883c10776194c32b84911e020e04080826f049a0a1444680a8801f170c2e385ad0bfa003a024c34508190096002804900de18342a683bf200e01dc28b803705c6013c09286530cae0f0c080826f004a0a1415f8d7e80930014006827704be00f4024806f09ae024c7a383d310ee0d6a024c00500d200341278049016e13bc0658476816f145c01e801d009300f400280491a8a4054006824f1c3201943018f3d07660ba40888084815b2d5427b8b6e810b197480a8523080618fc3a183150109012632586570922123c056403d8a26001401e804908d2066c23b805b07820eec2248381004309bc12c8021015f1844015405b80921eac0fb864b0c9e194c32b8491091e)) (q (ReplayFast.packedGroup 5 0x1d944e1886a800f001400380010cba002c0098d9f0bc2003c00a801d097e0d34302801f002213bc28088b91f8e0b4c6d382530d0a00ac2918f3d083202cc31e83b3096e11ec2a48609087613fc1fe808b058a07ac0ec401f8c0a12fc2f08d9f001a237c12780391b5602341db8ce11e7900762678b21028200b41318024802b17842a2854311be1bb425f400f800e004c2f080011b3e002c1a68605002a003c25f8b5900b222e4528811700aa011a007c001069a18146cf865d001e02cc34484030e8617ac030801c801f00041a686051b3e003a00ac0070026178429c80b28027001c000865d069a181400a84bf0026007c28088b91f8e0dac12986850806148c79e87430c7e127418a401f8026001c000834d0c0a355c0084015802a0004003834d0016133c590842b02523f1c1d9868501661bb446f8537002e0eec0678dac802f181470540158002001c1a68013002e12fc5ac801f1172294480984870fba1e0c5608171002a28147e3401780260004003834d0c0a002c32e801700b60ecc7e384770d0a2a9c1b5801d917213ec528401780020d3400f88b914a2404c3ee8427148d004e0038013097e14d40594013800e002c02d83bf11be14dc059401189923f1a005c0070002017400580111b3e178429f834d0c0a004c25f833100b2084445c401380020d3402e85e10a7e19ec331848d002613bc00b8da700561bb4346800d00820f0402987ba802700041a686050bc214fc6cf902d049e0092008c00700ba00041948011097e0cc429d834d0c0a01747e3801d016500460008007069a002c0098021002e0dac0084021800e02cc0098001069a181402e8329003a3f1a00fc60506d601e200ec669196a13242ad87e506ce0dac3fc8e150b0e147c413858501b607e41bf40138016001c02e853d0dda237a008c54f000e1f047ac83b307760f0409480c1019e00aa007d02d04a62944336803e801700040038fc700163e8c3ee834d0d0a003c6ab8c9c801f001c02e85330165001e0028007001e0044009815d0a1e019c0108271018e15bc1ea839a802700040088007001e261c8058111029e367c009823b144e28942d686850a46094c0318a5c8027367c00e84c900aa07044c04011800e0044009401d8d3e293c03c89e88027057433d900b0a2204840968033048a0f4c2744011860201f2007c0950039001e002800f000e05ac000832900ee004400483b30026296452e861514c1004e0a78467003e13442eb8013003f1a043ee87b30f0600ba004c47b0a32152405883fb0d52043c7c580230b3e10f40048dbe8023119c00886810fba1ecc3c18795003e296452a882714a2) (q (ReplayFast.packedGroup 3 0x20c04386ff0a320ab2004c00b001a1bb4005800d00ee0efc004400b80a22bba001c005000e2154001884b09fa001c0028003004e0064000800b1b3e0524805885510960cd44238089010614ec00d83b3087a11ac427866d075e00d4415400b800e001442a800310960cd4423853b0016213c0ae867b017e02f41c5857501d21e42005c5510cda1a043ee87830f8e21b41d981111112401a001c00710aa000400c802904c6002c00680030fba004427b800e80231a04336800f8dda213a001c0011b3e1974001400b9ec604c4427883b001613bc27b820b1386208c41683b310d6005a005cf63109e19b4240883b06c6) (ReplayFast.packedGroup 2 0xa000400386150005000600080a2800f00041c340038e6a0006035800103022e32000c001000e00142344001800e000441086050002001c00c8029000a098c01380030012212c00584f3109e11040a4900a8017208400c802904c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31620 : (runProg 6 (evenMask 217) (s31620,get4 s31620 0) p31620).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h3 h23 h28 h32 h55 h64 h79 h84 h93 h96 h100 h109 h116 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u119 := (R u55 Z2825 55)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s31620 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3990,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z722 7),Z5264,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1879,(R (R Z5781 u115 115) u124 124),Z1879,Z1879⟩,⟨(R u62 Z2787 62),Z6894,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4676 u114 114) u115 115),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5426 u93 93) u115 115),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u100 Z2074 100),(R (R Z5865 u115 115) u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7262,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4861,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),(R (R Z5559 u93 93) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2258,Z6152,Z2258,Z2258⟩,Z3424⟩,⟨⟨(R u28 Z558 28),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R Z1577 u23 23) u32 32),(R (R (R Z5643 u32 32) u96 96) u115 115),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨Z2463,Z6500,Z2463,Z2463⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4204 u32 32) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z805 u79 79) u96 96),Z5294,(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1924,(R (R Z5805 u114 114) u124 124),Z1924,Z1924⟩,⟨(R u55 (R Z2849 u23 23) 55),Z6967,(R u55 (R Z2849 u23 23) 55),(R u55 (R Z2849 u23 23) 55)⟩⟩,⟨⟨Z294,Z4769,Z294,Z294⟩,⟨(R Z1075 u93 93),Z5460,(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2159,Z5930,Z2159,Z2159⟩,⟨(R u126 Z3197 126),Z7367,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z467,(R Z4884 u115 115),Z467,Z467⟩,⟨(R Z1337 u92 92),(R (R Z5583 u93 93) u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨Z2308,Z6244,Z2308,Z2308⟩,Z3489⟩,⟨⟨(R Z593 u92 92),(R Z5019 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u65 Z1692 65),(R Z5715 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2502,Z6612,Z2502,Z2502⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4408 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R (R Z5311 u120 120) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1974,(R (R (R Z5826 u109 109) u114 114) u124 124),Z1974,Z1974⟩,⟨(R u57 Z2947 57),Z7078,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4797 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1116,(R (R Z5487 u109 109) u127 127),Z1116,Z1116⟩,⟨Z2196,Z6016,Z2196,Z2196⟩,⟨(R Z3234 u64 64),Z7531,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z487,(R Z4934 u120 120),Z487,Z487⟩,⟨(R Z1391 u92 92),(R (R (R Z5611 u32 32) u96 96) u114 114),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 Z2365 62),Z6313,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3550⟩,⟨⟨(R (R (R Z649 u79 79) u93 93) u109 109),(R (R Z5046 u114 114) u127 127),(R (R (R Z649 u79 79) u93 93) u109 109),(R (R (R Z649 u79 79) u93 93) u109 109)⟩,⟨(R u100 Z1753 100),(R (R Z5740 u114 114) u120 120),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2582 u52 52),Z6731,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4460 u32 32) u96 96) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z904 84),(R (R (R Z5351 u32 32) u96 96) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2012 71),(R Z5847 u120 120),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7167,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4828 u32 32) u96 96),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,(R (R (R Z5514 u32 32) u93 93) u96 96),Z1182,Z1182⟩,⟨Z2235,Z6071,Z2235,Z2235⟩,⟨Z3355,Z7701,Z3355,Z3355⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4971 u93 93) u109 109),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1473,(R (R (R (R Z5627 u32 32) u96 96) u109 109) u115 115),Z1473,Z1473⟩,⟨Z2413,Z6408,Z2413,Z2413⟩,Z3642⟩,⟨⟨Z689,(R (R Z5232 u93 93) u120 120),Z689,Z689⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5760 u127 127),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u55 Z2732 55),Z6853,(R u55 Z2732 55),(R u55 Z2732 55)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4020 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z759,(R Z5271 u114 114),Z759,Z759⟩,⟨Z1894,(R (R Z5787 u120 120) u127 127),Z1894,Z1894⟩,⟨(R u126 Z2806 126),Z6898,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4700 u115 115) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1028,(R (R Z5433 u32 32) u96 96),Z1028,Z1028⟩,⟨(R u57 Z2089 57),(R (R Z5869 u120 120) u124 124),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7279,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4868 u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1289 28),(R (R (R Z5565 u93 93) u109 109) u127 127),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨(R u100 Z2270 100),Z6180,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3430⟩,⟨⟨(R u28 Z563 28),(R Z5006 u114 114),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R Z5647 u32 32) u96 96) u120 120),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u79 79) u93 93) u96 96) u127 127)⟩,⟨(R Z2480 u64 64),Z6516,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4264 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z809 u79 79) u96 96),(R (R Z5298 u114 114) u115 115),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1931,(R Z5811 u120 120),Z1931,Z1931⟩,⟨(R u55 Z2882 55),Z6987,(R u55 Z2882 55),(R u55 Z2882 55)⟩⟩,⟨⟨Z298,Z4775,Z298,Z298⟩,⟨Z1079,Z5464,Z1079,Z1079⟩,⟨Z2166,Z5964,Z2166,Z2166⟩,⟨(R u126 Z3201 126),Z7392,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z473,(R (R Z4891 u114 114) u120 120),Z473,Z473⟩,⟨Z1341,(R (R Z5598 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2318,Z6264,Z2318,Z2318⟩,Z3501⟩,⟨⟨(R Z597 u92 92),(R Z5027 u124 124),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R u65 Z1700 65),(R Z5724 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2506,Z6636,Z2506,Z2506⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4430 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z854 65),(R Z5330 u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1981 7),(R (R (R Z5830 u109 109) u115 115) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),Z7119,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z334,Z4804,Z334,Z334⟩,⟨Z1124,(R (R Z5496 u114 114) u120 120),Z1124,Z1124⟩,⟨Z2212,Z6036,Z2212,Z2212⟩,⟨Z3319,Z7561,Z3319,Z3319⟩⟩,⟨⟨Z491,(R Z4944 u109 109),Z491,Z491⟩,⟨(R u28 Z1398 28),(R (R (R Z5615 u32 32) u96 96) u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2388 126),Z6328,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3582⟩,⟨⟨Z653,(R (R Z5050 u115 115) u127 127),Z653,Z653⟩,⟨Z1779,(R (R Z5744 u115 115) u120 120),Z1779,Z1779⟩,⟨(R u55 Z2625 55),Z6749,(R u55 Z2625 55),(R u55 Z2625 55)⟩,Z3827⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z4468 u32 32) u96 96) u127 127),(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z5380 u124 124),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,⟨(R Z2024 u119 119),(R (R Z5852 u124 124) u127 127),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u57 Z3019 57),Z7185,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4832 u32 32) u96 96) u114 114),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1205 u20 20) u23 23),(R (R (R (R Z5518 u32 32) u93 93) u96 96) u120 120),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,⟨Z2239,Z6086,Z2239,Z2239⟩,⟨Z3373,Z7769,Z3373,Z3373⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4977 u93 93) u124 124),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u62 Z1510 62),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2425,Z6428,Z2425,Z2425⟩,Z3649⟩,⟨⟨Z700,(R (R Z5237 u32 32) u96 96),Z700,Z700⟩,⟨(R u116 (R u100 Z1856 100) 116),(R (R Z5765 u109 109) u120 120),(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R Z2766 u119 119),Z6869,(R Z2766 u119 119),(R Z2766 u119 119)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4040 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z779 u32 32),(R Z5276 u127 127),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨Z1900,(R (R Z5794 u109 109) u124 124),Z1900,Z1900⟩,⟨(R u55 Z2826 55),Z6913,(R u55 Z2826 55),(R u55 Z2826 55)⟩⟩,⟨⟨Z269,Z4734,Z269,Z269⟩,⟨(R Z1047 u23 23),(R (R (R Z5437 u32 32) u96 96) u114 114),(R Z1047 u23 23),(R Z1047 u23 23)⟩,⟨(R u121 Z2119 121),Z5878,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 Z3182 62),Z7311,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z440,(R Z4874 u124 124),Z440,Z440⟩,⟨(R u28 Z1300 28),(R (R (R Z5574 u93 93) u114 114) u120 120),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u100 Z2277 100),Z6200,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3454⟩,⟨⟨Z573,(R Z5011 u127 127),Z573,Z573⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5652 u32 32) u96 96) u124 124) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2488,Z6576,Z2488,Z2488⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4319 u32 32) u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),(R Z5303 u115 115),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1950,(R (R Z5816 u124 124) u127 127),Z1950,Z1950⟩,⟨(R u57 Z2938 57),Z7006,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4781 u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,(R Z5468 u115 115),Z1103,Z1103⟩,⟨Z2183,Z5980,Z2183,Z2183⟩,⟨(R u126 Z3206 126),Z7456,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z479,(R (R Z4896 u115 115) u124 124),Z479,Z479⟩,⟨Z1358,(R (R (R Z5602 u32 32) u96 96) u114 114),Z1358,Z1358⟩,⟨Z2348,Z6277,Z2348,Z2348⟩,Z3517⟩,⟨⟨Z605,(R (R Z5035 u109 109) u127 127),Z605,Z605⟩,⟨Z1706,(R (R Z5729 u109 109) u120 120),Z1706,Z1706⟩,⟨(R u57 Z2518 57),Z6660,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z871,(R (R Z5343 u32 32) u96 96),Z871,Z871⟩,⟨(R u7 Z1990 7),(R (R Z5834 u109 109) u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2960 121),Z7140,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4811 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1128,(R (R Z5502 u115 115) u127 127),Z1128,Z1128⟩,⟨Z2224,Z6044,Z2224,Z2224⟩,⟨Z3325,Z7600,Z3325,Z3325⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4953 u32 32) u96 96),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨Z1450,(R (R (R Z5619 u32 32) u96 96) u114 114),Z1450,Z1450⟩,⟨(R u126 Z2394 126),Z6352,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3595⟩,⟨⟨Z663,(R (R Z5054 u120 120) u124 124),Z663,Z663⟩,⟨(R Z1791 u3 3),(R (R Z5750 u120 120) u124 124),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u55 Z2632 55),Z6770,(R u55 Z2632 55),(R u55 Z2632 55)⟩,Z3833⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z4603 u115 115),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z948 84),(R Z5389 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z2053 u36 36),(R (R Z5857 u114 114) u120 120),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3029 57),Z7211,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4836 u32 32) u96 96) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1220 84),(R Z5538 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2243,Z6112,Z2243,Z2243⟩,⟨Z3384,Z7778,Z3384,Z3384⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4982 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u126 Z1544 126),(R (R (R Z5635 u32 32) u96 96) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6452,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3666⟩,⟨⟨Z704,(R (R (R Z5242 u32 32) u96 96) u115 115),Z704,Z704⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z5771 u120 120),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R Z2771 u119 119),Z6885,(R Z2771 u119 119),(R Z2771 u119 119)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4104 u115 115),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z795,(R (R Z5286 u109 109) u114 114),Z795,Z795⟩,⟨(R Z1919 u109 109),(R Z5799 u120 120),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u55 Z2837 55),Z6937,(R u55 Z2837 55),(R u55 Z2837 55)⟩⟩,⟨⟨Z290,Z4741,Z290,Z290⟩,⟨Z1062,(R (R (R Z5441 u32 32) u96 96) u124 124),Z1062,Z1062⟩,⟨Z2136,Z5906,Z2136,Z2136⟩,⟨(R u62 Z3192 62),Z7339,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z456,(R Z4879 u109 109),Z456,Z456⟩,⟨Z1320,(R (R (R Z5578 u93 93) u115 115) u120 120),Z1320,Z1320⟩,⟨(R u100 Z2286 100),Z6220,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3470⟩,⟨⟨Z579,(R Z5015 u114 114),Z579,Z579⟩,⟨(R u1 Z1675 1),(R Z5711 u114 114),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2498,Z6589,Z2498,Z2498⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4390 u93 93) u109 109),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z830 1),(R Z5307 u120 120),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1963,(R (R Z5821 u109 109) u124 124),Z1963,Z1963⟩,⟨(R u57 Z2942 57),Z7049,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4786 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,(R Z5479 u124 124),Z1108,Z1108⟩,⟨Z2188,Z6004,Z2188,Z2188⟩,⟨(R u126 Z3210 126),Z7475,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨Z483,(R (R Z4903 u124 124) u127 127),Z483,Z483⟩,⟨Z1385,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1385,Z1385⟩,⟨(R u62 Z2358 62),Z6296,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3545⟩,⟨⟨Z620,(R Z5040 u124 124),Z620,Z620⟩,⟨(R u100 Z1739 100),(R Z5735 u120 120),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2567,Z6713,Z2567,Z2567⟩,Z3782⟩⟩,⟨⟨⟨Z87,(R (R (R Z4450 u32 32) u96 96) u115 115),Z87,Z87⟩,⟨(R u84 Z891 84),(R (R (R Z5347 u32 32) u96 96) u115 115),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u55 (R u7 Z1996 7) 55),(R (R Z5840 u114 114) u120 120),(R u55 (R u7 Z1996 7) 55),(R u55 (R u7 Z1996 7) 55)⟩,⟨(R u121 Z2964 121),Z7154,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4820 u93 93) u114 114),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),(R (R (R Z5510 u32 32) u93 93) u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2230,Z6060,Z2230,Z2230⟩,⟨Z3337,Z7656,Z3337,Z3337⟩⟩,⟨⟨Z522,(R Z4965 u127 127),Z522,Z522⟩,⟨Z1464,(R (R (R Z5623 u32 32) u96 96) u124 124),Z1464,Z1464⟩,⟨Z2403,Z6380,Z2403,Z2403⟩,Z3610⟩,⟨⟨Z678,(R (R Z5209 u32 32) u96 96),Z678,Z678⟩,⟨(R u100 Z1845 100),(R Z5755 u114 114),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2725,Z6790,Z2725,Z2725⟩,Z3854⟩⟩,⟨⟨⟨Z194,(R (R Z4632 u109 109) u115 115),Z194,Z194⟩,⟨(R u84 Z1002 84),(R (R Z5409 u115 115) u120 120),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z2061 100),(R (R (R Z5861 u114 114) u120 120) u127 127),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 Z3034 57),Z7244,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4856 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R (R Z5545 u93 93) u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2249,Z6128,Z2249,Z2249⟩,⟨Z3390,Z7788,Z3390,Z3390⟩⟩,⟨⟨(R u28 Z554 28),(R (R (R Z4986 u32 32) u96 96) u115 115),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1553,(R (R (R Z5639 u32 32) u96 96) u114 114),Z1553,Z1553⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6472,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,Z3689⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R (R Z5777 u114 114) u124 124),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u62 Z2780 62),Z6889,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3992,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z723 7),(R Z5266 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1885,(R (R Z5782 u115 115) u127 127),Z1885,Z1885⟩,⟨(R u62 Z2789 62),Z6895,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4684 u114 114) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5427 u93 93),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R Z2080 u120 120),(R (R (R Z5866 u115 115) u120 120) u124 124),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3124,Z7266,Z3124,Z3124⟩⟩,⟨⟨(R u65 Z422 65),(R Z4863 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R (R (R Z5560 u93 93) u109 109) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2261,Z6160,Z2261,Z2261⟩,Z3425⟩,⟨⟨(R u28 Z560 28),Z5002,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1578 u23 23) u32 32),(R (R (R (R Z5644 u32 32) u96 96) u115 115) u120 120),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2472,Z6504,Z2472,Z2472⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4228,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z806 u79 79),(R Z5295 u120 120),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1925,(R (R Z5808 u115 115) u120 120),Z1925,Z1925⟩,⟨(R u55 (R Z2850 u23 23) 55),Z6976,(R u55 (R Z2850 u23 23) 55),(R u55 (R Z2850 u23 23) 55)⟩⟩,⟨⟨Z295,(R Z4770 u93 93),Z295,Z295⟩,⟨Z1076,(R Z5461 u120 120),Z1076,Z1076⟩,⟨Z2160,Z5942,Z2160,Z2160⟩,⟨(R u126 Z3198 126),Z7379,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z469,(R Z4886 u120 120),Z469,Z469⟩,⟨(R Z1338 u92 92),(R (R (R Z5584 u93 93) u120 120) u124 124),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2310,Z6248,Z2310,Z2310⟩,Z3491⟩,⟨⟨Z594,(R Z5020 u127 127),Z594,Z594⟩,⟨(R u65 Z1694 65),(R Z5716 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2503,Z6616,Z2503,Z2503⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4418 u93 93) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R (R Z5312 u124 124) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1975,(R (R (R Z5827 u109 109) u114 114) u127 127),Z1975,Z1975⟩,⟨(R u57 Z2948 57),Z7091,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4800 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1119,(R Z5491 u120 120),Z1119,Z1119⟩,⟨Z2198,Z6020,Z2198,Z2198⟩,⟨(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),Z7534,(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127),(R (R (R (R Z3315 u96 96) u120 120) u124 124) u127 127)⟩⟩,⟨⟨Z488,(R Z4935 u124 124),Z488,Z488⟩,⟨(R Z1392 u92 92),(R (R (R Z5612 u32 32) u96 96) u115 115),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 Z2367 62),Z6315,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3566⟩,⟨⟨(R (R Z650 u93 93) u109 109),(R Z5047 u115 115),(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨Z1756,(R (R Z5741 u114 114) u124 124),Z1756,Z1756⟩,⟨(R Z2584 u52 52),Z6733,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3822⟩⟩,⟨⟨⟨Z141,(R (R (R Z4462 u32 32) u96 96) u124 124),Z141,Z141⟩,⟨(R Z915 u114 114),(R Z5374 u109 109),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u71 Z2016 71),(R Z5848 u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7173,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4829 u32 32) u96 96),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1198,(R (R (R (R Z5515 u32 32) u93 93) u96 96) u114 114),Z1198,Z1198⟩,⟨Z2236,Z6076,Z2236,Z2236⟩,⟨Z3357,Z7702,Z3357,Z3357⟩⟩,⟨⟨(R Z541 u79 79),(R Z4972 u93 93),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1500,(R (R (R Z5628 u32 32) u96 96) u109 109),Z1500,Z1500⟩,⟨Z2415,Z6416,Z2415,Z2415⟩,Z3644⟩,⟨⟨Z692,(R (R Z5233 u93 93) u124 124),Z692,Z692⟩,⟨(R u100 Z1851 100),(R Z5761 u109 109),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u55 Z2735 55),Z6857,(R u55 Z2735 55),(R u55 Z2735 55)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4024,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z769,Z5273,Z769,Z769⟩,⟨Z1895,(R (R Z5788 u124 124) u127 127),Z1895,Z1895⟩,⟨(R u126 Z2807 126),Z6909,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z247,(R (R Z4706 u115 115) u127 127),Z247,Z247⟩,⟨Z1032,(R (R Z5434 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u57 Z2095 57),(R (R Z5870 u120 120) u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7287,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),Z4869,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1290 28),(R (R Z5569 u93 93) u120 120),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2272,Z6184,Z2272,Z2272⟩,Z3443⟩,⟨⟨Z564,(R Z5007 u115 115),Z564,Z564⟩,⟨(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R Z5649 u32 32) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u93 93) u96 96) u127 127)⟩,⟨Z2482,Z6520,Z2482,Z2482⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4284 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z811,(R Z5299 u114 114),Z811,Z811⟩,⟨Z1934,(R Z5812 u124 124),Z1934,Z1934⟩,⟨(R u55 Z2888 55),Z6988,(R u55 Z2888 55),(R u55 Z2888 55)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4776 u109 109),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1080,(R Z5465 u109 109),Z1080,Z1080⟩,⟨Z2171,Z5968,Z2171,Z2171⟩,⟨(R u126 Z3202 126),Z7407,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z476,(R (R Z4892 u114 114) u124 124),Z476,Z476⟩,⟨(R u28 Z1346 28),(R (R Z5599 u32 32) u96 96),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2319,Z6268,Z2319,Z2319⟩,Z3503⟩,⟨⟨(R Z598 u92 92),(R Z5032 u109 109),(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R u65 Z1701 65),(R Z5725 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z6640,Z2507,Z2507⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4432 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z856 65),(R (R Z5332 u93 93) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1984 7),(R (R (R Z5831 u109 109) u115 115) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),Z7124,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4807 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1125,(R (R Z5497 u114 114) u124 124),Z1125,Z1125⟩,⟨Z2219,Z6040,Z2219,Z2219⟩,⟨Z3320,Z7597,Z3320,Z3320⟩⟩,⟨⟨Z492,Z4945,Z492,Z492⟩,⟨(R u28 Z1404 28),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u126 Z2390 126),Z6332,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3589⟩,⟨⟨Z654,(R Z5051 u120 120),Z654,Z654⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R Z5745 u115 115) u124 124),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u55 Z2626 55),Z6755,(R u55 Z2626 55),(R u55 Z2626 55)⟩,Z3828⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u20 20) u36 36),(R Z4524 u109 109),(R (R (R Z165 u3 3) u20 20) u36 36),(R (R (R Z165 u3 3) u20 20) u36 36)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R Z5381 u127 127),(R (R (R Z942 u3 3) u20 20) u23 23),(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨Z2030,(R (R (R Z5854 u114 114) u115 115) u120 120),Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z7193,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4833 u32 32) u96 96) u115 115),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1206 u23 23) u32 32),(R (R (R (R Z5519 u32 32) u93 93) u96 96) u124 124),(R (R Z1206 u23 23) u32 32),(R (R Z1206 u23 23) u32 32)⟩,⟨Z2240,Z6092,Z2240,Z2240⟩,⟨Z3375,Z7772,Z3375,Z3375⟩⟩,⟨⟨Z546,(R (R Z4978 u93 93) u127 127),Z546,Z546⟩,⟨(R u62 Z1518 62),(R (R (R Z5632 u32 32) u96 96) u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2426,Z6432,Z2426,Z2426⟩,Z3651⟩,⟨⟨Z701,(R (R Z5238 u32 32) u96 96),Z701,Z701⟩,⟨(R u100 Z1857 100),(R (R Z5766 u109 109) u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R Z2767 u119 119),Z6870,(R Z2767 u119 119),(R Z2767 u119 119)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4044 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z780,Z5278,Z780,Z780⟩,⟨Z1903,(R (R Z5795 u109 109) u127 127),Z1903,Z1903⟩,⟨(R u55 Z2827 55),Z6920,(R u55 Z2827 55),(R u55 Z2827 55)⟩⟩,⟨⟨Z270,(R Z4737 u93 93),Z270,Z270⟩,⟨(R Z1049 u23 23),(R (R (R Z5438 u32 32) u96 96) u115 115),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨(R u121 Z2123 121),Z5894,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u62 Z3183 62),Z7316,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z441,(R Z4875 u127 127),Z441,Z441⟩,⟨(R u28 Z1302 28),(R (R (R Z5575 u93 93) u114 114) u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u100 Z2279 100),Z6208,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3456⟩,⟨⟨Z574,Z5012,Z574,Z574⟩,⟨(R u1 Z1666 1),Z5708,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2489,Z6580,Z2489,Z2489⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4320 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),(R (R Z5304 u115 115) u120 120),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1951,(R (R Z5818 u109 109) u115 115),Z1951,Z1951⟩,⟨(R u57 Z2939 57),Z7031,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u7 (R Z317 u3 3) 7) u23 23),(R Z4782 u124 124),(R (R u7 (R Z317 u3 3) 7) u23 23),(R (R u7 (R Z317 u3 3) 7) u23 23)⟩,⟨Z1104,(R Z5471 u124 124),Z1104,Z1104⟩,⟨Z2185,Z5984,Z2185,Z2185⟩,⟨(R u126 Z3207 126),Z7457,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z480,(R (R Z4897 u115 115) u127 127),Z480,Z480⟩,⟨Z1359,(R (R (R Z5603 u32 32) u96 96) u115 115),Z1359,Z1359⟩,⟨(R u62 Z2351 62),Z6279,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3519⟩,⟨⟨Z606,(R Z5037 u115 115),Z606,Z606⟩,⟨Z1712,(R (R Z5730 u109 109) u124 124),Z1712,Z1712⟩,⟨(R u121 Z2550 121),Z6664,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4442 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z882,(R (R (R Z5344 u32 32) u96 96) u109 109),Z882,Z882⟩,⟨(R u7 Z1992 7),(R (R (R Z5835 u109 109) u120 120) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2961 121),Z7141,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4812 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),(R Z5504 u124 124),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2225,Z6048,Z2225,Z2225⟩,⟨Z3326,Z7601,Z3326,Z3326⟩⟩,⟨⟨(R Z517 u3 3),Z4955,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1455,(R (R (R Z5620 u32 32) u96 96) u115 115),Z1455,Z1455⟩,⟨(R Z2396 u109 109),Z6360,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3596⟩,⟨⟨Z666,(R (R Z5055 u120 120) u127 127),Z666,Z666⟩,⟨(R u100 Z1793 100),(R (R Z5751 u120 120) u127 127),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2719,Z6775,Z2719,Z2719⟩,Z3835⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4612 u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z969 u115 115),(R Z5390 u109 109),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨Z2054,(R (R Z5858 u114 114) u124 124),Z2054,Z2054⟩,⟨(R u57 Z3030 57),Z7221,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z386,(R (R (R Z4837 u32 32) u96 96) u127 127),Z386,Z386⟩,⟨(R (R Z1232 u96 96) u120 120),(R (R Z5539 u93 93) u120 120),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z2245,Z6116,Z2245,Z2245⟩,⟨Z3385,Z7779,Z3385,Z3385⟩⟩,⟨⟨Z551,(R (R (R Z4983 u32 32) u96 96) u109 109),Z551,Z551⟩,⟨(R u126 Z1545 126),(R (R (R Z5636 u32 32) u96 96) u124 124),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6460,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,Z3670⟩,⟨⟨(R u7 Z707 7),(R (R Z5243 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z5772 u124 124),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2772,Z6886,Z2772,Z2772⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4112 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z797,(R (R Z5289 u109 109) u120 120),Z797,Z797⟩,⟨(R Z1921 u109 109),(R Z5800 u124 124),(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨(R u55 Z2839 55),Z6942,(R u55 Z2839 55),(R u55 Z2839 55)⟩⟩,⟨⟨Z291,Z4744,Z291,Z291⟩,⟨(R Z1070 u93 93),(R (R (R Z5442 u32 32) u96 96) u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2138,Z5910,Z2138,Z2138⟩,⟨(R u62 Z3193 62),Z7349,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z459,(R (R Z4881 u109 109) u124 124),Z459,Z459⟩,⟨Z1322,(R (R (R Z5580 u93 93) u115 115) u127 127),Z1322,Z1322⟩,⟨(R Z2291 u124 124),Z6224,(R Z2291 u124 124),(R Z2291 u124 124)⟩,Z3471⟩,⟨⟨Z581,(R Z5016 u115 115),Z581,Z581⟩,⟨(R u1 Z1677 1),(R Z5712 u115 115),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2499,Z6592,Z2499,Z2499⟩,Z3741⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4392 u93 93) u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),(R Z5308 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1971,(R (R Z5822 u109 109) u127 127),Z1971,Z1971⟩,⟨(R u57 Z2943 57),Z7059,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4789,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1110,(R Z5480 u127 127),Z1110,Z1110⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨(R u55 Z3228 55),Z7508,(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z484,(R (R Z4924 u32 32) u96 96),Z484,Z484⟩,⟨(R Z1388 u92 92),(R (R Z5608 u32 32) u96 96),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 Z2360 62),Z6300,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3546⟩,⟨⟨Z621,(R Z5041 u127 127),Z621,Z621⟩,⟨(R u100 Z1740 100),(R Z5736 u124 124),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2570,Z6723,Z2570,Z2570⟩,Z3801⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4452 u32 32) u96 96) u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z892 84),(R (R Z5348 u32 32) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u55 (R u7 Z1997 7) 55),(R (R Z5841 u114 114) u124 124),(R u55 (R u7 Z1997 7) 55),(R u55 (R u7 Z1997 7) 55)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7158,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4822 u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2232,Z6065,Z2232,Z2232⟩,⟨Z3351,Z7657,Z3351,Z3351⟩⟩,⟨⟨Z523,(R (R (R Z4966 u32 32) u93 93) u96 96),Z523,Z523⟩,⟨Z1469,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1469,Z1469⟩,⟨Z2404,Z6384,Z2404,Z2404⟩,Z3611⟩,⟨⟨Z679,(R (R (R Z5222 u32 32) u93 93) u96 96),Z679,Z679⟩,⟨(R u100 Z1846 100),(R Z5756 u115 115),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2726,Z6797,Z2726,Z2726⟩,Z3858⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4636 u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R (R Z5418 u32 32) u93 93) u96 96),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u100 Z2067 100),(R (R (R Z5862 u114 114) u124 124) u127 127),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u121 Z3060 121),Z7258,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4857 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1265 121),(R (R Z5549 u93 93) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2252,Z6136,Z2252,Z2252⟩,⟨Z3412,Z7791,Z3412,Z3412⟩⟩,⟨⟨Z555,(R (R Z4987 u32 32) u96 96),Z555,Z555⟩,⟨Z1566,(R (R (R (R Z5640 u32 32) u96 96) u114 114) u120 120),Z1566,Z1566⟩,⟨Z2454,Z6476,Z2454,Z2454⟩,Z3690⟩,⟨⟨(R u7 Z716 7),Z5258,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1866 100),(R (R Z5778 u114 114) u127 127),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u62 Z2781 62),Z6890,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3996 u93 93),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z725 7),Z5268,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1888,(R Z5784 u124 124),Z1888,Z1888⟩,⟨(R u62 Z2790 62),Z6896,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4692 u114 114) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1017 84) u92 92),(R (R Z5430 u93 93) u127 127),(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨Z2083,(R (R (R Z5867 u115 115) u120 120) u127 127),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7267,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4865 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1282 u93 93),(R (R (R Z5561 u93 93) u109 109) u115 115),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R Z2264 u36 36),Z6172,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3427⟩,⟨⟨Z561,(R Z5004 u109 109),Z561,Z561⟩,⟨(R Z1579 u23 23),(R (R (R (R Z5645 u32 32) u96 96) u115 115) u124 124),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨(R Z2475 u64 64),Z6508,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4262 u32 32) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z807 u79 79) u96 96),(R Z5296 u124 124),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1927,(R (R Z5809 u115 115) u124 124),Z1927,Z1927⟩,⟨(R u55 (R Z2851 u23 23) 55),Z6978,(R u55 (R Z2851 u23 23) 55),(R u55 (R Z2851 u23 23) 55)⟩⟩,⟨⟨Z296,(R (R Z4771 u32 32) u96 96),Z296,Z296⟩,⟨Z1077,(R Z5462 u124 124),Z1077,Z1077⟩,⟨Z2161,Z5956,Z2161,Z2161⟩,⟨(R u126 Z3199 126),Z7384,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z470,(R Z4887 u124 124),Z470,Z470⟩,⟨Z1339,(R (R (R Z5585 u93 93) u120 120) u127 127),Z1339,Z1339⟩,⟨Z2313,Z6252,Z2313,Z2313⟩,Z3498⟩,⟨⟨(R Z595 u92 92),Z5022,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u65 Z1695 65),(R Z5719 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2504,Z6620,Z2504,Z2504⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4420 u93 93) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R (R Z5314 u32 32) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1976,(R (R Z5828 u109 109) u115 115),Z1976,Z1976⟩,⟨(R u121 Z2950 121),Z7098,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4802,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1121,(R Z5492 u124 124),Z1121,Z1121⟩,⟨Z2206,Z6030,Z2206,Z2206⟩,⟨Z3317,Z7535,Z3317,Z3317⟩⟩,⟨⟨Z489,(R (R Z4939 u32 32) u96 96),Z489,Z489⟩,⟨Z1393,(R (R Z5613 u32 32) u96 96),Z1393,Z1393⟩,⟨(R u62 Z2368 62),Z6316,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3570⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z5048 u115 115) u120 120),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R Z1763 u114 114),(R (R Z5742 u114 114) u127 127),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2585,Z6739,Z2585,Z2585⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),(R (R (R Z4464 u32 32) u96 96) u124 124),(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨Z917,(R Z5377 u115 115),Z917,Z917⟩,⟨(R u71 Z2018 71),(R (R Z5850 u120 120) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7179,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4830 u32 32) u96 96) u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R (R Z5516 u32 32) u93 93) u96 96) u115 115),(R (R (R Z1203 u20 20) u23 23) u32 32),(R (R (R Z1203 u20 20) u23 23) u32 32)⟩,⟨Z2237,Z6080,Z2237,Z2237⟩,⟨Z3359,Z7719,Z3359,Z3359⟩⟩,⟨⟨Z543,(R (R Z4974 u93 93) u115 115),Z543,Z543⟩,⟨(R u62 Z1507 62),(R (R (R (R Z5629 u32 32) u96 96) u109 109) u120 120),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2417,Z6420,Z2417,Z2417⟩,Z3645⟩,⟨⟨Z696,(R (R Z5234 u93 93) u127 127),Z696,Z696⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R Z5762 u109 109) u114 114),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨Z2744,Z6858,Z2744,Z2744⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4032 u115 115),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z771,(R Z5274 u120 120),Z771,Z771⟩,⟨Z1897,(R (R Z5791 u109 109) u115 115),Z1897,Z1897⟩,⟨(R u126 Z2818 126),Z6911,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z267,(R (R Z4707 u115 115) u127 127),Z267,Z267⟩,⟨(R Z1044 u23 23),(R (R (R Z5435 u32 32) u96 96) u109 109),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u121 Z2112 121),(R (R Z5871 u124 124) u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7298,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4870 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1291 28),(R (R Z5570 u93 93) u124 124),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u100 Z2273 100),Z6188,(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3446⟩,⟨⟨(R u28 Z565 28),(R Z5009 u120 120),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R (R Z5650 u32 32) u96 96) u120 120) u124 124),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨Z2485,Z6524,Z2485,Z2485⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4288,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z814 1),(R (R Z5301 u114 114) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R (R Z5814 u120 120) u124 124),Z1937,Z1937⟩,⟨(R (R Z2904 u52 52) u64 64),Z7003,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),Z4777,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1082,Z5466,Z1082,Z1082⟩,⟨Z2175,Z5972,Z2175,Z2175⟩,⟨(R u126 Z3203 126),Z7430,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z477,(R (R Z4893 u114 114) u127 127),Z477,Z477⟩,⟨(R u28 Z1347 28),(R (R (R Z5600 u32 32) u96 96) u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2320,Z6272,Z2320,Z2320⟩,Z3505⟩,⟨⟨Z599,(R (R Z5033 u109 109) u120 120),Z599,Z599⟩,⟨(R u65 Z1703 65),(R (R Z5726 u109 109) u114 114),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6644,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4434 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,(R (R Z5341 u32 32) u96 96),Z859,Z859⟩,⟨(R u7 Z1986 7),(R (R Z5832 u109 109) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z7138,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4808 u115 115),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1126,(R Z5499 u115 115),Z1126,Z1126⟩,⟨Z2220,Z6041,Z2220,Z2220⟩,⟨Z3322,Z7598,Z3322,Z3322⟩⟩,⟨⟨Z503,(R Z4949 u120 120),Z503,Z503⟩,⟨(R u28 Z1410 28),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u126 Z2391 126),Z6336,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3591⟩,⟨⟨Z655,(R Z5052 u124 124),Z655,Z655⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R Z5746 u115 115) u127 127),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u55 Z2630 55),Z6760,(R u55 Z2630 55),(R u55 Z2630 55)⟩,Z3829⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z4528,(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R (R Z943 u3 3) u23 23),(R Z5385 u115 115),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z2044,(R (R (R Z5855 u114 114) u115 115) u124 124),Z2044,Z2044⟩,⟨(R u57 Z3021 57),Z7198,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4834 u32 32) u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),(R (R (R Z1207 u20 20) u23 23) u32 32),(R (R (R Z1207 u20 20) u23 23) u32 32)⟩,⟨Z2241,Z6104,Z2241,Z2241⟩,⟨Z3378,Z7773,Z3378,Z3378⟩⟩,⟨⟨Z547,(R (R Z4980 u32 32) u96 96),Z547,Z547⟩,⟨(R u62 Z1519 62),(R (R (R Z5633 u32 32) u96 96) u115 115),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2427,Z6436,Z2427,Z2427⟩,Z3661⟩,⟨⟨Z702,(R (R Z5240 u32 32) u96 96),Z702,Z702⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5768 u114 114),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R Z2769 u119 119),Z6878,(R Z2769 u119 119),(R Z2769 u119 119)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z4048 u127 127),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z782 u32 32),(R Z5283 u124 124),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1909,(R Z5796 u114 114),Z1909,Z1909⟩,⟨(R u55 Z2830 55),Z6923,(R u55 Z2830 55),(R u55 Z2830 55)⟩⟩,⟨⟨Z271,(R (R Z4738 u32 32) u96 96),Z271,Z271⟩,⟨Z1053,(R (R Z5439 u32 32) u96 96),Z1053,Z1053⟩,⟨(R u121 Z2125 121),Z5898,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 Z3190 62),Z7323,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z452,(R Z4876 u109 109),Z452,Z452⟩,⟨Z1313,(R (R (R Z5576 u93 93) u114 114) u127 127),Z1313,Z1313⟩,⟨Z2281,Z6212,Z2281,Z2281⟩,Z3458⟩,⟨⟨Z576,(R Z5013 u109 109),Z576,Z576⟩,⟨(R u1 Z1672 1),(R Z5709 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2493,Z6584,Z2493,Z2493⟩,Z3735⟩⟩,⟨⟨⟨Z35,(R (R (R Z4370 u32 32) u93 93) u96 96),Z35,Z35⟩,⟨(R u1 Z827 1),(R (R Z5305 u115 115) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1954,(R Z5819 u109 109),Z1954,Z1954⟩,⟨(R u57 Z2940 57),Z7038,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4783 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1105,(R Z5472 u127 127),Z1105,Z1105⟩,⟨Z2186,Z5988,Z2186,Z2186⟩,⟨(R u126 Z3208 126),Z7458,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z481,(R Z4899 u124 124),Z481,Z481⟩,⟨Z1381,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1381,Z1381⟩,⟨(R u62 Z2354 62),Z6280,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3521⟩,⟨⟨Z609,Z5038,Z609,Z609⟩,⟨Z1720,(R (R Z5731 u109 109) u127 127),Z1720,Z1720⟩,⟨(R u121 Z2551 121),Z6676,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4444 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z885 u20 20),(R (R Z5345 u32 32) u96 96),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u55 (R u7 Z1993 7) 55),(R (R (R Z5836 u109 109) u120 120) u127 127),(R u55 (R u7 Z1993 7) 55),(R u55 (R u7 Z1993 7) 55)⟩,⟨(R u121 Z2962 121),Z7142,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4813 u32 32) u93 93) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1161 71),(R (R Z5507 u120 120) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2226,Z6052,Z2226,Z2226⟩,⟨Z3328,Z7602,Z3328,Z3328⟩⟩,⟨⟨(R Z518 u3 3),(R Z4960 u114 114),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1459,(R (R Z5621 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2401,Z6368,Z2401,Z2401⟩,Z3606⟩,⟨⟨Z675,(R (R Z5056 u124 124) u127 127),Z675,Z675⟩,⟨(R u100 Z1796 100),(R (R Z5752 u124 124) u127 127),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u55 Z2722 55),Z6784,(R u55 Z2722 55),(R u55 Z2722 55)⟩,Z3837⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4619 u127 127),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z999 84),(R Z5398 u115 115),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R Z2055 u36 36),(R (R Z5859 u114 114) u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3031 57),Z7223,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z387,Z4849,Z387,Z387⟩,⟨Z1235,(R (R Z5541 u93 93) u127 127),Z1235,Z1235⟩,⟨Z2246,Z6120,Z2246,Z2246⟩,⟨Z3386,Z7783,Z3386,Z3386⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4984 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u126 Z1546 126),(R (R (R Z5637 u32 32) u96 96) u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6464,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,Z3672⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5244 u32 32) u96 96) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1862 100),(R Z5773 u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u62 Z2774 62),Z6887,(R u62 Z2774 62),(R u62 Z2774 62)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4116 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z799,(R (R Z5291 u109 109) u127 127),Z799,Z799⟩,⟨(R Z1922 u109 109),(R Z5801 u127 127),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨(R u55 Z2842 55),Z6950,(R u55 Z2842 55),(R u55 Z2842 55)⟩⟩,⟨⟨Z292,(R Z4745 u114 114),Z292,Z292⟩,⟨(R Z1073 u93 93),(R Z5456 u109 109),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2151,Z5918,Z2151,Z2151⟩,⟨(R (R u62 Z3194 62) u64 64),Z7364,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z461,(R (R Z4882 u109 109) u127 127),Z461,Z461⟩,⟨Z1331,(R (R Z5581 u93 93) u120 120),Z1331,Z1331⟩,⟨Z2299,Z6236,Z2299,Z2299⟩,Z3472⟩,⟨⟨Z583,Z5017,Z583,Z583⟩,⟨(R u1 Z1678 1),Z5713,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2500,Z6604,Z2500,Z2500⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4396 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R Z5309 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1972,(R (R (R Z5823 u109 109) u114 114) u115 115),Z1972,Z1972⟩,⟨(R u57 Z2945 57),Z7064,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4791 u109 109),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1113,(R (R Z5483 u109 109) u115 115),Z1113,Z1113⟩,⟨Z2190,Z6012,Z2190,Z2190⟩,⟨(R u55 Z3229 55),Z7513,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z485,(R Z4931 u114 114),Z485,Z485⟩,⟨(R Z1389 u92 92),(R (R (R Z5609 u32 32) u96 96) u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 Z2362 62),Z6304,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3547⟩,⟨⟨Z623,(R (R Z5044 u114 114) u120 120),Z623,Z623⟩,⟨Z1743,(R Z5737 u127 127),Z1743,Z1743⟩,⟨Z2579,Z6725,Z2579,Z2579⟩,Z3803⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4456 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z901 84),(R (R (R Z5349 u32 32) u96 96) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u71 Z2007 71),(R (R Z5845 u115 115) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7159,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4824 u93 93) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1172 71),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2233,Z6067,Z2233,Z2233⟩,⟨Z3352,Z7674,Z3352,Z3352⟩⟩,⟨⟨Z529,(R Z4968 u93 93),Z529,Z529⟩,⟨Z1470,(R (R (R Z5625 u32 32) u96 96) u109 109),Z1470,Z1470⟩,⟨Z2405,Z6392,Z2405,Z2405⟩,Z3613⟩,⟨⟨Z680,(R (R Z5229 u93 93) u114 114),Z680,Z680⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5758 u120 120),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2729,Z6835,Z2729,Z2729⟩,Z3859⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4646 u109 109) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z5420 u93 93),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u100 Z2069 100),(R (R Z5863 u115 115) u120 120),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R (R (R Z3069 u115 115) u124 124) u127 127),Z7259,(R (R (R Z3069 u115 115) u124 124) u127 127),(R (R (R Z3069 u115 115) u124 124) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),Z4859,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),(R (R Z5557 u93 93) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,Z6144,Z2254,Z2254⟩,⟨Z3413,Z7837,Z3413,Z3413⟩⟩,⟨⟨(R u28 Z556 28),(R (R (R Z4988 u32 32) u96 96) u120 120),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1569,(R (R (R (R Z5641 u32 32) u96 96) u114 114) u124 124),Z1569,Z1569⟩,⟨Z2459,Z6480,Z2459,Z2459⟩,Z3691⟩,⟨⟨(R u7 Z719 7),Z5261,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1871,(R Z5779 u115 115),Z1871,Z1871⟩,⟨(R u62 Z2783 62),Z6892,(R u62 Z2783 62),(R u62 Z2783 62)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4000 u32 32) u96 96),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z758,Z5270,Z758,Z758⟩,⟨Z1893,(R (R Z5786 u120 120) u124 124),Z1893,Z1893⟩,⟨(R u62 Z2792 62),Z6897,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4696 u115 115),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R Z5432 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u57 Z2086 57),(R (R (R Z5868 u115 115) u124 124) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7278,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4866 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,(R (R Z5562 u93 93) u109 109),Z1288,Z1288⟩,⟨Z2269,Z6176,Z2269,Z2269⟩,Z3428⟩,⟨⟨(R u28 Z562 28),Z5005,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R (R Z5646 u32 32) u96 96) u115 115) u127 127),(R (R (R Z1600 u79 79) u93 93) u96 96),(R (R (R Z1600 u79 79) u93 93) u96 96)⟩,⟨(R Z2477 u64 64),Z6512,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4263 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z808 u79 79) u96 96),(R Z5297 u127 127),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1928,(R (R Z5810 u115 115) u127 127),Z1928,Z1928⟩,⟨(R u55 Z2881 55),Z6983,(R u55 Z2881 55),(R u55 Z2881 55)⟩⟩,⟨⟨Z297,Z4774,Z297,Z297⟩,⟨Z1078,(R Z5463 u127 127),Z1078,Z1078⟩,⟨Z2162,Z5960,Z2162,Z2162⟩,⟨(R u126 Z3200 126),Z7388,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z472,(R Z4888 u127 127),Z472,Z472⟩,⟨(R Z1340 u92 92),(R (R (R Z5586 u93 93) u124 124) u127 127),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2316,Z6260,Z2316,Z2316⟩,Z3500⟩,⟨⟨(R Z596 u92 92),Z5025,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R u65 Z1698 65),(R Z5723 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2505,Z6632,Z2505,Z2505⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4428 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z853 65),(R (R (R Z5327 u32 32) u93 93) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,(R (R (R Z5829 u109 109) u115 115) u120 120),Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z7114,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4803,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1123,(R (R Z5494 u114 114) u115 115),Z1123,Z1123⟩,⟨Z2207,Z6032,Z2207,Z2207⟩,⟨Z3318,Z7553,Z3318,Z3318⟩⟩,⟨⟨Z490,Z4942,Z490,Z490⟩,⟨(R u28 Z1397 28),(R (R (R Z5614 u32 32) u96 96) u120 120),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u126 Z2386 126),Z6324,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3581⟩,⟨⟨Z652,(R (R Z5049 u115 115) u124 124),Z652,Z652⟩,⟨Z1765,(R Z5743 u115 115),Z1765,Z1765⟩,⟨(R Z2586 u52 52),Z6744,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),(R (R (R Z4466 u32 32) u96 96) u127 127),(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R (R (R Z938 u3 3) u20 20) u23 23),(R Z5379 u120 120),(R (R (R Z938 u3 3) u20 20) u23 23),(R (R (R Z938 u3 3) u20 20) u23 23)⟩,⟨(R u71 Z2021 71),(R (R Z5851 u120 120) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z7184,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4831 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1204 u20 20) u23 23) u32 32),(R (R (R Z5517 u32 32) u93 93) u96 96),(R (R (R Z1204 u20 20) u23 23) u32 32),(R (R (R Z1204 u20 20) u23 23) u32 32)⟩,⟨Z2238,Z6084,Z2238,Z2238⟩,⟨Z3372,Z7727,Z3372,Z3372⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4976 u93 93) u120 120),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u62 Z1509 62),(R (R (R (R Z5630 u32 32) u96 96) u109 109) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2423,Z6424,Z2423,Z2423⟩,Z3647⟩,⟨⟨Z699,(R (R Z5236 u32 32) u96 96),Z699,Z699⟩,⟨(R u116 (R u100 Z1854 100) 116),(R (R Z5763 u109 109) u115 115),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨Z2764,Z6865,Z2764,Z2764⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4036,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z773,(R Z5275 u124 124),Z773,Z773⟩,⟨Z1898,(R (R Z5793 u109 109) u120 120),Z1898,Z1898⟩,⟨(R (R Z2821 u114 114) u120 120),Z6912,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨Z268,(R (R Z4708 u115 115) u127 127),Z268,Z268⟩,⟨(R Z1046 u23 23),(R (R Z5436 u32 32) u96 96),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u121 Z2117 121),(R (R (R Z5872 u120 120) u124 124) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3181 62),Z7303,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z436,(R Z4871 u115 115),Z436,Z436⟩,⟨(R u28 Z1299 28),(R (R Z5571 u93 93) u127 127),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2275,Z6192,Z2275,Z2275⟩,Z3451⟩,⟨⟨(R u28 Z566 28),(R Z5010 u124 124),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1659,(R (R (R (R Z5651 u32 32) u96 96) u120 120) u127 127),Z1659,Z1659⟩,⟨Z2487,Z6572,Z2487,Z2487⟩,Z3725⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4318 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z817 1),(R (R Z5302 u114 114) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1948,(R (R Z5815 u120 120) u127 127),Z1948,Z1948⟩,⟨(R u57 Z2933 57),Z7005,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4778 u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1088,(R Z5467 u114 114),Z1088,Z1088⟩,⟨Z2177,Z5976,Z2177,Z2177⟩,⟨(R u126 Z3205 126),Z7440,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z478,(R (R Z4895 u115 115) u120 120),Z478,Z478⟩,⟨(R u28 Z1349 28),(R (R Z5601 u32 32) u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2321,Z6276,Z2321,Z2321⟩,Z3506⟩,⟨⟨Z602,(R (R Z5034 u109 109) u124 124),Z602,Z602⟩,⟨(R u65 Z1704 65),(R (R Z5727 u109 109) u115 115),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z6656,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4436 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R (R Z5342 u32 32) u96 96),Z864,Z864⟩,⟨(R u55 (R u7 Z1987 7) 55),(R (R Z5833 u109 109) u124 124),(R u55 (R u7 Z1987 7) 55),(R u55 (R u7 Z1987 7) 55)⟩,⟨(R u121 Z2959 121),Z7139,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4810 u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1127,(R (R Z5501 u115 115) u124 124),Z1127,Z1127⟩,⟨Z2222,Z6043,Z2222,Z2222⟩,⟨Z3323,Z7599,Z3323,Z3323⟩⟩,⟨⟨(R Z514 u3 3),(R Z4950 u124 124),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R Z5618 u32 32) u96 96),(R (R u28 (R Z1415 u20 20) 28) u32 32),(R (R u28 (R Z1415 u20 20) 28) u32 32)⟩,⟨(R u126 Z2393 126),Z6340,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3593⟩,⟨⟨Z657,(R Z5053 u127 127),Z657,Z657⟩,⟨(R (R Z1790 u3 3) u36 36),(R Z5747 u120 120),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R u55 Z2631 55),Z6761,(R u55 Z2631 55),(R u55 Z2631 55)⟩,Z3830⟩⟩,⟨⟨⟨(R u100 Z182 100),Z4595,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u84 Z945 84),(R Z5387 u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z2052 u36 36),(R (R (R Z5856 u114 114) u115 115) u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u57 Z3022 57),Z7199,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4835 u32 32) u96 96) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1209 84),(R (R Z5537 u93 93) u115 115),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2242,Z6108,Z2242,Z2242⟩,⟨Z3382,Z7777,Z3382,Z3382⟩⟩,⟨⟨Z548,(R (R Z4981 u32 32) u96 96),Z548,Z548⟩,⟨(R u62 Z1520 62),(R (R Z5634 u32 32) u96 96),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2432,Z6440,Z2432,Z2432⟩,Z3663⟩,⟨⟨Z703,(R (R (R Z5241 u32 32) u96 96) u114 114),Z703,Z703⟩,⟨(R u100 Z1859 100),(R Z5769 u115 115),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2770,Z6884,Z2770,Z2770⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4072 u32 32) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z783 u32 32),(R Z5284 u127 127),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R Z1918 u109 109),(R Z5797 u115 115),(R Z1918 u109 109),(R Z1918 u109 109)⟩,⟨(R u55 Z2836 55),Z6928,(R u55 Z2836 55),(R u55 Z2836 55)⟩⟩,⟨⟨Z289,Z4740,Z289,Z289⟩,⟨Z1056,(R (R (R Z5440 u32 32) u96 96) u120 120),Z1056,Z1056⟩,⟨(R Z2131 u109 109),Z5902,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u62 Z3191 62),Z7328,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z453,(R (R Z4877 u109 109) u114 114),Z453,Z453⟩,⟨Z1319,(R (R Z5577 u93 93) u115 115),Z1319,Z1319⟩,⟨(R u100 Z2283 100),Z6216,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3469⟩,⟨⟨Z577,Z5014,Z577,Z577⟩,⟨(R u1 Z1674 1),Z5710,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2495,Z6588,Z2495,Z2495⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4372 u32 32) u93 93) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z828 1),(R (R Z5306 u115 115) u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1957,(R (R Z5820 u109 109) u120 120),Z1957,Z1957⟩,⟨(R u57 Z2941 57),Z7044,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4785 u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1107,Z5474,Z1107,Z1107⟩,⟨Z2187,Z5996,Z2187,Z2187⟩,⟨(R u126 Z3209 126),Z7464,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z482,(R (R Z4901 u120 120) u124 124),Z482,Z482⟩,⟨Z1384,(R (R (R Z5606 u32 32) u96 96) u124 124),Z1384,Z1384⟩,⟨(R u62 Z2356 62),Z6284,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3524⟩,⟨⟨Z615,(R Z5039 u120 120),Z615,Z615⟩,⟨Z1729,Z5734,Z1729,Z1729⟩,⟨(R (R Z2556 u114 114) u115 115),Z6680,(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4448 u32 32) u96 96) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z887 u20 20),(R (R (R Z5346 u32 32) u96 96) u114 114),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1995 7),(R (R (R Z5837 u109 109) u124 124) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2963 121),Z7148,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4816 u93 93),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1163 71),(R (R Z5508 u124 124) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2228,Z6056,Z2228,Z2228⟩,⟨Z3335,Z7639,Z3335,Z3335⟩⟩,⟨⟨(R Z519 u3 3),(R Z4963 u120 120),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨Z1461,(R (R (R Z5622 u32 32) u96 96) u120 120),Z1461,Z1461⟩,⟨Z2402,Z6376,Z2402,Z2402⟩,Z3609⟩,⟨⟨Z677,(R (R Z5195 u32 32) u96 96),Z677,Z677⟩,⟨(R Z1817 u115 115),Z5754,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u55 Z2723 55),Z6789,(R u55 Z2723 55),(R u55 Z2723 55)⟩,Z3839⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),(R Z4624 u109 109),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5400 u120 120),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u100 Z2057 100),(R (R (R Z5860 u114 114) u120 120) u124 124),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u57 Z3033 57),Z7234,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4853 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R (R Z5543 u93 93) u109 109),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,Z6124,Z2248,Z2248⟩,⟨Z3388,Z7787,Z3388,Z3388⟩⟩,⟨⟨Z553,(R (R (R Z4985 u32 32) u96 96) u114 114),Z553,Z553⟩,⟨(R (R Z1547 u93 93) u96 96),(R (R (R (R Z5638 u32 32) u96 96) u114 114) u115 115),(R (R Z1547 u93 93) u96 96),(R (R Z1547 u93 93) u96 96)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6468,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3675⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5245 u32 32) u96 96) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R (R Z5776 u114 114) u120 120),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u62 Z2777 62),Z6888,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4120 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z802,(R Z5292 u114 114),Z802,Z802⟩,⟨(R Z1923 u109 109),(R (R Z5804 u114 114) u120 120),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u55 (R Z2848 u23 23) 55),Z6955,(R u55 (R Z2848 u23 23) 55),(R u55 (R Z2848 u23 23) 55)⟩⟩,⟨⟨Z293,(R Z4749 u124 124),Z293,Z293⟩,⟨(R Z1074 u93 93),(R Z5459 u115 115),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2157,Z5926,Z2157,Z2157⟩,⟨(R u126 Z3195 126),Z7366,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z462,(R Z4883 u114 114),Z462,Z462⟩,⟨(R Z1336 u92 92),(R (R Z5582 u93 93) u124 124),(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨Z2304,Z6240,Z2304,Z2304⟩,Z3488⟩,⟨⟨Z585,(R Z5018 u120 120),Z585,Z585⟩,⟨(R u65 Z1689 65),(R Z5714 u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2501,Z6608,Z2501,Z2501⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4402 u93 93) u115 115),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R (R Z5310 u120 120) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1973,(R (R (R Z5825 u109 109) u114 114) u120 120),Z1973,Z1973⟩,⟨(R u57 Z2946 57),Z7073,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4792,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1114,(R Z5484 u109 109),Z1114,Z1114⟩,⟨Z2194,Z6014,Z2194,Z2194⟩,⟨(R u55 Z3231 55),Z7518,(R u55 Z3231 55),(R u55 Z3231 55)⟩⟩,⟨⟨Z486,(R Z4932 u115 115),Z486,Z486⟩,⟨(R Z1390 u92 92),(R (R Z5610 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 Z2364 62),Z6308,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3548⟩,⟨⟨Z625,(R (R Z5045 u114 114) u124 124),Z625,Z625⟩,⟨(R u100 Z1749 100),(R Z5739 u114 114),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2581 u52 52),Z6726,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4458 u32 32) u96 96) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z902 84),(R (R (R Z5350 u32 32) u96 96) u124 124),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2010 71),(R (R Z5846 u115 115) u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7163,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4827 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1177 u119 119),(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2234,Z6068,Z2234,Z2234⟩,⟨Z3353,Z7682,Z3353,Z3353⟩⟩,⟨⟨Z535,(R Z4969 u93 93),Z535,Z535⟩,⟨Z1472,(R (R (R (R Z5626 u32 32) u96 96) u109 109) u114 114),Z1472,Z1472⟩,⟨Z2407,Z6404,Z2407,Z2407⟩,Z3620⟩,⟨⟨Z683,(R (R Z5230 u93 93) u115 115),Z683,Z683⟩,⟨(R u100 Z1848 100),(R Z5759 u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u55 Z2731 55),Z6852,(R u55 Z2731 55),(R u55 Z2731 55)⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4648 u109 109) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5423 u93 93) u109 109),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z2071,(R (R Z5864 u115 115) u124 124),Z2071,Z2071⟩,⟨(R u28 Z3081 28),Z7261,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4860 u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),(R (R Z5558 u93 93) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2255,Z6148,Z2255,Z2255⟩,Z3422⟩,⟨⟨Z557,(R (R (R Z4989 u32 32) u96 96) u124 124),Z557,Z557⟩,⟨(R (R Z1574 u23 23) u32 32),(R (R (R (R Z5642 u32 32) u96 96) u114 114) u127 127),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2461,Z6484,Z2461,Z2461⟩,Z3696⟩,⟨⟨(R u7 Z720 7),(R Z5262 u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1876,(R (R Z5780 u115 115) u120 120),Z1876,Z1876⟩,⟨(R u62 Z2786 62),Z6893,(R u62 Z2786 62),(R u62 Z2786 62)⟩,Z3976⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31620 ok31620)
