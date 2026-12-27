import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s20146 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136351925567608) (lf 90117) (lf 90117)) (lf 100617059360931) (lf 14698602707) (lf 140753864851676)) (node (node (lf 112711552835717) (lf 9150621005030519259220) (lf 112711552835717) (lf 112711552835717)) (lf 132503030833297) (lf 120410684874907) (lf 3391845)) (node (node (lf 117110136348821) (lf 16442982504) (lf 117110136348821) (lf 117110136348821)) (lf 14161633475) (lf 57731139018789) (lf 100067102130230)) (node (lf 6375596055) (lf 1679437) (lf 1925295) (lf 8633895973994342301736))) (node (node (node (lf 872488965) (lf 1008923976355545174) (lf 872488965) (lf 872488965)) (lf 92919941079177) (lf 9003002018649834291348) (lf 3260675)) (node (node (lf 1695903) (lf 9150666049822886068324) (lf 1695903) (lf 1695903)) (lf 12550824099) (lf 8265136760400524181660) (lf 3457393)) (node (node (lf 7896026205551422750854) (lf 1103496271069052996) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 13758931077) (lf 15504007335) (lf 128654941323370)) (node (lf 15100813469) (lf 8707854107422429315212) (lf 811091) (lf 8265105207707556298792))) (node (node (node (lf 7231862348606289805445) (lf 1053968768722354278) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 837765199746654370) (lf 9076798002144061472918) (lf 3326231)) (node (node (lf 7674638256168252833928) (lf 1103463281961631756) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 9076653868811560468630) (lf 53332690018385) (lf 3383707)) (node (node (lf 118757994430600) (lf 104464745562150) (lf 118757994430600) (lf 118757994430600)) (lf 15503843527) (lf 1925227) (lf 131953878859888)) (node (lf 1351717) (lf 1827023) (lf 2007221) (lf 117659825176662))) (node (node (node (lf 11342585993) (lf 1117004870257147980) (lf 11342585993) (lf 11342585993)) (lf 1433647) (lf 15101272277) (lf 3424597)) (node (node (lf 1220629) (lf 1103496267847827476) (lf 1220629) (lf 1220629)) (lf 12819325103) (lf 1859683) (lf 963886877550231636)) (node (lf 981886983818403986) (lf 118760544960648) (lf 15906676941) (lf 963869287578779688)) (node (lf 125906229502117) (lf 132506252353741) (lf 16577781943) (lf 136351925502072)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026932877306921036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 8486285992611741450374) (lf 14698569875) (lf 17248805055)) (node (node (lf 918828891648401540) (lf 8412724221582542372950) (lf 918828891648401540) (lf 918828891648401540)) (lf 1080961229026328720) (lf 990912328639266970) (lf 3359079)) (node (node (lf 10256632915856606773254) (lf 1103492970386636836) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 55531042021443) (lf 1603338648727093284) (lf 128654404452458)) (node (lf 14966595743) (lf 114912724082885) (lf 1974385) (lf 1008908582387449896))) (node (node (node (lf 4630618117) (lf 1080981570393604182) (lf 4630618117) (lf 4630618117)) (lf 792726454291169416) (lf 103367511432038939215151126) (lf 3211529)) (node (node (lf 5435957261) (lf 1103464381204840456) (lf 5435957261) (lf 5435957261)) (lf 134152566751380) (lf 15101321435) (lf 3391859)) (node (node (lf 10805764233) (lf 134703462809670) (lf 10805764233) (lf 10805764233)) (lf 125908377247941) (lf 135805189808295) (lf 918834390011314230)) (node (lf 2885984291) (lf 6376005711) (lf 2007251) (lf 9150593959243499175976))) (node (node (node (lf 1122439) (lf 1117021362528911466) (lf 1122439) (lf 1122439)) (lf 1053944579064422562) (lf 66526963769431) (lf 3260709)) (node (node (lf 3422724115) (lf 1103472078054785036) (lf 3422724115) (lf 3422724115)) (lf 105015911276715) (lf 193520556769360) (lf 136349911933048)) (node (lf 102815008792731) (lf 14027382981) (lf 1630361895557480490) (lf 1117018062383415396)) (node (lf 99517145063587) (lf 12396716473473078771788) (lf 8121147447) (lf 128654941454442))) (node (node (node (lf 106507) (lf 1117015865373425760) (lf 106507) (lf 106507)) (lf 1450159) (lf 1843417) (lf 3424599)) (node (node (lf 14295408787) (lf 1103496267982045206) (lf 14295408787) (lf 14295408787)) (lf 860289795624386718) (lf 15504023779) (lf 1008923973335646294)) (node (lf 86322065875085) (lf 58829979623499) (lf 1974507) (lf 1035926881616838696)) (node (lf 8412526040113757855906) (lf 15101206673) (lf 1693419988264484952) (lf 963870387895713846)))) (node (node (node (node (lf 1597573) (lf 1117004869854494796) (lf 1597573) (lf 1597573)) (lf 1384489) (lf 1531272257522515988) (lf 140753998954686)) (node (node (lf 81605370723245044590002182) (lf 9150666042126304673878) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1378131176212152338) (lf 14832853197) (lf 3391851)) (node (node (lf 12282159251) (lf 1103500667370799146) (lf 12282159251) (lf 12282159251)) (lf 13758931139) (lf 130307497435301) (lf 12483723420)) (node (lf 12819095703) (lf 114912724033677) (lf 16175177937) (lf 1116994973444538408))) (node (node (node (lf 9463472261) (lf 1026943872423198816) (lf 9463472261) (lf 9463472261)) (lf 1400875) (lf 119311441649815) (lf 3195149)) (node (node (lf 11879456909) (lf 1103475376321282056) (lf 11879456909) (lf 11879456909)) (lf 3691307031) (lf 15101321423) (lf 3408249)) (node (node (lf 14563942549) (lf 134704133898320) (lf 14563942549) (lf 14563942549)) (lf 8412670172895966150788) (lf 57731273498665) (lf 1053942378832674870)) (node (lf 12013838499) (lf 14027448519) (lf 2023603) (lf 8855473075661373751336))) (node (node (node (lf 1122313) (lf 8486466144289054965814) (lf 1122313) (lf 1122313)) (lf 130303739125901) (lf 14564384981) (lf 3162439)) (node (node (lf 12013707411) (lf 1103492968776024076) (lf 12013707411) (lf 12013707411)) (lf 104466155454634) (lf 123709622460577) (lf 100067101958198)) (node (lf 120409073885339) (lf 14564253833) (lf 1062978719843958954) (lf 98967590600744)) (node (lf 125906229436579) (lf 123709085573325) (lf 2040055) (lf 1026920782142144566))) (node (node (node (lf 1206973497100812292) (lf 1117024661466447984) (lf 1206973497100812292) (lf 1206973497100812292)) (lf 12819226791) (lf 1558297154224275530) (lf 3473755)) (node (node (lf 10537312389) (lf 1103500666297057306) (lf 10537312389) (lf 10537312389)) (lf 5033746499) (lf 15772475619) (lf 94569275555880)) (node (lf 720662262378037388) (lf 129206375243971) (lf 16175128783) (lf 837769597523771432)) (node (lf 8412526040113757855876) (lf 1728595) (lf 136905708437720) (lf 1035927981933772854)))) (node (node (node (node (lf 1335443) (lf 1035944474608189524) (lf 1335443) (lf 1335443)) (lf 2751766537) (lf 9003002018649834406084) (lf 17249018097)) (node (node (lf 1695889) (lf 9150621011627589025888) (lf 1695889) (lf 1695889)) (lf 12148170899) (lf 15101304989) (lf 3285391)) (node (node (lf 14429905047) (lf 134704134488144) (lf 14429905047) (lf 14429905047)) (lf 125907840311491) (lf 9003074083391570215076) (lf 119858848301146)) (node (lf 10805829789) (lf 8707854109071898132676) (lf 16174948529) (lf 8412670153098246389800))) (node (node (node (lf 13221601413) (lf 1035953270701211748) (lf 13221601413) (lf 13221601413)) (lf 129204227498147) (lf 9076798002144061571270) (lf 3195157)) (node (node (lf 14026940553) (lf 1103496267042521096) (lf 14026940553) (lf 14026940553)) (lf 1107989974220161190) (lf 14967038159) (lf 3506553)) (node (node (lf 972865490509791368) (lf 96766150901768) (lf 972865490509791368) (lf 972865490509791368)) (lf 13893165251) (lf 66528037642341) (lf 116560716070996)) (node (lf 15235080355) (lf 14966972619) (lf 1108019663920054450) (lf 100067639132214))) (node (node (node (lf 1188972292932182022) (lf 9150611981338590085174) (lf 1188972292932182022) (lf 1188972292932182022)) (lf 1062946280693907620) (lf 15101272279) (lf 3244369)) (node (node (lf 14161207443) (lf 134699570495500) (lf 14161207443) (lf 14161207443)) (lf 855786745484361882) (lf 9445746397716005191840) (lf 112162266251275)) (node (lf 120409073868947) (lf 14564335753) (lf 15906726061) (lf 819754099502661672)) (node (lf 99517145063557) (lf 132506252353743) (lf 2023655) (lf 125356809224292))) (node (node (node (lf 112710479126669) (lf 8412724220483030745172) (lf 112710479126669) (lf 112710479126669)) (lf 132503030849709) (lf 121510733439179) (lf 3473761)) (node (node (lf 14295408773) (lf 134703463268422) (lf 14295408773) (lf 14295408773)) (lf 15235326147) (lf 15772442787) (lf 1035920283741765672)) (node (lf 990879889489035404) (lf 1053955576194228418) (lf 1925351) (lf 8043600163634562908200)) (node (lf 127004935774371) (lf 14430150867) (lf 2105565) (lf 116560716267604))))) (node (node (node (node (node (lf 548869) (lf 954875283268862028) (lf 548869) (lf 548869)) (lf 127005875298467) (lf 14430134467) (lf 2105591)) (node (node (lf 112711552966797) (lf 9150666041026793046100) (lf 112711552966797) (lf 112711552966797)) (lf 132503030800529) (lf 999920078253867210) (lf 3424613)) (node (node (lf 117110136283269) (lf 134702926430244) (lf 117110136283269) (lf 117110136283269)) (lf 15235375299) (lf 1603338648727339076) (lf 12483657884)) (node (lf 10805829787) (lf 44535388921925) (lf 1892559) (lf 8855256902879259574312))) (node (node (node (lf 1409359877) (lf 1026938374865059926) (lf 1409359877) (lf 1409359877)) (lf 97318121808009) (lf 1761367) (lf 3482023)) (node (node (lf 1695919) (lf 9150666050922397696102) (lf 1695919) (lf 1695919)) (lf 12550824083) (lf 1826911) (lf 3482023)) (node (node (lf 10805764245) (lf 1103503967650562116) (lf 10805764245) (lf 10805764245)) (lf 15369674949) (lf 127008828350631) (lf 131953476206704)) (node (lf 123705863938193) (lf 8707854109071898083468) (lf 1666396739890462770) (lf 9150548923247225389096))) (node (node (node (lf 73735) (lf 1080990366486626406) (lf 73735) (lf 73735)) (lf 1053937981860438178) (lf 1777753) (lf 3195163)) (node (node (lf 1204243) (lf 1103464381473275916) (lf 1204243) (lf 1204243)) (lf 450601) (lf 1585320401457315920) (lf 12080873607)) (node (node (lf 1269787) (lf 118759067811928) (lf 1269787) (lf 1269787)) (lf 15503909063) (lf 199018786078794) (lf 136351925371000)) (node (lf 1315073083908046852) (lf 1712209) (lf 2023543) (lf 119858848432218))) (node (node (node (lf 1187977) (lf 1117009268303659092) (lf 1187977) (lf 1187977)) (lf 11879702699) (lf 15101272277) (lf 3473749)) (node (node (lf 151734014066692) (lf 1103500665894404116) (lf 151734014066692) (lf 151734014066692)) (lf 12819325087) (lf 6913040483) (lf 1008922873824018516)) (node (lf 981886983952621714) (lf 118761216065672) (lf 15906676909) (lf 981883686088294440)) (node (lf 125905692565637) (lf 123709085556881) (lf 16577650871) (lf 1080990365949755494)))) (node (node (node (node (lf 1106053) (lf 1035940076561678412) (lf 1106053) (lf 1106053)) (lf 8486322021408760414342) (lf 8043744303020015894674) (lf 2023647)) (node (node (lf 918828892453707908) (lf 8855464093750886432854) (lf 918828892453707908) (lf 918828892453707908)) (lf 1080961229026295952) (lf 999919527894007962) (lf 3424615)) (node (node (lf 10256777031044682629126) (lf 1103496268921569316) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 55531042086981) (lf 130307497681093) (lf 131952939335792)) (node (lf 10671579287) (lf 114912724082829) (lf 202317723664464) (lf 1026922980896964648))) (node (node (node (lf 2483200005) (lf 1117010367412633686) (lf 2483200005) (lf 2483200005)) (lf 92919873962120) (lf 103367511405016791359471638) (lf 3227913)) (node (node (lf 5435957257) (lf 134700912934920) (lf 5435957257) (lf 5435957257)) (lf 1098977826827436180) (lf 123710025162959) (lf 3424627)) (node (node (lf 14563942551) (lf 134703731245130) (lf 14563942551) (lf 14563942551)) (lf 117111747289221) (lf 1108012517094375590) (lf 954863187030343734)) (node (lf 3422855203) (lf 5302214727) (lf 2007219) (lf 8486529186987256873000))) (node (node (node (lf 1237127) (lf 1117024661063794800) (lf 1237127) (lf 1237127)) (lf 97318390292645) (lf 66526963769429) (lf 3277107)) (node (node (lf 1812127763) (lf 134701986709516) (lf 1812127763) (lf 1812127763)) (lf 105015911276699) (lf 123710025179297) (lf 819747500218302504)) (node (lf 120407194837147) (lf 13356277897) (lf 15772442827) (lf 1080990364876013670)) (node (lf 125905424130211) (lf 12396644407632502292496) (lf 7986798679) (lf 131953476337776))) (node (node (node (lf 221195) (lf 1117018064396681316) (lf 221195) (lf 221195)) (lf 11745452199) (lf 16711950553) (lf 3277145)) (node (node (lf 99516339626131) (lf 134700241584150) (lf 99516339626131) (lf 99516339626131)) (lf 1597507) (lf 15772459235) (lf 1026938371845161046)) (node (lf 121506572230805) (lf 99740291179273090748661770) (lf 16175161551) (lf 1053941280126353448)) (node (lf 8412490009117514285188) (lf 16174948497) (lf 1153058410315284696) (lf 981884786405228598)))) (node (node (node (node (lf 1204359) (lf 963886880570130516) (lf 1204359) (lf 1204359)) (lf 57727112241189) (lf 1531272257522401300) (lf 2105593)) (node (node (lf 1187975) (lf 8486529217773582450784) (lf 1187975) (lf 1187975)) (lf 12282405043) (lf 14832853149) (lf 3441003)) (node (node (lf 14429642899) (lf 134703329181764) (lf 14429642899) (lf 14429642899)) (lf 14295802051) (lf 1099008066820260036) (lf 112162266906700)) (node (lf 14966579351) (lf 121510062301325) (lf 16175177905) (lf 9150503887250951602216))) (node (node (node (lf 11074084997) (lf 1053965470187470944) (lf 11074084997) (lf 11074084997)) (lf 102816082665643) (lf 118211661586583) (lf 3244301)) (node (node (lf 14026940557) (lf 134701986676744) (lf 14026940557) (lf 14026940557)) (lf 100617327796375) (lf 15101321375) (lf 3424633)) (node (node (lf 14563844233) (lf 134704670769240) (lf 14563844233) (lf 14563844233)) (lf 1630279) (lf 66528037642343) (lf 1080963976596946998)) (node (lf 15235063971) (lf 14966989007) (lf 1859795) (lf 9150620980841263448104))) (node (node (node (lf 9740061023700435124228) (lf 9150548930943806783542) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 97318390243469) (lf 136903762043093) (lf 3227975)) (node (node (lf 14161191059) (lf 1103496267310956556) (lf 14161191059) (lf 14161191059)) (lf 104466155454618) (lf 141302345375905) (lf 100067638829110)) (node (lf 102815008776339) (lf 14564335813) (lf 16175177963) (lf 102266125484072)) (node (lf 99517413531813) (lf 132505178595533) (lf 16712130791) (lf 112162669690956))) (node (node (node (lf 9887797105876965343236) (lf 8412679184486756958292) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 1433767) (lf 1558297154224275482) (lf 3490139)) (node (node (lf 12147990677) (lf 134700510019610) (lf 12147990677) (lf 12147990677)) (lf 13356277955) (lf 15504007363) (lf 98967322066984)) (node (lf 990879889489084564) (lf 129207314784459) (lf 16175128751) (lf 7527091329569755938856)) (node (lf 1368103) (lf 5839167571) (lf 140754200461528) (lf 1053942380443287606)))) (node (node (node (node (lf 1597587) (lf 1053958873117704276) (lf 1597587) (lf 1597587)) (lf 7046766629) (lf 9003002018649834406036) (lf 17249018081)) (node (node (lf 1433735) (lf 8855473108646722584676) (lf 1433735) (lf 1433735)) (lf 12550856883) (lf 14832804045) (lf 3375473)) (node (node (lf 118208171532435) (lf 134704671359064) (lf 118208171532435) (lf 118208171532435)) (lf 125908377182403) (lf 1099008066820014244) (lf 123157383184480)) (node (lf 123705863954589) (lf 8117504253868195217548) (lf 1153054011597390000) (lf 8486457129393218813992))) (node (node (node (lf 11074183301) (lf 1053967669210726500) (lf 11074183301) (lf 11074183301)) (lf 129205167038635) (lf 8191327264458147414166) (lf 3277077)) (node (node (lf 11879587985) (lf 1103500665089097736) (lf 11879587985) (lf 11879587985)) (lf 1107989974220161174) (lf 14967038111) (lf 3187075)) (node (node (lf 118757994446996) (lf 104463671820310) (lf 118757994446996) (lf 118757994446996)) (lf 14430036163) (lf 62129454227497) (lf 117660227698774)) (node (lf 12013887651) (lf 1695947) (lf 2040053) (lf 12483723436))) (node (node (node (lf 92918464454789) (lf 9150620988537844842550) (lf 92918464454789) (lf 92918464454789)) (lf 1062946280693907596) (lf 16711885015) (lf 3342673)) (node (node (lf 12013756563) (lf 134700913033236) (lf 12013756563) (lf 12013756563)) (lf 105015911309487) (lf 9445746397716005126304) (lf 128654941151338)) (node (lf 837756402579759250) (lf 118761216065732) (lf 16175177957) (lf 102266662354984)) (node (lf 125906229469349) (lf 15101206733) (lf 2023639) (lf 126456320852070))) (node (node (node (lf 112711552868493) (lf 8486529211176512684116) (lf 112711552868493) (lf 112711552868493)) (lf 132503030849705) (lf 121510733373595) (lf 3490145)) (node (node (lf 14295670933) (lf 134704134357072) (lf 14295670933) (lf 14295670933)) (lf 13624729795) (lf 8634112179769926238370) (lf 1080956280015552552)) (node (lf 1302559) (lf 1053962173398221003) (lf 15772475599) (lf 8264961092519480180776)) (node (lf 100617059377319) (lf 14698586323) (lf 2007277) (lf 125356809289828))))) (node (node (node (node (node (lf 548875) (lf 963882482523619404) (lf 548875) (lf 548875)) (lf 127005875364007) (lf 14430134419) (lf 2105567)) (node (node (lf 774704907479523460) (lf 8412697199984778100822) (lf 774704907479523460) (lf 774704907479523460)) (lf 797232803100295312) (lf 999920078253867162) (lf 3457381)) (node (node (lf 7822230220957683957892) (lf 1103489671851704356) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 8338874188302428700867) (lf 1603338648727339044) (lf 112161730035788)) (node (lf 10805829783) (lf 44535388872717) (lf 1892527) (lf 918836589839876136))) (node (node (node (lf 2483101701) (lf 1035945574119817302) (lf 2483101701) (lf 2483101701)) (lf 792726454291169416) (lf 52232641372183) (lf 3514795)) (node (node (lf 927837191354318982) (lf 1103458883646619656) (lf 927837191354318982) (lf 927837191354318982)) (lf 99517816152213) (lf 53332690034775) (lf 3506545)) (node (node (lf 10134659209) (lf 134703328591940) (lf 10134659209) (lf 10134659209)) (lf 14295801989) (lf 16577781927) (lf 136351522717816)) (node (lf 15100813457) (lf 1695823) (lf 2023669) (lf 8412724196293774934056))) (node (node (node (lf 188423) (lf 1117019163505655910) (lf 188423) (lf 188423)) (lf 1053944579064430763) (lf 53332287348821) (lf 3178789)) (node (node (lf 1543675923) (lf 1103466580496564236) (lf 1543675923) (lf 1543675923)) (lf 991287) (lf 193520556818520) (lf 100066028216374)) (node (lf 10404368998033136959498) (lf 127008023044291) (lf 199018786078762) (lf 1035953269090599012)) (node (lf 10773348921001831055364) (lf 62128917192783) (lf 8121147495) (lf 125356406571108))) (node (node (node (lf 11342585993) (lf 1117010367815286870) (lf 11342585993) (lf 11342585993)) (lf 11879702695) (lf 16711885013) (lf 3490133)) (node (node (lf 10537312403) (lf 134700913049622) (lf 10537312403) (lf 10537312403)) (lf 12819292335) (lf 7181475939) (lf 1026937272333533268)) (node (lf 88521223397525) (lf 118761216049288) (lf 15906480301) (lf 1008905283852566568)) (node (lf 125906229436549) (lf 132505178579089) (lf 2039929) (lf 918834391621926966)))) (node (node (node (node (lf 1204357) (lf 1053954475071193164) (lf 1204357) (lf 1204357)) (lf 8486322024707362447494) (lf 48933972254741) (lf 2023615)) (node (node (lf 253969) (lf 9150611998930776129622) (lf 253969) (lf 253969)) (lf 1080961228892078224) (lf 15101305051) (lf 3457383)) (node (node (lf 10256777044238822162438) (lf 1103503965503078436) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 55531042021381) (lf 130307497681061) (lf 136350985846904)) (node (lf 12819095707) (lf 112713566560397) (lf 24696987752) (lf 1035930180151722024))) (node (node (node (lf 4630683653) (lf 1026940573888315482) (lf 4630683653) (lf 4630683653)) (lf 96768366002312) (lf 119311441748119) (lf 3260681)) (node (node (lf 9731940489) (lf 1103472077786349576) (lf 9731940489) (lf 9731940489)) (lf 134152566636692) (lf 15101321431) (lf 3252619)) (node (node (lf 14563860617) (lf 1103500669920936016) (lf 14563860617) (lf 14563860617)) (lf 125907840311429) (lf 62129454243941) (lf 1008906382558887990)) (node (lf 11208532131) (lf 6375989319) (lf 2023651) (lf 8855464068462118993960))) (node (node (node (lf 1368199) (lf 1116994974384062518) (lf 1368199) (lf 1368199)) (lf 97318390292621) (lf 1549291054346977364) (lf 3350935)) (node (node (lf 10134659219) (lf 134702926233612) (lf 10134659219) (lf 10134659219)) (lf 105015911211163) (lf 123710025113761) (lf 954855489039663144)) (node (lf 102814874558611) (lf 14564335815) (lf 15772442795) (lf 1117019161895043174)) (node (lf 99517413499043) (lf 12396716465226540220432) (lf 7986798647) (lf 136351522848888))) (node (node (node (lf 352267) (lf 1117019163908309094) (lf 352267) (lf 352267)) (lf 12819226795) (lf 2040025) (lf 3359067)) (node (node (lf 117108525670547) (lf 134700913082394) (lf 117108525670547) (lf 117108525670547)) (lf 4765294659) (lf 15369789635) (lf 1117010364392734806)) (node (lf 88521223348365) (lf 120410416455883) (lf 16175161519) (lf 1080962877890625576)) (node (lf 8412526037914533249156) (lf 132506252353681) (lf 140754200477940) (lf 1008906384169500726)))) (node (node (node (node (lf 1335431) (lf 1008922876843917396) (lf 1335431) (lf 1335431)) (lf 2751782921) (lf 117112149942421) (lf 2105585)) (node (node (lf 1302673) (lf 8855464099248444571744) (lf 1302673) (lf 1302673)) (lf 12550840499) (lf 15101305045) (lf 3457387)) (node (node (lf 12282224791) (lf 134703463399494) (lf 12282224791) (lf 12282224791)) (lf 15369543875) (lf 1099008066820260004) (lf 116560313417812)) (node (lf 14966841503) (lf 130306155323533) (lf 17248952529) (lf 7896161319033439420456))) (node (node (node (lf 10000375941) (lf 1080987067951743072) (lf 10000375941) (lf 10000375941)) (lf 129204361732267) (lf 122609976533143) (lf 3162383)) (node (node (lf 10805715081) (lf 1103489669972656136) (lf 10805715081) (lf 10805715081)) (lf 105015642742935) (lf 14967070935) (lf 3449251)) (node (node (lf 14563942537) (lf 134705073422430) (lf 14563942537) (lf 14563942537)) (lf 12027664488512300269574) (lf 62129454243881) (lf 1116992773615976502)) (node (lf 11476983971) (lf 1712335) (lf 1859763) (lf 9150638995239772962856))) (node (node (node (lf 1188959098322862084) (lf 8634103147273783115830) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 130303739076749) (lf 14564384981) (lf 3244363)) (node (node (lf 10403111059) (lf 1103500665357533196) (lf 10403111059) (lf 10403111059)) (lf 104466155389082) (lf 9445746397716005191888) (lf 12483723399)) (node (lf 120407194820755) (lf 14027366537) (lf 15906726117) (lf 1080958479844114472)) (node (lf 95119098552453) (lf 15101206735) (lf 16712130775) (lf 116560716202068))) (node (node (node (lf 86321394720901) (lf 9150548947436481200212) (lf 86321394720901) (lf 86321394720901)) (lf 1564847) (lf 1558295504352788506) (lf 3408225)) (node (node (lf 14295474325) (lf 134701181567012) (lf 14295474325) (lf 14295474325)) (lf 13624713411) (lf 15504007331) (lf 819747501627588648)) (node (lf 990879889489084556) (lf 129207314768067) (lf 1974479) (lf 7822239234749645635624)) (node (lf 56628540153895) (lf 6107603027) (lf 2105589) (lf 1080963978207559734)))) (node (node (node (node (lf 1597603) (lf 1080980470881976404) (lf 1597603) (lf 1597603)) (lf 7046766601) (lf 9002984002601856041108) (lf 17248952545)) (node (node (lf 1695879) (lf 9150621013826612281444) (lf 1695879) (lf 1695879)) (lf 12282388643) (lf 14832803997) (lf 3408241)) (node (node (lf 118209782145171) (lf 16443113576) (lf 118209782145171) (lf 118209782145171)) (lf 14295867589) (lf 1892455) (lf 125356406440036)) (node (lf 15100813471) (lf 8707800064226900869260) (lf 974947) (lf 8855392010868080934952))) (node (node (node (lf 13221666949) (lf 1080989266974998628) (lf 13221666949) (lf 13221666949)) (lf 129205167055019) (lf 9076798002144061571222) (lf 3162391)) (node (node (lf 14027071633) (lf 1103503963624030216) (lf 14027071633) (lf 14027071633)) (lf 1107986125593821334) (lf 8265145767599913156766) (lf 3219847)) (node (node (lf 118757323341960) (lf 972867686445547556) (lf 118757323341960) (lf 118757323341960)) (lf 15503777987) (lf 66527500738601) (lf 125356809093220)) (node (lf 15235113123) (lf 14966972615) (lf 2007269) (lf 112162267037772))) (node (node (node (lf 1122437) (lf 9150639002936354357302) (lf 1122437) (lf 1122437)) (lf 1062944631225090188) (lf 1777879) (lf 3375445)) (node (node (lf 14161240211) (lf 1103472078591655956) (lf 14161240211) (lf 14161240211)) (lf 105015911309471) (lf 9445746397715736690848) (lf 136351522545784)) (node (lf 981871590655615122) (lf 972891882010476680) (lf 16175177933) (lf 918833291304992808)) (node (lf 125905424130181) (lf 16174948557) (lf 2023607) (lf 128655344107626))) (node (node (node (lf 95118293049477) (lf 8855464092651374805076) (lf 95118293049477) (lf 95118293049477)) (lf 97318390276241) (lf 122610245066907) (lf 3514795)) (node (node (lf 99516339626117) (lf 134704671227992) (lf 99516339626117) (lf 99516339626117)) (lf 14161600707) (lf 1876069) (lf 1116985077034582056)) (node (lf 2080595991) (lf 1053962173263995074) (lf 15772475567) (lf 8412535045109425029160)) (node (lf 127005338443943) (lf 14295916739) (lf 2007261) (lf 126456320917606))))) (node (node (node (node (node (lf 286739) (lf 1008918478797406284) (lf 286739) (lf 286739)) (lf 6715398561535624495238) (lf 14698569923) (lf 2105535)) (node (node (lf 918820095555379332) (lf 9150566962934502342742) (lf 918820095555379332) (lf 918820095555379332)) (lf 1080961229026328744) (lf 999920078253801626) (lf 3506533)) (node (node (lf 1237015) (lf 1103490771363348516) (lf 1237015) (lf 1237015)) (lf 1613893) (lf 1603336999258325028) (lf 125355869569124)) (node (lf 12819112095) (lf 1495239061920104516) (lf 1080992568866095278) (lf 954865386858905640))) (node (node (node (lf 4630585349) (lf 1053959972629332054) (lf 4630585349) (lf 4630585349)) (lf 96768366002340) (lf 103367511432038939215151174) (lf 3178761)) (node (node (lf 1140957193) (lf 1103463281693196296) (lf 1140957193) (lf 1140957193)) (lf 134152566751396) (lf 123710025195735) (lf 3359091)) (node (node (lf 14563860629) (lf 1103496271203270726) (lf 14563860629) (lf 14563860629)) (lf 15369543813) (lf 15503777959) (lf 102266796474422)) (node (lf 1008894837821505680) (lf 5436465223) (lf 2007267) (lf 8486511172588747358248))) (node (node (node (lf 581639) (lf 1080992565509881962) (lf 581639) (lf 581639)) (lf 1053944578930204834) (lf 66526426882133) (lf 3195173)) (node (node (lf 1812111379) (lf 134700912967692) (lf 1812111379) (lf 1812111379)) (lf 991273) (lf 193520556818512) (lf 117658214260822)) (node (lf 87421711769747) (lf 8486466157489704943750) (lf 199018785882154) (lf 1080989265364385892)) (node (lf 95119098552483) (lf 62128917192781) (lf 8121147479) (lf 126455918198886))) (node (node (node (lf 1384585) (lf 1117012566838542426) (lf 1384585) (lf 1384585)) (lf 12819243183) (lf 1777877) (lf 3359063)) (node (node (lf 12147925139) (lf 1103472078725873686) (lf 12147925139) (lf 12147925139)) (lf 12819292319) (lf 7181492323) (lf 1117009264881107028)) (node (lf 88521223397517) (lf 1663051) (lf 16175161575) (lf 1026919682362081320)) (node (lf 6641602578041397330052) (lf 16175079633) (lf 8121032793) (lf 954863188640956470)))) (node (node (node (node (lf 1335429) (lf 1080976072835465292) (lf 1335429) (lf 1335429)) (lf 8486322024707295297670) (lf 1531272257522516036) (lf 1827007)) (node (node (lf 647199) (lf 9150621006130030886998) (lf 647199) (lf 647199)) (lf 1466419) (lf 14832853205) (lf 3359083)) (node (node (lf 10671546515) (lf 1103496269324222506) (lf 10671546515) (lf 10671546515)) (lf 11953940561512599404548) (lf 125909316706469) (lf 100067639001142)) (node (lf 14966579355) (lf 121509793849485) (lf 202317723664464) (lf 1080966176425508904))) (node (node (node (lf 4630814725) (lf 1117012566435889242) (lf 4630814725) (lf 4630814725)) (lf 96768365985928) (lf 122610110881991) (lf 3326217)) (node (node (lf 10805715085) (lf 1103473177297993736) (lf 10805715085) (lf 10805715085)) (lf 1499191) (lf 123710025162911) (lf 3375481)) (node (node (lf 10805747849) (lf 1103503968455868496) (lf 10805747849) (lf 10805747849)) (lf 125908377182341) (lf 66527500755045) (lf 1026920781068402742)) (node (lf 11476967587) (lf 14027448523) (lf 2023635) (lf 9150611973642008690728))) (node (node (node (lf 1630343) (lf 7896161326730020814902) (lf 1630343) (lf 1630343)) (lf 95119232770189) (lf 123709622509781) (lf 3227973)) (node (node (lf 10403094675) (lf 1103489670241091596) (lf 10403094675) (lf 10403094675)) (lf 102816351084699) (lf 123709890896033) (lf 1008898684568207400)) (node (lf 120407060603027) (lf 14027382921) (lf 15772246187) (lf 1117024659453182064)) (node (lf 125905692565667) (lf 14027448525) (lf 7986667575) (lf 102266796605494))) (node (node (node (lf 614411) (lf 1117021362931564650) (lf 614411) (lf 614411)) (lf 1433771) (lf 52232909840411) (lf 3391835)) (node (node (lf 117110136283283) (lf 1103472078994309146) (lf 117110136283283) (lf 117110136283283)) (lf 5033730115) (lf 15369789603) (lf 1117024658043895920)) (node (lf 121506572181645) (lf 120410282221763) (lf 1974503) (lf 1116991674909655080)) (node (lf 8412526040113556504708) (lf 8855446076609906966672) (lf 1153058410315284696) (lf 1026920782679015478)))) (node (node (node (node (lf 1597575) (lf 1026937275353432148) (lf 1597575) (lf 1597575)) (lf 7046766631) (lf 121510330671253) (lf 2105569)) (node (node (lf 1433745) (lf 9150612004428334268512) (lf 1433745) (lf 1433745)) (lf 12148170915) (lf 15101305037) (lf 3506539)) (node (node (lf 14429708439) (lf 134703731834954) (lf 14429708439) (lf 14429708439)) (lf 117111747289283) (lf 1099004218327990436) (lf 117659825045590)) (node (lf 8191210140627843104918) (lf 121509793800333) (lf 17248952497) (lf 8265096200508301541416))) (node (node (node (lf 11074117765) (lf 1117015864970772576) (lf 11074117765) (lf 11074117765)) (lf 102815948431523) (lf 135804116066455) (lf 3244303)) (node (node (lf 11879456905) (lf 1103490769484300296) (lf 11879456905) (lf 11879456905)) (lf 855784546461073558) (lf 14967070879) (lf 3473785)) (node (node (lf 87970997764232) (lf 792724803009429512) (lf 87970997764232) (lf 87970997764232)) (lf 12027736546106338197510) (lf 66527500754985) (lf 112162669559884)) (node (lf 12013854883) (lf 13893198023) (lf 1728691) (lf 9150666016837537234984))) (node (node (node (lf 1188972292462395396) (lf 8855464076158700388406) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 792728653582860428) (lf 15101272279) (lf 3490125)) (node (node (lf 12013723795) (lf 1103503963892465676) (lf 12013723795) (lf 12013723795)) (lf 102816283967642) (lf 8302034753247350751392) (lf 112162266251271)) (node (lf 120409073901723) (lf 14564237449) (lf 15906726093) (lf 1116987276863143976)) (node (lf 125905692598437) (lf 16174948559) (lf 16712130743) (lf 123157785968736))) (node (node (node (lf 95118293082253) (lf 9150566961834990714964) (lf 95118293082253) (lf 95118293082253)) (lf 97318524526761) (lf 122610379350171) (lf 3440993)) (node (node (lf 12147925125) (lf 134703329050692) (lf 12147925125) (lf 12147925125)) (lf 14161584323) (lf 15772442819) (lf 1026913084487008296)) (node (lf 990878240020267148) (lf 981897982156300482) (lf 1974447) (lf 7896026211044618059816)) (node (lf 100616656707747) (lf 6107619411) (lf 2105581) (lf 1116992775226589238)))) (node (node (node (node (lf 873787397950718084) (lf 1117009267901005908) (lf 873787397950718084) (lf 873787397950718084)) (lf 97318121824421) (lf 9003002017000365523092) (lf 3195139)) (node (node (lf 1433759) (lf 9150639028225121796196) (lf 1433759) (lf 1433759)) (lf 12282388627) (lf 14832738461) (lf 3441009)) (node (node (lf 118209782210711) (lf 16443228264) (lf 118209782210711) (lf 118209782210711)) (lf 15369609413) (lf 13208400238713586335782) (lf 126455918067814)) (node (lf 10805813393) (lf 8707854109071898132620) (lf 974931) (lf 9150539916047970631720))) (node (node (node (lf 13221798021) (lf 1117018063994028132) (lf 13221798021) (lf 13221798021)) (lf 129205167022243) (lf 9076770979996205891734) (lf 3211543)) (node (node (lf 14027202705) (lf 134699302060040) (lf 14027202705) (lf 14027202705)) (lf 1107989974220062870) (lf 1843297) (lf 3416479)) (node (node (lf 118757994446984) (lf 96768164167718) (lf 118757994446984) (lf 118757994446984)) (lf 14430101703) (lf 66528037642281) (lf 126456320720998)) (node (lf 8338730055520019054755) (lf 1695943) (lf 2007253) (lf 116560313548884))) (node (node (node (lf 11342520453) (lf 9150666024534118629430) (lf 11342520453) (lf 11342520453)) (lf 1062946280693858444) (lf 16711885015) (lf 3391829)) (node (node (lf 7748434236364146507923) (lf 1103475377126588436) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12819325111) (lf 9445746396616225063072) (lf 136351925198968)) (node (lf 981886983952629915) (lf 114362498449544) (lf 16175177901) (lf 954862088324022312)) (node (lf 99517413499013) (lf 14027432081) (lf 16577781975) (lf 131953878990960))) (node (node (node (lf 112710479093893) (lf 9150611997831264501844) (lf 112710479093893) (lf 112710479093893)) (lf 132503030833321) (lf 122610245001371) (lf 3375461)) (node (node (lf 117108525670533) (lf 134705073881182) (lf 117108525670533) (lf 117108525670533)) (lf 15235342531) (lf 55531981545509) (lf 12081004700)) (node (lf 6375596059) (lf 1053962173398212802) (lf 1925327) (lf 8486322021404397453352)) (node (lf 127005875314855) (lf 14295916691) (lf 1941725) (lf 128655344173162))))))
set_option maxRecDepth 524288 in
private def p20146 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x46452dc45d087929660a8848494af13bc00f4a5589de13b400f4a538896103c18383a314a30f0c2644a4f87f6120a526c5af090518d613c8634949715dc05241a38346066c0524a4982020aaa523c0f5083529160ed82a69487118426a4a418692106251fc23b05a1269623289a4947b06bc1214a3b82020ab251cc6b30d2528de05780a4946b00340f34a3389221222518c37b06fe0bd44b24a01817a28024f4c189017a27a2517c5c10b7a07b2516c49902f128ae35689d6945300c40434a278802120a512c18b01aa056a511c5650741288623e894c89bb11a426bc4dd0bf2135a50fc0cf030605940ad438583d207ac14b82a8805302a4014838500e517ae2aa85ea943b056c0af80dd0905285630b8a1493ff13e44ff4a1b893a180250cc34706bd285e1338288942b115c25684d494270bfc17e85b894230a4c1534a0f818e00aa506c04b03220292505c5db0c2e12b43084a098aae1542503c4eb0a250a16134828493ef012c4fb4a01899a069a4eec49b0c0125be0ca896e93b711441fc84528ad715ac05249d18c2a18024dcc0cd0241038e0c8804b140100ae01580e292df09d44b743938aa6154212ac2550c0105be059816f0726021a360c97503d50bce17983468d7b25d40f743b187620d1a35ac31f0a251aae1ee859a8d47155c30040d78032035c15481ee8d33156412d42f985f20bdc2dc46958c0e1802347c61312c50afe13a82e8856f0adc2d882be86d718ac021406980d227420a2c3a713b5014e03489dc8087010c02940578086015a039c06900e501ae0358144866f011c19b407180d201c2037c06f06d50cd6023833482170114085410d808a0432084c04502111a361e3838688b716ec22d468b8d6a1aaa341c6b50d1519a635a86688cfb1ad4341467b8cfa19ea339c67d0ce5199633e86648caf19f432b46898d461a52342c6a30d1919ae35186848cb71b04347464d8d821a22325c64d0cb50a4634c82908c8f1a64335461f8d7a187a310c6bd0c8d0a46325829080131884004461f8c3e0022065c0cb008a26e24cdc49d1335271e02689c6837317540dc49818b7626022f9c5bb0be514562de8514855717041554207809a081a107c04d041d082e026820a84130134104420d809a083220dc5bf0835048602581208a2716f4289451b8b7a146a28bc5bd0a2d14662de8518884316fc210441d8b7e107220cc5bf0831107e2df841e8553170415442ad8b820ab2153c5c1054d17b62dd85ec92f317044bc4947809a251a502c4971407185c3004a0184ea1a9a4ffc4f7003d17ae275855088b7116c2ea85ea93fb15941cc4347809e0d1a4fdc3dd073127e600d833093ef061405249f5803a0cc24f9c11101bd27c60d681ea93df045c21f49ed868610fa4f5c46909bd27a61d980a493cf0efc05249e587ce137a4f1c0b7014918ee34c863a8d770f9c2cd46ad8ca2189a329c46909a918de13180a48c6b0a0405240918072021a02ac0910c6a18dc35d86ad0c4e194c02a80030669278602682650149277e1ef80a493bb008403949db80860cda4ecc26f04911afe01c80848d530bd41bf4059808601622d1c6bf0d52168a4ebc04300a92756021802700a9193e356864e93a3010c05389d093a7025414249d180e201544e7c62b0c6511ce1fb84a508e5273612f825d04c609224e5c0b104a60a124e0c0b104a627024e4c1b504d609224e3c265040d189631286648cdf1afc33746b38d6a1aca32fc6bf0cbd2716059859a938707ec15c46a7876a0292315c6ad0c5518c635e86308cff14142d186a70cfd270601b8084937f071c11349bd807202224ddc26d049118f635d863c937305f408446438d7a190a328c6bb0ca126de31e86bb0c4d18e635e86388d4f1b0435346458c8a26d60d481c38056070a348c271057907c635f869083d307a400781f0936703540b146a1809a09c40d682088c47188c35045ef802200740f344538b7e0c7424d8418837316fc22985ee836f06dc0dc85b88c4b189435c49b182320af24d7c079074526b607989a98b8226a24d5c3eb014926a614982a88be316ec22d85f0934f175c4d149a58b7618642f549a38b7617c24d0c975003d267e26283f30cee1984208499d806e07aa4cdc19f01ea05ca4ccc5bf07f2115424e80f50835265e2df829501f60aa2355c6ab0b45198635a86608ba716ec2e985ec8cdb1b0433646678d82199a4cac2d305aa0a8412149938b72264600c801b09f5263e0de898d84de090a4c5c26d048126261358242930f17a426189858d661ad433b49838b7a144c2ff84189303184c2f6497f836206bc16b497d85a60b5c0d7897b84da090a220c2fb0881186e1db82fb06fd17ce30d85f292f30a5415349678bb6259a4bbc09d003d25d60d881b30b7125ce1dc837e92e3166c134896f878202924b6c0d3081525ae24b839e92d316b42d9843c92cf062425e4965892e0e8a4b1c5bb0ba217ba269c0bb051111061db8376887711042d7843a899f134c267860092c3100c20285b70b520a9c4afc1e503a2007a4aec5650b52256e24f8600848b09bc12249598d621a0635f868092af15944aac4970c01254e2db85af03fe0af24a8c5b70b5e062c0c682ba929f0f541f480a4929b03740ae494b8b6616bc2958273040d25261fe83ff003d251e0da826b041d251625283f708e1) (ReplayFast.packedGroup 6 0x2cf25dcc015035e18d412f4ac789220544242861512b91a5656386950e212ede2428bb58b5218025d9c2490136007a5d8c1af0a292e8e24886008d2b124424285b70b521a541694b97907e2e5616287ee970f0cb40f18518958f2e1c30b8ac68d171a2c3494ac786da2e545d18ac7172d2eb6163876c972f12441b68ba504de0f8412484db002a2e460c180a497130f7c1d14b8797122e5c5c3838917220f745808b6a97232e445c3836707ba08c41e187ff0c261c9439187fb09ca14e42a48b9f83e21a742c54b9182ae2e1c1b683df1722002c5cf804b0092069c09b4b87970e2eb25d7c6b10bd12eb6240860315aa27625d5c13b06ae04da5c3c23702b212441d1836f06422e1a5cbcb9517462e5a5d4c725174f0b143874ba58c2217645b54ba3812e0254124801902b52e862e88610973f033c0824b9d90922e6e16287f297331fd4162884a972f0db42488ac716552e5624882cd16552e4e19083a2971312441b7808117112e461198157014923fe47e84c111fd2b1e1368ac7031a004c0524b8989022e2400c815913b12e3e225844510552e3636e82c50da52e265638b8916552e2e163876a9713180c56a8b878d86007a595c6010b4a18421b5c0ab06d5035e06680d6961f17ec5954a5d88022972371c5590dc52c0e2488b02958b16fc587439581660e524e7c26715891aee30b89ce8d57187435d40698aba1aaa010c02100d129ae24a8a6a9703124c5c04b77891e2dda5a8c18f16a12cf624f8b3c9483176c5204b858a5a2a9255ec493157928060c48a00964b0a541684a21831e2c924c7c18f144105be01a816e8a9b15344c74a59806e07ba123c37b06f200741808a59048d2e0e033835e970305442434b7f82a22df624285b705ad290e2ff85f714852dee1e0826f01492de62d882d096ef05445ad4b7585360ae25b9c46d12c528ae228841880ab117421d4005803200340f6400180aa00040028a2a841706b41054b7189d6155428a4b6f8b6e0af25b6c29505a526e64dc814096d70eec137854f0b0d2da62ed8401096a10e254dc4b515352d9e30b861096cb00ec0824b6383de09dc0f64abb86162aea5b0c49508352d7e05f80bb09ad01c60108070964b03745924a29815a28a25aec1af03d52d6e1fd848496b3063c54c498989ea007a0dac1b5131101c6053807100852d5e30e8b448dd306b410746e384760962370c6e90dc6112437046e98896111c3744b5582ce021a5a9c3f5081d2d4623f815c969f102c2dc4b4d830210940854b4b89220e7a517c04f0016005451789069693178c1604b47809e01342ef852a968b157c30043cb82a20f2a599c5dd16652d0e2748514968317044ad4b3f89c6140a59ec56501060e8a59dc55b0a252ce62b18600966f0fcc2074b3589261802599c04d00960b7c14d82c0966317444c04b2f809a012c14982bc965b13a42954b2b945e097232ac5b30b6e06fa1e5c29b05a50dae1e5836b0cb1193e327865496530e34593c2f506ed2c9623e8162964706dc1034b21810a256c0444b1f815e059c0424b1d88062c6e18185b89633024c17a803d003d2c5e2a585b89573115c26a8ab9129d152e1dd854b06060de2520c4ad0c2e113c26a83f9148210e2583c3e303462c1a338c6890ce12c5610182b89627012c0524b118b8a17a2587c3f9161b178c2dc43b186c20ec41b24b0b88ca114a584c4e50a052c1e24c84da960b061c55a4b0386e60e82580c4e90a252bfe2f1843895fb1394548ca910a852bee14c80ef05552be62b2808304b52bde18a8327003d27e600689f895eb19f434f4af380ce08ba578c665081d2bbe2ad860095db127c1cf4aeb88ce106a574c06708ba0d0c1b04ae780ce04fa572c5df13d91416272850495c70da42a14ae186d211c256fc3f508212b761fd848895b7188c2c54ad98cd6140a4e7c4ad09b1014e01089d7139e014a312c625082109ae13581b504112b5e13281ad043e082256ac5f515a706ec0de85b895a316e40de82d6959f1294337867509892b3605f83ee959703dc1564ac9816209340444ac7831a0b340ad4ac581762b0e0c380a4958302ec49fc189014924e60d78240842b24e410a893e957f0cec00f4ab980962ae255ec40114b12aee272850690ab138c2738854945728ac19a4ab9809e10ea55bc26705d101c64e78070956b09b40524395872a02242af83ee956700fc00f4ab189e62abe2f085b8955b01ec12d4aab831603540904aa9831a0b3413682e8851b02c40444287851a025c1434aa7893e020c0bc45f38be62a9c3b7853b107d2a9e29f85390ecd17ce425876d0a7a20f2235c46b0be5267e222899e954b138c2824aa387e61114208467f89c619fa550c0f305512a7e24a8418953b175c30c85ec953710042424a99819e056a54bc4eb0646144a54ac3fb0831154e2a98600952702cc1f74a918a062a3e33e8692951b18643004a8b8ab6166a544c0b301112a1e24783fb0835168632f86810a0616842074a8587e6197c2074a8387f6107a540c1e1055529fe14a82aa94fb0a541544a7b8922020c53cc15102ed29de1498a6894eb178c15d4a7387f21072538c0bb09aa06244b849e58c3a2792537c067028129b61fc841a94d7118420c4a698bc6046415d4a6783c225e2532c23b05ad298e2488373090529862498a5894bf019c1b24a5d8bc6)) (q (ReplayFast.packedGroup 6 0x11d25cbc29b163d2dde14d82df05a5258e14d82df05a102762ad851a8137026c04e861908ca258a58fcbff05a127462f084f50b71027604e8b1f013616fc2ae849b13a12c86163876092f70b5c4bd82d295e325642f44ac78b6a0b42521c3e7148528c627781cb0a291d7e1fd875e87c313bc0e78514813b02741f087cc8cfb177c2dc43e181362ddc5f9409d8abe026c24785bf13a1026e04d8a310aba02742dd861912b61c52123c5bb0536175c2dc419b84fe097a04ecbfd0137026c30a8247013a16ec2ba837b0aba256c390409d8c2a2fac5ce809b848e02741f086151462157424b809b0cfa0eec0cd4a579612221e57886868a8f0fcc443409d813a156c1238a56813b1854518855d013602742dd895b0dfd117e180845e813b091c5188b2109ca026c2ae856f0c2a02741b383bb06fe007417a85770a86090c3498b790d660b8c05283e5135e1c9438d844b0a8d26be24f89ae8a8f1c945fd871e81371574123809d0a8e026c56385750c692c8630a8beb172d2c7e2ba837a9463091c5ef466b960e20da22fc45f0871151e24f866a87c30ebc1f0419b813a0dfc5188011015e2c8458f80850b560b5c169819b0a8d2f7e1dd837a978f0c2c2d04bb783fe2f7a04dc66b01362be25d0c06706c51d8e163876287c30f841bd4a57978e0eec1bf4247848e17fc2fb85fb0aba2e845f5855f14ad2e862e88ba10aea0de42a58301090a0b2c2dc447987ce1372209c4130d0d091e1238479092218545db86fe981f0a0c2cd4a5797ea1f32196c51b0a2a0cb452b4c0d84d2166a240c4810b712ede0a88bb698171004604c5e3023210f2603c26f05a13016141827b0149300e2ef8c01868610e25ffc1b516e9091e23c86ff09262dfc2ba824696ff124c5bf4b1b86022c6a5fcc447089622225fac2c50f712a3e5478aba97c70eec0524bdf8bc22dd24e2c037010d11e65ef8be308f22fe45fa861912ba11ec16b85b505422ffc2ba8379002e18d405289c504b52ffe04a80a106f2004417a808704b6097413f851303d92ff630a8beb179f2f3c40f4bf597be2f8c5fa4bfb8a5e2c425fcc097014609e41bc825b0022021a5fbc27f03ae0962209c665082511e65ef8be308f22fd63928bf38c2a2fac5d347e5858a1f925f8ca2904bd1d76163875c97df2bdc2894bed881205642424b17875e0de223cc6150b7617445d0895d059211e458b4beb85be17743084be986162cda5f3c2fb076e0de25f2c5b705a52f8e2498151090a2df42048301046e0de44bb807d01e205da5efc49101362dfc3354aad8ede0b0c3fb466b813619ac04e8bdf0bf22de4171857515592de65bc861097bf2b1c5ef488587ea0fcc4424be185360b741684bdf81362f7c16b85ab13a12f7e335815d003615d41bf4bdd85ae2f6e168818d02b92ab613a8aac8cd712441b6809b158e19ac17086c3155b18d455680a497b3176c2dc4bd786fe0ebc1d14985898a26142f44bc58c262e823afc46708a50e3e163875e8137026c1c78bc4974b00440f6438f871e026c5d24bd5863e2cf204ec01701392f4e201801e97a3046402a4bb381c22a9a32dc65b0d352e965d98ba4979f0b143f347eb858a1faa5d2c2330106127c1dd8b6b06fe176400b830106060bd459e8bcf059e0b342dc85f517492f3e0ba80bd179b06640524bb38106127c3358575158e0b345d9819f02e9027604e837e94a7127c35886b90cbe19ec5294bcb860e2cf21c7c09b071e2f125e4c6650d0d2f161dd826f17892f1e1818bb185ea144a0dec1bd17612f16124801d06fd2f0e202801e978314cc5884bbf8b6616b421c4bbd863e2c025ddc1d70a292ee615d8b89831603540ae47f1858a1fc2583c2c50fd92b5616287f4871f2b541c7809b160e17d41dd860306fe0c0418185b905362ea258ecb1d06fd2c1e5d282e3077618341bf8bb306020c0c17a807b160e17f45c44bb386fe005c55a4b8d83ae146a56ac09b15a92e2e05f828a96570b7415d4ad58b76184c1dd8ad4871f0eec1c74a8d803e0a8c3b2c4050b711a563b282c7106d0e3e04d838f04fe1a542fc85fd151a2b561bf830106061744583469586fe0bd41268ad4871f026c1c7824f0d292c1e2dc82c90c212b561ee83a2871f026c1bf801704be0e3c119807b014a2b1e171866a95530b1c3b34a8d8e4a0b1c379469586fe0bd41ee869492bb16ec5464695874617e42cd467d8c3a136a335c615165518de30a80688137026c34a454784da2c1c55a409b86de0db4248808312ba151c0bb8175090a102404d825f035e00ec5d9409b813602ec0cc86368a8f2b1c4ae809b010612441b6823106ce12040a5866b04da2aa455a82490bba06bc569825f0b7616f413e80bf0be60e8c18387f90a8e1a4c0f8867d0d3a2c242c6883c8ff32e2c424466b81062e945c68bb904be1fe4309809b0106098c31b8249017602dc13e80bf15aa2a9c1d185dd0bb603841838aab027e110c209831f0cc617cc3358b090ff52e365c6825f177306bc4ec4b8d8c26212404d863704fa2e2a04dc015013609224aec08309220db41b78151046e29ec0ba848501a6048c2d785b712ba0b4c5dc804d057a184c5c64bb9803e273c01d825e958f0db41b78bbb158e020c248817702ea121406980f1176606645dc4bbb86de0db45638083029e052c5dc82491766098c12f803f07ba) (q (ReplayFast.packedGroup 6 0xfc4fa81ee868b0d1464d8c649a0f10e421f8193014a0fac03283629a0b00fc0f74d039942007c07382a89a03019c676434589e60d142954cc5852633146594cff81f6119c20e43038b6612142448303186133f62db85b108792ac62e08ab0996f076c5084c9d86ea120a5cfc405087d150e5cf8542952700fc65b438b87162a4a5ddc4b5193908f611e823318b9190e0c1815a866b08840d6820680d701ac32189d682fb0eac1788334821705f40854b5b8ab213ac5dd4a978aaa2a5a599c48f16b51b5636a86d3058a2cc436e46d596661b5267dc3230ac62c025f2c15117c9291e22186e1093a291a67ccb4518b92bae24e8aea99ef119c5434cf586462cea312c6250bd12a1654286b099df149c64c4cbb935207b2643c4931975288e0418a22971b124c64349fb893627ea5c3c565170d2c0e2b18b8c952b155c581495b8926256a1f0c56307c129062478a94873b1254520439b873a17fc1cd49b7936e015a676c34308ba0d8a26dc617091a136a4dcc1d3054d1aee22c86ba90bb144c5188af681c711ac42e82c70fe61e042348ced076a33bc1f3806701c604fc2ec85db1372027c2c340e380ce0fa409f814101c6039c5058b6709660482679c12105320aa2676ccef0c2e11a467684de99e302f43534cef83421cc25b0c46316c1292e2ba8a4a99db12643984ceb83a625e2674c2691581136e25484da99cf019c08c845d0279339608e82bc8ecb326c3b24ce382220af2670c27b04e608b266fc5af0b62037a665cc15003e03940a68405199533760568088997f13b418d8512856f02540cf8cbe843f0adc10f851519b716d42d682ba99b307dc0df46438c8618a266bc5250b7133562f0852a995f30546574cd3822e04fa657c49d129232bc00f41bd837a0922668c4ef1981333e00f814d1839333620183049997044c06f4c3d8bc630f2664c14d13e703944f94cc784ba097c13c8248994f07946534cc5835a3192558c2931561330e18d83fd083d33062ad8514997f058c0ba4cbd832a0b4a65dc0eb029e05da4adc14f12b52c362008b0c93a7027c4e94cb9831a058a51ac019146932de17a801e996b0314085430186020dda623c5b705512ab62de8aad0b7a1d946234cb38232319453a8c7584e20822556c293161921de2498409029e21dc618848890ef124c556848506f2053c4bb454798ea151c43b4cb182961212657cc8f01da053406f812b02e5329e4af8ca1194d32b62f08c9b0b7132ae15e8ca981b216e2653c0eb05511d962f18764994b14542da82a6994703ac00f4ca1852e0a6400f4c9b853a326a64fc193027d32762008aac99370a7c00f4c9984e6082264bc2c70eb52bee57d82ab052e007a64ac16701aa04da649c14b033205ca0a3c14701ca06640b84c918bc6101414f85b8991f12744a4801f01da106a646c17902ee06640b14bcd81062bb25d8c119056d24de07982ac842f16dc15c40478342135a000c0470001085610a821d042e24da5bec0d101a616e257cc19f1799288e24f8a22955b124c241495b881212122cbc7591559024e11d809302a2124c5be860f05a9024e2758559047615441dd809317620dda049c4eb0ab208ec2a88083093e256c5c38af906e20974134859703ae073c14580930176007c0a68174991718342dc400b8016005c024804f06620d82644c3bd06c5210e2978539108515261188548990f0544244454986ce1522642c1a109bd320e26a84df0962068a640c4e50a8531fe63582a698fb11a44f24c7b893211640d086ba980f019c23483648523175c60340098522002263cc2e302920b4a63bc3db13d531d61fa83f710e9301e30b85ec87c70b8460343d187c60f44052499d835e2672639c44910e52bae07a8aea931313cc4c449fb8aba0c744fd41f989ea07e42954c7193a2007a637cc53102129b62288a6c98db0c1c5f94c6b8392076400f4c698bc207fc279833d0a55319e162877498cb178c4d84abb8aba0e8a209c30b08262aea631c06706c131861858abb17922d4a3d3c52f0a7a1e9a62fcb31106d31766218c5d163e2fd262ecc4318b72cc43e64c598aea12f262bc5e912b214124c0c5d7130125762ae895c8a8b13942a24ad195a225ea4d1c5af1345315627381f58b9a07d428f4c53863a2fca628c4b9067e10ea627c3bb16360dfa4efc3cf13bd19c6338854293cf013c4f34c4d803a102a56ec49d02a22b721c3c369070d312e509834698930c2c52b4b2384e62c8a623c40312bd3116201833b0609310e14a8aa098830ee41bd4c3f83b6145a61ec4030b7130ee1d7837a987303f40f282aa986f19ec3524c35985600e40bb469b864e145a326c64d0d3517c62ea85f08c33186422d46b58ac21ad2619c31f073130c61dc8378985f0f1c2644c2d89d2145a615c17302ee02bc0444b4982322d22557c5bd09d22aba614c1dd0a352af625a8abc8eb30b141638758984f14dc3e34c25982a0b42611c173155604ea4cdc49d01ea266c4de81769843139c2a24c1f8a7e14dc4214c1d982a0b4a60dc3f917b130661918bf2982f026425e4c1585420a8c00f4b1f85360b7c2ee8b1e982715842894bd797ae0e82608c3af06fd1536168854d0b712ffe2db85af05be0aea5fec2f506f128ae1fc8a2a97e7127407a846708412ef6139852a973b15845de495b8b7a15844ad44758286) (ReplayFast.packedGroup 6 0x2c1a16dc5bb0b821c943e68af904ee2472047c5c1011e2e3c2df85c11025042e2df85c1102600042dd808f0b822e3a047c5c1104100060338001099a110c1b28001099a1b840ce81a1097e019c108800b0b7a16fc16d88bf1262008c02b86270c7a0d24253843511d6031465a810b011e23cc1b5815d070227e21a4c0a30b0a0bca16dc001099a019c221836284c316ec2e0882a80031b8413081a1088634cc033800b0bfa16942fa85a909aa0f6c2268349012222fc49488d9126a10e41d680a7000205fc0c088f311d6247c51282db15551136005844d081a2492226c4bf00ce0844005844d0c8e18b449288bf005a015a370c44303421b9c0ce85fd0bea1b843cd8067099a0d92370c4430342067437086e70bfa17d43cdc94f09a91b86699819d0dc2019c26683628dcf01e436346e18bfa17d4027834909aa0ef4052417b888617f42fa85fb02f6019c35583e713ca13541b1804f19d11b3e36785a50b5616a403c8c09136212ac13880a48d9f17f42fa819d032a13620bdc00b0d9e084422180670d9a22fc01180570c4e18f43cd8ce102f6110c2dd85bf014a1b9c37086ec82f705ec0c28cb511d51e6e03384431a251e661f68d308e9f17d42fd8c0d00f216942d48971014a0efc21c474d95f202940c788a08df316942d48189030a10f2373c0790f320292372c4ab1571002e2f3800b0b5616ec2e0826f04ea0b44400400b8bce002a367c5f50bf60fac60740758b4a16a419f843907660d8a005c5bd0b76170441f84430d9e01e400586e700e901e62d285a90096013c21f407588861b941df833b0df2169422185a9087a045c07085fd0b7601d429680a500f202f405983eb02f21d3a03cc06706ca17d42dd85fb014a01e43a68af90176166c3a7474d8bfa16ec0bc80c105061d3a03cc5bd0bea16ec2df85fb007202c4198859b00f21d3a03ac5a5088616a421e811701c217f42de85f50b7616fc440874d081a029455c8af902f201d403c889911fe02cc19889208df31b9403380e10dd710d409e46e580ce03842d285a9087e10e41b1811707661b942d485a50b76341c3a6852d0e9d1b9657c86e48dcf1b3c22185a90b4a0d0c21f81170016019c67685a7168e038467881408dcb17f40bc86e701491b3e2dd85c10bce20aa366c3d7077e0d8a257c27b03f608b21a7c5fd0bea17ec257400b8b82002c1a787610b7a16ec366888d0a6214ec447856f11211b3622185fd0b7a17d42fd844b0a7e14f4444888b0dd612be1f386ab14e227921a7c5bb0b7e21cc43a400b88861b34005879b08960d3c2de86f70a7214bc37d86e50df10d3e2fe85f5069e32142de86cf0f4a12bc3d3434f81c216942d4834f087e012c2de85bb095e1eac1f387a70f490d3e2fe85bd0bea1e740d084d9086a0d3c09c479d8f4a0d0c3d3479b801616ec2e0876e8f3316942fa85fb0b52026419f83d712e210e2377c3eb0b3512be07085fd0b4e16942d48343087e10e429581170f31002e221800b095d1b962d283430b5210e41e0843f032617d42fd85731a6e2c4a005c5310a7a14ec2dd85c100161bbc42285a7168e33b42b880630dc91bbe2de85a70b4a16ec2d486ef0f560d0c676843f087214ac0318117078209cc052400b8a6214f42de85bb0b8217cc2de85bb0b7e17041eb83eb07ba002c42286e58b4a16a41a1843f022e15cc05244af895e1b923ccc3c104e62c4c3738af902f11b9e05980ad06c51b962dd85bd0b8220fa257c4430d9a112c29b853f0dca1b9c02784430a6e16f42fa85bb0b7e17ec1a188930f561e6469984af12e11b9e22185fd0b7a17d42dd85bf0686224c3cc84d48dcb16a42d28443087210fc0c985bd0b4e1b9437383b316262ef43ccc5bd0b7616fc44983e70f551b9e1f583e911291b960c9804b0bfa16f42fa85fb06c604a426f889500c625c2366c5bd0b4a17d42dd85bf0bf616a436686e710fe1b9429b853f10f634d469c887c8dcf16942fa85bb0b7e17ec2d485310a7a14ec44086e71a76220a366c5bd0b4a17d42dd85bf0bf616a436687990f3e14e4297879d0f3634ee1a18d39887e10e40c983c10ae6029469bc3eb0b3602dc1b14d358b7a16fc1a1887a90e716f42df88730a7a1e52699c5fd0bea0fa4698c1a509bd15362f082c0859f0b3c4c7854c9a5f01dc12f4a1b8b7e286a696c2df176d34ae2d08bae952313941b48a909a5308dc16b4d278ac607845a14d2583ae348e2b185148ecb1d9400f4ce9878233a266ec373170132f62ed84bb0c21261e0c78cbc8c9f0fe42f18119087d0c3e2e384a5130d0bbe2ff825a80df0bbc037864f061d00c60188cdc951300dc5444ae187ee2b82240c48105ad34862ac823b05aa0b442da80db16a2154268fc5610a35228e24e841e914317f40b9489d86de0c1210bc5af042d226e2c383c10c211ec624d84208f5b135405e84d88f571eac44e87af0f6e14b43d947ab91361ec43d685330f551ec629785390f61226e29b853d0a7e226a44ec8a3114214d444e48a38a6214ec4514d1d804a275a591cb230a55346e5698240943b06341668a1c87570bc41d5833697fb0ebc5fe4d19806607b40f385630a25345e4e0824d037d224e449887b089622721dbc3b705f60d1a519c3731465345624684a90909344e07081409a23046409f4d0f81f60ab2686c4a50989342e13986e89a13)))) (q (q (ReplayFast.packedGroup 6 0xeec4e788cc814f16f42df8381014e030e01f8330814f0e041e18051119e0e0c46883bb06be0d941bc845d0ace0d1a029c0a700a501ae00b804f804216644694029802e00844644017802e094c013804f077e273c481401780520f0c0618253004e014400982810b12241c00b835e804700d40824017874e094c2de85bf007201b448481090662024400b816702da33a447788dd121a031c011846f02fe01aa084c5bf0b820e0404183cd020a196446e862b0046275a036c0390b7a16fc036402984a600a2061c253015600a62cc890a804f09fc13c8027014e23d44e588c6804f009c01488f511ee09fc125887d0b7a16fc01f83310702014c463408d807a0412036c2f502f500a612988f4804f166413f8279004e23d447d89cb118e00a44448632805f16f42df800f13e9004e13c801904fe16942d58013019a17042dd8597057a15bc1044013805e01442d585a90026043c06f8183026d004e2e0827f0b7601b413f80c30b8216f4002802f02fa004c31a83d7011a0e9400d800d0b7e1624084890b11ba239c01183bf13ae241c313862f0c7a192c5a683cd121a0e041dc833112120e0c482410984fe030c2e085bd000a00bc0be80130c6a0f5c0468109005e00941d28051003600342de85bf0b120efc4eb862f0c960f341c086e6821300bc13f80c30b8216f4002817d002618d41eb808d0502157c47481090c4e18f41df8927169a224449741099a3a00ba046c5bb0b82023405580a711c223ec469812b049a23a44878597055e042431e890b043219120bec02f00a209fc2e085bb00da04f2054c5bb0b7e170405484450892207a054c5bb0b82224c1d6402f84fe0a0401785c1002616ec13c8599015215c4052810f02fa06042cb417d821e15c400980190b4a16ac4e381c5069e0aec00985bb0b8225bc4e7821302fa1a52109c5bb0b8224b447f8694838b043c2d285ab0b5204cc15d818d01bd06062d285ab057902a613f82790032082420685a50b560af42dd85c100db04442cb402f805e166445c4045939e0aea017c5bf0b7a00bc4fc838111560a0413f840d022222a415780c30026162467488bd0752060408486410c960f341e480a90982229445d80830262222a017c8ab04fe103408888a9008a0abc2e085bd000a22b40618013003222d401788bf0a0233a445e8181021218fc31886210052229412688b100da06a430f81c505da084c45b8cef115d224e22388369123004c2d585f50b5225c40c9818f01bd222e00985ab0b52220c0c2818301bd222631589d69107069c234834e910309ac56b825c90fb00740088b0e90f7055c5b6487585ae06341684873833a135a3d3c19d09b11e960c7847702bd1e7606d815a8f3712640d08c7c8ec30c7c68f474f87ba2d2a3a6c3f3088e1042376c499140519c61b4867108e11bae0ff822c8dcf0cc41af432d8ac20cb2372c1d3126d1b86074811308aa04f236ecaf116111b3e32382371849191e00f81591839169e00d823b054617ac16b83bb02b20dda21ac23b0dc6043612e80b1010d02d60e98258801711240054043808616ec2e080b50b4e20aa05ac0e10b82043432382c7058a02d421a86ce8c8f010c2d3c0e10b761704323852b88ba29ba086c04301c21b840a0845d00860384370813700960b1c16286dd0b7a169c2d285ab0b82208c3f481150dca0ae413386e7021a14bc1418825014a0efc29546e780862402372c2c50b821fa42de882303fe209429789008dc30b1c03386dd81c216ec2e087610c8f165c08c86468d8f0c2c584464788ba04ea021c6c70b761704021882a84c3098440f40438086000432346c7808603842fa85fb0b820b1c16286c70b361b3e414876d19ce1fd2363c043000210d4323c45d123510d62c4891d021b16f42e088230a7220a205ac5f50bf6166a021c0430176000405a8435021a24cc37c8d010e9e16f42e0862d908620e4299883c886b000402185bb0b8210d4425845d0b7616f42e0883f0dba16942d489330a5a21146748c00886b010c05d810d0df21d3a086c45d008716ec2e0882b164208442dd85c1105602ec21a812b026a18b449888eb117e031401180ab0086189c31e82c5021918b62e085bb105616f441185390a5e20a42b78824886b17042dd882b0b7a208c00080e10bea17ec49985390a5e20a44128c0d0ae2019c4fb813c84c30c2c40840b58176038422e80798b4a16ec2e085ab0b2e26c40268a690d9e02d2000c0e108860004005843500f2098405ac62d0df216ec2e08597034e046405a813c8c5b16942d585bb0b8216a40cf8597023229a44d88c09087e09c41de874c80f310d422185bb0b5201e43638a470dd9023e2dd808e894f0cfc21f444d8156246221ac00b034a000422185ab0b76170413085970d9e29a2130c0010b822c84130438d871a0242206c5bb0b82165a005c00b12010eb62df85c110290d2613f806885b717f42fa86e50149000622180e100ce00040a0417d888623fc47d417b871a0cc2085c3910121000607085bb0b7e17040858ce7179e019c0058001004622fa000c067001622fc221800b02f6019c000810b05b6103410880570c4e1944492807506c624a405e83ef02fa0e2449542db85b60384085844300ce1baa16dc0e10216339c22180790002002c2d285bb0b7e17042d48439067e2f3c2e082db0896) (ReplayFast.packedGroup 6 0x132e1f384ca8c93166c32489708997192c23484ca8c97126439044df8a6e166c141876a8997187426f861d0db6132c31e464985061fe2265c4cb0bfe31f2265c4b30bfe1b6c2658577043518be317894705a1191668180f7135119061b985f90bee15442d98605090518fe18f8b3a8c7b33a42cd463b8936106231cc53518a918ce11f81be82530aec15e8271025118be138820e8c5700c409b462185262ab230fc4b51815048e2aa81228b4f12d452e458b896a1004531456d8d3e1a0c0fa456b9352284407b89f08a53112462b4523888a2fa21cdc5b5053e0a7457b8b3a804b009457f811d157d05861dc86a882b7056c0b0818f09050dfe1d1849106fe0e6a280c5d90c210afe15f861089bb00ec01b81768983034c5e944bf8476169c0498bdc890b0a4c5588c7088df0cec2f183f90b7e0c941a58c9b0dc231940db801e885b078457d4425819e0572043c035010d1036204840712bd0d160ff85e103ba0d121ecc45d13d90f362a8825d07762ca21e4c01d04de09021dec559047609721d6c3c70b150ea622e8c62874b157430e89548337157c0ea819a872721745188a5515ee30a21c4c11505362caa1c1c56d0ad50dae65082aa86b30c2c281435189d21a6a1a6c29301ee0aaa1a3c03b006604f219bc29318c90bfe0d284dc85db0a4c4dc42b588ae0464628404d809a09cc5f14279877224fa126c3db12c9092e2d785b70575087629684e30b162bd4281421b8c2e15d43cc80a4843321042998846825f01340974213853203ac54041c58922070e2e0860083530c743d84181864610742d98b3a82ff158c28c417d888e2fa20bdc559047615420b6c373141105a62ab856518b9059e2b28bcc82cb16d42d682b8826b158c0eb8b42826309d4561412f835a015a096c42d06c504ae23b815c825306dc104412389d6146205ac0bf0169043e2a789d882130dfc1bc84910909035629185290b71032e14f80d5056a0b4a063c52119ad031603c835e816b09a435340a995a60922053c5ff0b35023e1df8346810b013415985b905f203644a4840a80f301244f1406b843a0cdc356805880af0be45594051822a0aea027c38917f9012e141859b017208ba021c5dd05be15a45cb40138a4e09cc1df801300860d1c00e82e7041d010e00982e7008501162af827f0169010e009852704e608340c88187005f117457340138a4e004c00383b680570834374822e8053326c53a4027822e04f2012c5e30879005e2498cb08027149c1df8007068e0bfc1c98615000e002c2938273077e0d1c00e820f05e6004404a85dd0c22128c0c98189096e004c03382bb027e0a4c1a6859b04fe005c1cd87c90f821f1c3e187bd0047139c1fb8670802f166413f8089010a005624f83988027149c13983bf068e007410785dd00160bcc17f8b3b002217ec2af859318960a4c0f78af2800f185465e40018b4a16ac13f80070002103400982bd009622ac0c28635002a1b32009c001000e22ac13f840d0b4a16ac1408279009a004c1eb89f70089004e00a8007000222ac13f840d00260a0413c855f0046080c6778016804722ec2fe85f50b7e17044408023027a01e401389f70782135200bc00106c60056000800704fe22ac20685a50b5604c409588a7057a0aec454804d030e18d41eb8043077e22dc21283c1117900062dd85c104fe165c01585bb0b8209fc00b80250252005446d800111f9009600b802b0b4a16ac09d82bd057601240c3863507ae16a413f82810abe15c401283bb110632645e6802e802f013c13f802b009216942d58281026a04b446d88f911ca0af415d802911ea0d641ab80431202109400b404f805601242d285ab06a20efc31a8115008a04ea015c0490bfa16942d585bb0b8216a413f812f024a04cc63e88fd0b2e0aec013843d087e0cfc0ca8634802f25bc10d85bd0b82005c491402980660082012c04d12de0d6c604800b877e002a010c5bd0b8206b40f6400b99de149c00e834680031a542dd85bf0b8200040058445103d005602585fd0bea137c26c83d9032618d2003c5c10b7e004c01080070046093400a85bb04fe0a0413c8597043200a409589f7030a046401281670342009c48888e311e206a40e18a0f0c761922012c3a5043200942fe85f5034e12fc1ec84d5077a00ac048838100ae0dac3148621009d00ae028835c805317042dd85970b4a16ac15d82bd030e15d44f0402382da008a003c0070bfa31f2003c01504fe0864035827f0b8216ec2cb82af002a0864010824d004a01440148007026e05a447688e5136e032a003c219004a049c02b86290c72188404788df0386001c015408f843206a40e188da809f243c4da88e0805309fc2e085bb0d2a165c028813f0096045408c8635004e00a42cc892c80530f0447f40278152023a010c015004a09fc140804f0156275c313863d0042086401488d500d6231c0d0802680d7170437940278b8216ec2cb82af07861a5405484c10086235c46081890246069c4618165004d00a6055802513ae18a431c88c7026204ac46088c3018a00aa013c0cb1189005e2808766802b01ac055827f002e00a4125887d004e09e42c48021014e005446789d50c5e192c1e683a507520e9c46b8a2f158100560108017005216f42e0827f007e07b42af806b078617f42df824b10fa0cc41cf8015004e)) (q (ReplayFast.packedGroup 6 0x8ec2c4871f0596091c27082fb0de6163434f868303ea258c38742fb8e221bfc11d85b505a213ac38e88750e3e163437f86c30d3a1a045c281c10dc60b8413e857f01490b2e37f85350a5a1bcc5ad871c848f1c4437f817b07761c7c11d87230d86091c38e858d0d3a1a045c281c10dc60ef413480b112c6029438782e310ea0b1416a82cb0e49091e37f8711071a075c27586c305f60dd41b88247097e1c9414d8758871b1b8c1de812301620e3217dc4eb0b7a08ec0f181cf182a309400f8a6501ba322a123c6ff0e2211ec2d8828f048e1c3c0bd83bb04761564361871905960b5430782750af2184c2b482e30e3e1c8c05285cd0902004417a837105f610d438b81c107ee175c33f871d16b622822ebc52d0db61c72240c719051e1c4437f817b077615643618377182a01ec45e8b87077a1c5438e81c107ea14b433f42cb8e220a8c1658b51178911ee2dd817b0476156453282d110ea181c300847b0ba225342dc42478b7605ec11d82470bae0a6c5f08481129a2992463c24f045d231611d86989187074c156418d831a0b2c3ce48c189ee13e407c48bd8b7e277245ccbc11472308245bc09b0ed50ac6158893a916b33a430848b18b720aa40698056873f166c1cf80b10731222e2b1888b07c22bda3d2c5b707fa0ffc6358a488d7f28845ac87a508350e661cf86bf073122be041856517ad22b61dd8b26915308e427c8cd8914f08e40df41a988ce06a2452c4430275228616186f291330c7c36d402f823200ba44ac1871979224e18f81228217075c13f809d1516042c12f488b9116144a448c01b0022041243bc5e310ed222e52a81e30a35220e1f08bee90ef10fc138c24b04e20d12348cc9b0d2121760e381d5003d1a462f18691005121261fc8a9e908f16d414f8bee9083100425a8a9b0bb6289421e483b8fca2042419c09104ad209e139820e8a97152c241481b8b6216ac2db80a8901b16c42db87ff95a627620adc15b091103e607480f9003d196605e865887b3177c1ec464b8032192a373c4670dcd0bfe1f482fe838b15940e247f3849e2672327c4550c9d1f262348d3287170ebc1c5476b891e293a36dc555140d062e0c589b2821702cc0854677853e32aa22fc55f198d0bee17d845e8c97003443b4649819e325206bc00d01ad137e24b8c768997124c64944c38ac62fda238c29d13a10bbe0f481ed035e0bba237c7eb105d10a60578b5482d700ec4d0412b831e033c0b5812a884f11fc4b943458b5e2dba10cc30b089634aa0c0cb311092086442384290302156c1a2883a8303086442381810bb615d430a84291662212436d856f108214bc29b883b0ed60e4c2bb84050226296c25d89ab0c910606598884908de128c21385bf0432211c3fc81810bfe21720c0c4290432211c59888490db615bc420852f08ce20ec0c080e9072511be59888490432211c30a84290db615bc420852f1076156c16287f30bba18441738a4b07d6137a214c219108e185459888490852209c2e384cb106611244c284a3058a1fcc2ee846f0c2110a6214846f8432211c2ba86db0f921c843ff857705c6029457c863507d621f2214c4cb10660864423856f10822cc442485db0c2a184425186db000e292c2e2898500c6112c40d844307d61fe416287f314be11bc1b143458a5e0d1200ac4c308e20f0c1b38014868b15bc420421984320d1421442198f92220c420864b1662212426588330432206c22587f9058a1fcc2f086770bd2171c413811912a60f6233bc83b0c962cc442484cb1066086440d844b0d621adc5e38623101a163c1e1888a868b220c420864b1662212426588330432206c22586db0cea19dc32f86b3058a17a43f9859f0b8e1fe42078827060e0d146164429910621045988849099620cc10c881b089630bc214488b9076192c5988849099620cc10c881b089616845e5872091072cc4424864b099620cc10c881b08962c4435c867b0d6230bc4068883060e0c7c2d0883a91072cc4424864b099620cc10c881b08962c4435c867b099230bc1e1880d0f922cf4390464b8b122cc4424864b0f9108662c48b3110921b6c44182190a7e14e43b5883b09d20c8c61681cb03ba252423389829107220c41389990e41222625a848f16d22f9c52748839662212426588330892171c2f486b90cf6220c617880c9107314c39045238786163a1acc4e30a4614b45e483589103124c67c46ef8abe286a334c55b0ddd13162de8aee88532e7440644279036209c1f985c7099620cc22585e50db61fe416287f3098a19d433b865f0d6619a43a68b370bd210a421380e1060e041c1998067026e0d7c05e8881095e0f741eb880d014a05f40c3883b19b62cea440c847043214e42f081ff165a20ea43ec06300ee030242ec615168a1f223e1c3eb0f630d9417983628f330fec57546e781f20c9420e44cb899611ac42446cd86261062356c0f502811aa62ee8b7705360b7c5dc44cb8c2e132c2f287c90ff20b143ff87f30bba258c16f8233176e226a325c8470a7e1dac42382190a72192a353c1d70ec11a6e2de8b388cb30ed4098464b826a20ea265c4cb0c3a0f9c23588490ade192c42085ff0ab615745218a1509aa20ec406881b104e110c29784e306162fa45e485028c9711a4235861d07ce132c26b86ab181a02ec36d8873014a0efc1b180670ff1) (q (ReplayFast.packedGroup 6 0x96a1f6c19d027d029e30e8b5f07da029c3d649d9845200fc1af49d78ade1bda103c27f040d2476506813e91a303c449042ff88ae04640338a0b095a314468882ff02610f661a1811907b22f44307824a8d5b06843564843892a1bea3a5c4970df7160c2c288da8def1bdc29785390df61d2c4d68842882b050452f841502d51bee37b853d0a72247446886fa80bf07fc02f822a923b1bdc2f081ff139e31a4033822b10ba247429c87ca93ab069409849d188ae019c0d08d10936b12b417d40ef81de007a46dc4690c2e26dc47d89b48857123446d4333862603e2083c333020e10aa4e7c29f19c523462f289ad0be51b1630b84990d8a136425988fa8e8b185c24c84690d8a26dc47d43cb85be0f2a37bc745135a1bda3a2c83d0dee26b43fd85e50e8a17ca424c5dd05be23443544747942633523a2c5331a5a20e202fc58318d207fc2f0805f00ca248415c82bd05ca283237bc6f70e8a07fc2f08c6910921c723a2c7470a661d12424c29300ce0d3415e88490222007a424c1f7039208aa1a6c1d906991bde3a3853f0ded19f6260867c889f113c424457d8aba2d0223ac49f08e9062e24c81a102e6062c09d457b8af615f405249cb806e07b24e3c29b031e0b4a160cb8905811e8637785bf093a1e824dbc4b30f4d26d669880a491a323445cb49b384ee09f405244b9897202924d8c49d150e106c4d5c3ff1919268665c816309662d9a291c523167926760a0813d033204824c4c0831919261613482889307096412e80b1051525c601f838491df07dc00f46c5893223ba042c6c501091496362852492df1b145bd49658d8a2e42290c6c50a41138636284e085f71b1417d41338d8a04ca32cc6c50cb1100e362840291831b14460416b8d8a05aa3d2c6c50f4922d636288b490bb1b1442e40f98d8a03e2445c6c511151a46362869091071b1444148478d8a211a322c6c50c8918f6362863c92c31b14602442d8d8a10b21cdc6c507350dae362836a881b1b1420642798d8a09e2260c6c50981257e3628988804b1b1401244858d8a121210dc6c504350e0e362838280af1b1402b49598d8a2a4a05ac6c5016904c6362813080531b1401442db8d8a0b6a367c6c50d9d25563628cac8c8f1b14323494f8d8a29524a5c6c5151925263628c24869f1b141a749418d8a340a49fc6c514950e4e362839292771b1466749338d8a332a497c6c515f124b63628cae924f1b1465346218d8a1882492c6c5191d248e3628ca087a31b141e849218d8a326a48fc6c513bd24763628c6a92371b1460a49118d8a3072196c6c50659243e3628af6921b1b14582490b8d8a2ad2484c6c5139d18d63628634920f1b1451b41a38d8a068a482c6c513d1240e362896e92031b144b848ff8d8a257a47ec6c512c1029636280a491f71b144a7401f8d8a007a47cc6c5129123de362894a91eb185416f8beb07963162479c2df141523c614d82df14d123be3628617190516762438407162d140e29c830b0a0623b210cc30b0432140e2ce859f110e140a476cbc7175d11d60418a2302ee0d9c23a48eb8aca020c12e458d8c461632474c0191899239e11d8ac702f523965f28b8c91c716dc5c648e184d202c4144416d94c633742d9849106e605b450e848691bf1b142708c9d003d237636289fe91b71b1425482fa91af039c46948d5834a136a469c6c518fd1a8e24886a291a31b140e48c6b09ee1482467cc3707592326254861709b122f62ac8600916312d421e463b8d8a2dfc530823709c10c5e18b863a91431b1407e8ca284c702ec131828a90b307842b18ca48f43154c62e47658b7e125450146df92b22cfa36ac10111451b4e2478a828da3076c5b846cb8106159412f46c98cc614b43b246c58d920b1416386d50da61b2c36286e50da11b562ee8b2f0da91b2659886d50d92310c36f476589c62b6239ac101188e228a37ec55f03850ac615889408deb138c29685028de70fec4a646c38b6a16c42db8b2284df15441378d1a8d0709b440d462b82f22aac315464d84d62dd231cc6390c9a163233fc49d084114962df8b7d082a05aa28ac4ef035a14521cbc2e7000d0cd64e48258844317d42fe84d4810b0acc08c85210109081e2af86aa826730f43b2404980920b1416187a280931ddc16388528043008411081ad026604940248207072d01260928221035a00cc024820b022232ec52a83348267008411081ad0266082c63a8cdb1a3217742eb433593523462099c133035a0884010839700c6012413983350a4a175c293827306b60ed417380a4826706b41108021072e04cc103c2a90526081a32cc0f90839175e14982ba8a53171c29445218b72138620484e088070f642018bc289c3101c00f44bf897e2164163877c897f0b1416187ae88f711ec16182c70e6911ee37a82c50df90e5e01981ed09d23462126c5650499008611081ad19320e5c010804900c611ec2f08033062a326c25f82bb0b0604c225fc049006606b4110839700420c5464d8af708f60d5c069813a8903111c22587a0804301240198221072e14842f08021035a07b465d82a5116111ee11081ad0066012409282071976044457b40d381a6039c55781ec872f08840d6820784e6081a1c6c4e70ce10bee30b8b6709b2196426a42cb872e02420fac5690af207d43914247877605ea0fac7110dfe) (ReplayFast.packedGroup 6 0xc40bc408b97e208a2042c00b0182022c04281dd039602a40eb8536815317742ad86150736280c08889cf05762b5c4ef8a8a810b03043b085dd016e002c06280850b66022c0338af3045607ec0fb84ed05fe28840888cdb0b7a0b7c05482710a160c640f384bd001a2eac06f842904b912f6072808704b90c662698bab01ca1c0a138cb0304e10bfe1c9890f0ac609c61448099017e2862042c067045607dc51081fb15e616f469285170b720c9c04282f909c225b42698baa848b0c6460941e784fa018411740c58ab615d42bb86150bba330402585b5014a014617380508117091400580c10bba07fc27485bd0cee31a43f1400b8016022c0f380c105fe074414985dd0b7a0314288850f00ae32a428a40c588d207940e882930bba16f450785ff0a1a0bec32289a90b7212c417e88db06c20494138408b8182002c30b84b303ce349c2c28583014a03141438a1103ca2e7447d89ad00c6069404544818bd610c62bf83768017030417f85bd0bba079c149800b086207940e8852103c226b4354870288630794286850f141d0d46135848085ff28440f340d9863e0dda005c1e70182349c062800b05be10ca005c0c103ce0a4c55780b71422103417f80c501b213a42ee85f70a2218442c184bd012a064c1f7854d001621f206cc0c103ce0a4c5578a1103ca07442ee80d914050bfe5ce80c083cf079c16f8c9683cf079c062812881b3036415d41e786a2079c01f80c10b7a13a418a89550a2210c417f888288630d440f3803f018216f418a89210bba28d421841e7818213a41a885dd0db6144c2ff85630b0a28f42f7858312c61c0c497847d03ce248458a447d806e00ec0bc440b925e05e21a8c0c5048a04a215bc8db09620bea122c0c116e217742de84e9168630b469185ff0ac20d4418a895512420adc16f8245121e2df406e8c350e050ade06085bd09d20d44616831512aa24845a185f71a462dc405b85dd0c220adc20582ff81b2092a15bc5dd0a4211f45bb84f4818b02dc2ee80c10b7a156c2b786150aee15d417f829318960adc0e881e519321f6c06282e713be166c03c835f0a1e19da062c56f0bba16f42ad8575189615dc30a86110a2a18840c98b1310f2031433442ff818215d430a856f056e0bfc31082e705be277c4f2875a8c4316f42ee850f073616e42ad856f0a2a0364218c12f05710bfe060855b0aea15dc30a856f016e17742de8b3b0b6a312c17f82e713be03142cd42ff93e22cea15bc0c1013a330419380c10ab615bc4f640b781820bfc05b843106460ada17fc0c1016e32dc21880c105fe02da29bc7cb0a661f1a218c0c1016e18541cb85750aee04b64b08669014902de0608431016e04a409686f70c421db43b344338ea614fc3ef412d886202dc5088129983e14da05bc4310bba03042ad8615072e15d42bb839b10f202942cd80b7025a03042ad8577086218541cb88790b3615d405280b70bba04a2218c5dd018216f4274834319222cb4101890f185a008422e836085ff16f408c806719ce117409f8c51056e0c9c18a80290d2224244978af3011a143c64842b788ba04646288067027e339c17f83a906ca0cec05e83ef0ec2289415b82e7034d0ad650582e5056a161a096c3270a2a16f408e894f17b210cc096412996760d941af85b3086204a2196c5610659289e25a8a26883f145c28d85b309da13bc2ff80f9083d28962b08c130726044466d4a218b6a0a7c487851685ef1f8c4ac805705ee0a6c13747e383ba072c00f476d8a1a188229bc7690a661db21cac5370fc50ade36d85bd00760394490894f003e2c342898c1307c217fc1ca83ef18ba0ada50ec563110528560f18a0f93da144a240c20904ca09621bec48106f921f643e851685670acc09e442d813a088c1af40ef81de10b2503c0f916c1280e487894f0a251d6e613875a8ecf04743b34129873616f409449ff823a04a24fac32308ce1fea4f8c4ef04120592253c45d094d27b63b38111129d27a61a58021165910be30d842f12b5275e618809a8ffb271412d47fb997e144c2d984ef0cb11d9e2da87668fb716f44a7805716751d9e2d685148def23fc2768620865b146c18c832c8a2b0af415d851518e90f4e1f283d3014912be04c80a1034d030637b89d70ece0304257873e8967177417384b30c211cfe1f38469077f2e8452f83bf05e5030606086f70fb612bc39f89ad0ff51f6e06086f70ece275c29784af0e7e1f6c17687fc8e7f185416f8beb138e23d2257c0c10dee1d9c2ba806708ba12bc4978d1081831cfc3b3871d05da1c1a045c08b01811cfe2ee86f70c2a1d9c03384af0e7e0b7c1c4856910f215d44f28b968e7f275c297873e8667119c543833314811e3613f86e28a0f2f2428347678bba1e3416f89d70ece2dd41358b248f1b1e34163878a8f1b275c297853d0f1927962af89e38c6a166a3b3c9e3107214dc3b349e38a5e14f43b441eb803a00440f543b988ce2e820cbcb330772056e1fd848f02b6033c244411f823e065a27ac4f5048b080c12281be93c303ec4d449df85ce0b9443c49dd81de0aa243ec02106bd21e61eb83eb01491e5e49780a50c6a21f206ac33d081603523cacc7310f10df63ca84490f2d040e1be832101022f5a077c10301dd0cae24d83fd11f203e41958420939713d42d984f301f2106a3d6c2591396))))) (q (q (q (ReplayFast.packedGroup 6 0x30e449380eb02a2253c1ca8245062a0372219c00b002e022c0ed837b0a6614fc219829512f229f44be8c39124e03ac0a8894f062a091428580dd81ba0cf45ef8304898b21642cb41db8e1614fc378408b802e002c0ed8ad503b6022c1bd800b0a661fc409a848998ba1eea0edc1db06f7005c00582c509121fd4162801709120dec262801700161cca244c2c5001614e43f7800b0a720b1429f84890ef9131637284c488eb0c1c23a44898a7214f437284888a7b14e439e8ceb0e0d131662e87de891331743ec442f89e60cf4188840711390bf64a0801911a50a362fb825883b7076c15385b5052e0a644878c3e84a7094c14640dd81ba23fc00e82fd11ed0e561ca8754873b115c4da40d991ae29f2045c08b00160e7429987f08117036404581350dfd10b611b81be88271764215440988ce297a201c30715d10f5e3f6844b0fcd0ee6225844710410e76005801715a90dee00588570a7a1e0a0fcc5df03f10bee25185af05f507e61a183a903f20c44190801f0226100a1aac323160504b60a080cd027d022e00b800b0bca2e6429c8b94802f005c096867d011504b609680d8866b1144539412d825a15bc005814b0ea5064e192803b0841054e47c84670836119c36680f8802f04b4045801707ba2f542b786f7008b18541a440178326011400b81530259064e096801701160cd40c98045825a0cd400b827f03a601144e48226866b005c621808a8327064c0ef81cd0b82002c5508561067a1b0a0c9c5c1025a002c15382970d86117c19e807d124506460c981898322184200bc0d9025a002c0a584c5002d052e13f855f026a075c1aa40178ea604b413f80170abe166c2fc808b033615cc2b880a503120cd40e3814b07ae0ee20a5c14b09c20e742444189825a09fc00b808b033606241bd83d78886019c2174189811615c40c4839d97ce0de417a8b8286f70ee45794017802e1d4a1aac227128e09620c4c49306fe0dea00bc5e706aa0f5c1bd800b025a17942af827f01160cd40e0809f073a124c00b814b031205cc0708b95179e1f942098b9a873b04b42af827f00160cd40e0839c86ab0f5c1aa837b8ae602921aac00b025a022c0cd837b032206540c3809b085a07041aa8875046210221aac5b70b6a246c19e830506aa0d4c09f442d80ce04b413f822e86f7022c0a4812d07ae066c13f855f00160b4c16a89110b6e16ac2da8231067a1654440837b060a0d54463842d04bd066e03e819a898b025404c83eb0c2a2792217c36306ca0cf4198442d838210220a9c8590ded022e005812d02a615bc30a8349085a09fc2af808b008910b6096815302161db219ac335044d022e4a381d3011510262f28b95179e1f945cd8a8f0a890ee60e0800b073b17945ca8bcf0fca2e6c63087ea86ff055c17984870b6e261a179c1570911055619a822882a704b43ad885901b104c6162877a8237077c07b8a7e81bf0a8c202811b02a6037a096c57502620dfc1f5856f025a05545f9899905e60ee21bfc12d02aa12745f980f515d6314c3cc89bd18ba26aa0aac131025a15bc1bf80c502a90dfe1ce873e82ab04b4098876d02aa02642a54155801615bc096813102aa1db20a3c5db028d05560aa854a84470194015c02b045905561f5806508ce1ff43d84147814a283425d843c82631d9c096c12d0262029c2b7873e826304b405381310ab615d41f3856f0c2a1fec23487b0825b04c42ad85750c2a15bc0968155072615dc006822306fe0294044814686ff0a0c33442238ab60f7424f8761063e01a46198223085a0d9421783b682ab04c4096800b0fb61d62096c6150262156c2ba837f0c5e0e4c2bb801b06f21314250812d081212dc0aa848a8c5f002c2f7c5e508f514de162877086ff156c1ee8761063e18fc03489c109da0dfa098c53718ba17ba053c3e7095a15d422b8a0b014e04c426b45378eda15bc3ad800b0e060a540338979039218bc116827b050614dc43ec2e3127d214617185368ffb019c30a85750ffa2584116857700551ff622e889519a51e565fc8794800f0b8c00347fb8b3630344e980788a1b171428646f780161bda3edcaa10b6a0a5c14c890f167517be00585ee8edb15bc3a9c00b0ea51d9e3ad8cf5064616cc0058cff0eb11d6e005856f0def179437b4753972a14bc3f846f7897e002c297853d0a1519fe33f89bd136119f6080873505520c9418989228cef019c4cc864581ea119c57583ff1339167607e81d90392158200bc8790296167400b462181e614aa07ec2a7055a03f449145ef858a1f3a21dc195032210ea2b0c92311420aa22a6c5df068627ba2a5c06701f6119c0a0813d030a069a29bc29512f228f4168451581f633da288c467148114362e385c910a1142e162877e821718542af810a816f123405b44f58ffa096225ec15b150d0636254818d16cd107e0ed8936873703e453643198b7a158450242ff9342052c25482be85ef17040e98ceb008a203415342718b820a544bc8a7d03920764073895f0cf903660058758818306b4104400b8016278400580c10646119c3fd856317e61bfa062c55b13e90216191841e80170304005808509d615545b886db1a4a28c40ee84eb0b7a1774062829f0a4216e400d811105762ffc4c585eb0afe0362062c55509d616f417b40858016030465b8084816f16cc254854a8153) (ReplayFast.packedGroup 6 0x764044418d831a18fc21582ab0b5e287c68a410180920e5408081c909ee15b20e4c3950e05062625a85db108218bc2fc8189057d040602483950a2a072424e810114761214154803d05490726024839507a203ec22a82ad0392100a1e8c46701f6019c2a5809507a1177e29782188adb15b43eb87d90faa08643e9459d8aae28121cac29515420e52212c97b084a090e04f824310e914de29b87408adb1f7c29c87d8845326cc11445378e7215b439e4437827e10dc1ae40bd817a27da129ca1312ee312a0b1c163191902265168253011200c429b42a5854a074c14c8c8d0ac230ac0b1c089012a058a29bc097005502e605c83ee89ef16741e4c4f7079214da2cfc061034a04fa086c10d04b1122e05e87b0841f08bc107822a883b14e410c4403855216d42d885b70b82106c20185ff083a09ba084c48b077604222b6c5030e6d158614a8923079216d429b892286c7029447d834106c514de1b88a088a571144189833b06c1141607e81cd03be158220ec03d05ea248c4ee4403988e10721e8c9a919e604f2194c5c1052a148201ec03d007e0ab2109c2690b0d05e62b683ac8297124c34d41178bba10aa077c33d0b0616141e888d5014903ae2ee85de80930124162873101170b14024808b01d61b94163878081172e6c024c179029603bc024808b10b2116430b85db095a10ac47e811682f303bc63d808a82970b143dc82c50e1e022c07780490ac614aa077c2c502961c0407788590091052e0778049011612640bc40ef81160b1400b8212809301240a5808b058a03bc63d87008093052c162804901de1f42024c2c502960124045801706510f5e1f38a5e86530ca407787008653068424c80f3126e05cc0e08aab114a315a0a5c14b0bca2f3c04582c5002e0ca43f282130a7e022a109c7e90b8e084c3874329972a1b1c343870f0cca068424c817d0d761fa20a5c08b029603ec6238b6082970b140a541f187b6301a0a5c64b0e1d022e16280eb01160b14077c5e5058e03bc3938ceb08f503be07986e50a6d03ae3348700811703ac2f2859701161a9c21940eb8bca03bc5e785e70b2e2e5404582c5002e03ac35885e91622167c2e387f114ae100c3f440ef81160b140a58329093603bc21980f514462cf466186d31821052e04582c50bca19ac0f88449029507c604582c5002e03ac35885e90b8e052e4ed87e881d707c434087ef086613945848505060e0704075870e81171954162808b02961c04533872682971224334408b8cee195416280170bca10cc3f683d70b2e1f9409a814b0fe21a7c3598b108093171c2f28049011614320a5c5e502960eb45cc46778caa0b1460c80ef8e0203bc3874655858a005c32a86770cfa265c393467d8e5a1ca439782190e5519de162865501e619a437282c70a6f29f429b466998ba1f3a32ac2c50e1e005c32585e50cd61f945ca8219179d192e2f286770b2d18fe24688c88c5f10042ed88b08607124c0a883028c4b111c476462187e6294a23acadf16a6038423a4523860e148a0a5c14b0b2d045e2ed85c1087a045c5c482bf052a2b42295c1a10bca165c29580e50725179e2f2866b08962f3a2efc6150c21172643c879680bb18d469780a48083017402045958e2a23b43894179834203cc0b98aab02f10ee61dc8813089220522bec0f50a9a03e22b9c18d0b7115c604c87c28a9b0a8411b854985ae21d421242138bca165c2a4867701c22f3c22383f30c4905e60798499034205e4234821302720c640184549893206842348c22842707841098a810b6a0a5c487817e802b129400a453f892e0e72285c30b152103be0f080ee86370c6c28542638d96098c475431b8e6a0c6c12e453d92e6026a07fc0ff01da253a285ca3b020225c439a42818abe025c140881b04b114064c88bd8898b18542be44b98c2a1bf2259c6151689099625d84b8841f099410744898426222a242c7a50da910d647c82370ca90cbe30a86ee81df158c65f83e10a360cbc077443389121bfa1cec5db0739036614a80d885bb0b744e3441f8c2e26da208c4630d5908662258218861f1124187418d8b6206321c5c49314f10dee00d864a867b185c259424589da0912164c2c90d050b3e16682ce85fb170424242f78ab210d2138c7f11089097649380fc81d723ac2a48a228117022c221825d01d61c0c4d68aa101e60a6403382fd133903ae04580eb04bb110c0e986e519d626e468787390b6e111c0338af30e7633b42a680b48117005c045825d0e061f7420f89ad126e1f643e781c10b92315a12ec08b0b82005c14a8271132e03644bc8a7d1542291400e801109e6070407087090e0e141462b86870b3e170c2e385c90cca148420886a9109d022e2e0813503a61b9467582f7118626e468787390e7a1d0407b85b70b6a140c39b85650116019c1bd8311067a20341af8305071609721cac2c50e010dee0338469067a0c441b0419784be097413b824882b7056c1bc80a11532065a0c6c5b7031a34520ecc1d9159503ae14a8aa101d50bf655085b708ba34043108c030b0a24120edc2e305c20292075c29501b2007400d801109e60a544bc897d0b821764290815d0b0a214206ec2e3130e1402045c92305f9005e045837b00161794262808b002e03743e5853f0ea1037600b808b03b6002c1bd84330fbe0a544bc8a7d12fa)) (q (ReplayFast.packedGroup 6 0x43210accd1021632ca102c6150bba0a6c16f8b7717d62d1423b80d4837b158c08c861f09421a6c35481bd0a322c0c2da84ef12d20d443048b48837b158c18a8327021a24844e48b4905ca06f2100c0c10dfd07ae2e385c510490786163837c83a30e3c2238b2081ff16cc07f88a2820b04140a0415b897a2a1c52082f502b505964e48d2307c226ec0b241c98ac62d0a0c2c23f1259056635b86230759049e17b8039077904860c780a481ef050409e8185024103ce257813a81cf09ac1008982810f043404380970491035616082d281831794010401796e2005a031cb71009100ce2aa8b42804300cc4d68020806f05cc646803702c500f611c83cc804300cc2ee808900420b7c5bb897914fa1aa44b18b7502b206b407b81d104d50086010856f006600f404481c8807b00842b78033004215dc14980510bba02242ba829901820ae401e80a513be018c3d8403d80420a6401985dd052602242bb80c1024e0af2010c033007a008453b83430c1e2f42010c03d00660a640108703135207340ef80e703a1008614c803d0066177414985c10e0626a407d80e701e6008406a81eb06c200cc14985dd05321c0c4d480fb01ce00f4079820503d6170406a802100a20d7c48f803305321c0c4d480fb0886078415341eb8b8204ba079c0331352039c0ef81cd0bba0a4c2e0895f0e8e03ca0e8c4e105f900f60198089007a07266628a1080af247c1d1403d8066177414980890b8200f414c86a1035a008406085d70146044402b8c4b06c2049e09382a8831b23a40db403d8066177414980890b82273c15e825501ee049c092803d0f560a640c681cd04a614520c6c0330bba0a4c15e8125024e03dc07d8089050e07ac137821512da045c1948942807b00cc2ee8293057a0954092812701ee03ec4e780890b82216414382ad031a0a640e882150652072401e8017128507262aa81c8855b00cc2ee8293057a0954092812701ee03ec4e785c105320744156825306c10ab628782aa854f14dc3a14299942200ca137c0890b821b0212ec095182d09564d4803380660a54550812a841728a4214813883cb090453f412b811211ea07ec5750b9103ce07380f7003d022e169812b0c2100f614382150ead00ce2a58033098a022c044803d0106321c0798aa704c607340ef801f06de0ab201ec20b0066152c04585c10d4619041e4808903ca03f45ae87f3007a2a52019c0330116152c5dd825517ce11745b442558116152c01984b512b610042ed80f30996124c2e082bf12ea100c23e819f052d00ce044854b0116124c01984b904ba0a641378255054d0afe49b854a854f012429d42558a9603cc04584930b82185c0d082bf145a0954153426f84de00ca14cc54b091200ca12ec54b0f32022a019c033041701243f0417389ba30aa019c29902e617042a5808b09260bb417f857901120a1c079825d126e082c019838484bb09741ad42ff8a9603cc04581a1057e136c5168a89054d0a662a581e501150a5e2c082fe84df152c04584930b82156459a8505003a006c008860511bd09763c787870f161e2420e878483cb17042aa84eb04ba2cd41ba84070c0609ba02ec55f00b904c61b485428117152c04481310c2a131414b81e50dde0a64045856f0f222184436886310ce21ac43785310a150a662b48130852f152c24481e58262152c2b4808b0fc105ce0b9854a8263022409883ae806700cc10a417381120c6a098c54b01e6012409882a901e6127c14c89890a0104c6024857902e6152c04481e5026212fc16382c50ac104c64cc80890f560b1c16281310aa61de20f2c0490a9615545508937052e0a640f28a0282e701242a580f30b82126437681a10b3a31ec0b985590c5515b6161885a8a772194434886310d614ec437856d10c114ee3c888710a7621aa2b6c3f3088a31222b0c7750ef61dcc2ef877e890f0dcc2488605090d152e044854b075d154e3bb87830ee60f1c187454b811217ba279c4f310a6172c42d44f38b9a173c447440d858e319a0c6c63f031a287c2068d14875f1e44161884c86b71e7c3db87930f521ecc3d783590f450ca61be87a90f4611143cf41d9940218f205cc35b06c20ebc05c41d38db6005a06cc8cf185d02260e985d901120a5467580d91542076453e801d09e615e41948424880b127c457408983a6022430985d28113101437280888a2b015c1b045018aae127c2e085b70b6216d414c856104de01fc1b98c8c80a3177402844f78d123202044c0890e85121625288968863125c15b411f814a0994173811e83a7074c6218430890332243d8443183a61b94598840581121f82201c493096a237a0e9cb3103a60a544dc80890e19074e0e98702856f11a415b43d18aa2160449c439589020bd42f5434d8862154217fc57f01490be62028500857f12a44ad85b70b620afa176c6150aa50afe30b82ff1a29083e0c786108113022417680490af202240e9c2ed03a60a9c14b820e855b0c4451140cd803e1304066843c841f019c107424185ee00d41de4089811232dc12042ab85f22d3a120c0890da20122044c2ab0112010c12082ab811215a402442a58bba0b944e14241935a1c0a0e4c8dd003e2c6c2a881018b020902044c089135a02241a6870314fa039c4bc82930b822122044c395020201242e085790e06167407989370342) (q (ReplayFast.packedGroup 6 0xa741a840338aca0e5c2bb85750c2a0f4c4f14009800a169c100400580160024002855f01fa00cc17682c0806703f419780058bca002434a8b21089207ac00584fd0066159407e808305b603d455382630382001429487f9037a0a9c0bd40fd80120812064c9cf003d00ce2f285e90d621a041608033007b00f43fc8c6d161100f62ac849d01ea2fcc3cc8aeb064a0c4c2d983ff11f20a0401e4033804e07040994009801209fc08f83b903d6002c0198af30382315c0c040138abe177430a857501fa0e242cd892f022a0b9c0288249027e336c075824b1242004c1a984b718820c12019c56900130af408f83b903d6002c2f486b10d6e188c00485650106032401985230b4100ce35b86230d621a0401942bd85ee011408f800b05790bde08f83b903d6002c2f486b70b1a1c8a08fc11f0553314c154411f823e009c0e3833304010936040832104990bd608c825d068e00a449086a118c90bb604182db877217945908695071e171c162c6210bd1015e2f0871107120ee40058b21071e171c2f486b10cbe2cdc18385650d52258c16f842f092208cc367808100ad07860f085650bca070400584fd000a2c8434a838f0b8e14a41f985e90ff20b140418a52858b1c4414d838901aa057453240418bca002c020802105831794091869504320e3a020c9e10bca070400584fd04ba2c8434a85c70a5211243fc85e909e21ac405b8681008214246368710855f178c22c811912a612b421e427999ce00bc07881ab8332067c0bec45d023205f462880a482fb1a4419d8876819320d44148621103900ce40e88190a462cfa004c1eb00160ee42f486b70c461ac432f8681055e05f401988ed0b42201440586d90dae0c34184874d07e6138c55286b10b4606ac064800883e307c40fd85dd086107c619e86170bba0f6c24b856508d2019c4e784df03e213540d28311096221740f28279120e25aa15fc5dd01121c4416f8b7482672a9438f402588ae029416d84ab067e00945df85b702650af60f583b90b290aa60338bf308ce2bac19283130b6616dc1ff892510ba07dc0df8225086a2b24154411f863a14442b2849b063a019c23381a90832065c07485b30b6e0cac42e81f7023e089468b8bd6855b12640d089ea8553119c07a89b0846b127c03f8b9282db07bc474816c82eb16cc46e814f1465033e0418557093e098c47586cb154e05d411a82391716033c1458aed16320e8a153c3730aae286c302876a850f155c24f82a7176a0a1a153c151090d0a66249895b11bd0a4e1ef89ae82d709740b5428786e62e32140c55900823234127855107760c0212ec01d1749094e129893a806700cc1d6880282fb208440a817d100d094e11f894883eb08fc2a441278102097a06ac373024e239a063c5e500422e9a013c0c71422022400b85e5004e12fa063c027002e1c72045c1f718c9018e08c84590b3e03da013c02700c628443894063804e28440314035806a2732031c02700161c440fa872101161c5c2e3826f00c61c6c22486dd0bd20c1c358866f16ee050c239825c80c7002c13787150b7e07d4388829b0dfe12545ab85dd067a185c03182df16ee0f8c06a889b0de6031a045c1f5004e1c4414d86ff0016005c140871b04a60fe4562845116ee258c0458889171208dc1898ae509f50a0601388f30e2109be2e3862484831b7c58841e583f609a4112412b8bba0adc04b80f7867a0a5a05bc5bf07f611c4199408b85be177414d8a2b14e617e404540638b7e0fec05b8572804f1794095804903ca179437f87590e2215641de82410dc60bdc3c6827700c628a4058800d17321c5429c85030432110c33580f7027a050401382db13ee133c19f824683cb1c4c38281e50e6d097638c85110e29095616287e884a71c5410c8712848f28a4048835c8437019c2348362842b13e431941d188d20f5a0e4c5bf1835065e1fe831682ff11ac01040d381a2034a081c41f04350046008810282f7127c4c4416d84de1af2093c60f02d9048e3ae8810813b0a7442340338066203a042c23b1a422de2031c23b05ee049c120800d00221b4c02085b517b62992020c17b048e0dda019c8350432207200bc0170392018c06081970066005e00b8085008203fc28b40418646005e00b808500c602740918563160605fc02080e70b5a273c4a741238182005c0918063032f2c7c3dd4017802e0214129856300c603045b88315064e09540cb80e704ba074200bc327062a02141298563060e018c060801716e209540cb838f01ce248463281eb16422a142f4419796e2158c0338d2307c216cc2da8215032e0e4c32489f2842b16d42d98cc9042909764908c6484ab158c6608cd10b6616d42d6890f13e6273c0a689c909860d42129c0c116e210ca03ec25d12dd010603e80f10081039e0738350842b158c1c9829b064e243c4a780e708590806354871082172c842248694810b0214085408785be1b3c3544035806a021a0b2c3f908aa196208fc1f7114d042e03180c104022dc408f810b042a07445818315064e0f840b282df0c8e1aa210ac71112c608c4390871f11721c8a102c711037b177416f864d12c5042e060820100c616f4668810b0aee08241028710823f2dc40318201023e0ad422e81bc823f23c46688577072e15d422f82150f3a241c140811e82cb158c581832702ca) (ReplayFast.packedGroup 6 0x336a043c12d027a061c07281a680830b7c40040258066010401280b68083001441e8981008203bc0198005004a035c4118005010e20e42e58063001617a40ac8808810f1e54222887e808300cc154898101de00cc002883d104620c40208749101220b41e3800b061d01062888333064a010404340ef806607c401980250aca0014077808318a6208c41c88310b9601fc00583b9058a205a077c0050e39033e25286708013046422c859f055e0022019cc5b019e00ca06bc0051061033e06b80cf0865035e00287c4819f16f42ee86db16e213ac2aa8327063e072c1c9809d0a4204442dc839517fe040203fcb3100c7001441f402796fa30aa011cb310041001659880211662018c2348117000a20bc30b80270e4a068424c8c7b09be136437d812b1056048c251884500461fe2031cb31004e001427e80630be61dbc298856f1089018e5988027000a018c400856f0379018e5988005106e018c067807f07962ddc478882f028620ac0608acf08e501fe5988005106e212c4cc80f500fe20ac0028b31109620dc2c786a50cf613242638443094a2a1c41740cf800a2cc4400407f878e31ba031c00516621c92028c29f19c9010614e804080770c8403f8a94804f014401d84fd004e02dc0538062816f1cfc2348067016e0efc47d83d507d207ec07b82130459017e425852d1089009e2348067016e02242f082af004a1bac02f802704d23424190821b01de1f240b6406380c60ad2028c03b011200140288a9d0f9a1c9440f827f033600945798133108a070427180d7060e0c2c067881081af141c06b40e78c120762067c34907ba17e44fe83b71705014600280e701fa0c1c067808913021f34392802514462cf442283670786138c29680510536041c2a1886e820f0a6c14f8a2301062a541b888d102f5014602882a5123d03f604489811095039e4c0803b011200143e687251096009442286f50d0e199413c80d7903e030459b882a819f00ec0448005130209840028981019e0094044884b108a14b437a86810d3a20dc1d68810819f022400289810f99030641b80bf971e207a05bc11507d900ee01d800508ce269c0448724810f119c199815b003a021a054cad30219022e14d82df147d01060e388a880770aa462985dd01ea127401d8aeb07fe119c03380410282085c0cf82df0cfd00ee0338aeb17e608ac1ff83fd064a23ba01bc03b03dd002607b82b4800b002400284fd006e0cdc044856a806f00140198037000a1bfa02bc1190bc6339c22e80e501e2007c260833b087d011e14e808a806f09e4004c0c1001100ce16387508013002416380050ea10026004800500660f6c30b82ad0dfd00ce00280330ad210ca019c0050866002c002803700660ee40f585e90d621a0402380090d6e1efc2d084ff060e1a14033805703e6147c3e340578aae07040028225057e0a4c4c24047954a1f1a019c005006500de00286ff18a60026060800500121bfa013c1d100ce301c37583e9130900260058009006e009c00284fd034211a4033814101e217743a2842b03ca0a942d5816c806f1794590812304de0e3a013c0c1004e001400582c1006734b43dd402783d600141dc800b0f7e23b43de4009806e00140238027092a118c0c98009053a00ca023c495034203d40548410806f278400284fd006e119c02381e900ce015c2b886ff08ce03d424e8aeb02e619fc4a8838318b9015e00285670865011e0028037004e03d424e8bf315d61e64192899b07fe254447a8162806f00dc2f28005001613f405b8047004e017c07a849d17e62bac34a8b21060e0c944cd85b707fe23e42e384490dba058c10182150ff1011e23385e10b7e07a403381ff18d21bac4e782690512134c05f8414806f1794002800b006e0704013804717e61a5459080e7060e1124120403788ce001400585e5006e24f4023810a806f119c00284fd03d2019c02b813d02822a1c06b8115019e12745f9819f032600dc682831318ba094c0fb8a170459033e257848b034d015e00284fd03d2019c233803b03de00740d983b10bba1492023c02701ea12745f98aeb0f3230d418983250b6616dc1ff88f902c607dc0df818518b900160608004808316fc21082b3025d00f60fb89be800b00f41ec8004807b00f42b78004807b00f4002874b007a011c590800500161794091826f10860e3a01ec04700162c842e385e50d2a11242f486af0cce1ac432f80050bc200f402081e1071e015c1318bb31545010624d846708a6272c1f8832b04060d140838cd4807b011c0058b210b8e179434a84490bd21ac434080050582010401e8026808f0014012c5e103fe273c634885d00bd001601284fd000a011c22c82f518f614fc0134025800a011c4e88005008e046422c859f005e0674012824d02f900960028047005e067403380fd023211642cf8027038e07540124047808e2c8400280cf0342047c30b84de823f0014234800b0bca048c137838f01ea1e640de818a808f001406781a108d2019c09f811501fa23ec240804681fb07ec13b822c81cf0b1c3b440cf800a11a408b8200806706b42ee82b705ca0ae2004c49502a5001600580050012266408f82c10066002400580051332047c16084fd019e117417a40cf8aca033c47580fd01ce0b246324133835600ba08fc00504f2002207eca691762)))) (q (q (ReplayFast.packedGroup 6 0x1144444831306460fe437380050b7e047c19f8343001a00a4048814704ce09b412b400d8bb60b8c006815d0245047e4cc89db08a222242ed831307f21b9c21f81131712047c091c01f123634a208fc5db07f2114421d899913b600142df87ff00522adc4194117822e007a054c335064a007a01ac035001e02a208ec34b06ae2e7a08dc4ed199902b603b80ad094211441ae41198c2a2a2a08bc1b1035e2f6c4bf4019860e0e1a006c019001a26444a540ed921222d203ecb7712c62fac0c7807c81a3006407680d1084904560ed82d081af054406b411187f6114c0ad410b8a6a18e2084c4990d35000600089d6804300140104107800a0952080c0050fe103fe00287e481fb00143f540f78a1a13ca07ac00508dd03be29a817881cf075c01e801681c7139c57140c98cbe19bc067404f98be1794026c0050cd500ce0198469082500ce01984690c7d00ce002804d006615d44ea404d806612a45b385af0aea15dc68a81a512c900ce01984a9091a03245e28b67141616bc2418d1506ce0edc5558183034a0a5c02680e709a2013c0718c630f55038e1e18049015e0ac402480e310be21542a140e78c2e12a424686528193123413a860d056d01ee0338046806712a4246807b08d200ca03dc07b077603242c381a5033a0a5a064c3bb019216bc68a84a90b0209d403d8b6b0c2e0c641bc801b16f2068432140e5883210842db83fd03ea03e206cc82f105603644084001800214f206ccae1030101ee06c807b08f1036606a856f095a1cfa06acb31008901ee234855b0c3a01ec266863c80f70f9c043402f800a20ea000c6150922157403d85690002070c04d836f084e00ba000c3dd000102fe2f68046800315a42ae800118ba12441cf402f805e180203dc07b06e612442ae80bf08fe18042e0809a817f1574000807b06e626340dd836f092202fc30782d2817f2ed4084407b8aba2e8c2ae874f0b52124424182f300f60f944b740818b761704023407b8b522e3400084910aba0e6405880688003157424880d501020dfc30a8601000202fc12f825900f625ba05fc0810aba124430a860106fe035406c8233049e02fa06cc0010b56157412d82d100f6240a040c0d50aba124423f836d01b20394040860081cb16ac000898705a60b5c485807b07ca0392040c36d01aa12444ae808104fe18d40ca887b008d020606c836f01aa11fc248895d0aba02044bf885d003e077c023408184be0a340408237003d036606a836d0546261c31a863681ab035424884830b5212ca06ac49117da03542ae809b06da0dbc0e280d902ae18d407381df024d039e367801f059a073414640e58aba096c12f8abb046e256206cc49101aa026c14a836f17da0b5c11b811b003d035e47182d681a700145cc40cf87ea11d202fc62d00bd00863478020819b21e431a8a8a8197174402240c9895209d45b340c18772030205fc3d3169502ee0028bcf0112103201ec899048a127c041803d01ca05dc0a7831f080902de11b823f18b902be0028271015e02243d940af800a15b204ec005097d021e0bf8086812b00145e740878c3a135426b81a510e617fc04e80950d5609ec043409d840e11ac0234095850a1aaa043c9e7174102160028b9480ff001412a882a80bf017c41f406387ee033a02bc89b01260212028c0050eb1011e0028596808b0014010c0210b2d010605789c4807300141384033949a10aa017c5ab05ad00a604b809505d1004e509808e801702ec1454009853e264a002c023001611a40198005052200240098039005200ba01cc5630bc22c045a184e907c20c9c4f48a1d0222034c09e402f8012002c1488469000a004c01985dd022e01fc2de8323064e0c544908039003213bc1554013955220fa005c0090066004c00583d900530f842b180290a36144c0f1802e80530c9c18a8029121d002e01980130ac616f40058009008a178427489810d2a01041f08b430a26078c183809d008e2e74487852100c6014409180e50222015c59b8bab094a19740cc819f0cda15ec57087f880ff158c50a851a808f0c8c07f85128017002c2b780458012004c019888b003600341f0804680832c84415400b8066004c1f0803300260024020898119f62e7434a804502460f6402880d900161c92031c38f103d015e3b1882e80a31a541dc80be8083004c019805100ae158c28984ed0081015e0048c9880a3002418a8327008f177401c4045975a212a01cc921007100be2de85b309da00ba020c5630a26146c2d681e3019100f61f0801f03c60cb201cc01f0222273c63a82ba805f178c49089ff003d00a608e80390d220822012c56309de073c28c401380120014554807e8013002413c8012801300cc004855f04fe004c2f18119008e1174673802f15e6010444881d50052039c066400980260024019803d004a004c002804700ae1c7201ec033002600f408c856303ae0e4c22e806703ce2bcc043821e8083193c19d80f8807b001441f85f1002500e62f18050802700e40198013004b075c02040138066009413f8005008a15dc38e819b00ce15a401e8013045900e601980250abe09fc03181d71a4a2c0c2618b7104be13b42778227139200e400f80cb05be336a031c025153a018a022c025008a00ca020c761002d009601980250ac6075c4c086a70726005c69281110082) (q (ReplayFast.packedGroup 6 0x5e05d8005009201bc2aa801700360e4a00bc039015200140248027003e01dc00b809112fe01bc2de84eb017607742c0893b0fc60b8c5be85790afe0a5c0498031016200aa049c92f02e1005e054801f0046005c0424091800a0124013814d017601bc2aa839280ef012401180930109009603b88c504fa009403b88c504fa024203bc077004a02460a48296804f008c054801f010a0244002804909d61554056802706e60f4444940278072001404880ad0092155427585bd0926005c1e8837501761f8c0ee814f004d02ee0118050815b0124275814b007a02b400b81cf0c0a0a62048c023012201bc0738050812302a400f8023010a0014024809116e101be054801f00dd02a60028049012e00e42c08499056d025e00280c6807316942ee80150c2e00e405d8097005a031a04bc0150072169404b855500461bb437f40978176008c04b8039015217642ed80cb0f8a1ef413787c08197008c2b4862c8177008c2e88039100203fc3e640978b4a00542ce80398bba012401c8015006617442ec86170046169404b8589107e20bc0c0805f0f9a255c1308a911021025e2e885dd0092005401180d30f361c9201cc5d1002a185c01187cd02121c92016c499117900562e880cb0176008c065801f010a008c2e885d901ea032c0168039002a17742d6804f012e05643f240978b1204a42998d250f8d00b606585dd005901be0118084802b032c2ee8015005b01242e880230ad2034a00ac5dd019601242ab8105003e03d401185d10bb2176c07c80390d621ae432f866f0cf600b4442840f060e015441180150e3900b601185d10bb203d406580390d62197c2ee8049020a00b41838b5301f900e65e08038805b03e42ee80cb009204141c08541003e03d401185db0b86074c2f486b10cbe19bc083874d166e00b404b830f128a0f140374097812e032a054c5d1015103fe2d880fe819b138c273889e819717442ec80f50046013c40f80cd01a6032c02f81010f9904162d7860b14c504062e885d9015e176c011882b107e04041838359102204141e18b3d00461c92082cadb0cf21322080c6c9166d032e06585ad1a4a174401187cc819b008c2e887cd0c2a174401185db1056013c06585d9015e16b42d88d250abe09fc41f84e30ad206041a488110b3615dc43c860d00c62004066882e81ff183451f40f98ba2008c02640f58bb6174401180c081e7063441340e9825a0412066c15705a502e62b18615017216d42d68575019a184417181db0c6a0464059825f03ae02fa066c5770c2a261c06640b99a4a032c05c403b8076063c48040df831e0b62067c0230173185405f40ad83c62e1c00b40a980460252010c2c30046084400280a90fee11b401040a98422014204bc5e5004603d2048c55509d61b6c1e886b5115901560118b3101e90106136890d123900ee1d98120806b196c1d6402996ee11dc5f5402584760b541718296803f179400280c70092008c00f804d004a01fc4cc80950432112c07f858b01ea00a435c8bfb0af200e2014c0050bca031c4cc80950896199433980cf17e9009601180510bca019c0268005003e012406384230b8e11242f486b10d72197c337867b0c8a025459b821907e60c1c07f8557002a03d401d828706e62a540ba8a2307a208bc2b488e0803f008c2f2852f0a7204042b780d2801b021441f400b88a2276c1fc85bf13321b9c005844f14560cd42888cff0bfe03a4006801f005201540488165004a153402085db00690106177816b145205bc0208436812317fc19d811b04ba097c0b780ad048d0156033852b001a002c515899900ce17fc014833501d214440b2885d0a9a0552014c00b005210241fc800b145617e467f845b008d00a602a833f001628ac2fc83f919fe113c4ed8acd037200a202ac00b07521144005833500aa04941b0405587f2002c2288cff087e1754023401f98761104620835d024a0152006c3f9001633fc00f8619001a00a613f8046801b002c19a89db0a2200344608165188a0cec51585ff089e26642a7869909ea05bc056400d803a003200fc00b0a2211444ed83f9003e003432c401f8016113c22889db06760cd446080b91889002e1fc86e71332276c189800b005212542478417001a025c048801f175612bc4b3811d0dc1025e089801e812311444b48cfd039100362ac84f9001900a653685bf001622f42ac831307f21b9c4cc845113b60014460839b04720d3430386cf0311003611c834c801700a418983f90dce002c07d836a8017176c22883f9001a26644ed800b00521b9c2df84a7087e10f456981b7069604342fb81b9008e12ec114400d9332276c005802907f21b9c2df85db15a606dc08685f70bfe29b409281b90456011a005c31307f2281c189839b0052003418983f90dce266422889db0bfe105c08680a902260244079800a812317fc4e68249012e0b2a005c11307f21b9c4cc89db021a1144488823301be082c12f813b136618d40054029801a0c4c19183f90dce266422885bf0052244448d86cf1712045c57282f880530c4c1fc86e708a216fc0148975003e03e4089811d027900a64cc8451022200a408980e919be1afc0af805503060d2c09c40298baa0c4c1fc86e7003e21740e68046801b008c006832307f21b9c2df85db12ea07b403383130dc22172006c99913b6) (ReplayFast.packedGroup 6 0x13a002c00301a6001c00f84e70ac61d940278355005203bc0024007805a022c0128596800b001403b400380d6001c30a80030abe166c13f80d4800f0024003801708ce0052004c0070006176c004856f0aea1ec2004c009000e005c00a85af0bfe106c00b8007002a17442d8856918ba008c305860d0b2622dc16882d301a206d403a815c8013000c30a8c0d0b3615d403c806713a5001e06780670c2a000c00485750b3603b40678615000600242cd82830ade010c00385b7009a0a8c150856918ba08ac0078137032224fa007c023006e03145b240098c2a15a400382a1131a021c06780430aee164c49f80610ade00aa003c0cf000615a4003898d008615bc413857718ba008c00780090bfe25ec12182d1008215d44b080a50c1e026c2418a2709c2004c02d89d88013000c2b48007131a18542ba859b0506258400482e301bd003e0018569000e26342bb86150ab62a2c141800910fa00ec16c400781aa15dc021856f000e088c0048987127d001e06a8283001215a462e887d000d002630a887d0c21001e00e800f05a2015c4884003800a009c2b78615000615dc41382a10b22001c171820f05a5001e2b7820d0dd2012c49f40038006009c2b4856f128e18542d8808705a20b8443c40038006157c2bb80270ade15a40048599128e1ba412c40038aee01c4013856f002e185424987a10aea000c003805d000a342a001c03900fa000a013c56f0c2a008c013800705c601ec2b480b900d231e403687a102920a3c14d82d504622cc400f8085001a023c07b80810d161512034c07b004e01a417185690012008c0448bc517510226011860b134a2ea2034c017004e0b8c03d80710c2a00e43088599096e01a4250407b8b3218545b9807a810f0b8c04f8995031e2de203dc0270ad20b8c04f8615132a063c5bc8075813e28f41138044808305744a680db13220102026c04d104d01ae5988059804601ea025c6150095005e02c801708d6008c01740178ad211ac0198055003e01ac01c8615014e020400b860f07ce11a4043406b892a15dc230810280431594035401f8042007c0448180802f005c03a408f802e0332046c01701b1021600b80ae8103005c2a3407b802e200203bc0170fed012600b87cc805b005c3924029802e1dba00fc0170f6900262ee82df01d60b742b786150536008c16980b900e2263c014800902b9005e0028049003e17940068a97002d007e03b8005003e01240638617005901de011800517e901d62b78611015e128c1c6400d813a0224006407386f60c0c50e4003800603ca016c0030059004e00180128013000c0044071800612ca037c0030dd901b6001888080d7000c50240658006148202cc0030749015e00182ce80a7000c627405180062c72026c003036d011e00186008083000c2dc4001800211944d18b0a800300040d480fb18a61c4201fc169047a23ac5b1825a8003314c011875f063a126c23381a90832065c2db857d00820004023803f07c6152451e8289036a089a020c75f09360c7423380e4800300044fd403f863a01941ef83648007000c2dd85c100f5009e1f5893e8007001400180270b7617040238af3045a15bc68540038102009c11680270b7617ec2e08003007e09ac020825900a1010601385bd0bf617040d68040807f009c1178005035a209c001c053117e009c01f844d0102014c498852712520d7c108851d00b2189c31486510c620eac0a2892b05d6000c036804d11b1014e293803f004e22cc48c835f122a0e9c055851d0b7a16ec2e0802100d60164175800305e218a448b863100da232c2f9804d804e16f42df822f01860e04039403f807e009c2dd85c115e6011a020c7ad03d100fe02b803f004e244a01fc03f0102009c2de85bf0082014c1a9822d117607f41da804d13f201d449788aa809b16ec2e085bf012a0f6c0fc8b8f0099014e0408005004e342c1164041810200140138041003a08b44138081004e014c11680210bfa07f41da807100de02cc46d83ee80eb16fc2e0808d01d202f409e406f804e232a029c0810622010601f85c1004e16f42df85fb06620d4c1c0839107be0f3c11681ad1a0a096c02980411199015e0408027045a0ed42de85ab0b7616fc2e081ad04e6015c0598a59014a093c43a80171001015e13981ad076a16f42e0806f00ae00dc2fe85c108161bfa02bc0270b5617d42fd825b16d6043c06e891f0b7a16ec2df85c100ad01be18385fd0b7a16ec2df85fb0b820e8402bc00d00630254185802e804f0204013803100ea16fc00b8031077600c41e080770886009c033803100ae02842fe85a9090602d41af83070b06009c2ba85bb015e16fc2a385c100aa0214037808f167e221c40f408f8b7602bc2e0852d109502162dd85bd0b82017c49a4077804e00c40508075016a2e8203ac3410672023a02bc0a10132028c1ea846906c612041104031806211a41a787c900ce17f42fa89851366067464f87a6806316ec2de85c1006216ec02b89b30b821f32037c5bd0b76121444640578b4a16ac2fa85bb0b7e170402b80170c22261c40040578b7a16ec2e0800d003e0b8c40040278b76015c2d285f50b8202fc22e806700ea009c4d987cc80af16fc00b405180a21f32018c01f0019009e37c8cd280370f8c02b4017812e001402480170152007c01188990109))) (q (ReplayFast.packedGroup 4 0x110c016800f00222cf40b0800c8023127c2b280110c36020c01e83cf07be01442db82a1087200fc132400f9446059c1888321079e0f7c499891b016e0452006c61b087216dc029400b805a01540028095000600840278007019219d40058a5102cd002e02a801f007a003406486750106127c2b2836709920f0c1d1830716a613dc3314009800a02540018021009e01fc060802d019219d468640058002000e00180d3005e00240278007003e001400684e5001e320434b86570d1a0c1c018800b00fe018c2888054801f003c2ec802f000e007c1b3836900aa00b418188e5171a2e0424980d70c1216dc0238251046e0194078838a801f000c069802f0012013c1e38007003e001400684e5010a017c10e81310a8600c402a836715ba00b2004c005001a00bc003801f000600cc02a83690012021402f80e30a162bf434b8095060e19cc0058495011a119c17d8a6a801300bc003801f006601541b48005001a160c00485ff0b0a32040168693034619841ce86c500fe110c2338be9012900160028085026a0112002c007003e00bc00180d3000a00a42b18009009e0f1c007805500e600b2007c0e30d2e195c00c8b02801301bc0164005800a00e400180d3000e007c29a8009021601da004c51d00060b7c14d8963003608c430b8c21006a) (q (ReplayFast.packedGroup 1 0x6011802d000600840028001012a013c2b28a7b157a038403f80c11546197c4cf86750946132431d83c304690016001800700aa001401c80090016) (ReplayFast.packedGroup 0 0x1662016400080230091))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20146 : (runProg 6 (evenMask 217) (s20146,get4 s20146 0) p20146).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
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
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h64 h69 h76 h94 h96 h100 h116 h119 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u31 := (R u32 (R u30 (R u28 Z1607 28) 30) 32)
  have u24 := (R u32 (R u30 (R u28 Z1617 28) 30) 32)
  have u16 := (R u32 (R u30 (R u28 Z1618 28) 30) 32)
  have u36 := (R u100 Z1818 100)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u29 := (R u62 (R u32 (R u30 Z1504 30) 32) 62)
  have u26 := (R u62 (R u32 (R u30 Z1513 30) 32) 62)
  have u22 := (R u62 (R u32 (R u30 Z1515 30) 32) 62)
  have u14 := (R u62 (R u32 (R u30 Z1516 30) 32) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s20146 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5338 u26 26) u29 29),(R u1 Z4 1),(R u1 Z4 1)⟩,Z954,(R u121 Z2121 121),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨Z292,Z5781,Z292,Z292⟩,Z1224,Z2339,Z3776⟩,⟨⟨Z485,(R (R Z6342 u16 16) u116 116),Z485,Z485⟩,(R u65 Z1703 65),Z2576,(R (R Z4922 u14 14) u22 22)⟩,⟨(R u7 Z723 7),Z1924,(R u127 (R u119 Z2866 119) 127),Z5098⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5383 u26 26),(R u1 Z36 1),(R u1 Z36 1)⟩,Z999,Z2188,Z3323⟩,⟨⟨(R u71 Z331 71),Z5860,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 Z1279 121),Z2396,Z3829⟩,⟨⟨Z545,Z6610,Z545,Z545⟩,(R u100 Z1751 100),(R u119 Z2652 119),(R (R Z4948 u14 14) u26 26)⟩,⟨(R u76 Z797 76),Z1975,(R u57 Z2945 57),Z5158⟩⟩,⟨⟨⟨Z87,(R Z5408 u26 26),Z87,Z87⟩,(R Z1070 u69 69),Z2240,Z3430⟩,⟨⟨Z386,Z6030,Z386,Z386⟩,Z1393,Z2459,Z3881⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R (R Z7603 u31 31) u116 116),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,(R u100 Z1797 100),Z2719,(R (R Z4976 u14 14) u29 29)⟩,⟨Z864,(R u119 (R u71 Z2023 71) 119),(R u126 (R u121 Z2998 121) 126),(R (R Z5199 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5540 u29 29),(R u76 Z184 76),(R u76 Z184 76)⟩,Z1129,(R u100 Z2279 100),Z3710⟩,⟨⟨Z440,Z6150,Z440,Z440⟩,(R u127 Z1594 127),Z2507,Z4554⟩,⟨(R Z650 u69 69),(R (R u100 Z1868 100) u116 116),(R u126 Z2815 126),(R Z5079 u26 26)⟩,⟨Z908,Z2070,(R u121 Z3059 121),(R (R Z5233 u22 22) u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5367 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,Z966,(R u121 Z2128 121),(R u127 Z3247 127)⟩,⟨⟨(R Z296 u69 69),Z5796,(R Z296 u69 69),(R Z296 u69 69)⟩,(R Z1232 u96 96),(R Z2346 u125 125),Z3784⟩,⟨⟨(R Z514 u12 12),Z6378,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1720,(R (R Z2586 u54 54) u58 58),(R (R Z4933 u14 14) u22 22)⟩,⟨(R u71 Z740 71),Z1951,Z2878,(R Z5108 u29 29)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5387 u26 26),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1019 u116 116),Z2212,Z3352⟩,⟨⟨(R u7 Z338 7),Z5962,(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1337 u92 92) u94 94),(R u127 Z2430 127),Z3835⟩,⟨⟨(R u76 Z577 76),(R Z6646 u116 116),(R u76 Z577 76),(R u76 Z577 76)⟩,Z1755,Z2659,(R Z4955 u14 14)⟩,⟨(R u1 Z817 1),(R u7 Z1986 7),(R u121 Z2952 121),Z5176⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5413 u26 26),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1075 u69 69),Z2248,Z3493⟩,⟨⟨(R u1 Z395 1),Z6046,(R u1 Z395 1),(R u1 Z395 1)⟩,Z1484,(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z4114 u14 14)⟩,⟨Z628,(R u100 Z1845 100),(R (R Z2744 u54 54) u61 61),(R Z5045 u14 14)⟩,⟨Z892,(R Z2051 u36 36),(R u57 Z3022 57),(R (R Z5204 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5570 u29 29),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u119 (R u71 Z1165 71) 119),(R u100 (R u76 Z2286 76) 100),Z3719⟩,⟨⟨(R u76 Z470 76),Z6214,(R u76 Z470 76),(R u76 Z470 76)⟩,(R Z1600 u96 96),(R u121 Z2535 121),Z4594⟩,⟨Z683,Z1879,(R u127 (R u119 Z2853 119) 127),(R Z5083 u26 26)⟩,⟨Z912,(R u100 Z2074 100),(R (R Z3092 u58 58) u64 64),(R Z5318 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5371 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,Z970,(R (R Z2159 u46 46) u58 58),(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u7 Z317 7),Z5814,(R u7 Z317 7),(R u7 Z317 7)⟩,(R (R Z1256 u26 26) u29 29),(R u126 Z2382 126),Z3803⟩,⟨⟨(R u76 Z522 76),Z6478,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u100 Z1739 100),Z2605,(R (R (R Z4938 u14 14) u26 26) u29 29)⟩,⟨(R u71 Z748 71),Z1963,(R u119 Z2907 119),(R Z5113 u29 29)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5397 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1023,Z2224,Z3373⟩,⟨⟨(R u71 Z363 71),Z5982,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u28 Z1349 28),(R u127 Z2435 127),Z3859⟩,⟨⟨(R u76 Z585 76),(R Z6682 u116 116),(R u76 Z585 76),(R u76 Z585 76)⟩,Z1763,Z2670,(R Z4962 u14 14)⟩,⟨(R u65 Z845 65),(R u71 Z2010 71),(R u121 Z2957 121),Z5184⟩⟩,⟨⟨⟨Z141,Z5476,Z141,Z141⟩,Z1112,(R u100 Z2270 100),Z3642⟩,⟨⟨(R u65 Z421 65),Z6078,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1495 u94 94) u125 125),Z2498,(R Z4194 u22 22)⟩,⟨Z635,(R u100 Z1853 100),(R Z2770 u125 125),(R (R Z5057 u22 22) u26 26)⟩,⟨Z899,Z2058,(R u127 (R u121 Z3045 121) 127),(R Z5216 u22 22)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),(R Z5584 u29 29),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,(R u71 Z1172 71),(R (R Z2316 u46 46) u61 61),Z3738⟩,⟨⟨(R u76 Z477 76),Z6278,(R u76 Z477 76),(R u76 Z477 76)⟩,(R u1 Z1672 1),(R u121 Z2544 121),(R (R Z4904 u14 14) u22 22)⟩,⟨(R Z699 u94 94),Z1903,(R u119 Z2857 119),(R Z5088 u29 29)⟩,⟨Z916,Z2083,(R (R Z3121 u92 92) u116 116),(R Z5322 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5377 u26 26),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u28 Z984 28),Z2183,(R u126 Z3301 126)⟩,⟨⟨(R u71 Z322 71),Z5845,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u121 Z1271 121),(R u126 Z2390 126),Z3823⟩,⟨⟨(R u76 Z529 76),(R Z6514 u24 24),(R u76 Z529 76),(R u76 Z529 76)⟩,Z1744,Z2611,(R (R Z4944 u14 14) u26 26)⟩,⟨(R u76 Z785 76),Z1971,(R u119 Z2914 119),Z5151⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5403 u26 26),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1056,Z2236,Z3413⟩,⟨⟨(R u71 Z367 71),Z6010,(R u71 Z367 71),(R u71 Z367 71)⟩,(R Z1389 u92 92),(R u127 Z2444 127),Z3863⟩,⟨⟨(R u76 Z594 76),(R (R Z6837 u24 24) u116 116),(R u76 Z594 76),(R u76 Z594 76)⟩,(R u100 Z1792 100),Z2677,(R (R Z4969 u14 14) u29 29)⟩,⟨(R u65 Z853 65),(R u71 Z2018 71),(R (R u121 Z2964 121) u125 125),(R (R Z5193 u22 22) u26 26)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z5497,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,(R Z1124 u94 94),(R u76 Z2275 76),Z3691⟩,⟨⟨(R u65 Z428 65),(R Z6094 u116 116),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1499 u125 125),Z2503,(R Z4271 u26 26)⟩,⟨Z644,(R u100 Z1862 100),(R u126 Z2807 126),(R Z5073 u26 26)⟩,⟨Z904,Z2064,(R u127 (R u121 Z3055 121) 127),(R (R Z5229 u22 22) u29 29)⟩⟩,⟨⟨⟨Z288,Z5768,Z288,Z288⟩,Z1212,Z2326,Z3761⟩,⟨⟨(R u76 Z481 76),(R Z6322 u16 16),(R u76 Z481 76),(R u76 Z481 76)⟩,(R u65 Z1695 65),(R u121 Z2551 121),(R Z4916 u14 14)⟩,⟨(R Z704 u94 94),(R Z1920 u69 69),(R u127 (R u119 Z2862 119) 127),Z5094⟩,⟨Z947,(R u121 Z2112 121),(R u126 Z3202 126),(R (R Z5330 u26 26) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5363 u26 26),(R u1 Z7 1),(R u1 Z7 1)⟩,Z958,(R u121 Z2123 121),(R u127 (R u119 Z3242 119) 127)⟩,⟨⟨Z293,Z5786,Z293,Z293⟩,Z1227,(R Z2342 u125 125),Z3778⟩,⟨⟨Z486,(R Z6366 u31 31),Z486,Z486⟩,(R u65 Z1704 65),(R (R Z2581 u54 54) u58 58),(R (R (R Z4923 u14 14) u22 22) u29 29)⟩,⟨(R u71 Z733 71),Z1925,(R u127 (R u119 Z2868 119) 127),Z5099⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5384 u26 26),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1008,Z2189,Z3335⟩,⟨⟨(R u71 Z332 71),Z5866,(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 Z1280 121),Z2401,Z3830⟩,⟨⟨(R u76 Z573 76),Z6618,(R u76 Z573 76),(R u76 Z573 76)⟩,(R u100 Z1752 100),Z2655,(R (R Z4949 u14 14) u26 26)⟩,⟨Z799,Z1976,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5163⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5409 u26 26),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1072 u69 69),Z2242,Z3443⟩,⟨⟨Z387,Z6034,Z387,Z387⟩,(R u32 (R u28 Z1399 28) 32),(R (R Z2475 u46 46) u64 64),(R (R Z4058 u14 14) u26 26)⟩,⟨⟨Z599,(R (R Z7728 u24 24) u116 116),Z599,Z599⟩,(R u100 Z1799 100),(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R Z4977 u14 14) u29 29)⟩,⟨(R (R Z885 u22 22) u26 26),Z2030,Z3018,(R (R Z5200 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z5549 u29 29),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u71 Z1158 71),(R u76 Z2281 76),Z3712⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),Z6154,(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,(R u127 Z1595 127),(R u57 Z2509 57),Z4562⟩,⟨(R Z651 u69 69),(R (R u100 Z1869 100) u116 116),(R u126 Z2816 126),(R Z5080 u26 26)⟩,⟨Z909,Z2071,(R u121 Z3060 121),(R Z5304 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5368 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,Z967,Z2131,(R u127 (R u119 Z3254 119) 127)⟩,⟨⟨(R Z298 u69 69),Z5804,(R Z298 u69 69),(R Z298 u69 69)⟩,(R Z1233 u96 96),(R Z2347 u125 125),Z3787⟩,⟨⟨(R Z515 u12 12),Z6382,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1729,Z2592,(R (R Z4934 u14 14) u22 22)⟩,⟨(R u71 Z742 71),Z1954,(R (R (R Z2899 u54 54) u55 55) u64 64),(R Z5109 u29 29)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5388 u26 26),(R u1 Z43 1),(R u1 Z43 1)⟩,(R (R Z1020 u92 92) u116 116),Z2213,Z3353⟩,⟨⟨(R u7 Z341 7),(R Z5970 u16 16),(R u7 Z341 7),(R u7 Z341 7)⟩,(R Z1339 u94 94),Z2432,Z3837⟩,⟨⟨(R u76 Z579 76),(R Z6666 u116 116),(R u76 Z579 76),(R u76 Z579 76)⟩,Z1756,(R Z2663 u116 116),(R Z4956 u14 14)⟩,⟨(R u1 Z819 1),(R u7 Z1990 7),(R u121 Z2953 121),Z5178⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5415 u26 26),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1103,Z2254,Z3559⟩,⟨⟨(R u1 Z398 1),(R Z6058 u24 24),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1485,Z2487,Z4130⟩,⟨Z629,(R u100 Z1848 100),(R u119 Z2757 119),(R Z5048 u14 14)⟩,⟨Z894,(R Z2052 u36 36),(R u57 Z3032 57),(R (R Z5205 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5575 u29 29),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u71 Z1167 71),(R u76 Z2287 76),Z3729⟩,⟨⟨Z472,(R Z6226 u116 116),Z472,Z472⟩,Z1659,(R u121 Z2538 121),Z4598⟩,⟨Z685,Z1894,(R u119 Z2854 119),(R Z5084 u26 26)⟩,⟨Z913,(R u100 Z2075 100),(R Z3118 u116 116),(R Z5319 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5373 u26 26),(R u65 Z25 65),(R u65 Z25 65)⟩,Z974,(R (R Z2162 u46 46) u58 58),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u71 Z319 71),Z5838,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u121 Z1265 121),(R u126 Z2384 126),Z3805⟩,⟨⟨(R u76 Z523 76),(R Z6502 u24 24),(R u76 Z523 76),(R u76 Z523 76)⟩,(R u100 Z1740 100),(R Z2607 u116 116),(R (R Z4941 u14 14) u26 26)⟩,⟨(R u71 Z749 71),Z1965,(R u119 Z2908 119),Z5146⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5399 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1051,Z2230,Z3375⟩,⟨⟨(R u71 Z364 71),(R Z5986 u24 24),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1381,(R u127 Z2437 127),Z3860⟩,⟨⟨(R u76 Z587 76),(R Z6694 u116 116),(R u76 Z587 76),(R u76 Z587 76)⟩,Z1765,Z2671,(R Z4963 u14 14)⟩,⟨(R u65 Z847 65),(R u71 Z2012 71),(R u121 Z2961 121),Z5185⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5479,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1114,Z2271,Z3645⟩,⟨⟨(R u65 Z422 65),Z6082,(R u65 Z422 65),(R u65 Z422 65)⟩,(R (R Z1496 u94 94) u125 125),Z2500,(R Z4254 u26 26)⟩,⟨Z637,(R u100 Z1855 100),(R u126 Z2800 126),(R (R Z5059 u22 22) u29 29)⟩,⟨Z901,Z2059,(R u121 Z3046 121),(R (R Z5224 u22 22) u29 29)⟩⟩,⟨⟨⟨(R Z270 u22 22),Z5755,(R Z270 u22 22),(R Z270 u22 22)⟩,(R u119 (R u71 Z1174 71) 119),(R (R Z2318 u46 46) u61 61),Z3739⟩,⟨⟨(R u76 Z478 76),(R Z6286 u116 116),(R u76 Z478 76),(R u76 Z478 76)⟩,(R u65 Z1689 65),(R u121 Z2547 121),(R (R Z4905 u14 14) u26 26)⟩,⟨(R Z701 u94 94),Z1905,(R u119 Z2858 119),Z5091⟩,⟨Z917,(R u57 Z2086 57),(R (R Z3123 u92 92) u116 116),(R Z5323 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5378 u26 26),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u28 Z985 28),Z2185,(R u126 Z3302 126)⟩,⟨⟨(R u71 Z328 71),Z5854,(R u71 Z328 71),(R u71 Z328 71)⟩,(R u121 Z1274 121),(R u126 Z2391 126),Z3826⟩,⟨⟨Z532,(R Z6518 u24 24),Z532,Z532⟩,Z1746,(R Z2612 u116 116),(R (R Z4945 u14 14) u26 26)⟩,⟨Z788,Z1972,(R Z2930 u116 116),Z5152⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5404 u26 26),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1058,Z2237,Z3417⟩,⟨⟨(R u71 Z368 71),Z6014,(R u71 Z368 71),(R u71 Z368 71)⟩,(R Z1390 u92 92),(R u127 Z2446 127),Z3866⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R (R Z7263 u31 31) u116 116),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R u100 Z1793 100),Z2679,(R (R Z4970 u14 14) u29 29)⟩,⟨(R u65 Z854 65),(R u119 (R u71 Z2019 71) 119),(R u126 (R u121 Z2992 121) 126),(R (R (R Z5194 u22 22) u26 26) u29 29)⟩⟩,⟨⟨⟨Z179,Z5501,Z179,Z179⟩,(R Z1126 u94 94),(R u100 Z2276 100),Z3696⟩,⟨⟨(R u65 Z430 65),(R Z6110 u16 16),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1590,Z2504,(R Z4298 u26 26)⟩,⟨(R Z646 u69 69),(R (R u100 Z1865 100) u116 116),(R u126 Z2809 126),(R (R Z5074 u26 26) u29 29)⟩,⟨Z905,(R u100 Z2067 100),(R u127 (R u121 Z3056 121) 127),(R (R Z5230 u22 22) u29 29)⟩⟩,⟨⟨⟨Z289,Z5774,Z289,Z289⟩,Z1215,Z2330,Z3762⟩,⟨⟨(R u76 Z482 76),(R Z6330 u16 16),(R u76 Z482 76),(R u76 Z482 76)⟩,(R u65 Z1698 65),Z2556,(R Z4918 u14 14)⟩,⟨Z705,(R Z1921 u69 69),(R u119 Z2863 119),Z5095⟩,⟨Z948,(R u121 Z2115 121),(R u126 Z3204 126),(R (R Z5334 u26 26) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5364 u26 26),(R u1 Z14 1),(R u1 Z14 1)⟩,Z961,(R u121 Z2125 121),(R u127 (R u119 Z3245 119) 127)⟩,⟨⟨(R Z294 u69 69),Z5790,(R Z294 u69 69),(R Z294 u69 69)⟩,(R Z1229 u96 96),(R Z2344 u125 125),Z3780⟩,⟨⟨Z491,Z6370,Z491,Z491⟩,Z1706,(R (R Z2582 u54 54) u58 58),(R (R Z4926 u14 14) u22 22)⟩,⟨(R u71 Z736 71),Z1937,(R u127 (R u119 Z2869 119) 127),(R Z5104 u29 29)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5385 u26 26),(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1017 u92 92),Z2207,Z3337⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5954,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,Z1322,Z2402,Z3831⟩,⟨⟨(R u76 Z574 76),(R Z6622 u116 116),(R u76 Z574 76),(R u76 Z574 76)⟩,(R u100 Z1753 100),(R u119 Z2657 119),(R (R Z4950 u14 14) u26 26)⟩,⟨(R u76 Z802 76),Z1977,(R u121 Z2949 121),Z5172⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5410 u26 26),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1073 u69 69),Z2243,Z3488⟩,⟨⟨(R u1 Z389 1),Z6038,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u32 (R u28 Z1401 28) 32),(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z4062 u14 14)⟩,⟨(R Z621 u14 14),Z1805,(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z5042 u14 14)⟩,⟨(R Z887 u22 22),Z2038,(R u57 Z3020 57),(R (R Z5202 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5557 u29 29),(R u100 Z186 100),(R u100 Z186 100)⟩,(R u71 Z1161 71),(R u100 Z2282 100),Z3713⟩,⟨⟨(R u76 Z467 76),(R Z6174 u16 16),(R u76 Z467 76),(R u76 Z467 76)⟩,(R u127 Z1597 127),(R u57 Z2512 57),Z4566⟩,⟨Z679,(R (R u100 Z1870 100) u116 116),(R u126 Z2818 126),(R Z5081 u26 26)⟩,⟨Z910,Z2072,Z3071,(R Z5316 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5369 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,Z968,Z2151,(R u127 (R u119 Z3255 119) 127)⟩,⟨⟨(R u7 Z304 7),Z5805,(R u7 Z304 7),(R u7 Z304 7)⟩,(R Z1234 u96 96),(R u126 Z2377 126),Z3789⟩,⟨⟨(R Z517 u12 12),Z6390,(R Z517 u12 12),(R Z517 u12 12)⟩,Z1732,Z2593,(R (R Z4935 u14 14) u22 22)⟩,⟨(R u71 Z745 71),Z1957,(R (R (R (R Z2900 u24 24) u54 54) u55 55) u64 64),(R Z5110 u29 29)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5391 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,(R (R Z1021 u92 92) u116 116),Z2219,Z3355⟩,⟨⟨(R u71 Z361 71),Z5974,(R u71 Z361 71),(R u71 Z361 71)⟩,(R (R Z1340 u92 92) u94 94),(R u127 Z2433 127),Z3854⟩,⟨⟨(R u76 Z581 76),Z6674,(R u76 Z581 76),(R u76 Z581 76)⟩,Z1757,Z2667,(R Z4959 u14 14)⟩,⟨(R u65 Z840 65),(R u7 Z1995 7),(R u121 Z2955 121),Z5180⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5429 u29 29),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1105,(R (R Z2264 u12 12) u36 36),Z3613⟩,⟨⟨(R u65 Z415 65),(R Z6066 u31 31),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1487,Z2489,Z4150⟩,⟨Z631,(R u100 Z1849 100),(R u119 Z2758 119),(R Z5049 u14 14)⟩,⟨Z895,(R Z2053 u36 36),(R u57 Z3033 57),(R (R Z5206 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5579 u29 29),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u71 Z1169 71),(R u100 (R u76 Z2288 76) 100),Z3733⟩,⟨⟨Z473,(R Z6234 u16 16),Z473,Z473⟩,(R u1 Z1663 1),(R u121 Z2541 121),Z4614⟩,⟨Z689,Z1899,(R u119 Z2855 119),(R Z5085 u26 26)⟩,⟨Z914,Z2076,(R (R Z3119 u92 92) u116 116),(R Z5320 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5375 u26 26),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u28 Z978 28),Z2171,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u71 Z320 71),Z5840,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u121 Z1268 121),(R u126 Z2386 126),Z3806⟩,⟨⟨(R u76 Z525 76),(R Z6506 u24 24),(R u76 Z525 76),(R u76 Z525 76)⟩,(R u100 Z1741 100),(R Z2608 u116 116),(R (R Z4942 u14 14) u26 26)⟩,⟨(R u71 Z751 71),Z1966,(R u119 Z2912 119),Z5148⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5400 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1053,Z2233,Z3382⟩,⟨⟨(R u71 Z365 71),Z5998,(R u71 Z365 71),(R u71 Z365 71)⟩,Z1384,(R u127 Z2439 127),Z3861⟩,⟨⟨(R u76 Z590 76),(R Z6702 u116 116),(R u76 Z590 76),(R u76 Z590 76)⟩,(R Z1787 u36 36),Z2673,(R Z4964 u14 14)⟩,⟨(R u65 Z849 65),(R u119 (R u71 Z2013 71) 119),(R u121 Z2962 121),Z5188⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5495,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,Z1121,(R u76 Z2272 76),Z3665⟩,⟨⟨(R u65 Z424 65),Z6086,(R u65 Z424 65),(R u65 Z424 65)⟩,(R (R Z1497 u94 94) u125 125),Z2501,(R (R Z4258 u26 26) u29 29)⟩,⟨Z638,(R u100 Z1857 100),(R u126 Z2803 126),(R Z5070 u22 22)⟩,⟨Z902,(R u100 Z2061 100),(R u121 Z3047 121),(R (R Z5225 u22 22) u29 29)⟩⟩,⟨⟨⟨Z284,Z5759,Z284,Z284⟩,(R u119 (R u71 Z1175 71) 119),(R (R Z2320 u46 46) u61 61),Z3759⟩,⟨⟨(R u76 Z479 76),(R Z6294 u16 16),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u65 Z1692 65),(R u121 Z2548 121),(R Z4906 u14 14)⟩,⟨(R Z702 u94 94),Z1914,(R u127 (R u119 Z2859 119) 127),Z5092⟩,⟨Z926,(R u57 Z2089 57),(R u126 Z3200 126),(R Z5324 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5379 u26 26),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u28 Z990 28),Z2186,(R u126 Z3304 126)⟩,⟨⟨(R u71 Z329 71),Z5855,(R u71 Z329 71),(R u71 Z329 71)⟩,(R u121 Z1276 121),(R u126 Z2393 126),Z3827⟩,⟨⟨Z535,(R (R Z6526 u24 24) u116 116),Z535,Z535⟩,(R u100 Z1749 100),Z2613,(R (R Z4946 u14 14) u26 26)⟩,⟨(R u76 Z791 76),Z1973,(R u57 Z2939 57),Z5154⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5405 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1064,Z2238,Z3422⟩,⟨⟨(R u71 Z369 71),Z6018,(R u71 Z369 71),(R u71 Z369 71)⟩,(R Z1391 u92 92),Z2449,Z3868⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z7562 u116 116),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,(R u100 Z1794 100),Z2681,(R (R Z4973 u14 14) u29 29)⟩,⟨(R u65 Z856 65),(R u71 Z2021 71),(R u126 (R u121 Z2996 121) 126),(R (R Z5197 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z5504,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R Z1127 u94 94),(R u100 (R u76 Z2277 76) 100),Z3707⟩,⟨⟨(R u65 Z431 65),Z6114,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1591,Z2505,(R Z4306 u26 26)⟩,⟨(R Z647 u69 69),(R u100 Z1866 100),(R u126 Z2812 126),(R Z5077 u26 26)⟩,⟨Z906,(R u100 Z2068 100),(R u127 (R u121 Z3057 121) 127),(R (R Z5231 u22 22) u29 29)⟩⟩,⟨⟨⟨Z290,Z5776,Z290,Z290⟩,Z1220,Z2334,Z3763⟩,⟨⟨Z483,(R Z6334 u16 16),Z483,Z483⟩,(R u65 Z1700 65),Z2560,(R Z4919 u14 14)⟩,⟨(R u7 Z716 7),(R Z1922 u69 69),(R u119 Z2864 119),Z5096⟩,⟨Z950,(R u121 Z2117 121),(R u126 Z3205 126),(R (R Z5335 u26 26) u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5366 u26 26),(R u1 Z15 1),(R u1 Z15 1)⟩,Z964,(R u121 Z2126 121),(R u127 (R u119 Z3246 119) 127)⟩,⟨⟨(R Z295 u69 69),Z5794,(R Z295 u69 69),(R Z295 u69 69)⟩,(R Z1230 u96 96),(R Z2345 u125 125),Z3782⟩,⟨⟨Z493,Z6374,Z493,Z493⟩,Z1712,(R (R Z2585 u54 54) u58 58),(R (R Z4931 u14 14) u22 22)⟩,⟨(R u71 Z739 71),(R (R Z1945 u46 46) u54 54),(R u119 Z2874 119),(R Z5105 u29 29)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5386 u26 26),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R Z1018 u92 92) u116 116),Z2210,Z3351⟩,⟨⟨(R u7 Z335 7),Z5958,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1336 u92 92) u94 94),Z2428,Z3833⟩,⟨⟨(R u76 Z576 76),Z6634,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u100 Z1754 100),(R u119 Z2658 119),(R (R Z4952 u14 14) u29 29)⟩,⟨(R Z808 u96 96),(R u7 Z1984 7),(R u121 Z2951 121),Z5173⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5412 u26 26),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1074 u69 69),Z2245,Z3489⟩,⟨⟨(R u1 Z392 1),(R Z6042 u16 16),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u32 (R u28 Z1412 28) 32),(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z4086 u14 14)⟩,⟨Z626,Z1817,(R (R (R Z2743 u54 54) u55 55) u61 61),(R Z5044 u14 14)⟩,⟨Z891,Z2044,(R u57 Z3021 57),(R (R Z5203 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),(R Z5564 u29 29),(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,(R u71 Z1163 71),(R u100 (R u76 Z2283 76) 100),Z3716⟩,⟨⟨(R u76 Z469 76),Z6178,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u127 Z1598 127),(R u57 Z2518 57),Z4582⟩,⟨Z680,Z1871,(R u119 Z2852 119),(R Z5082 u26 26)⟩,⟨Z911,(R u100 Z2073 100),(R u28 Z3091 28),(R Z5317 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5370 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,Z969,(R (R Z2157 u46 46) u58 58),(R u127 (R u119 Z3257 119) 127)⟩,⟨⟨(R u7 Z315 7),Z5809,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1235,(R u126 Z2380 126),Z3801⟩,⟨⟨(R u76 Z520 76),Z6474,(R u76 Z520 76),(R u76 Z520 76)⟩,(R Z1735 u36 36),Z2596,(R (R Z4937 u14 14) u26 26)⟩,⟨(R u71 Z746 71),Z1959,(R (R (R Z2904 u24 24) u54 54) u64 64),(R Z5112 u29 29)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5395 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,(R (R Z1022 u92 92) u116 116),Z2220,Z3359⟩,⟨⟨(R u71 Z362 71),Z5978,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1341,Z2434,Z3858⟩,⟨⟨(R u76 Z583 76),Z6678,(R u76 Z583 76),(R u76 Z583 76)⟩,Z1758,Z2668,(R Z4960 u14 14)⟩,⟨(R u65 Z843 65),(R u71 Z2007 71),(R u121 Z2956 121),Z5181⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5464,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1108,Z2269,Z3635⟩,⟨⟨(R u65 Z418 65),Z6070,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1490,Z2495,Z4162⟩,⟨Z632,(R u100 Z1851 100),(R u119 Z2761 119),(R Z5054 u14 14)⟩,⟨Z897,(R u100 Z2057 100),(R u57 Z3034 57),(R (R Z5208 u22 22) u29 29)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5582 u29 29),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u119 (R u71 Z1171 71) 119),Z2310,Z3735⟩,⟨⟨Z476,Z6238,Z476,Z476⟩,(R u1 Z1666 1),(R u121 Z2542 121),Z4722⟩,⟨Z696,Z1902,(R u127 (R u119 Z2856 119) 127),(R Z5086 u26 26)⟩,⟨Z915,Z2080,(R Z3120 u92 92),(R Z5321 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5376 u26 26),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u28 Z979 28),Z2180,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u71 Z321 71),Z5841,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u121 Z1270 121),(R u126 Z2388 126),Z3808⟩,⟨⟨(R u76 Z526 76),(R Z6510 u24 24),(R u76 Z526 76),(R u76 Z526 76)⟩,Z1743,(R Z2610 u116 116),(R (R Z4943 u14 14) u26 26)⟩,⟨Z754,Z1968,(R u119 Z2913 119),Z5150⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5401 u26 26),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1054,Z2235,Z3385⟩,⟨⟨(R u71 Z366 71),Z6002,(R u71 Z366 71),(R u71 Z366 71)⟩,(R Z1388 u92 92),(R u127 Z2443 127),Z3862⟩,⟨⟨(R (R u76 Z593 76) u92 92),(R Z6807 u24 24),(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R Z1788 u36 36),Z2675,(R (R Z4968 u14 14) u29 29)⟩,⟨(R u65 Z851 65),(R u71 Z2016 71),(R u121 Z2963 121),Z5190⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z5496,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,(R Z1123 u94 94),(R u100 Z2273 100),Z3677⟩,⟨⟨(R u65 Z427 65),Z6090,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R Z1498 u94 94) u125 125),Z2502,(R Z4269 u26 26)⟩,⟨Z641,(R u100 Z1859 100),(R u126 Z2806 126),(R Z5071 u22 22)⟩,⟨Z903,(R u100 Z2062 100),(R u121 Z3048 121),(R (R Z5228 u22 22) u29 29)⟩⟩,⟨⟨⟨Z287,Z5766,Z287,Z287⟩,Z1209,Z2325,Z3760⟩,⟨⟨(R u76 Z480 76),(R Z6318 u16 16),(R u76 Z480 76),(R u76 Z480 76)⟩,(R u65 Z1694 65),(R u121 Z2550 121),(R Z4915 u14 14)⟩,⟨(R Z703 u94 94),(R Z1919 u69 69),(R u127 (R u119 Z2860 119) 127),Z5093⟩,⟨Z945,(R u57 Z2095 57),(R u126 Z3201 126),(R Z5325 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5380 u26 26),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z997,Z2187,Z3319⟩,⟨⟨(R u71 Z330 71),Z5858,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u121 Z1277 121),(R u126 Z2394 126),Z3828⟩,⟨⟨Z538,(R (R Z6594 u31 31) u116 116),Z538,Z538⟩,(R u100 Z1750 100),(R Z2635 u55 55),(R (R Z4947 u14 14) u26 26)⟩,⟨(R u76 Z795 76),Z1974,(R u57 Z2940 57),Z5155⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5406 u26 26),(R u65 Z71 65),(R u65 Z71 65)⟩,Z1067,Z2239,Z3424⟩,⟨⟨(R u71 Z370 71),(R Z6022 u116 116),(R u71 Z370 71),(R u71 Z370 71)⟩,(R Z1392 u92 92),Z2454,Z3875⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R Z7586 u24 24) u116 116),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,(R u100 Z1796 100),Z2684,(R (R Z4974 u14 14) u29 29)⟩,⟨Z859,(R u119 (R u71 Z2022 71) 119),(R u126 (R u121 Z2997 121) 126),(R (R Z5198 u22 22) u26 26)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5506,(R u100 Z183 100),(R u100 Z183 100)⟩,(R Z1128 u94 94),(R u76 Z2278 76),Z3708⟩,⟨⟨Z436,Z6122,Z436,Z436⟩,(R u127 Z1592 127),Z2506,(R Z4414 u29 29)⟩,⟨(R Z649 u69 69),(R (R u100 Z1867 100) u116 116),(R u126 Z2813 126),(R Z5078 u26 26)⟩,⟨Z907,(R u100 Z2069 100),(R u121 Z3058 121),(R (R Z5232 u22 22) u29 29)⟩⟩,⟨⟨⟨Z291,Z5777,Z291,Z291⟩,Z1221,Z2336,Z3775⟩,⟨⟨Z484,(R Z6338 u16 16),Z484,Z484⟩,(R u65 Z1701 65),Z2570,(R (R (R Z4921 u14 14) u22 22) u26 26)⟩,⟨(R u7 Z720 7),(R Z1923 u69 69),(R u127 (R u119 Z2865 119) 127),Z5097⟩,⟨Z952,(R u121 Z2119 121),(R u126 Z3207 126),(R (R Z5336 u26 26) u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20146 ok20146)
