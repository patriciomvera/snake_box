import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s31717 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15435874344) (lf 57349) (lf 57349)) (node (lf 57728186064937) (lf 9150638997438796218412) (lf 57728186064937) (lf 57728186064937)) (node (lf 5839151123) (lf 6789149491433807593480) (lf 5839151123) (lf 5839151123)) (lf 1728691)) (node (node (lf 42334217805837) (lf 128657088397396) (lf 42334217805837) (lf 42334217805837)) (node (lf 1387139475112869908) (lf 126450683084854) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 136903762026697) (lf 828739304229896204) (lf 136903762026697) (lf 136903762026697)) (lf 3293463)) (node (node (lf 12013756563) (lf 954848889352650780) (lf 12013756563) (lf 12013756563)) (node (lf 1630279) (lf 8855464086054305038408) (lf 1630279) (lf 1630279)) (node (lf 8634112179769926238370) (lf 7453277329477995986980) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3391821)) (node (node (lf 1297089471455674384) (lf 1117009263874179112) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 182524299550732) (lf 1035953265466703968) (lf 182524299550732) (lf 182524299550732)) (lf 1071986469458690218) (lf 3506547))) (node (node (node (lf 1204359) (lf 109963242962996) (lf 1204359) (lf 1204359)) (node (lf 26941055131685) (lf 9150485879449511854132) (lf 26941055131685) (lf 26941055131685)) (node (lf 186922681647124) (lf 7674674271766769500168) (lf 186922681647124) (lf 186922681647124)) (lf 16712106200)) (node (node (lf 918828892453732493) (lf 15301640288) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 66524279136309) (lf 1080973869248479290) (lf 66524279136309) (lf 66524279136309)) (node (lf 122610245066955) (lf 828743702276407316) (lf 122610245066955) (lf 122610245066955)) (lf 3260711)) (node (node (lf 954862087519248530) (lf 94561624227880) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8486466154191170060422) (lf 8486529206778466173004) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 61029808136231) (lf 7453313359374526644262) (lf 61029808136231) (lf 61029808136231)) (lf 3539285)) (node (node (lf 8338730055520019054755) (lf 1080990361923141672) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132620) (lf 9150666053121420951658) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129856929895) (lf 12080701492))) (node (node (node (lf 11074084997) (lf 786486) (lf 11074084997) (lf 11074084997)) (node (lf 792728653582860428) (lf 119852807700534) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 103367511432038939215151174) (lf 6272559594774731063308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3252619)) (node (node (lf 3288473613) (lf 810733698323644444) (lf 3288473613) (lf 3288473613)) (node (lf 5033746499) (lf 136347495694394) (lf 5033746499) (lf 5033746499)) (node (lf 1826911) (lf 7453232287984164061210) (lf 1826911) (lf 1826911)) (lf 3326257)) (node (node (lf 10470252690) (lf 112155286749224) (lf 10470252690) (lf 10470252690)) (node (lf 14564270279) (lf 1117009263874277460) (lf 14564270279) (lf 14564270279)) (node (lf 57731273498665) (lf 792726999885283370) (lf 57731273498665) (lf 57731273498665)) (lf 3318163)) (node (node (lf 1026919682631049378) (lf 954857684640153644) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13893198023) (lf 1103500667370799146) (lf 13893198023) (lf 13893198023)) (lf 16040943823) (lf 1026937272333533268))) (node (node (node (lf 1122313) (lf 13422559304) (lf 1122313) (lf 1122313)) (node (lf 11216124826914660876304) (lf 981901273039798326) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332287348821) (lf 7969714092754625363980) (lf 53332287348821) (lf 53332287348821)) (lf 3326221)) (node (node (lf 14027071633) (lf 7822230220953321111580) (lf 14027071633) (lf 14027071633)) (node (lf 14295867593) (lf 8412679177889687191624) (lf 14295867593) (lf 14295867593)) (node (lf 6510288977) (lf 7674674284960909033504) (lf 6510288977) (lf 6510288977)) (lf 3522875)) (node (node (lf 88521223348365) (lf 109957605818408) (lf 88521223348365) (lf 88521223348365)) (node (lf 129206509478091) (lf 1117010363385905238) (lf 129206509478091) (lf 129206509478091)) (node (lf 66527500509225) (lf 8781541992974418231352) (lf 66527500509225) (lf 66527500509225)) (lf 3391851)) (node (node (lf 31338833174565) (lf 8855392013067104190508) (lf 31338833174565) (lf 31338833174565)) (node (lf 132505178595533) (lf 6493920521460625080328) (lf 132505178595533) (lf 132505178595533)) (lf 132507124990128) (lf 125354795368476)))) (node (node (node (node (lf 548869) (lf 98967589650476) (lf 548869) (lf 548869)) (node (lf 89464347826474012186542088) (lf 1026919677798301748) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14295916691) (lf 7969741112153366380552) (lf 14295916691) (lf 14295916691)) (lf 2007253)) (node (node (lf 81000834017453136196747268) (lf 14362083414) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 101716973740181) (lf 1035953265466703926) (lf 101716973740181) (lf 101716973740181)) (node (lf 1117012018962530504) (lf 6125012668180596998164) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3244315)) (node (node (lf 46732801187861) (lf 963856088607408156) (lf 46732801187861) (lf 46732801187861)) (node (lf 98531217821735768226848774) (lf 9150620998433449492552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1603338648727339044) (lf 7969930278730879074340) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3539277)) (node (node (lf 2617548835) (lf 119853210615848) (lf 2617548835) (lf 2617548835)) (node (lf 14832738507) (lf 1053968763756265568) (lf 14832738507) (lf 14832738507)) (lf 16175177963) (lf 3408249))) (node (node (node (lf 1597587) (lf 119858847760436) (lf 1597587) (lf 1597587)) (node (lf 1351106279510458404) (lf 8412670159695316156468) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14295916693) (lf 7969885227341442498568) (lf 14295916693) (lf 14295916693)) (lf 2007261)) (node (node (lf 647185) (lf 16643981408) (lf 647185) (lf 647185)) (node (lf 16711622837) (lf 963886874261880890) (lf 16711622837) (lf 16711622837)) (node (lf 999920078253867210) (lf 6272631657866327261206) (lf 999920078253867210) (lf 999920078253867210)) (lf 3457321)) (node (node (lf 1237015) (lf 981879282806915112) (lf 1237015) (lf 1237015)) (node (lf 48933703852103) (lf 9150639015030982262860) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407143526599) (lf 828753597881057318) (lf 131407143526599) (lf 131407143526599)) (lf 3227993)) (node (node (lf 55528357437477) (lf 1117024657037197352) (lf 55528357437477) (lf 55528357437477)) (node (lf 6376005711) (lf 1103463281961631756) (lf 6376005711) (lf 6376005711)) (lf 110620845065368920025317422) (lf 14228185172))) (node (node (node (lf 1155205) (lf 13422362682) (lf 1155205) (lf 1155205)) (node (lf 1062946280693858444) (lf 918844280247222326) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 122610110881991) (lf 7453151215494289850380) (lf 122610110881991) (lf 122610110881991)) (lf 3350935)) (node (node (lf 5435957257) (lf 1053928081825529884) (lf 5435957257) (lf 5435957257)) (node (lf 1859779) (lf 1117024657037197370) (lf 1859779) (lf 1859779)) (node (lf 12913153249393756454942) (lf 7453250302382673575962) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473717)) (node (node (lf 14631002258) (lf 125351036895272) (lf 14631002258) (lf 14631002258)) (node (lf 14564335817) (lf 9150611997831264501844) (lf 14564335817) (lf 14564335817)) (node (lf 66527500755017) (lf 7969903260431649685546) (lf 66527500755017) (lf 66527500755017)) (lf 3391845)) (node (node (lf 1026919682631049348) (lf 7896107278036934131756) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 16040714439) (lf 134701986414640) (lf 16040714439) (lf 16040714439)) (lf 62129856913489) (lf 126450683084811))) (node (node (node (lf 9740205152082650513412) (lf 131954818023496) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 16174686353) (lf 1117009263874179126) (lf 16174686353) (lf 16174686353)) (node (lf 66526963769431) (lf 738667311682322444) (lf 66526963769431) (lf 66526963769431)) (lf 3260687)) (node (node (lf 1543675923) (lf 85768349859868) (lf 1543675923) (lf 1543675923)) (node (lf 14295834757) (lf 9150548940839411433544) (lf 14295834757) (lf 14295834757)) (node (lf 6913040483) (lf 972865487422292000) (lf 6913040483) (lf 6913040483)) (lf 3211591)) (node (node (lf 990879889489084556) (lf 1080973869248479272) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 129207314800843) (lf 9150639020528540401750) (lf 129207314800843) (lf 129207314800843)) (node (lf 61030076604459) (lf 972878681561825336) (lf 61030076604459) (lf 61030076604459)) (lf 3539307)) (node (node (lf 26940786663433) (lf 9150548925446248644652) (lf 26940786663433) (lf 26940786663433)) (node (lf 132505178579089) (lf 6493974564656153624584) (lf 132505178579089) (lf 132505178579089)) (lf 974947) (lf 136349911810076)))) (node (node (node (node (lf 286739) (lf 116559775957036) (lf 286739) (lf 286739)) (node (lf 90068884478223274941366282) (lf 7527172400960118521908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14698569923) (lf 6789167505832317108232) (lf 14698569923) (lf 14698569923)) (lf 8121147447)) (node (node (lf 112710479126669) (lf 131955757547606) (lf 112710479126669) (lf 112710479126669)) (node (lf 1098979476296319124) (lf 1117021358502264886) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 52232909840411) (lf 7969714097152671875092) (lf 52232909840411) (lf 52232909840411)) (lf 3178785)) (node (node (lf 99516339626131) (lf 1035913683048071196) (lf 99516339626131) (lf 99516339626131)) (node (lf 118211393167559) (lf 8412670172889455689804) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676901) (lf 6789167522324991524902) (lf 15906676901) (lf 15906676901)) (lf 3260753)) (node (node (lf 11476967587) (lf 125351037239336) (lf 11476967587) (lf 11476967587)) (node (lf 130305886871693) (lf 1117021358502264928) (lf 130305886871693) (lf 130305886871693)) (lf 16175177957) (lf 3187075))) (node (node (node (lf 872488965) (lf 128654940913716) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 981883681256456244) (lf 97318390292645) (lf 97318390292645)) (node (lf 14832803989) (lf 936823496263729160) (lf 14832803989) (lf 14832803989)) (lf 1949918)) (node (node (lf 81605370723245044590002182) (lf 136354743648356) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 172627285327898) (lf 1117009263874179130) (lf 172627285327898) (lf 172627285327898)) (node (lf 999919527894007962) (lf 936831192845123606) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375405)) (node (node (lf 84023517546408279781031942) (lf 1080958476085461032) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 48933166964745) (lf 8855401042256591503444) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857387704518) (lf 891803992664358950) (lf 130857387704518) (lf 130857387704518)) (lf 3391835)) (node (node (lf 99517413499043) (lf 8043591158634331406380) (lf 99517413499043) (lf 99517413499043)) (node (lf 7449731147) (lf 1103472079396962336) (lf 7449731147) (lf 7449731147)) (lf 132507192090855) (lf 15301927012))) (node (node (node (lf 73735) (lf 15435874362) (lf 73735) (lf 73735)) (node (lf 3154468903) (lf 109957605818422) (lf 3154468903) (lf 3154468903)) (node (lf 122609976631447) (lf 666609717644263436) (lf 122609976631447) (lf 122609976631447)) (lf 3211529)) (node (node (lf 9731940489) (lf 774704901438930972) (lf 9731940489) (lf 9731940489)) (node (lf 14161633475) (lf 8412634141893413404744) (lf 14161633475) (lf 14161633475)) (node (lf 14967070935) (lf 972862188887408666) (lf 14967070935) (lf 14967070935)) (lf 3408183)) (node (node (lf 15944730714125) (lf 109955995090984) (lf 15944730714125) (lf 15944730714125)) (node (lf 972891882211819656) (lf 8412697199984778100822) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129454227529) (lf 828759095439196208) (lf 62129454227529) (lf 62129454227529)) (lf 3539301)) (node (node (lf 88859811084653856798556166) (lf 9150485875051465343020) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62127843418185) (lf 5460866824533992112136) (lf 62127843418185) (lf 62127843418185)) (lf 7584161841) (lf 1117019159478976523))) (node (node (node (lf 900799099506311300) (lf 126457528238156) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3959857203) (lf 1035945568885194806) (lf 3959857203) (lf 3959857203)) (node (lf 66526426865737) (lf 7453232280287582666764) (lf 66526426865737) (lf 66526426865737)) (lf 3195157)) (node (node (lf 1812127763) (lf 1116978477548355612) (lf 1812127763) (lf 1812127763)) (node (lf 15369609349) (lf 8634058121173113978952) (lf 15369609349) (lf 15369609349)) (node (lf 15772459235) (lf 7453232293481722200100) (lf 15772459235) (lf 15772459235)) (lf 3342663)) (node (node (lf 2214846487) (lf 1080976068271767592) (lf 2214846487) (lf 2214846487)) (node (lf 1053962173398221003) (lf 1080983764853325914) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1630361895557480490) (lf 936857581124190278) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3309935)) (node (node (lf 57727112241161) (lf 1026915279752134700) (lf 57727112241161) (lf 57727112241161)) (node (lf 8855378520966094717072) (lf 6493992579054663139336) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 811059) (lf 475176)))) (node (node (node (node (lf 1106053) (lf 131952938975276) (lf 1106053) (lf 1106053)) (node (lf 15704883371) (lf 900818887963639860) (lf 15704883371) (lf 15704883371)) (node (lf 48933972369429) (lf 7969786148149640167432) (lf 48933972369429) (lf 48933972369429)) (lf 2039929)) (node (node (lf 112711552966797) (lf 126458467762266) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512781245968695334) (lf 981894675969933370) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1558295504352788506) (lf 6789149498030877360148) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3326241)) (node (node (lf 117110136348821) (lf 9150611967044938924060) (lf 117110136348821) (lf 117110136348821)) (node (lf 127008023044291) (lf 1026932871938179148) (lf 127008023044291) (lf 127008023044291)) (node (lf 61029942616135) (lf 7674638259462424887334) (lf 61029942616135) (lf 61029942616135)) (lf 3391829)) (node (node (lf 12013854883) (lf 136347495694376) (lf 12013854883) (lf 12013854883)) (node (lf 121510062301325) (lf 9150639028225121796196) (lf 121510062301325) (lf 121510062301325)) (lf 15906676909) (lf 126452897726475))) (node (node (node (lf 2483134469) (lf 13422362678) (lf 2483134469) (lf 2483134469)) (node (lf 97318390243469) (lf 1080962874132398132) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775720983) (lf 5682263784414951669772) (lf 52232775720983) (lf 52232775720983)) (lf 3162371)) (node (node (lf 13825605766) (lf 131957099724906) (lf 13825605766) (lf 13825605766)) (node (lf 1450145) (lf 125351037239354) (lf 1450145) (lf 1450145)) (node (lf 14832804045) (lf 7969714100451206758426) (lf 14832804045) (lf 14832804045)) (lf 3178801)) (node (node (lf 1269787) (lf 981883680853491752) (lf 1269787) (lf 1269787)) (node (lf 57729796874249) (lf 1026937269984690260) (lf 57729796874249) (lf 57729796874249)) (node (lf 1071983720075411622) (lf 8781623047872106397734) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3162463)) (node (node (lf 125906229502117) (lf 94564442882092) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027448523) (lf 1103500666968145956) (lf 14027448523) (lf 14027448523)) (lf 132507192058063) (lf 1035913683047514123))) (node (node (node (lf 1122439) (lf 112163608428616) (lf 1122439) (lf 1122439)) (node (lf 62125695672361) (lf 112156629106742) (lf 62125695672361) (lf 62125695672361)) (node (lf 972895731106496662) (lf 7453178237092054122508) (lf 972895731106496662) (lf 972895731106496662)) (lf 3326217)) (node (node (lf 10805715081) (lf 8633850931400998748188) (lf 10805715081) (lf 10805715081)) (node (lf 15369576643) (lf 8855392028460266979400) (lf 15369576643) (lf 15369576643)) (node (lf 53332690018385) (lf 6494001599448057430048) (lf 53332690018385) (lf 53332690018385)) (lf 3391803)) (node (node (lf 88521223397525) (lf 918844280247222312) (lf 88521223397525) (lf 88521223397525)) (node (lf 99740291179273090748661770) (lf 1026938369496318038) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 57731139051561) (lf 972874283515314224) (lf 57731139051561) (lf 57731139051561)) (lf 3457383)) (node (node (lf 126455045701766) (lf 8043735273822407524396) (lf 126455045701766) (lf 126455045701766)) (node (lf 101553901283135817486237712) (lf 6493884492663606050824) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 132507192107217) (lf 10469425180))) (node (node (node (lf 221195) (lf 119860995244116) (lf 221195) (lf 221195)) (node (lf 98968060313746) (lf 1026940568519524406) (lf 98968060313746) (lf 98968060313746)) (node (lf 12691900407449987498056) (lf 765688909446594572) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3162391)) (node (node (lf 14161191059) (lf 900805693824106524) (lf 14161191059) (lf 14161191059)) (node (lf 1026932878649868420) (lf 1080973869248675912) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 15504007363) (lf 7453250307880231714852) (lf 15504007363) (lf 15504007363)) (lf 3195211)) (node (node (lf 6375596055) (lf 116554675683368) (lf 6375596055) (lf 6375596055)) (node (lf 44535388921869) (lf 8634112174264247173210) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962027) (lf 972891875701358672) (lf 131407411962027) (lf 131407411962027)) (lf 3359091)) (node (node (lf 31338833158153) (lf 1116987273641721900) (lf 31338833158153) (lf 31338833158153)) (node (lf 1728595) (lf 7969732104954111623176) (lf 1728595) (lf 1728595)) (lf 2007251) (lf 14362001448))))) (node (node (node (node (node (lf 90117) (lf 15704342568) (lf 90117) (lf 90117)) (node (lf 57727649128457) (lf 9150666019036560490540) (lf 57727649128457) (lf 57727649128457)) (node (lf 14430150867) (lf 7305658325498614562824) (lf 14430150867) (lf 14430150867)) (lf 134155586912434)) (node (node (lf 80999653353768227677749252) (lf 131955623329876) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1387137825643986964) (lf 128649974775862) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1117012018962530504) (lf 936825695286984716) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3326231)) (node (node (lf 14161240211) (lf 8412670146501176623132) (lf 14161240211) (lf 14161240211)) (node (lf 56630687899719) (lf 9150611991234194735176) (lf 56630687899719) (lf 56630687899719)) (node (lf 1876069) (lf 7969786163542802956324) (lf 1876069) (lf 1876069)) (lf 3440973)) (node (node (lf 10805813393) (lf 981902372551442472) (lf 10805813393) (lf 10805813393)) (node (lf 14027432139) (lf 1053967664244621408) (lf 14027432139) (lf 14027432139)) (lf 1071986469458493610) (lf 3539315))) (node (node (node (lf 1335431) (lf 112162266251316) (lf 1335431) (lf 1335431)) (node (lf 26941055131661) (lf 7822338320538517733428) (lf 26941055131661) (lf 26941055131661)) (node (lf 186922882998292) (lf 828737105206640648) (lf 186922882998292) (lf 186922882998292)) (lf 16712106168)) (node (node (lf 918828892453707908) (lf 15435874400) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 66524279136297) (lf 1117002666804314170) (lf 66524279136297) (lf 66524279136297)) (node (lf 122610245066907) (lf 7969930269934786052116) (lf 122610245066907) (lf 122610245066907)) (lf 3309863)) (node (node (lf 954862087049461892) (lf 94561892663336) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8486466157489772093574) (lf 9150611993433217990732) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108203214782563847118798886) (lf 7674674288259443916838) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359063)) (node (node (lf 1351717) (lf 1117019159478976552) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 1103472077786349576) (lf 1695823) (lf 1695823)) (lf 62129856897071) (lf 1105974))) (node (node (node (lf 1122437) (lf 15301640246) (lf 1122437) (lf 1122437)) (node (lf 1062946280693907620) (lf 6442926134) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 103367511432038939215151126) (lf 6493920523659648335884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3260675)) (node (node (lf 5435957261) (lf 85765531172892) (lf 5435957261) (lf 5435957261)) (node (lf 1630403) (lf 1117018059967332410) (lf 1630403) (lf 1630403)) (node (lf 53332690034775) (lf 7674593216869081333786) (lf 53332690034775) (lf 53332690034775)) (lf 3375413)) (node (node (lf 119857237680274) (lf 116553870131240) (lf 119857237680274) (lf 119857237680274)) (node (lf 13490512009) (lf 8486529211176512684116) (lf 13490512009) (lf 13490512009)) (node (lf 66528037642343) (lf 828755796904312874) (lf 66528037642343) (lf 66528037642343)) (lf 3342687)) (node (node (lf 1026915284114751620) (lf 94564442914860) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 1103490772168654896) (lf 14966972619) (lf 14966972619)) (lf 16040911055) (lf 1035944469373550603))) (node (node (node (lf 9740061023700435124228) (lf 125357748158536) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879686289) (lf 116554675683382) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603593) (lf 6125057699778824273932) (lf 48934106603593) (lf 48934106603593)) (lf 3162383)) (node (node (lf 14027202705) (lf 810733701276532764) (lf 14027202705) (lf 14027202705)) (node (lf 15369609417) (lf 8486466154184659615816) (lf 15369609417) (lf 15369609417)) (node (lf 53332287299617) (lf 828750299346173984) (lf 53332287299617) (lf 53332287299617)) (lf 3350935)) (node (node (lf 121506840682637) (lf 1026930672914726952) (lf 121506840682637) (lf 121506840682637)) (node (lf 120410282221763) (lf 8486529212276024311894) (lf 120410282221763) (lf 120410282221763)) (node (lf 108807456308923179341512744) (lf 7674755362948341383224) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3441003)) (node (node (lf 22542605918217) (lf 9150539918246993887276) (lf 22542605918217) (lf 22542605918217)) (node (lf 132505178595529) (lf 666607518621007880) (lf 132505178595529) (lf 132505178595529)) (lf 1085498367919390896) (lf 126454307012636)))) (node (node (node (node (lf 155659) (lf 11543167020) (lf 155659) (lf 155659)) (node (lf 1400875) (lf 1080962874132054068) (lf 1400875) (lf 1400875)) (node (lf 14698602707) (lf 747672311913824264) (lf 14698602707) (lf 14698602707)) (lf 2007221)) (node (node (lf 86321394720901) (lf 125358687682646) (lf 86321394720901) (lf 86321394720901)) (node (lf 99517816152213) (lf 1053967664244621366) (lf 99517816152213) (lf 99517816152213)) (node (lf 136354006221000) (lf 7969687075554907602964) (lf 136354006221000) (lf 136354006221000)) (lf 3440925)) (node (node (lf 10182836931262867980292) (lf 981870487116922908) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 98531217821735768159698950) (lf 9150639012831959007304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 195719848542244) (lf 936838889426518052) (lf 195719848542244) (lf 195719848542244)) (lf 3178833)) (node (node (lf 2885984291) (lf 1035947767908483112) (lf 2885984291) (lf 2885984291)) (node (lf 15906480331) (lf 1080990361923141728) (lf 15906480331) (lf 15906480331)) (lf 15906726117) (lf 3449251))) (node (node (node (lf 1597603) (lf 12080382004) (lf 1597603) (lf 1597603)) (node (lf 1351106279510458380) (lf 8486457135990288580660) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 14832836821) (lf 891787499989942280) (lf 14832836821) (lf 14832836821)) (lf 1941725)) (node (node (lf 385055) (lf 126459138850916) (lf 385055) (lf 385055)) (node (lf 16644513972) (lf 116554675683386) (lf 16644513972) (lf 16644513972)) (node (lf 999920078253867162) (lf 6789149499130388987926) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162411)) (node (node (lf 10256632915856606773254) (lf 94564442800168) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 57729796874311) (lf 9150666036628746534988) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407143526567) (lf 8781478932684030279718) (lf 131407143526567) (lf 131407143526567)) (lf 3277145)) (node (node (lf 55528894308389) (lf 810742494550982700) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449747535) (lf 1103500665894404116) (lf 7449747535) (lf 7449747535)) (lf 13503521126143666798638) (lf 14362402902))) (node (node (node (lf 11074183301) (lf 14362001466) (lf 11074183301) (lf 11074183301)) (node (lf 3288719403) (lf 954873077803057206) (lf 3288719403) (lf 3288719403)) (node (lf 122610110881943) (lf 7674512144379207122956) (lf 122610110881943) (lf 122610110881943)) (lf 3547567)) (node (node (lf 3288604689) (lf 1080949679992406044) (lf 3288604689) (lf 3288604689)) (node (lf 13624729795) (lf 7822338331533634011208) (lf 13624729795) (lf 13624729795)) (node (lf 12913153249393488019486) (lf 7674674281662374150170) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3506485)) (node (node (lf 1286173) (lf 126450682740776) (lf 1286173) (lf 1286173)) (node (lf 14027399305) (lf 9150621005030519259220) (lf 14027399305) (lf 14027399305)) (node (lf 66527500754985) (lf 909820590197129258) (lf 66527500754985) (lf 66527500754985)) (lf 3424613)) (node (node (lf 1368103) (lf 8043681230626878980140) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 134702523285560) (lf 16040845519) (lf 16040845519)) (lf 62129856913457) (lf 1035953265466703883))) (node (node (node (lf 9740205152083120300038) (lf 136352864600136) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 131953275011216) (lf 981902372551442486) (lf 131953275011216) (lf 131953275011216)) (node (lf 66526426882121) (lf 6272640659568023879692) (lf 66526426882121) (lf 66526426882121)) (lf 3293455)) (node (node (lf 1812111379) (lf 1026906483658768412) (lf 1812111379) (lf 1812111379)) (node (lf 15369576581) (lf 981894676372734024) (lf 15369576581) (lf 15369576581)) (node (lf 7181475939) (lf 6272640672762163413028) (lf 7181475939) (lf 7181475939)) (lf 3227975)) (node (node (lf 990878240020267148) (lf 1117002666804314152) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 129207314768067) (lf 9150666042126304673878) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098570) (lf 999900279326097464) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3162479)) (node (node (lf 57727649128487) (lf 981879283209945132) (lf 57727649128487) (lf 57727649128487)) (node (lf 132505178546321) (lf 720650714149552136) (lf 132505178546321) (lf 132505178546321)) (lf 974931) (lf 11543085096)))) (node (node (node (node (lf 548883) (lf 117659287601196) (lf 548883) (lf 548883)) (node (lf 129204227498147) (lf 7822320306140008218676) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698569875) (lf 765686710423339016) (lf 14698569875) (lf 14698569875)) (lf 7986798679)) (node (node (lf 112711552868493) (lf 136353804124246) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098977826827436180) (lf 1117024657037197366) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558297154224275530) (lf 6125057704176870785044) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3211553)) (node (node (lf 117108525670547) (lf 1053928081825988636) (lf 117108525670547) (lf 117108525670547)) (node (lf 127007486189767) (lf 8855392030659290234956) (lf 127007486189767) (lf 127007486189767)) (node (lf 1099008066820260004) (lf 7453250308979743342630) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293521)) (node (node (lf 12013838499) (lf 126450683084840) (lf 12013838499) (lf 12013838499)) (node (lf 14832771277) (lf 1117024657037197408) (lf 14832771277) (lf 14832771277)) (lf 16175177933) (lf 3219847))) (node (node (node (lf 1409359877) (lf 131953475846196) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 9150566944242804670516) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406036) (lf 972852293282758664) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 991345)) (node (node (lf 1187975) (lf 128658296356966) (lf 1187975) (lf 1187975)) (node (lf 1414162721943142426) (lf 1117010363385823290) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 14832853205) (lf 972859989864153110) (lf 14832853205) (lf 14832853205)) (lf 3391789)) (node (node (lf 10134634630) (lf 1116987273641295912) (lf 10134634630) (lf 10134634630)) (node (lf 57729259986953) (lf 9150548947436481200212) (lf 57729259986953) (lf 57729259986953)) (node (lf 130857387704486) (lf 909818391173873702) (lf 130857387704486) (lf 130857387704486)) (lf 3440987)) (node (node (lf 125905692565667) (lf 810742497369554988) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 1103475378200330276) (lf 6375989319) (lf 6375989319)) (lf 16175194347) (lf 15436144742))) (node (node (node (lf 188423) (lf 15704342586) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 1026930672914726966) (lf 7449468971) (lf 7449468971)) (node (lf 122609976533143) (lf 8781316788803793485836) (lf 122609976533143) (lf 122609976533143)) (lf 3227913)) (node (node (lf 10805715085) (lf 7822194192156302082076) (lf 10805715085) (lf 10805715085)) (node (lf 15235375299) (lf 9150503904843137646664) (lf 15235375299) (lf 15235375299)) (node (lf 14967070927) (lf 6125057710773940551712) (lf 14967070927) (lf 14967070927)) (lf 3522871)) (node (node (lf 18143888187405) (lf 6442926120) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663051) (lf 8486484176279750525014) (lf 1663051) (lf 1663051)) (node (lf 62129454227497) (lf 7969885249331675054128) (lf 62129454227497) (lf 62129454227497)) (lf 3359079)) (node (node (lf 88859811120685952419553286) (lf 918828888426643500) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 62128917192781) (lf 6051162634893771505672) (lf 62128917192781) (lf 62128917192781)) (lf 62129454063665) (lf 10469310492))) (node (node (node (lf 109960357789828) (lf 131955086458956) (lf 109960357789828) (lf 109960357789828)) (node (lf 3959873587) (lf 1080981565829988406) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769417) (lf 747674510937079820) (lf 66526963769417) (lf 66526963769417)) (lf 3227925)) (node (node (lf 10134659219) (lf 85768349892636) (lf 10134659219) (lf 10134659219)) (node (lf 15369674885) (lf 1026930672914923592) (lf 15369674885) (lf 15369674885)) (node (lf 15369789635) (lf 7674593222366639472676) (lf 15369789635) (lf 15369789635)) (lf 3408201)) (node (node (lf 6375612447) (lf 1117004865827602472) (lf 6375612447) (lf 6375612447)) (node (lf 1053962173263995074) (lf 1117012562409160794) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407546245323) (lf 972886378143219782) (lf 131407546245323) (lf 131407546245323)) (lf 3342703)) (node (node (lf 31339370061861) (lf 1035922479141093420) (lf 31339370061861) (lf 31339370061861)) (node (lf 1080978823360118928) (lf 6789140484234552836104) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 679987) (lf 13422362664)))) (node (node (node (node (lf 1204357) (lf 136350985551916) (lf 1204357) (lf 1204357)) (node (lf 128654404575394) (lf 8412616116499787612212) (lf 128654404575394) (lf 128654404575394)) (node (lf 186922882998354) (lf 792708308187611144) (lf 186922882998354) (lf 186922882998354)) (lf 8121032793)) (node (node (lf 774704907479523460) (lf 128657491050586) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 93696104703966975552176150) (lf 109957605818426) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 122610379350219) (lf 747678908983590932) (lf 122610379350219) (lf 122610379350219)) (lf 3195173)) (node (node (lf 117110136283269) (lf 9150620974244193681436) (lf 117110136283269) (lf 117110136283269)) (node (lf 127008023109831) (lf 1035940071327137868) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029942616103) (lf 7969786164642314584102) (lf 61029942616103) (lf 61029942616103)) (lf 3424597)) (node (node (lf 15235080355) (lf 1035953265466703912) (lf 15235080355) (lf 15235080355)) (node (lf 130306155323533) (lf 9150666049822886068324) (lf 130306155323533) (lf 130306155323533)) (lf 15906480301) (lf 10470088732))) (node (node (node (lf 2483200005) (lf 14227767350) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577765) (lf 1116991671688233012) (lf 130304007577765) (lf 130304007577765)) (node (lf 48934106488855) (lf 5903624713299868942348) (lf 48934106488855) (lf 48934106488855)) (lf 3187075)) (node (node (lf 1187857) (lf 136355146301546) (lf 1187857) (lf 1187857)) (node (lf 12416589985) (lf 126450683084858) (lf 12416589985) (lf 12416589985)) (node (lf 14832803997) (lf 738675008263716890) (lf 14832803997) (lf 14832803997)) (lf 3211569)) (node (node (lf 50031738724379) (lf 98962489376808) (lf 50031738724379) (lf 50031738724379)) (node (lf 57730333745161) (lf 1035944469373648980) (lf 57730333745161) (lf 57730333745161)) (node (lf 62129454243941) (lf 1071947978162110502) (lf 62129454243941) (lf 62129454243941)) (lf 3211615)) (node (node (lf 125905692565637) (lf 1026915279751790636) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027448519) (lf 1103503965503078436) (lf 14027448519) (lf 14027448519)) (lf 16175194319) (lf 116557292929064))) (node (node (node (lf 1237127) (lf 116561655005256) (lf 1237127) (lf 1237127)) (node (lf 11215841098488869093392) (lf 1026932871938015286) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 999917878962077846) (lf 7969687071156861091852) (lf 999917878962077846) (lf 999917878962077846)) (lf 3178765)) (node (node (lf 11879456905) (lf 8855211860285916020764) (lf 11879456905) (lf 11879456905)) (node (lf 14295867587) (lf 9150539933640156676168) (lf 14295867587) (lf 14295867587)) (node (lf 53332690018337) (lf 6789149504627947126816) (lf 53332690018337) (lf 53332690018337)) (lf 3440955)) (node (node (lf 88521223397517) (lf 954873077803057192) (lf 88521223397517) (lf 88521223397517)) (node (lf 99740291233317385855918090) (lf 1035945568885276758) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 66528037642313) (lf 7674737348549831868472) (lf 66528037642313) (lf 66528037642313)) (lf 3539303)) (node (node (lf 15436406918) (lf 954857685445673004) (lf 15436406918) (lf 15436406918)) (node (lf 101553901350691461298487312) (lf 630578721601978376) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 132507191877809) (lf 10469457948))) (node (node (node (lf 352267) (lf 14227865684) (lf 352267) (lf 352267)) (node (lf 1482805) (lf 1080983764853276726) (lf 1482805) (lf 1482805)) (node (lf 119311441764553) (lf 7969786150348663422988) (lf 119311441764553) (lf 119311441764553)) (lf 3211543)) (node (node (lf 10403111059) (lf 8486403079600620503068) (lf 10403111059) (lf 10403111059)) (node (lf 1026937276696379524) (lf 1117002666804510792) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 15504007331) (lf 7969759141945038684196) (lf 15504007331) (lf 15504007331)) (lf 3244363)) (node (node (lf 1297054836638056464) (lf 1026937269984591912) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 182524299550794) (lf 9150621008329054142554) (lf 182524299550794) (lf 182524299550794)) (node (lf 131407411765419) (lf 1071971067906293840) (lf 131407411765419) (lf 131407411765419)) (lf 3391859)) (node (node (lf 57728185999397) (lf 9150611975841031946284) (lf 57728185999397) (lf 57728185999397)) (node (lf 5839167571) (lf 738665112659066888) (lf 5839167571) (lf 5839167571)) (lf 2007219) (lf 14630469672))))) (node (node (node (node (node (lf 155653) (lf 16107044904) (lf 155653) (lf 155653)) (node (lf 57728185999369) (lf 900818886352879668) (lf 57728185999369) (lf 57728185999369)) (node (lf 14698586323) (lf 7453232278088559411208) (lf 14698586323) (lf 14698586323)) (lf 2040053)) (node (node (lf 81000833945388945089052676) (lf 136353669906516) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1387139475112755220) (lf 131948912312374) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 119311374647496) (lf 972854492306014220) (lf 119311374647496) (lf 119311374647496)) (lf 3162395)) (node (node (lf 7748434236364146507923) (lf 8486457122796149047324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 98530627489893313900199942) (lf 8634112164368642523208) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 195720049893474) (lf 792723701350400036) (lf 195720049893474) (lf 195720049893474)) (lf 3457357)) (node (node (lf 10805805200) (lf 117654187327528) (lf 10805805200) (lf 10805805200)) (node (lf 121510062301387) (lf 1080989262411497568) (lf 121510062301387) (lf 121510062301387)) (lf 1062978719843958954) (lf 3252619))) (node (node (node (lf 1597575) (lf 116560312827956) (lf 1597575) (lf 1597575)) (node (lf 24741897609229) (lf 918833286473154612) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564368595) (lf 8781478916191355863048) (lf 14564368595) (lf 14564368595)) (lf 136905573990584)) (node (node (lf 253969) (lf 15704342624) (lf 253969) (lf 253969)) (node (lf 66524279119913) (lf 112156629106746) (lf 66524279119913) (lf 66524279119913)) (node (lf 122610245001371) (lf 936830093333495828) (lf 122610245001371) (lf 122610245001371)) (lf 3326247)) (node (node (lf 7822230220957683957892) (lf 954857684640038952) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8486466157489704943750) (lf 8634112166567665778764) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 108203214755541699262988326) (lf 7969822193439333613606) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3490135)) (node (node (lf 29139809902627) (lf 1080992560946429992) (lf 29139809902627) (lf 29139809902627)) (node (lf 5436465227) (lf 1103478674856214536) (lf 5436465227) (lf 5436465227)) (lf 61030076833839) (lf 13422878792))) (node (node (node (lf 10000375941) (lf 16107044918) (lf 10000375941) (lf 10000375941)) (node (lf 1062946280693907596) (lf 131948912001078) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122610110882003) (lf 6789068428839538032652) (lf 122610110882003) (lf 122610110882003)) (lf 3318163)) (node (node (lf 2214731785) (lf 85768349745180) (lf 2214731785) (lf 2214731785)) (node (lf 1663171) (lf 1117019159478976570) (lf 1663171) (lf 1663171)) (node (lf 12913153249393756520526) (lf 7969741122048971030554) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3391797)) (node (node (lf 14631010459) (lf 119852807667752) (lf 14631010459) (lf 14631010459)) (node (lf 119311039013063) (lf 8634103163766457532500) (lf 119311039013063) (lf 119311039013063)) (node (lf 62129454243913) (lf 891806191687614506) (lf 62129454243913) (lf 62129454243913)) (lf 3514795)) (node (node (lf 1026919682161262724) (lf 1053936877918699564) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16040714443) (lf 1103496269726875696) (lf 16040714443) (lf 16040714443)) (lf 1080995317913796814) (lf 1117009264881107028))) (node (node (node (lf 9740205138888510980100) (lf 126457259802696) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 16174686381) (lf 1035944469373550646) (lf 16174686381) (lf 16174686381)) (node (lf 66526426882133) (lf 7453223273088327909388) (lf 66526426882133) (lf 66526426882133)) (lf 3211535)) (node (node (lf 7674638256168252833928) (lf 8412526031313100505116) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 13758963845) (lf 8634040106774604464200) (lf 13758963845) (lf 13758963845)) (node (lf 6510223393) (lf 7969930276531855818784) (lf 6510223393) (lf 6510223393)) (lf 3547567)) (node (node (lf 720662262378037388) (lf 1035937872303685672) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 129206375243971) (lf 9150611998930776129622) (lf 129206375243971) (lf 129206375243971)) (node (lf 108807751488355205487591464) (lf 909828286778523704) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3457387)) (node (node (lf 57727112241189) (lf 963864884700430380) (lf 57727112241189) (lf 57727112241189)) (node (lf 132505178579145) (lf 6051252706886319079432) (lf 132505178579145) (lf 132505178579145)) (lf 132507124760752) (lf 128653330300956)))) (node (node (node (node (lf 286731) (lf 11543199788) (lf 286731) (lf 286731)) (node (lf 58826892337187) (lf 900818886352912436) (lf 58826892337187) (lf 58826892337187)) (node (lf 14430134467) (lf 8781397851398063046664) (lf 14430134467) (lf 14430134467)) (lf 8121147495)) (node (node (lf 95117487743109) (lf 126458199326806) (lf 95117487743109) (lf 95117487743109)) (node (lf 101716973625493) (lf 1117018059967332406) (lf 101716973625493) (lf 101716973625493)) (node (lf 136354006204616) (lf 6051252713483388846100) (lf 136354006204616) (lf 136354006204616)) (lf 3490077)) (node (node (lf 10182981046450943836164) (lf 9150566931048665137180) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 118210990497987) (lf 9150666034429723279432) (lf 118210990497987) (lf 118210990497987)) (node (lf 195720049893412) (lf 8191327236412815376420) (lf 195720049893412) (lf 195720049893412)) (lf 3211601)) (node (node (lf 2886000675) (lf 1053962166686400552) (lf 2886000675) (lf 2886000675)) (node (lf 13758980237) (lf 1117019159478976608) (lf 13758980237) (lf 13758980237)) (lf 15906726093) (lf 3473785))) (node (node (node (lf 873787397950718084) (lf 125356405981236) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1351104630041640972) (lf 9150539922645040398388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 121510599237781) (lf 909801898499457032) (lf 121510599237781) (lf 121510599237781)) (lf 16376496348)) (node (node (lf 647199) (lf 128658162139236) (lf 647199) (lf 647199)) (node (lf 172627285393450) (lf 1026937269984591930) (lf 172627285393450) (lf 172627285393450)) (node (lf 999920078253801626) (lf 747680008495218710) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195179)) (node (node (lf 10256777031044682629126) (lf 1035922479140667432) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 44535120453641) (lf 963886874932985940) (lf 44535120453641) (lf 44535120453641)) (node (lf 127008828350631) (lf 7674737338654227218470) (lf 127008828350631) (lf 127008828350631)) (lf 3342681)) (node (node (lf 55528894341157) (lf 7379508371979579588652) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 1103472078725873686) (lf 5302214727) (lf 5302214727)) (lf 13503521126143398363182) (lf 786439))) (node (node (node (lf 1220741) (lf 786490) (lf 1220741) (lf 1220741)) (node (lf 3288719399) (lf 963880277192015926) (lf 3288719399) (lf 3288719399)) (node (lf 119311441649815) (lf 7969660049559096819724) (lf 119311441649815) (lf 119311441649815)) (lf 3383707)) (node (node (lf 5436088337) (lf 1116978477548240924) (lf 5436088337) (lf 5436088337)) (node (lf 14161600707) (lf 7896125307828606435400) (lf 14161600707) (lf 14161600707)) (node (lf 12913148743045081579550) (lf 828747000811290650) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3522869)) (node (node (lf 18143888236565) (lf 128649974431784) (lf 18143888236565) (lf 18143888236565)) (node (lf 14564270217) (lf 9150639019429028773972) (lf 14564270217) (lf 14564270217)) (node (lf 57731273269289) (lf 936842187961401386) (lf 57731273269289) (lf 57731273269289)) (lf 3457381)) (node (node (lf 56628540153895) (lf 900814489917128748) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712209) (lf 134703462809670) (lf 1712209) (lf 1712209)) (lf 62129856716849) (lf 1053968763756265483))) (node (node (node (lf 79174032212100) (lf 13690994764) (lf 79174032212100) (lf 79174032212100)) (node (lf 1466419) (lf 117654187327542) (lf 1466419) (lf 1466419)) (node (lf 53332287332425) (lf 6494001588452941152268) (lf 53332287332425) (lf 53332287332425)) (lf 3326223)) (node (node (lf 3422724115) (lf 1035913683047727132) (lf 3422724115) (lf 3422724115)) (node (lf 15369674957) (lf 8412697192288196706376) (lf 15369674957) (lf 15369674957)) (node (lf 7181492323) (lf 6494001601647080685604) (lf 7181492323) (lf 7181492323)) (lf 3260743)) (node (node (lf 990879889489035404) (lf 112156629106728) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 981897982156300482) (lf 1026940568519573594) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1630363545429098538) (lf 1071957873766760504) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3244399)) (node (node (lf 31338833174537) (lf 8486484153190006341676) (lf 31338833174537) (lf 31338833174537)) (node (lf 1080978823360118984) (lf 6125057697579801018376) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 974899) (lf 12080021544)))) (node (node (node (node (lf 548899) (lf 11543511084) (lf 548899) (lf 548899)) (node (lf 11544125602) (lf 7896107282434980642868) (lf 11544125602) (lf 11544125602)) (node (lf 8043744303020015894674) (lf 6789194527430081380360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 7986798647)) (node (node (lf 95118293049477) (lf 14630518874) (lf 95118293049477) (lf 95118293049477)) (node (lf 1098979476296204436) (lf 954873077803057210) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1558297154224275482) (lf 738671709728833556) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3244321)) (node (node (lf 117110136283283) (lf 1116978477548699676) (lf 117110136283283) (lf 117110136283283)) (node (lf 127008023060679) (lf 9150539935839179931724) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 765703203097755686) (lf 1892455) (lf 1892455)) (lf 3342673)) (node (node (lf 15235063971) (lf 128649974775848) (lf 15235063971) (lf 15235063971)) (node (lf 15906513101) (lf 8855473108646722584676) (lf 15906513101) (lf 15906513101)) (lf 16175177901) (lf 3416479))) (node (node (node (lf 2483101701) (lf 136351522422836) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 1026919677798645812) (lf 95119232770189) (lf 95119232770189)) (node (lf 1761367) (lf 1071931485487693832) (lf 1761367) (lf 1761367)) (lf 991329)) (node (node (lf 1695889) (lf 131956831289446) (lf 1695889) (lf 1695889)) (node (lf 1515697) (lf 119853210615866) (lf 1515697) (lf 1515697)) (node (lf 14832853197) (lf 6051252716781923729434) (lf 14832853197) (lf 14832853197)) (lf 3457325)) (node (node (lf 117657878806662) (lf 98959670804520) (lf 117657878806662) (lf 117657878806662)) (node (lf 57730333810761) (lf 8412697198885266473044) (lf 57730333810761) (lf 57730333810761)) (node (lf 127008761233574) (lf 936839988938145830) (lf 127008761233574) (lf 127008761233574)) (lf 3473755)) (node (node (lf 125906229436579) (lf 900814488306368556) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449731143) (lf 1103483074781839396) (lf 7449731143) (lf 7449731143)) (lf 132507192090831) (lf 16107233392))) (node (node (node (lf 319495) (lf 16107044922) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 1053952271081603126) (lf 7449468967) (lf 7449468967)) (node (lf 999917878962176198) (lf 6051225687487578062860) (lf 999917878962176198) (lf 999917878962176198)) (lf 3260681)) (node (node (lf 11879456909) (lf 774704904257503260) (lf 11879456909) (lf 11879456909)) (node (lf 13758963907) (lf 954873078608461896) (lf 13758963907) (lf 13758963907)) (node (lf 14967038159) (lf 7969732118148251156512) (lf 14967038159) (lf 14967038159)) (lf 3277113)) (node (node (lf 1279039888305635348) (lf 131948912001064) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 58829979623499) (lf 8855419057754612645974) (lf 58829979623499) (lf 58829979623499)) (node (lf 66527500738633) (lf 7969930285327948841008) (lf 66527500738633) (lf 66527500738633)) (lf 3408231)) (node (node (lf 88859811120685952352403462) (lf 9150503889449974857772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62128917192777) (lf 6124949611188743929864) (lf 62128917192777) (lf 62128917192777)) (lf 7583965233) (lf 94568469331996))) (node (node (node (lf 109960827576452) (lf 136353133035596) (lf 109960827576452) (lf 109960827576452)) (node (lf 12148170915) (lf 1117010363385823286) (lf 12148170915) (lf 12148170915)) (node (lf 12691792317210438565960) (lf 7453250294686092181516) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3277077)) (node (node (lf 10403094675) (lf 1116978477548388380) (lf 10403094675) (lf 10403094675)) (node (lf 1026937276964864194) (lf 1035937872303882312) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 15369789603) (lf 7969741127546529169444) (lf 15369789603) (lf 15369789603)) (lf 3490121)) (node (node (lf 2080595991) (lf 963886874261880872) (lf 2080595991) (lf 2080595991)) (node (lf 1053962173398212802) (lf 8855464095949909688410) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 130307900137643) (lf 936859780147445834) (lf 130307900137643) (lf 130307900137643)) (lf 3408241)) (node (node (lf 26940786647049) (lf 1053936877919010860) (lf 26940786647049) (lf 26940786647049)) (node (lf 1080978823360086160) (lf 7453223270889304653832) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1666396739890462770) (lf 13690830888)))) (node (node (node (node (lf 1335429) (lf 12080037940) (lf 1335429) (lf 1335429)) (node (lf 15704875170) (lf 8486403092794760036404) (lf 15704875170) (lf 15704875170)) (node (lf 1531272257522515988) (lf 7305739390291907379208) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 8120901689)) (node (node (lf 918820095555379332) (lf 131956025983066) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1515577) (lf 1026930672914726970) (lf 1515577) (lf 1515577)) (node (lf 122610379350171) (lf 792714905257377812) (lf 122610379350171) (lf 122610379350171)) (lf 3162407)) (node (node (lf 810733704834072708) (lf 9150638988642703196188) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 7896134315035445444742) (lf 1080976068271931468) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 57731273252903) (lf 792724800862027814) (lf 57731273252903) (lf 57731273252903)) (lf 3473749)) (node (node (lf 12013887651) (lf 1080989262411497512) (lf 12013887651) (lf 12013887651)) (node (lf 14832738445) (lf 9150639029324633423974) (lf 14832738445) (lf 14832738445)) (lf 8855504637150434525356) (lf 1105960))) (node (node (node (lf 9463472261) (lf 14362001462) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577741) (lf 9150666023434607001652) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834326425623) (lf 6051198665889813790732) (lf 47834326425623) (lf 47834326425623)) (lf 3195139)) (node (node (lf 1140957193) (lf 136355548954736) (lf 1140957193) (lf 1140957193)) (node (lf 12349472928) (lf 128649974775866) (lf 12349472928) (lf 12349472928)) (node (lf 14832738461) (lf 6272640667264605274138) (lf 14832738461) (lf 14832738461)) (lf 3244337)) (node (node (lf 85232590831888008332066826) (lf 1116991671687872552) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12101532535098593321030) (lf 1053958868151566420) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 66527500755045) (lf 7453277332776530870314) (lf 66527500755045) (lf 66527500755045)) (lf 3244383)) (node (node (lf 125906229436549) (lf 1053936877918666796) (lf 125906229436549) (lf 125906229436549)) (node (lf 14966989007) (lf 134701181108260) (lf 14966989007) (lf 14966989007)) (lf 16040943847) (lf 126450682773515))) (node (node (node (lf 1368199) (lf 117661166649416) (lf 1368199) (lf 1368199)) (node (lf 91882494582086001678942224) (lf 1117004865827602486) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 999917328870719638) (lf 6051252709085342334988) (lf 999917328870719638) (lf 999917328870719638)) (lf 3195149)) (node (node (lf 14026940553) (lf 9150359765465805717532) (lf 14026940553) (lf 14026940553)) (node (lf 15369609411) (lf 8043744296414825070664) (lf 15369609411) (lf 15369609411)) (node (lf 6510338129) (lf 747685506053357600) (lf 6510338129) (lf 6510338129)) (lf 3473723)) (node (node (lf 121506840682651) (lf 963880277192015912) (lf 121506840682651) (lf 121506840682651)) (node (lf 99740291233317385788735498) (lf 1053959967663194198) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642281) (lf 7969885253729721565240) (lf 66528037642281) (lf 66528037642281)) (lf 3309929)) (node (node (lf 126455045701766) (lf 8412670155297269645356) (lf 126455045701766) (lf 126455045701766)) (node (lf 101553901350691461298454544) (lf 6051198663690790535176) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 132507057660081) (lf 116558702215196))) (node (node (node (lf 614411) (lf 125358553464916) (lf 614411) (lf 614411)) (node (lf 31339638464533) (lf 1117012562409111606) (lf 31339638464533) (lf 31339638464533)) (node (lf 136903762043093) (lf 792710507210866700) (lf 136903762043093) (lf 136903762043093)) (lf 3227927)) (node (node (lf 12013723795) (lf 9150485866255372320796) (lf 12013723795) (lf 12013723795)) (node (lf 1026937276964814980) (lf 8486529204579442917448) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 15772442819) (lf 765702103586127908) (lf 15772442819) (lf 15772442819)) (lf 3342667)) (node (node (lf 10625756950164884652048) (lf 1035944469373550632) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1495239061920104460) (lf 9150639022727563657306) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 129207851638955) (lf 999917871512141912) (lf 129207851638955) (lf 129207851638955)) (lf 3424627)) (node (node (lf 57727112224777) (lf 8634112148975479734316) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107603027) (lf 6272640657369000624136) (lf 6107603027) (lf 6107603027)) (lf 1859795) (lf 786472))))) (node (node (node (node (node (lf 286725) (lf 16643981352) (lf 286725) (lf 286725)) (node (lf 89464347826477860678582308) (lf 98962489393204) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14295916739) (lf 7674593206973476683784) (lf 14295916739) (lf 14295916739)) (lf 2007269)) (node (node (lf 81000834017446539126980612) (lf 119861129461846) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101716973740197) (lf 136347495694390) (lf 101716973740197) (lf 101716973740197)) (node (lf 136354006221012) (lf 6051225691885624573972) (lf 136354006221012) (lf 136354006221012)) (lf 3195163)) (node (node (lf 1220629) (lf 9150539909450900865052) (lf 1220629) (lf 1220629)) (node (lf 98531217785703672605851654) (lf 8855473093253559795784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1603338648727339044) (lf 828752498369429540) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3490125)) (node (node (lf 1335331) (lf 1117010363385823272) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 1117018059967332448) (lf 114912724082829) (lf 114912724082829)) (lf 1071985919098699946) (lf 3375481))) (node (node (node (lf 1335443) (lf 117659824472116) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 954862083492184116) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832804051) (lf 7674737322161552801800) (lf 14832804051) (lf 14832804051)) (lf 2007277)) (node (node (lf 385041) (lf 16107044960) (lf 385041) (lf 385041)) (node (lf 1405154423445291048) (lf 1117004865827602490) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 120410684874907) (lf 972858890352525332) (lf 120410684874907) (lf 120410684874907)) (lf 3408169)) (node (node (lf 954862087519248516) (lf 963864884028997672) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1646665) (lf 9150621000632472748108) (lf 1646665) (lf 1646665)) (node (lf 108203214782563297027211302) (lf 8191183122324250886182) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178841)) (node (node (lf 29140078370853) (lf 1117021358502264872) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465223) (lf 134699302060040) (lf 5436465223) (lf 5436465223)) (lf 13503521126143666995278) (lf 13691314252))) (node (node (node (lf 11074117765) (lf 16643981366) (lf 11074117765) (lf 11074117765)) (node (lf 1062944631225090188) (lf 136347495383094) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 119311441748167) (lf 7305577262904345001996) (lf 119311441748167) (lf 119311441748167)) (lf 3326211)) (node (node (lf 3288473609) (lf 1026906483658653724) (lf 3288473609) (lf 3288473609)) (node (lf 1728707) (lf 1117021358502264890) (lf 1728707) (lf 1728707)) (node (lf 105784551419033653416149022) (lf 747682207518474266) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424565)) (node (node (lf 119857237680274) (lf 6442893352) (lf 119857237680274) (lf 119857237680274)) (node (lf 119310502125705) (lf 8855464092651374805076) (lf 119310502125705) (lf 119310502125705)) (node (lf 62129454243881) (lf 7674755355251759988778) (lf 62129454243881) (lf 62129454243881)) (lf 3375461)) (node (node (lf 8412526040113556504708) (lf 1116987273641410604) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966972615) (lf 1103500667773452336) (lf 14966972615) (lf 14966972615)) (lf 1974385) (lf 1035947767908483083))) (node (node (node (lf 79791760605864921497911300) (lf 128656283091016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 132503030833297) (lf 1080980466318344246) (lf 132503030833297) (lf 132503030833297)) (node (lf 53332287348809) (lf 7969732107153134878732) (lf 53332287348809) (lf 53332287348809)) (lf 3244303)) (node (node (lf 1204243) (lf 900805692213346332) (lf 1204243) (lf 1204243)) (node (lf 15369674953) (lf 8855401035659521736776) (lf 15369674953) (lf 15369674953)) (node (lf 1859683) (lf 936836690403262496) (lf 1859683) (lf 1859683)) (lf 3162439)) (node (node (lf 990879889489084564) (lf 1053952271081603112) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 129207314784459) (lf 9150621006130030886998) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 936849884542795832) (lf 1925227) (lf 1925227)) (lf 3506539)) (node (node (lf 31339370061863) (lf 8855401020266358947884) (lf 31339370061863) (lf 31339370061863)) (node (lf 114912724066449) (lf 6125039683181291503624) (lf 114912724066449) (lf 114912724066449)) (lf 132506990543024) (lf 131951865233436)))) (node (node (node (node (lf 548875) (lf 109962706092076) (lf 548875) (lf 548875)) (node (lf 58827831877675) (lf 98962489425972) (lf 58827831877675) (lf 58827831877675)) (node (lf 14430134419) (lf 6494019600652427411464) (lf 14430134419) (lf 14430134419)) (lf 8121147479)) (node (node (lf 95118293082253) (lf 128657222615126) (lf 95118293082253) (lf 95118293082253)) (node (lf 1098979476296319140) (lf 1117019159478976566) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1794139) (lf 6125039689778361270292) (lf 1794139) (lf 1794139)) (lf 3522845)) (node (node (lf 10182981059645553156100) (lf 1026906483659112476) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 127007083520195) (lf 954875277631717452) (lf 127007083520195) (lf 127007083520195)) (node (lf 15369789605) (lf 972867686445547556) (lf 15369789605) (lf 15369789605)) (lf 3244369)) (node (node (lf 11208532131) (lf 1117012562409111592) (lf 11208532131) (lf 11208532131)) (node (lf 121509793849485) (lf 1080992560946430048) (lf 121509793849485) (lf 121509793849485)) (lf 15906726061) (lf 3539321))) (node (node (node (lf 1089541) (lf 126455917625396) (lf 1089541) (lf 1089541)) (node (lf 1351106279510409228) (lf 963869282746941492) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14564368533) (lf 7969930263337716285448) (lf 14564368533) (lf 14564368533)) (lf 1958111)) (node (node (lf 647215) (lf 131956697071716) (lf 647215) (lf 647215)) (node (lf 172627285393434) (lf 1080980466318344250) (lf 172627285393434) (lf 172627285393434)) (node (lf 990912328639266970) (lf 7969930271034297679894) (lf 990912328639266970) (lf 990912328639266970)) (lf 3309867)) (node (node (lf 10256777044238822162438) (lf 1053936877918584872) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 57730333745223) (lf 8412679184486756958292) (lf 57730333745223) (lf 57730333745223)) (node (lf 131407143297191) (lf 7969885243834116915238) (lf 131407143297191) (lf 131407143297191)) (lf 3359067)) (node (node (lf 88253503491431971867082756) (lf 7822230229749414133804) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6375989323) (lf 1103472078994309146) (lf 6375989323) (lf 6375989323)) (lf 13503516619794991923246) (lf 1106016))) (node (node (node (lf 1351813) (lf 15301640250) (lf 1351813) (lf 1351813)) (node (lf 7449485359) (lf 981894675969933366) (lf 7449485359) (lf 7449485359)) (node (lf 122609976631495) (lf 8191020978444014092300) (lf 122609976631495) (lf 122609976631495)) (lf 3178761)) (node (node (lf 5436219409) (lf 6641602571436743295004) (lf 5436219409) (lf 5436219409)) (node (lf 15235342531) (lf 918844281589432392) (lf 15235342531) (lf 15235342531)) (node (lf 122610245099727) (lf 936833391868379162) (lf 122610245099727) (lf 122610245099727)) (lf 3359031)) (node (node (lf 18143888236557) (lf 136347495350312) (lf 18143888236557) (lf 18143888236557)) (node (lf 119311039013001) (lf 9150666041026793046100) (lf 119311039013001) (lf 119311039013001)) (node (lf 66528037642341) (lf 972870984980430890) (lf 66528037642341) (lf 66528037642341)) (lf 3506533)) (node (node (lf 88858040197222780681601030) (lf 8412616112101741101100) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750395977) (lf 134704133898320) (lf 53331750395977) (lf 53331750395977)) (lf 7584161873) (lf 1080990361923141643))) (node (node (node (lf 900799099506311300) (lf 125358016593996) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3691421747) (lf 1026938369496236086) (lf 3691421747) (lf 3691421747)) (node (lf 66526963769429) (lf 6789149493632830849036) (lf 66526963769429) (lf 66526963769429)) (lf 3178773)) (node (node (lf 5570207763) (lf 1080949679992520732) (lf 5570207763) (lf 5570207763)) (node (lf 14295867525) (lf 8486484168583169130568) (lf 14295867525) (lf 14295867525)) (node (lf 15504023779) (lf 6789149506826970382372) (lf 15504023779) (lf 15504023779)) (lf 3293511)) (node (node (lf 2214846491) (lf 1053954470104891432) (lf 2214846491) (lf 2214846491)) (node (lf 1053955576194228418) (lf 1035947767908532314) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1630363545428901930) (lf 7969930297422576746566) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3285391)) (node (node (lf 57728185999399) (lf 9150566939844758159404) (lf 57728185999399) (lf 57728185999399)) (node (lf 941365585509941392) (lf 6272631650169745866760) (lf 941365585509941392) (lf 941365585509941392)) (lf 811091) (lf 442408)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125355869110316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128654404575394) (lf 8043681235024925491252) (lf 128654404575394) (lf 128654404575394)) (node (lf 1744981) (lf 7453277314084833198088) (lf 1744981) (lf 1744981)) (lf 7986667575)) (node (node (lf 112710479093893) (lf 125358956118106) (lf 112710479093893) (lf 112710479093893)) (node (lf 31339772698647) (lf 963880277192015930) (lf 31339772698647) (lf 31339772698647)) (node (lf 1558297154224209946) (lf 6494001592850987663380) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3277089)) (node (node (lf 99516339626117) (lf 8855464061865049227292) (lf 99516339626117) (lf 99516339626117)) (node (lf 127007486173379) (lf 9150566957436944203852) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273482311) (lf 6789194543922755797030) (lf 57731273482311) (lf 57731273482311)) (lf 3375445)) (node (node (lf 11476983971) (lf 131948912312360) (lf 11476983971) (lf 11476983971)) (node (lf 14027432077) (lf 9150621013826612281444) (lf 14027432077) (lf 14027432077)) (lf 15906676941) (lf 3383707))) (node (node (node (lf 1409392645) (lf 475190) (lf 1409392645) (lf 1409392645)) (node (lf 130303739125901) (lf 1035926877187604532) (lf 130303739125901) (lf 130303739125901)) (node (lf 52232775721031) (lf 5534689831825006821388) (lf 52232775721031) (lf 52232775721031)) (lf 925793)) (node (node (lf 1695879) (lf 136354877866086) (lf 1695879) (lf 1695879)) (node (lf 1515681) (lf 1117012562409111610) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 6125039693076896153626) (lf 14832853149) (lf 14832853149)) (lf 3522861)) (node (node (lf 14362534022) (lf 954862082686615592) (lf 14362534022) (lf 14362534022)) (node (lf 48933703852041) (lf 8486484175180238897236) (lf 48933703852041) (lf 48933703852041)) (node (lf 130857387475110) (lf 972868785957175334) (lf 130857387475110) (lf 130857387475110)) (lf 3490139)) (node (node (lf 99517413499013) (lf 981879282806997036) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449862223) (lf 1103496268921569316) (lf 7449862223) (lf 7449862223)) (lf 16175194343) (lf 16644104312))) (node (node (node (lf 581639) (lf 16643981370) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 1117002666804314166) (lf 1450033) (lf 1450033)) (node (lf 999917878962176150) (lf 6125012663782550487052) (lf 999917878962176150) (lf 999917878962176150)) (lf 3293449)) (node (node (lf 14026940557) (lf 8412490002516081475612) (lf 14026940557) (lf 14026940557)) (node (lf 14295834819) (lf 8412670170690432434248) (lf 14295834819) (lf 14295834819)) (node (lf 122610177982670) (lf 738678306798600224) (lf 122610177982670) (lf 122610177982670)) (lf 3359035)) (node (node (lf 1279039888305635340) (lf 136347495383080) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 99739700883462732043010058) (lf 9150566962934502342742) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500738601) (lf 936845486496284720) (lf 66527500738601) (lf 66527500738601)) (lf 3424615)) (node (node (lf 11208507526) (lf 7896161321232462676012) (lf 11208507526) (lf 11208507526)) (node (lf 101553310987325458780586000) (lf 6272523563778688778248) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13577312605488242360368) (lf 98966515908636))) (node (node (node (lf 106507) (lf 117661971955796) (lf 106507) (lf 106507)) (node (lf 12148170899) (lf 119853210615862) (lf 12148170899) (lf 12148170899)) (node (lf 12691900403601495457864) (lf 7969759128750899150860) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3326229)) (node (node (lf 12013707411) (lf 8043681221830785957916) (lf 12013707411) (lf 12013707411)) (node (lf 954875284611940484) (lf 1053952271081799752) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 15772475619) (lf 747687705076613156) (lf 15772475619) (lf 15772475619)) (lf 3162443)) (node (node (lf 6375596059) (lf 981901273039798312) (lf 6375596059) (lf 6375596059)) (node (lf 1679437) (lf 9150612001129799385178) (lf 1679437) (lf 1679437)) (node (lf 131407411962059) (lf 972888577166475338) (lf 131407411962059) (lf 131407411962059)) (lf 3482023)) (node (node (lf 57727649128485) (lf 1080958476085887020) (lf 57727649128485) (lf 57727649128485)) (node (lf 1080978823225868432) (lf 7674584199774221926408) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2007267) (lf 14227767336)))) (node (node (node (node (lf 1597573) (lf 12080070708) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 8855337974269622157364) (lf 1417261) (lf 1417261)) (node (lf 1531272257522515988) (lf 7453313342881852227592) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 13872496543862660726840)) (node (node (lf 918828891648401540) (lf 136354072559706) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 31339772813353) (lf 1035937872303685690) (lf 31339772813353) (lf 31339772813353)) (node (lf 121510733373595) (lf 7969822183543728963604) (lf 121510733373595) (lf 121510733373595)) (lf 3227943)) (node (node (lf 954848892909928580) (lf 9150666010240467468316) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8486430125394151096454) (lf 1117004865827766348) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61029808365639) (lf 7305739406784581795878) (lf 61029808365639) (lf 61029808365639)) (lf 3490133)) (node (node (lf 15235113123) (lf 1117018059967332392) (lf 15235113123) (lf 15235113123)) (node (lf 15906480269) (lf 9150666050922397696102) (lf 15906480269) (lf 15906480269)) (lf 1957999) (lf 11543830572))) (node (node (node (lf 10000343173) (lf 14630469686) (lf 10000343173) (lf 10000343173)) (node (lf 130303739076749) (lf 109955995090998) (lf 130303739076749) (lf 130303739076749)) (node (lf 52232641372183) (lf 6124985642184786214924) (lf 52232641372183) (lf 52232641372183)) (lf 3227907)) (node (node (lf 2214731789) (lf 774704900767809564) (lf 2214731789) (lf 2214731789)) (node (lf 1597507) (lf 131948912312378) (lf 1597507) (lf 1597507)) (node (lf 995415378645057692) (lf 6789149501329412243482) (lf 995415378645057692) (lf 995415378645057692)) (lf 3309873)) (node (node (lf 120407060603027) (lf 3892756520) (lf 120407060603027) (lf 120407060603027)) (node (lf 14027399367) (lf 1080980466318442580) (lf 14027399367) (lf 14027399367)) (node (lf 57731273498697) (lf 7969786166841337839658) (lf 57731273498697) (lf 57731273498697)) (lf 3277151)) (node (node (lf 810742502000967812) (lf 1116987273641377836) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16040730831) (lf 1103483074916057126) (lf 16040730831) (lf 16040730831)) (lf 131407411994831) (lf 1035940071326973963))) (node (node (node (lf 1630343) (lf 119860189937736) (lf 1630343) (lf 1630343)) (node (lf 11216124826914795094032) (lf 963886874261880886) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1777753) (lf 6125039685380314759180) (lf 1777753) (lf 1777753)) (lf 3244301)) (node (node (lf 11879587985) (lf 7379508363183486566428) (lf 11879587985) (lf 11879587985)) (node (lf 15369674947) (lf 963880277863219272) (lf 15369674947) (lf 15369674947)) (node (lf 53332689952801) (lf 792721502327144480) (lf 53332689952801) (lf 53332689952801)) (lf 3506491)) (node (node (lf 86322065875085) (lf 981894675969933352) (lf 86322065875085) (lf 86322065875085)) (node (lf 120410416455883) (lf 1080981565830070358) (lf 120410416455883) (lf 120410416455883)) (node (lf 62129453998121) (lf 891813888269008952) (lf 62129453998121) (lf 62129453998121)) (lf 3359083)) (node (node (lf 26940786663461) (lf 8486457131592242069548) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912858317001) (lf 6124985639985762959368) (lf 114912858317001) (lf 114912858317001)) (lf 132507124990160) (lf 10469769244))) (node (node (node (lf 1155085) (lf 126458065109076) (lf 1155085) (lf 1155085)) (node (lf 1387139475112869924) (lf 125351037239350) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 136903762043081) (lf 7674674273965792755724) (lf 136903762043081) (lf 136903762043081)) (lf 3277079)) (node (node (lf 14161207443) (lf 9150503880653881835548) (lf 14161207443) (lf 14161207443)) (node (lf 1026937276964864132) (lf 8634103157169387765832) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 15772442787) (lf 6789194542823244169252) (lf 15772442787) (lf 15772442787)) (lf 3375437)) (node (node (lf 10625756950164884652048) (lf 1080980466318344232) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 182524098199564) (lf 9150666044325327929434) (lf 182524098199564) (lf 182524098199564)) (node (lf 1071986469458690250) (lf 1071975465952804952) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3473779)) (node (node (lf 31339370061833) (lf 9150620983040286703660) (lf 31339370061833) (lf 31339370061833)) (node (lf 6107619411) (lf 6494001586253917896712) (lf 6107619411) (lf 6107619411)) (lf 1859763) (lf 15301640232))))))
set_option maxRecDepth 524288 in
private def p31717 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1740ec41db80ba076a219c60908650c7e02f831e826f016c09b413580b604d2038c05900e10a463058290852b182c14a428f8c160a3a190c05f06410c8e02f8322863b017c18e4dbd859636f26d3c0411b4d36be0218dae83bb01740ee46d380b61b4a73cce7900c53b3627e802c9d9716343164ec9845a3b1e36486b58eee1ad272cc0c71cb13b162c485e69d87165c316462188fe1882369c03d0da53b0631b81809d7f1a440c0432580be0c92351c2970d451bf637186fc8d0b1e443424ebd831e070a75dc059008201c2334c3c70a7102c633480b09c5b00f402c8e2c9d7301046d94eb78082376275ac0e31d670eec05c4eb181c63abe1de80b880db008c00e806c80eb010c03a46758ede19d2756c32d0b9a0f62755c6e70c9d3aa63bd87549d4f13741ee4ea59cda060271fce3f016138761288e1c9d47038c05c4ea18dd21be63c986f88cc7014405886630f22193c03380070391099e13380b89d3f13742644e45816239140964e9d80ba02e274dce5b03013a6601880869d2b0e9402882c11d293a5e0288e95865a0c1a749c6bd04bd190606383b30a3a1902336c66d01613a46217848c9d1f01440964da589be3692746c6530e1d1906101833300a21902745c663016107260e481d08ef71e543bd85f49d1306441244e8780a2078c01a80629d0b194c35e4e4f818a07a412686a29c57137c1ee46a380a2393c3a086a3039e00440038e2a9c9f014432b86811c9d38fe71f81d28d5f1d043574e8380b6112c09a4e8183220912378c6e30de139fe7038e5e9cfb011c11a8e7b832206fa332c6650161369605883dd1b4a198a73cce5b02f539de30c82aa9ceb03cc0994e7380a202f404180651ce3194c32f4e6f87fe130c24a46c58f2a1b1236cc7950db139b633e86949cd7016401f86d29cc301647304e698e2a1b8c3304e5181aa08e472846458c8a1c52733c6c90d531ddc35447318f2a1cc2335c66b01611c663ca87189ccb09c41404e6384e20aba730c0db1c91397e138827e9c7b0af40698e3c8ce319c43c986509cbb0efc05c469d81a21a72099c05b02651aae3c886aa8d3f1e1434f4e5b8d2a194e3c286529cb301540f48e589c97014c0588e4502611b5e3cb86d68d5b1ab4725825c9cb300cc03146c58d8a09fa32ec7930cb9385e70b825c9caf141c711c5f51c461d1a728c0470135390e3c986ac9c7f390c34f46eb80aa394234ec03d0135192601e803f02d5191605886490cd918ee34e86a30c76191432786ef1c7d199e33380b08c8302c433186670c76190432786eb1c7f38fc0334e558f0a1baa729c6a30e821bba728c18d03a12696160843f061525564d2820f12a9393e03180050255393612d865d1c971e4c35d4e49807e01b2723c3b90171390672080b08cfb1e1433e4e458cfa390e3c286669c8319a46e2812a8d7f191435f4e3f80120c1a71ec1611c2519e63c886789c77014c01a80c51c2b018c0588e150c9d075e02e81d69c73034c15e4e37829605ea713ce270d3938d60ba812a9c671e4434e46878f261a1a718c19104391b9e3c886e69c5f1a440be4e2d81a201b233fc67f0ede1a82715c12b00c638a633c8e278f22193a712c7930ce1388e3cb87789c43191435147618f2a1d820e4c6a30162191433541c1838200740e44e1f869a01ca70ec18d039d386e07d81489c33096c70bc0b10d7238563c886629c27011404d4e1180ba063c0eb407380b201ca707c01f005606fa6cfc0431b3d383606d826a8da70364036464b8c961b4a700ce010dad1896304847d0c49382e0cc819b0c05378625e8de09c13181424086209c0f1e24702c7950d89110630983030881380e6e0802c8d9f1e5c3674e018f2e1b0a6ffc3fd083937f625a862c9bf709bc0e682988efb1df42fa4df987d2178a38dc78b0e3537de08086028c471814311472f81c20af2326c64d0e5e124a6fac6050c4637ce15a85e49be312541578def8e6e1d1436f4ded8f2e1cba6f5c6050c4137a624a85f50e661e2c3be472388821c5c3cb87229bcf378c301468b8d161b1e3c586c69bcb09a405c4de3804e00a42804de1830602440b443f78bee36521f6c3ed016a0fda6efc3fb0835377600d802905ed376e229844f0209376602c80db00d9368e1658da29baf0f0416583749bab3754617832b185137566e58c31065e309a6e9c11d004e07126e8c25d0d3a1e4435c4dcf878e114c26b4dcd816a06126e5c335065230aa6e4c45909ad01be02c80d900dd0006004800500020e9c194843b060a04b46e3c6ed1b8b1dbc33f4dc3816e00b26e0c1931b7f06543014dbd80be0f0418e4dbb879602e220ac0f9082936e62fe84569b6f0ef426b4db581b206126d9c0d91b6301640364daf81b236b602c834d00dd1ce63c887389b5703cc08f4da98c0a18926d3c05901b601c26d2c7910e15368e1e0836c9b3b0b146ce4da18776017c19f82c3063d367e02c80dd069601ba6cec38307720db26cdc40d081e18042fc828f1b3306f40da802c9b2f166c2fc8d95897a18b26c9c19704291d263ca87489b230d5424c4d8f8a5e07726c6c1030285362e2fe81d70a692cc65988b3f08ca2d7a598c46908de2cc26c4c407081200b20eec19703b9361e26183ff0925360623383cf1b0136166c28a4d08e629b26c2c46908d629426c1c3d107aa2c7a6c0c3030679) (ReplayFast.packedGroup 6 0xde40424f9989220d5a7cbc04b02453e5629781d89f273a341ec4f919ce2020a7c7cdd71b4616342c04e4580a639127c6c04f00593e2e131859b012609127c4c24b031608841084f87876a14641834f85816a076400e80709f0703ec09a4f6f87823dba7c0c23d1eff035404f4f7d897a02640b64f7b89d2141a7bcc3fb08c210727bbc7530e8d3dd63a485069caf13a472b4f73881612aa093c0f502810486093801b02413dc62c4862c9edf0b2c18f4f6b8a0a3d9e3a587629ec716442f342ff89ea06cc28942f585ea007c17f4e0181ae027a6f8c049071a316616282f68fa31b3413f47cf8966101421945ef8e321d2428285ef08351f360dc82928f97100c21947c99c0239923e3c4f10afd1f0e25a836709511efe3af86fe8f7b13d401647b989ea13cc0164799880a12a224bc1190525055e0ab87c885631c1439a41578f961e6403c807d00ee01ec31b87cf02ae1f342d9863109821ef415886dd0dbe3dac39b84970f8e134c24e849b1bca02e462c80d70bc5055e31a87d10c0a1f2c0ab862c8d1f09c415941579be21d9c39b807900fa1a3c3e18f630f8e12dc25a87b902ae1efa6f8c6350fa218dc3e787cb1ece188c15a85e08d1f18dc3e7807900fa01ec25984b909761f1c3df87b902ae3d9c2b886310bde17c42608df10f79055e03c807d00ee1da43b3868f0e0e055c272837c8f9701f403b86370f9e1f2c2c987670f7e1c1c1bf4f6d8322085a7b5cf6b0c0a1f4431a87c89ecf01f403d859f0b663d9a7b5c7650c5a1f2e03e807b0b2216243e587cd1ed313ac2b84f678ade1f327b2c3c50b893d8e1fe84989ec301543778e551c42199c00681d09ebf01f41d887449ebb034c05c4f5b803606fa7accde101713d5e25a84ae9eab0b0c1a0831c9d533aa42914eff82f63bfc0414f53809202727a8c65d0dd13d3e16083331e9b0c1c7a5ceab00cd3d261e3844f0946135a7a3c0e11d5d1e4e029843f0f26371c0984f4589ee15fa7a1ceab00c93d0601e809c9e7f03ec09944cf899e3cf620584a89e7703ec0a04f398b9214642d44f379e0609aa79ac0831dfe05f2799c10102813cc607a815902813cbe0e081c304ea0a4270ec2c308a6387277ac58b1de93cb60a08145020612a2356c22103161ab21a7c34f00e93cae2ed83f49d9b13fc7664f298a52180a280c5010c053c9e25c86090c593c9625d862c9e470b3c16686029c4f389c0e84f21858e0bda78fc3bb063d1b5611e86d49e3b1dac39984929e3716ec3184efb82de3bea78cc3c706493c5e1d487449e2b39c40424f138b1a1612788c5c10c613c3e099801b1b61160e2c485b30b053c3602d80b88bbb17743164f0b84a6199a784c11f024e03dc1474f0789c60f5a782c43502693c0e2c9862c9e03016c72e4eff8cba1a4a77ec2c705f53bee018814f1cf138d614b8e349df3074400a83069def093428d85cb0b513bd627885849de7053c0bd4ef1889238761e3831c854f0a9c70e4e8b8ca619cc33e8e8b00c93bbe13882ac9ddb0eec18e4eeb89c605f2321c12d1b8a190a774c3bb07dd3b9e16182f69dcb00ac17c4ee39b82070a770c6050c5939b626d843902fa39b40964dd1849a146c2e58dd103a13b7e3a28e2e9dbb1d042d54edb85860c9276cc4b90c593b5e32980669c57031c19b8e2a9dab191c3614ed38b9a097a36ac39b013d0a9e35086d5054d3b461e480b89d6b0f942f346ad84961ab410847258e4a1dfa756c2c305f13a6606b8397013d3a5e16182fa9d1f05bc0a680331cf13a2e0868463025939ce32b86bf04b5393e07081849c93058c31642c785920b1c301423f808e08fc1cf809e9c7f08fc3164e3b82ee1d12715c5cd07560f626e9c0e107dd072602a81c89b97015471f49a5819e3ab2320c24d0c8118ee02b863a8f2f05c471d4795875238aa3c9c3af13491e4603b8e728f1712ec0c247858096374a3c1c05f1d691e060b88e8e8efb05c47274777874e3a5a3b9c0771d311dc619b8dca80cf0144033406380a2018a034c05100d10196028806480d7014403541cf80aa073a043c077010d022603b8088842301ec108413d80f204f2183c057060d020e03b808286b301f41ac430580ae0c12185c05706150c2602b830883ab01540ea41d180aa07420e9c05503a504c60298130825b014c096412f80a604ba095c05302550d5e03e835686b701f41ad408580ee02121aec07d06b9188630286208edf016c724476b8f161df23abc78b0ead1d2e3c5874a8e031e5438046b38f2a1aca31fc7850c7d1ca63c287288ce71e1433947458f223a2a31cc7910c711bde3c8876a8dcb1e4437b46e18dca1b82366c6e50d991ade37286b68d1f1b9434747378e8a1cda392c7450e491c7e3a2871e8e0f1d1438346f58e8a1bd2346c7450d191d963bb87648eb31ddc3ac47058eee1c123a6c7770e99191e3cb86468ebf1e5c3af47538f2e1d4a371c6e30ee51d0e37187428e5b1b8c39647158dc61c523a0c7410ee11d763a0875c8e7f1dbc39f472b8ede1caa36ac76f0da91a5e3b786968c7b1e4c31e469b8f261a6a2fac7830be91dfe3c085f48ef31dfc2fa46478ef217d200bc647002d190e32180168c7f18fc00b463d8c7a005a31cc639002d39e606280511cf13b3e2d9821c9c3b015470e4e3581e2014c71a45138c0e144a149c60b0525363e02e8d8e83b3)) (q (ReplayFast.packedGroup 6 0x32e62688f7298c335946b685691a85316e62d8c611971428e2a885450ab62e5a6eac86b0a8621923dbc6eb1ba91dc63758c310ee230ca375c6eb0f6d42868508b030aba258a850c55f0ab6267a84fc53b0aa2153c5844fa796063e9c57e48c78062231a826c1032099427619b84e307b93d060688f40a13706440e15099880a12aa7c8c603058e239627d802c91af0b0c77648cf832e085a463c0bd1f22018a460c0c500c50d962c684fd06ca15fa338c6711182233c0d588d69183069c0d488e48ce322fc46381ad1181043e17c82fd064e105c0328671021d415e2909056a12f12f40b6509582b60272849c3fd08354246215862c9adf06246b7508f871218b2846c4a50285422e0b880cb1c893bfe0a980bf1dfd316e0a9814d18b542260bc843f0259421e1c18d9d210b1f3c17b5083896a0e82840c38d013941fe1ce839f0c5941f60a980bf010941d625d87ca8f3b089c043464583e21e721edc64507b541a639086cd0509418606381e9049a1d14722864f000a018a7dcc18d03913d367fe850c8dd70cc4199832d1af11aee12886ea8d371a6c35d4d6f83be418268cc17103012fde30385971b291ede3db8337067235ca3dbcd6f067635c23cdc79b0f5d1ed630f86470f0d1ec63768e551b8a199c005812c8f5713bc28947a98bfa11623d3cbf718151e963058d948f4712e43e547a182e230da3cfc3670afd1e6e00c86350f6d11fe1608356816f05d47dc4025802a001c7a640199bd6117c05b83cd004a0064311829d05521ebc3ce87a10f4609bc3cd87a508fe12043d587a907f6185c20d87170e421b343cf87a705fa0f4c3da85910bce346428984e70c8d1e7e3d082e30f6206ac13f479b8c460aa43d0879d0f5e02dc1e6860500b2008400c906920ea0f3c2f387a71a3209943cf862d034e12e425e81230f362f7419c8c94a0f713a4282507984ca0af283bc4b51f9541d63d79069079e164c3d34f519ea20212839c2a90c4541c62cc862ca0d31ebc1ea87b49d0b3b5413f4d2d83be078c60c47d18fa23dea679ce8504b9309e13781ab09d23dec60dc6151c4502de05b8dea8cff075433f813097ef077c60d47b380be01742db8536816f1e743118cf30552017400c80230f4a1e8c05b8bf7184e071469690691a6a07343d940b78c0a02dc05983f507de164c1c9862c9a5b017c02e833303e234b2613c05f00ba01646138c31180e14742ac87b320d21ec2837c1eb17e133ce311834919e52fa65f381eb17d133660f8820319b1327625b862c97c332745f081f1192d41b67ef8e6499e733cc3ce4d198032008c13281be99e7017402c8cf31a3230c469a81e9056a355a68cd06900be017402c8d19184e301c28e87b29a33017410181f120ca3462679cbf70032008c15481c497ef017402c906d20de33cc0f88bf6a0df017402c81e503fa301a836c05d00b230c469a81e31a1541ae0f481e319fd41a602f805d20cf13bc29a44418c261c942204ed98b263b626fec59b1bf9419615a8622a0c71954376832d060a00240325061849a072231dc63b03a1417e2fe86010341417608080f702cd416e25b816ca0b3062482bc25503a13b5e1eb8ed70e1d40f601e903c9c3f010c70f50559b860c7a829c3c9063d337e66f81e919b941461c6904f858a0db2826c4a30291412e2688148a093382c0eb504780a605e4335504585a6180a821c0f7003a09d408e5041894a368a81fc04d05f20bf4217835086bf12d41af84cea07b0344038503b8c0640e61e2857705a60dba81bc7650e6940d63af86c2a0671844818c635205f18cc54247e1905a1f84084887c8f371e6c3d481090f4137a6139813b1bd12c8627584ed164140b62db8630a057100c3015029807e01ca7f1c4eb0a0917ae2f585ed1fc5409e20584a91ede1172812c53f09d214141bd90238e0e1d3a62cc513009e31627b5c4eb1ed615aa810c277022a0a4a80fc5a109da15aa80ec59b0132091280dc2d905d600b280cc0490145405e6888d210ad234aa80ac2a3039a34a2809c4eb0a0e1f463e887509c4f389c03350118bfe0a3a807c1a90a19403630a81cd1d51402e13582bca0131dfc803c71f0835401638f877ea00716443165001897a0e827ffc5071ffb1d343644ffb84de0a027fcc10702d53fde646814f18793fd60d48ff389d6141a7edc13b1fb53fc62a985069fdf13ac107856c9fdb0d54249456f86aa083c2b74feb88fa37aa7f4c1a7041e3f9e1aa8cf89fcb13ac10783550ae13f8e20e8fe185023f7e36687209fbb18ac0b44fdb841e3f661aa8cc8997b083c65e4fd787fe36427eac03100c53f4e10782b30ada1b763b286dc9fa31d342824fcf83523dea7a7c3ad1e9d3f3620584d109613f2e305862c9f93102c2574e7180620194738877298c305446304fc78092027a7e2c6d705593f0e0ce819f0c053f060c781d89f7f038c1f94fbd80aa062431c4fbb87620b04290830a9f7303c47224fb7896a3dca7dac07d075e1d127d9c2031f5634a27d8c0d50466027a7d7c0df017108c61188fad832208527d5cfab183607b468e4fab8402079c0ff8c0a9f5315542a78b069f4f150c2a4853d16013e962a48d7f1a6e14846b94fa389d6142a7d0c4e909da2a2a7a1cf430609005e37e80169f3f0f243184f9d81c2034c6254f4b874e0cb47a583088d5b15a43564f9b8062) (ReplayFast.packedGroup 6 0x400604c9000a17b42f45344c159a2e41ac60a4fab9f56081410081ef17fd48ce07b80f90c0548c62c7862ca447488c68b81f1182948be6ea8969160e152c586522d896e12a2915c27104de290a914c0fd08b1489e0478168a44b104c255522383d6080c60052218c0e327290fc6331661487604782630489486e1e38350a4332044238880ea42f20442328812a42b3d3413f5213853e201a908c13308b1483e11388c6a41b0b0c190520b89d615aa904c53f173d481e2aa85570a9e25a2902c7890c3d2d561fe83fb16a9480e1fd8982a40309bc8d651ff83562492872d0e5212542ce71190b2a01f15648074ed587fe3b524ebc3fd13ad47f61fe83ff166547ee25d8432a3f340dc6c8513fa27e20b28fbc469111547d62f99150a3e7473413f5105835a44147d15155a31645528f8cde5057947be16d802c91cb13e447251ed8f9611ec8f5c04f05f247a601581c2a3cf11ec3e55175a2ea124a8f2ce6907ad478e31b8b7ea3c316dc81685e11d62177a8efcded0929477626a8630a1e743cc8db51db8a7a155c4c94e8584de0a8474251d987d617928ebc465111147063a487191fe6470420e51d586a63da28e9c8a10c6e22ba7efcfdf0841474630b826f0efd473e1fd900989d640228e6cffd1f45472e0d681a9127543968728fa285630ac41bd464d8c9a1d1a8e4c0b10e7e131a04bc097212d24a60d58928a38f09bc30b876aa38b1bd43a751c3897a46e28e0c107237f068c14951bd83460a3a8ddc26d050546e62c98ee0a36f13ac2b651b5845a46c47f951b3845a46c635b8750a35f06a43f651ad835a404a8d5c4ed0c2a16848d4c1cd0a45469e26a831108b543ae1e2904506e90f7e1ef90eaa34b40dc2b54ed180be3b428d1c3110b89468621090e51fc5467e29f8f7aa33b0d541bd519b858e0be24fec4e913f9466684990e50a19465e0b38169008a048a8cac04f037d464e1fd9008a15713bc85551918b3e1304318518f8c662dc28c6c3cb09ad462e1e18370a31310343015187822e06f4149512f84de069c8975185a2e601240b5514f8d9a453a8c1c3c306dd46062cf8630a2ff16ec1f185dea2fb0c541a8517b862a14c28bcc5910f5545de1fe835508da0f3c20d837b0e0a1c728bac4c1205912561fe8494a2e7059c0b580d3013d45c600e802b05ed45be237847110c12996308860d14c942f6543846d14ad28b613786110531284e5098a21147611b45164a13a2de42f42398a12a2df28642388a26a2db298c2388a50a18322a4435846d11092cb66bc8ce909be35f2231c463218245744424463965a45b42314b2d965a2d042358ad4a2db11942388ade88c72bec2318b60a2d711a450a516987860f1431851678c6628e28b2c467104d458e4158469104d4586454915f8c66229a8aec46908e621728adc86108d622228acc0b509ad455e05a826aa2ab375c89650038c0e400a8a9c2ed215d45460d3827ea29f0a7413f514d8a6a14cc8a5c3c9063945266e081be9ff301fc7fc51478d661e228a2c5950c59450e1dc90aea28313ec301513f85420a944a44ed98c123b62494c1ad125144f63a5850aa23f447c7d1513b9ffe0a1289ccb3913b6429c4bc51378b22177a4ebc3ff13ad44d60d3897aa00f3f8c803874e96af0ff41fd8b56a26716542ef513183ae14e2897c29f04fd44b6099845c9fc33f8421151038212440c7d1512b89f6075a894c45f1bd5449e13791258c2a191a891c541039a33da3dec51305e21ef2890c26f04fd447e7fe8284a23b11c423788f8a23712146f55119862a115288bc3e50bbd44561bf90230a15444e2cf85dea2231b1c13f910f853a188a886c047014541161689044a21711bc5ac5109810208b2883c047013944167fe8282a2071d3c3a886cd0e3e0a0c2f98420a203035c04e50ff8c6a289a87ec6cf053143461dc90d0a04b0f3c81250fb970e11845b250f985960f041b750f780860d42871d0e30439438605a90e0a1eb15842a4899aa1e71d8c3a58fe29bdf37bc15950f1a1e218dc3198b40a1e32cfc31a8b4ea1df13b486650ed81ba01c2875c3e7017143a6206802ca1cf1084872c71f0e9d438e0cf81910a25438610e802b06e9437e237847115f143762fe8454a1b703ec0a150d98f12381438c828121af17cc20e50d581c20fd23dbc40f0c051dc63db8770a1a71b1c39950d1878a178a867cabf21662aea866c76b0ec615c2865c2630491432608487dea18f0a84862c2a50fdd41a68348422a187065c10e50c188da11bc2308ae890ef11a443b50bf8c6a20d285ec46d08de288284ec46f10693b5e0648ed69f6701847d94f35817e3cd2736c1731cd9418e064909c99bf032483146a383da1a8a66cccd919bd40562a59014a177033c76950b9818a05f27a5c0c91e951e4e0bc87929e730ed479c4dd183d637424d2c3ab134942de01980628f3b00e43ce506b83da41aa815c60920553ea629e8fa89d6b164c75a4795819a1e523c8c0310f2142d60cc81d8a0fb00dc83e50b38a763dea36ac0d70da91dce05e87728f8f162c3e34d01858a0dca60bc52100492fd660b8bf503d2340260bc1df03c6305a858c3c3215f0b141b750ad835a08b2855cdeb0a6242a61e384491ea93fc60d58ff0a14f15047e750a5804e006c0e24d6d89e2162c289463b81ae0282012c0250c75350e20584d108a9))) (q (q (ReplayFast.packedGroup 6 0x1ff427787af2532229c3038259102a166417f862d0f56406c17381a3037221ec4159345268e1c7439087050d9a46ec44a93490baa0dea9a4c35306aa22942de87c6a37712dc20990c92376180a9a3d0930846225425b90c8a68b117c6f5933ea687166428952e9853a0aa441587fd108209bc8a892e8a6831ebc94c8327114e18cc4548deb0ffa0964974c8150b323b8417f87ab0856075c02782f725d21212855d0ab0c614cfe31988a8a67b0f2c7d7533b8b7a18c299cc3cb07863d1299bc5bd0a654cd620582d08f4f073413982988d37181c724839f0b323f1a12dc25b0f4e2fea12dc25b03d2078c682425b99ee07d468e41af818e092c0c58035044207d412d869b035d4c0606382030ba64c020bfc4df02fd4cce02880c7049602c2998d31703ea39ca997c609250b12cc31651cb9d6218c27f6c62b0489380601e92848c9b0ff4275850506aa1932391cddf07f61c8a6a8c3ff1fd933fe45091cb102932461c380451c01323e07a80f90955322e2d88f4498af18a40b34c1782a6053462b4201876a305a0f9c0bd00cd079e0f9820103ce35440ef8d28840308040fb81e51a2d080667f81eb19dd07ce0f9820103f607bc67641f383ce07840f98d1c99133eac60a41e79a0a33dc0f38d06937726ec61f4a09989a322c0a78c90937732240a78c8e9337150c997899f135214ec4d14543a6624ccc4ce8543133526ae4d58a09034e26ea4d5c1ab035226aa999c53d0a9e2682998c54b0aae15745ca532fa65e2e6c2a38b96a65f15042a98b9ea65b07a4639532b851a0af298bc035262d4ca6101806aa64f00d4032532583d21a82991c0310105236e31988da81e303c40965321878612948274e0788d6183c2b082a50c3e381c8a8531f891e4c761e1904ea637088c125825a9aa735cc1018d52a6333f0c10a531783ea018a98ac2a91b514c4e19f88d6a6230b041d68306a61f00c4032530d8102206a985c01b2615071e027802d05be071a985c02905f14c16015802926094c263f493078c661f9a982c279058d4c0e03d824b04423862980c24b04bd0d3e06e834e9dd7033477552ff91d223140e68910a5fb065c0eb403f807e048a97dc3c105960c9297ccf61060e4bde007801503913c1e1948f068a4f162c29352f58a7a1492979c59504854bc60798134a5df04247fd52ed896632e2679c0c719e6019a975c5b70a61071e02781c6a5d313e418c853485a717f425584af05a6460a973c4b71dc14b961e1836ca5c7180422b52e182321f3a408c81508de204296fd21710351cee263813d0d0e1cea96ec58d1dc14b6e27b8532a5b316041058eeea1a343442da857ea5af0fa405c44a986d612a296ac40f08b14aae275874d0eca4aac28352d3809e49ca968c4d124754b3e0af8142a59b382c0ec5283806603ac0a680c5027a4a0c03252cb81ba016475752c9875a0b0418252c7867e3872962c0eb02de04f20cfc219042a067c2bf52c389b605cc85c52c181f64232293c4f10b01110e293844305354afe2d985e0a57b16cc2c050998966426295dc0c700cd4ae632a8064888710f4323440181d2100422152b78af60dba737c13b1cdd4ad620584d108b94ace68f843f1a4d4ac67bb8524a55f09b432352ad8e921d847bd92aba36e4aa60d1820b04854a9e2d987c6a177165413285e099bf0e9c66f4fbb849e42ea3cec0c10f3904fe25b813e85ff166417f410f8066043a720c0531c811ec602987b09ca714847dd8e5303a54a960b8926a8d431a8432a8063000e07427a1ccdf065a37143c08013000a3d0a05bc079016d4a8e0208e02a543098c05c529f809a377408f529d89f20c7294dc03f00e14a662c891e0a52f04247325295809a0bda949c27705214a460708e5ca51f16ec05c528d877e18c2945c21d048d4a2641282a50fed432e04790caa50f16046c98538a50b034404f44cf896e133a941c6870ca110861fe8420899f133c05c50bd87720fba525ca4b217948fe179923ea50305b40b480f51f2d49fe0268122a4fb13d493a527b9a1e30cc0f18d36a4af289c8498a30a06b06f492b4d3f841e08a263dc20f24a640d42b6478f8d9a1e3c30f4c7798ee34fc63d82251a0531de93d8221044e31da93dcc67044633ea912c36f09e6316209fc13f244949e610782aca4ef010c03952758b22144a8cac19323293d6e0138f5aa4e70b140165271858a43441b6526f92f2073459d526d825a002c3a2526b81d204b2934c2650491499e17b84f30a254996132821d0485498e2b4821085a30b441b6516d80b603fc8748134949745b42398a4aa4c30f1c18f525f841e08b292dc4b7082604fc92d925da30612ba92dc4b7245a12ac1b7813f1b85292e5258a5108de295a92cd24720920b0c29a52579b32491c0888290a4ab00cc032515d8ebe15b2835c2c3248d305660a8bf320d633ba8add15d22b5081e0d38206a4a7069c72f525181fe180a60ec32b06723072927c4451b8140468088512a49b08542c2524b8a2617fc27984f505264926088802ca48f09d413b802ca47f0b7c91f4e9980923a6291dc40b2459486690c90c0982b48ec60a5245877a0fba920d2410bcd490e42d846f10c149061f783bf0bc1418602a9060a47f046491ed021052609d4016523b83ea077c600523982320a5291bcc231aa207a469452358976362401681130865) (ReplayFast.packedGroup 6 0x2f145d28033040a22c429d87bb1e960c545e14ba7a6a20ae45d38bc50ba22cca5d3d3510572106459985d31b5e2f1a599c605117917569a882b917922f3c31385e70c0a175445e4ad78572189c2f39351269209f456b8605179e2ef45e68ba7166621aa5e6c0d91d752cce1968b32975b2e8c5e68baca6a7207441d81090fb10d861b0857ea6a3431c305863510554d3e31a8a06a69b18d43fe534b809e07125e6d0b701d238a40974b3396662f329a4c6050c1620d284ec6050c1620743f782a5108d1d6e25284d68d8b08e40e045f18be209fa325c6c50da1153e325875a8a131b9c39344198a9e18143058419100e20d444985090bf30a7c42345098c0a22a49a0860508be182430588352182181c4588807035617e445b84e90a121d443668e5f10ad106630286090c161064412909d1055106620c8609268f18d443d441988de10649a3854f0ffa06ac11488a30c1a13a428487472456191a9a3c6070c1221f423788a0a68b08a445153418c6e22f2755ceab25910fc61c380d707720fc299fc4e91c461412974c63310652cce0278b32a5b32b5408488f8a4b3193c03151bb872e3d4a7a8c0c325920de47a84b4789aa3c6a599c6070c123a5a56bc6070c0a154645888bd0aa221aa4bec835035a22c24bdc46f11451f0623788a68f77181c302897b117a14ec458454f8a9e1f043dd87f88f83181430491bb16651eee30386051126155c885454f88be181c3dd87c112fa11c43f987ff0a9e14f440285f9100125f63e08605100d256e1f585e68f83117c30287c10a82155c2ac855312b625ec45e85f98bee0c5429885f908aa0f2c22c862725b23c324bdc605116d256e302886a8f83181c30287c111611f1606b80d106a11f0622f87bb08de181c45047bb8c0e17dc30286090c4e17e43dd87c516921f042a585610aba2d0c56b925925d22d1a3e2c5f70c0a182431385f90a82155c2ac855316961f1456d933f169d1eee30385f70c0a182431385f90f7625ec4c0854f0aaa14f44bf895b12fa4cfe18a92e98a6211541e580b925b30fac2f380db06a14966303860915ae0c545a151bb8c0e1824597855712e946a622e845708f6414a8b0c27122bf083c15951518c2a46a2733c5890b66399c2ef51378b2244dc733d1cb0bc11dd68b490ae8bd3399c103452384de18540e6829f22a2148c3a986c28baf13dc2de85808593023c1244229859216f445287751082175c453822911421ff42a985e905523fc441542c98eea21042eb88a7045222843fe85530bd20a7416482a9105621340d58ff11cbe229436184f70dae4b62792c6091e493fc60d5829f04de404a6c8d0490a711ebe29c844520911d9e2588f3b08b91c8e70881d703320a3a334c4491b790b2616485e98f5e188c45442c9845222842eb88a70592166c40a858d114a0a742f4882b24561d9c8d645e98f5e0aa445442c984520b2417a822911420b2443d85d7114e1ebc4548621111219a43b38ddf0e3a1d341fd82291142401c28288a509ce17a42de933b0a62130418087228f5f175c8af47678aa61ff2334c45f23ae37ac45442c990da0b241fc85fd08061014334882b0f5e1d9c45285bd0b1e18c426b83c3042a161a3b3c895111208a445084eb06aa1d9c2cf920b1b221d8a3b3c229114213ac44a88890bae229c31884c11aa21d9c39947af8cd220ac1648405112a100c444886d0bfa0fe411488a122c2229427583550f5e15ac2cf8631098235443998d91a38e21023d7c229114213ac2eb88a70ec61d9e3a58ff10ff919a61648405112a100c2fe83f910da175c11488a10f5e19a408d81191b121f7c8b088a506aa46ec2cf920b0ece1cdc6c8813b109946ee11488a10bfa458445284eb0fbe225444483f90c62130442086171bd221328b0c5bd0c62135c1e383c30a72065c2c34669880a100c30085fd0526013c3348d890b7a06c42ce46698c62384433484d68593175c45382c9267d3bc62de8530859321b42eb88a704522284704886107da15441e882c9009a013c778882b05520a52778c22911423bc468542c984523824772886d0bae0fb431382f905920b1c70486270f5e49642eb88a710c20f4411488a110563bc40e285d7114e08a445088610aa2342a778c1ab0ff93b9600e8ee48eeb175c8b0476b808a028a2ebc7fd0eea22a43b584f7114a08a445087af0aae3f8c3a386d72376175c40a47758ed613e42fb85fd0b6e40b46f5877520923bc429b47758f5e47842ca88151bd6117c3b584f7114a08a44508e090c4221ec4448ddf0e3a1d347d181a90ff91dae81684c10b6e1dac4548deb0a6214cc22f844906020f1c44488410c2e1dd418e8e090e4621ea3bac02b03ad1dae11488a125d2162445284eb0c4e1dd440a85b723761b6c420884d0c2209cc3b583f9209214ca974c7af23c146ee420884d04e649e23bac7af0baf16548f0422984521dd44548deb0c460a742cb82ed08be21ec3d581a30c0e0aa441590691b2a4322114c7af2532229c114933e86f716640dc87aa8453175c1bd8deb0c46188485585bd0b860a7427782a9105621043fe826f04520bfc0eb8f550a6908a6452881522a2069c36486b50452083c42647758f5e4a648af45d78f5e4a64453933f06f621b43d79299114e21841e887fd0abe37ac31190ab0b3e175c3ba8e0525d10dee436934110c2)) (q (ReplayFast.packedGroup 6 0x2ec9c78c3f03324e440ec41998176036c5e880df18764e3c61f9393188e06640ec539381be30ec06d8bd102e201ec02880e3189602ec1968f43087e4c9c627864f0e8a094c8d041998176036c5e880e31896037c61d938f187e06640cd802b016a2ea418f83251de20c9c626932709c6195434b8d18a7232ea41d283a7075231246238c4f1c164bea9c7c17104a24e1a9c6c133186d4cc6125822126614dc621a843f26e14e2e0bc8177186e3cfc61c53898dce363c0ee8c470a2a0c24820c33318a136962298c4e97cb0ea46d2449da65231420aed041187e093482683c7175218bc98c8fc318a608742c7862d093a2f940a48e1b02ba36540738c371876135c6d18435189201f41d8908aa0832ea40cb90c31b26163c7ca81dd1e8a18b482084bd17c9438602f90e0a70f1a8c9c2c2b5188914b62968602a4a7036c621937f24a631429bfc0d9187603746258347189a138c3fe50e1a09a0f1c05c8ba926fe312425290e1029215f46fb537f878e02e49bf9383a15231329c0c56704394dfe05d8053074a01f4058869709c606029bec51b18a1004600881d0a6f732d4621526d8e1e1c2c33e926ca67b016406d80b8a5eb02a405683a7074a0ea41d58c471892313c62992fb267a4bd46214ea3849a3a8c6214f8d858e3e329bcc17102de30dc61c937788963e0a9bace8318994d7e021935ea6e714746285371826a30da036c18f187a01b49b7cba9003a00ac0cd819926de065c0d180d901ba036c6218241032e31041108c4d189630ec2718c5103ee24aa9b7c3471de20c7405a8070a1830ecc8608c4ea6db006c037536b8192019a9b4c0431b654d9e06785d307b94d96196832917a236bc6265361864e0cac6de8c469f730d0c03a4eb980f63ee2749c0dd1d260c9c75d4e939d26032c75c8c3a9d2731442e5825526c64d84749536383d631429b0c521076a395434f8307002a415a9afc32700e54d76067825503d20cb4100535b8706450a965c0cb02e63742860c3a72596312a35dd0c118821aec35286e30b52159c2b48c49094a375a860c3c700b22ea405c80d9209a30ec0b88c371c363cec24e90c126314d660c3818d043a31026e8c5cb0a3607ac126935500f600346208dd103a2087c35282190dc6159c2d45355849a01540e48e17030e063410f821518813bde0568c4b1f76311c02f83c11dee4d5405c4ef785960f042e58da306ea0ddc2b383d91dee4d5e3a08712a6ab312c7dd8c4726aa30e40ba8177186e313c2298136a6ab1294627817902e630dc61d80fb26a3060c0a053498dc616b2713c003001a389a97ac515078e017c2978c3f18a209340f58f470172312c06c8bd106724d2497a8c48a69301f41d28662a65b0adc62252f585862ea424d92f5230615cc31652f589362ea41c5862ca5d74bf462052899f7631428d8c1f518793eee8d88fbb24a707ac0fb9243987e48de7088c3ca363146412785cd074e1ae437b85aca3531bbc32b8f870012019a8d2c137089631341978c50a34318bc629516f9e7e30e40b7915d856e30ea88bcc5103ca3adc61e4e638b92172c625878318851f263e48e62a183023c0b6509d81724a3c78d83bd0bc541c6860906fa48645bc239887a8fbb1f743ef846f0fd13fde025811e9f57100c8d44f1f840607d46874ef1888e180a705c44f1c153b1e27492f49d1f03140bd48119022206a746c3a709c60ca41ee4e85803e0c7a738c3fb2341336631a899099a7013c17e4c6d817a39c2092c045024931763f687f702121f4a5ffc0c9066e0f74746806497e739a41ec4bed9c8a1ec45f4c013060907ee0fd8d071a52078c61141fb83f607c40f28bf283f733bc0fe8c0083f307e467b820517d907e60fc81fb18152f665f48bff17b207ac5ea4bff83e2080c6364be998fa4cb45ed4be79f56488c91b4be5893a05125f0ccd917d22faa5efc34f04b52f3e5e78cd303e22f925e7c1fd03ca2f9a5e3cbe1178e2f8c0f48c9a978f31740f58bde84b7096c5ff8bcf178d2ffe12d81f703fa07945ff4ced853e1fca65ac0db00e9316662c82f489370e2424d931c803300647334c978c223a12646c5fd25d5316e1fd84650839282662d8a08990f0d548d2849298bf164c88b4c5d83e2080c64b4c0f8b363652606c5ff0a611ac669f820f22ba1ac25f8c08107012fbe7fb8c8697af317465a815119192f3e0f8820303fa33b25e6d2531d8e34fa5e4c15118bd2eee5dd8bc917a608845ec4bc9844608945f84bc7a0de2fb25e2cbfd0ad230325e1c14f02f92ef621782fa97772f5c5f78227181d2ede27b8ef09763102c25847bd8b2e1ef25d7cf6f1e3e0e825d6c02b005209e25d3c5951dc12e9625d90029747091c460c0d501391b1630390708ba3134431844198c0e182c362427d8ba20a7415e8ba50c1609f43f682a3103909f65d285d108320a9413e81070c52181c304860b251204243e9816d1c5a2e8a20ccba5054a174408386290c0e1824305841925120704084823902da1f4a20cc03300c22e9415282a104fa174420c8bb117722edc74780c511822ebc5d686551f06112c34b8bbb09be05cc0c04ba38d8a2e8a5d2c60b0c0a20d4909909c966708bc8d8850a95af3adc15e4a3b8c6e22a23ddc8a907a621d22eac637147517469a8860511260ae431385e715ae17545d393510572181c3028b330ba2) (q (ReplayFast.packedGroup 6 0x1e407f8251005214841da8201187605bc335873f0e824ef42b385ae81631bf46298f0100420d6c05c80bb26c230fc02a80fb187201e41288027076202c46238521040230ec0b7898b8cd63ae43a08c41270216ba100c0bb26d23e749b2820117a102c637e8c5307623c041ad9361187e03fc07e825100522ea405883250a2a180c27b8c511cc616b43b6869f26b20742058c6fd18a60ec4010835b017202ec9b08c3f00aa03ec61c807901fa094421a8ddb189e05dc2488e8701611cfe8d292f88dfb3c04010835b017202ec9b08c3f00aa03ec61c807901fe03f41288029004e2ea43178603189e05dc4c58c49075e3ed424880b10cda1ae439f86fd099a10d4787821d18823ae428a85c50b8e379412f8c429e1f159c27b835d04ba0b046234f0186b64d8474fcc3f131b4efc628498b8aee4ef21add361187e0d6c2d4d3631886445c5e881ed27090d6e9b08c3f13163ce462080fb187203fc2d48c47078e0f041e48c4f096231246298177092215a41ad898c8b533c046259361187e262c79c8c410746015407d8c3900f209442d48c5307960f146278c4902ee1244058873f1d3d16a60c683a301f630e4128801b20ae14843528eb90de205dc2d48c4f05820f0c6244f0193163ce462083a3016a4d8461f80fb187209441dd8f01077a311c6298c4f0a4205dc75c498b816a4d8461f80fb01fe4e549dc8c4b077a0ee42588f0f18724e5462583b918920ef462784910776314c29b8c3f272a312c1dd8c470a42262a787d3a31e1e2f4279cc3a326c230fc07d8c3904a23ce40bb816f189e30ec1e583c7077a4da46298c4718962f442909365004a07b48b78c449e730e8c9b08c3f00aa03ec61c807904a219ac33687410dfa4e3462993c307820ee46238c4b0eee159c79c8c508eef009c10e45a9874602d418387770b514f0e07d8c3900f209441d19361187e015433686fd271a009c1ad821c8b532f44193807086b7312462983a300f2094402a866d0dfa199c3298e550cd61d042b387c706b6124462783c7077a311c6258521058216a418383d106b10d6e1d1802900360d741ad82c106ee311c17c832706862f4462893c183e201aa9c6c3a3004e0f241e583c5188e313c624849105824e329dfc1eb03e2310c99e8bd0a77b0dd41b784b509554eee2bb8602a773008405d939501720efc62553b781fa03ec1db83b50762313c6238c491bb64bea9dac0fd01f600a401083a3076e0eac1da836f189e312c62383df1bb63bb29c6d38106b909461289361804e075a9afc32d26be2f42128cc3f049a310c9b0802101720944620802704c608529b0cc3f04aa314c1288c41004e170410e4ea384aa314c1df8ea29f1f15e43014e878e7e133270bc2b518852f960b98be48dc7146c12a81f103a21a943718e168047009c9c683ab272a13ec28a859f00562ea402980231d0e30fc0cb90491882314403d82530b9219ac3a287410e1616a42b3856918920f047c7836f08160ddc9b083d89d0f008c9ca818704aa4ed403d807d188231240c883c1187a4cf45e881e303a238cc3278e86a76b095402983ab272a061c333869f03aa4ece14b93848047008c0bc8171189e30ec1e38faea7630eac1da8c4b0f06311a9d7d3a900c94aee0f492baa75b4d9c628526d87924cf2931c0c500c9438612992628f631ec41824da785860f1c9b48c3b24c20c7421a844908a6313461b8da7187e14bc6298c51234200341d590e0a343093c9d550e182e2014c9ca84e30b920cd493683dc9b4f31448d08d9f18960f1c9b48c3b1b4e438412693aba67a310a870d2610a2a0f1c18e843508a630dc0b893951d7202dc62090e1187146866cf8c4b075646826d3c1e503d630f46d38c42a7530ce462853a79d3601aa9d2c69703014e5606480cd27294e8e0f88c50a7430c9c03a539f8d2a06029cece2900d54e6e7e1821ca73313dc2bd8532a72f032c063939598764da45e85379849e4de29c9c0c7262d4e4661e81fd18a119a61da83b707560ec46238c4f189631241a28668a6f3172c12f525983923d2e3a2800724b13a9e02f80b89c2f09541d185ac9b4b065c620818f187a10d4015802304a6314c0cc8dbb189e10fc623852f04bb0f24192419984a6314c1258c4304ba06623cbc3c3189d1bfe06f8f0c8d830e9c01a833926d6196438a86570eba193c37b86e701921b0462985c90a320f642b18e9506fe1bfc3af85a70b5a094c7b446c1874e00d419c936b0cb21c5406483cb189e173c753467f808636c2006cd9f1895002e005800d0cfd097603d852f188e015c62880bb016a1e5c5e880dd01b24cf46258c3b18860e9c2e9824b044207dc70b825d02e61b04627871526f23a3462647978a5e311c6288515017602d401a833303fa019c7a7864f0cae312435587970d7e310c12582211f1209742b385d3058a312c1c1836e8f2f038c6258797074e0eac623852f18a51e5e06f8c3b01c6312c05d80350a2a01ec5d48da5188e3d2c21a879704a6314c2959063186e4e3e21f92518c5e313a831c13501fa49423cbc0510f2e1d1461b816f1f0630e26d2c0df1876038c62580bb016a00d4028807b0a5e314c628825306721e5c3a2936b186e05cc6d285150c9e19647198715271e30fc2978c5318a217248318f5518994e3e0c5825103c607420ccc0db17a2037c61d80e31896) (ReplayFast.packedGroup 6 0x3ac41838c3d18960cb475b8bd0868f02dc6239361187e14842cf800b189e03fc61c802900f601f40ab8c4118920f0c25283750afa14e2185c3c30eb5074e2528d9c8257008405d939501720ef4625400b804e002c0eb8c3e8017074c05b8c470616314c29080b1186e05e421f825101ce04ac0058e4a83a7074c62180b1276630da185c201277202c461b8179016e311c21f825101ce39120e9c0b1186e05e405b8c47087e0944073939703a6314c7228201804e01ec03e8c4102ba31220e9d397016230dc0bc80b7188e10fc128812f8a424d8c09741cfa6e604ba0aec57b043904be7b092f7061503fe07f812f18a64d8461f80b1186e05d412893b902ba4cf49c38bd082bb04bc62980b1186e05d403c80b7188e014c12883a3078a0f2c1df866d1892313c62586f1039d03fe0978c53016230dc0ba8079016e311c029825118864e5c0ae866d0de203fc1e283cb077e31246278c4b039f0b0421f935f060903fe6219397016230dc0ba825100f2014c0ae866d0e864d8461f80ff052e31140978c530c5e313c05b8c47016230dc21f812f18a605d40148ba9099a132c247849118920dd41b68573056e30ec31684df070a312a0aec12f18a602dc62381318766494207fcc4326c230fc05b8c47016230dc01080ff07460e9c86080b91f3a2f443be8c3a81ff310c9cb80fe825f02dc6239361187e14840588c37025e4e5c09593b3188504be05b8c47076a4d8461f80b1186e05d403c805304a219ac710812f18864d8c1ad90571e962f42097c0b1186e4d8461f93b3016e311c1da80fe825702dc62380b1186e039c01080bb272a02e462583bd0772313c3c98c4881ff02c461b817500f209440738e40816f02dc0588c3726c230fc14b8c4501fe05c48ae40ffa6c230fc0588c37016e0a5c6228e17016230dc0988bd1025e04ac28a825101ce00a49cb81e901fe0f243508dc5025a10d418e83271c4e198a07fd397025e03fc6294131826204ac010831324a602e2098c01b00e504be0978bd10746008405c925301ba369c62583a9189d04be097802703ae074a097c12f015202b41d1812b0a2a02c461b825101ce00a40358327063a10d40968dc50d4230fc2978c5318a219a4100412f80c202b41d180b7016230dc07380210c9e19e409684350262312c97a86a5187e0a5c0978c45056a0392098c0290746039c05680b1186e193c33c812d086a0c740958345189a10e462784d70f9e37ac114846108d22212097c021017104ae014812b063e04bc19f8c4a825f00a4095831f016230dc0108131189e073c097817102ea30ec61c8faf188605746208bd1272a0c9c62893290cae1afc980412f805204ac19280b1039e2f449ca831f064e10d461b80e7025a04bc6e286550d4a01ac0e9d3a3187d073e014812b06860c7a098d395005204ac18f8325081e02c461b84c102f20ea40978bd1068e115a097c02902560c7c1938325086a02c461b825101ce04b47228dc500064ae2095c0b1186e094407383a3078e0f041dd8c4f1892312c0bc807d272a39140588c37078e313c014843508720c841a08c4c816f02c461b825101ce00a405b83a3078e0f041dd8c4f1892312c0bc807d272a392c21a8439189a04ac1a08320825702dc1e38c4f016230dc1d181790776312c9ca82510782312403e80530cd61d041e48c530a2a31442e485ac816f006c09581cf189602dc8768bd0816f074c621802902560c742078435063e02c461b80e7025e11246278179026237149cb8515016230dc1288ba9264a30fc296852f0202314c61c83b7016d04be0e98c43272e00a4095831d189a04bc6e2865518a20cec99441d3839e1e0c62541cf805204ac18f8515063a09449ca81cf189e11246268da717a21274097833718861a046e281d31c42195461f8065000e075224ec02902560c740e78c4f089231340978dc5066e195424e41cfa72a00a4095831f0a2a0c742078435016230dc12880e7175205e41d48e4b00f2002c61c8c3f020214b2095c3270256371432a834317a2073c61f81d3188612769cb849c8d4b009c1d586fc83a7009c4c58dd0839f0d0c5e8812b1b8a19543408e21064e09440e981cf188602a46e841cf864e09449d181cf00cd074e0f492bb039f001c0e7412b816230dc09580ad02e205d46e88c3b1872310c9b4810102062f446b78c3f03d204bc0e98f9d1d4d04be0588c3701ce10d409741d39ba2310c128802917520c9428a8f2903a6314c35285cd269104ae0588c3701ce04aa6e8c0b1186e0944073802101721e0c99e80bb01be312c5e88c3b02e204ac7208dc5000619549d74d6f816230dc0138ba902f205d46278c391e92040429681d893174ec437ecf9518a516be1018c5086b74e5c2908d6f187a4a247498c4a84030cec62640ff9ba23142058c0fb187200a40109361187e0d6c05c80bb0dfa314c0588c4901fe311c2d78c3b01c21bfc621820102ee313c229831d064e3bdc628420180420d6c05c85af18763e7437e8c530dfe310c2e683ab1e0202ec9b08c3f01f630e403c820126a916be0588c490dfa314c9b085af276e4ed439fc4f7266d16be07d8c3902de080437e8c531e0200841ad80b901764d8461f805500f20944013898a84031bf4629936126fa30fa07fc0b118921bf46298f0100420d6c05c80bb26c230fc02a80fb1872))))) (q (q (q (ReplayFast.packedGroup 6 0x7a49b9849d18a1009607f8f0501fe016c09783ad004a3122097c00f00ba30fc126800d17a207a49cb81ce804b00947238c4a81ff003c02e8c3f049a00345e881e9272e03fc28a812f18a63144098849c825f003c02e8c3f186e0094625824d272e0ed4097879b087e3abc62740ff801e017461f824d001a2f440f4939700a203fc6298521076a055c92c40ff801e017461f800d17a2314428e81570c824942012c00f00ba30fc126800d17a207a49cb832d074e4dcc012406d8dee16aa02ec00f001a2f4402e8c470b5e03fa02ec06d1896017475940ff801a2f44820806d18960174628800f272e00345e880b9077e314c8d486bf26f101b602e800f04ae314405c806d04a2311c7dd834703b101b60068bd118a20ce400785d304060f3412b806d188e14bc18985e512d101b628a800d17a2003c2e98203272e3eec62983c50b7e312474a86ef0d7e4c041308c41043e233a007cc43001e3142011c32d26d5003e00785150a56003c28d851d18a63b44623400f801a2f44007805d0c8a30fa007c00d17a2003c0f881fd2485003e0078c53004601b461f40238312003c629800d17a23a740118c471c2230f407f84cc80470e8c0058783078e0c5c18d83131896313c2be802f0046370a2bec00d17a21e0c62583390b924e549b586570cb21d7438a856507ba186426c848b189906260c4852b83b630fa266c00d17a200d47a78c4907721b046254189801e314c036c0b904aa00345e883a300da1274623878318961724371818d188208c40c48c3c893b0ccc012406d801a03fc5e8400f81720054625800d17a20f1462483c9188e3a54378865906724e540078c3f00ca00345e88041806a48da007c00d27822f42006c67f099a0034629806d187e14ac62880db188603746258041188e0cac1d385151752003c61b849d26ce1c3c72a8309086a418a007c06d187e314406d8c4301ba312c0208c4706560e9c05d84cd0a2a015c9b48c3b00b2002c0b8857d26ce1c3c3858e55060e0c2400782c10e8a31240218da524e515f60068c5301ba312c9b48c3b09be4942036c041188e314406e8c4b06560e9c06d8c43017602d4266851526d230ec9df824d00da15f2266c041188e31449b48c3b03b630fc28e867f016a02ec06d80dd277e310c625857d049a0e9c195806d893a1e8497c404180da01043318c3d0b96133461f45cb98a20034629926d0b96310a331c04118a20034629926d18863f0461f85cb83d601040068c5300da0f24161937f063d0106628800d18a649b46218059001614542978c3f049a07ac2e586bd0d3e07440c38189187a010433445cb801a314c9368c4318a214bc61f81eb049a01b406e8c4b0ba6198a036c00d18a60f2402c80b8801b314402c800b001a146c28c8c3f188e19ac628800d0a32311c28d8c3f0a2a01b4266d36f03b101b6628800d0a2a1464623851b187e0d0c0388f851d090036036800c83ef093c333406d80da311c6288fbb188632d40fb834d189907de0fb815700da311c628832b0b924e541da805726d230ec746870f0e2a39541838309058210d421b8c49189e13341e191a10cd907de0368c4718a23eec62180db065617249ca83b50b3e4da461d85371d3a07dc1a68c4d1d1a1c3c72a830706120b0421b8797189107de6288fbb26f501b603680b50b9601b462883bb189617249b48c3b078e313c26f8b8b00da0eec62581f70d024da461d83c7189e137c88985950b2216244f98b81171206a42758b328d034da461d83c7189e0eec62584df132602d42e541f780da0eec6258c510b9202d42cf82570bca07dc4d085cb862601d20fbc2570776312c05a8c5103d607dc61f8c3d04a20c4c75d406d98a20164005806d0b96310c0f581f7187e19ae61e8041031e19a6161802c8b9701b406d8e9d222e30fa036c5cb187e01b40eb45cb8b96313c1db8c5126d230ec96593aa8b9731448d093691876172c056816f1872398c35d45cb98a2468499e8c43272e172c331805500b2002c35e86b90d3e3d7c0e890591892061c61e82cb008200b2331d39704bd15f612683a7065614749b3870f1caa1a7c77c4375874e05c4194843b06ea003c5f6437586520dd2296c3c52679133661d817302de313c1858c38893b4da461d800b09be138c9ba8c4e86eb05c421d87b086b70104039434798a60f1462483cb189e4d7c160807d00ae4e541d1800b032e3104125938b0cce39549b8830484a3310c2e9939707920f046298c4903b2063c0cb8c3d188207dc3564201878e2ea416183251c1607620ead331188107260f493970ca601aa095c141187103fe9cb8c43018a0ae461d40b786920fba058c3331f0d00860b98fb4802b038c72e400b975200a405b8c4701fe30e4080810300160e8c1da83b3075a314c6278c49094a4eec1ba400b8016313c09580b7188e02c461b9361187e002c6278021002a05c461d93690c5e2f446298f4718964d7415c8c42802b0054100834718a500560588c3726c230fc00a8297188a02dc623937303924d8c70b41c9a6c230fc0588c3700a609440138eb9039231040c48215187a08c410f8e191885005605b8c4726c230fc0058c4f002a314c10083cb26e609449b08c3f131a372a00ad361187e002c62780b7188e02c461b805304a2008429083470cce372c72a869f26c6075462180150312) (ReplayFast.packedGroup 6 0xcfc7744c4581a642525e1c04b1c0502fe05f8bc281e305d407840638472018a621c2232645310602482c5071a0be261fc57b1ed930f62648c3b8e721a424c6c4e90a7a11944c64c3989a212cc6a190f90f3121fe8e28d808a7713a436e853b10fd1d6e23e875a986f16547924bfb8ab2185c18184e9039a14925f6d119234611525e8c149232d2ef60c182bc8f4f18543d3495b84d216444ad4ba99c6248725cac4d31e3516ae2ca82650b5649a2599d0671c221eaa4c6c87f1bbd262e35a822e92f73b6c1a848e584da1dea46bc59b0c59233e274915090ff3f4438e4877880a013c77147e38212108a0aac10902a91f462838ffd0ef91f2e1df8f2a8f6302e43d0c4d31e21133e267836901711e7e2de8f450b0e163c6c9427981fa09e23cbc04d17791e4e5d68f228f07151c8d5477d84e20a0a2b5c35523f215aa3adc4030f96013417c82c30e8339d422c426184c2160237ec2730ef51bbe268840b0f851b8e18084588be306b43a48e050be2141a36ec4611bbd16ae0e081c50b2a3a020fcc1f90b551b061d38f428d7b05c40be46bb82e239e235cc27124291ac62e186308d5b14f43e8405f80be41aa353cf2306391a9600e8027023d1a8e013802b22e21ef417d46a1822e0444472469f809a3bf2347c7e310fe0424417468181b202e2054c6e90ca20c1405480648cd74b0c72d92628cd30ebc7cc456d81f243a22a7c7a70a9e4542156c56d0dba0ab2331c595265d191607a81428c83034c2e5c045013916fe6e68dd28b5f020410781cd18d515f60d58557227507ee1e2905083f307ec0f781f8801b0034851857d0aaa15245ca457da14615f45cd45ab83f607e40f681e117f516a62c6879e8afb140c85192088a570d9c2c140cb89fe032a266c0270036070a24fc4b9237112762ca82650bcd0d1e7ba86a68637491c149431789ee007489842b18b62317a130c20b0559097e18a906684a3166c124422192f621fa100c3c3017100460088c7d18d2088463c41f783aa22a44428461112507560ea91d710f50756237887683a313f48c441cf86aa0ac46a841c984e206b48b0820f215a0544141419985be0bcc218923c832f09dc08887cc831311946ef415782721a3a098c20f1a9d04be2458432825712ec1a4843281ff068c7d140cb86ce3c4a059c1b702360a4a057c59b200102b62d084ed0d61018e06a8047013e3654728405d871a340202dc0f5259d010606581f6802300446a082251a090046113822319f9003e0668f16801b3e9c7d4909f1619002e0249272800f002c61f805b186e001c0078e11187a0664975400b8022002c0068c390282009682d8148801b016c61b8041188a001c00780b31d46312c012800d17a202ec71a8dc50caa4ea40354041800e093470b4025801e02d40208e9e8023001c00780df1886093461f8041000e003c06f8c43049631041278c53049a30fc057805b186e00345e88011188e0094327938f271100960078f9d001a2f4406f8c430022311c19680bb00d50046003824b1882093c629824d1b1e30fa003c05b186e003c05d800d17a2001c056802500223e740958c3f0d464cb2012c12f188600345e881e9004a30fa008c007001a04bc00780e500ba312461d80ff188e016c61b8bd1026230fc031864f0cf238cc19f8dbd1ede10d428a80110f0101761d883af00b9018e61d8131187e016c61b800d17a204bc00780e51886001c07f8c470176018c19f80051b42235c28a8435264a37143c04131a46e00345e8812f1886003c05d931703aa195c35f812f1886001c07f8c47001e02ec6c78c5326f23142012c12f1886001c0068bd1004a46c2097c007015a016c61b800f017600345e880e3189604ac9c38c3e825703fc62383a90756313c629852f040103fe1da83b300bb49446294025831e00345e881d9004a16bc6214025801e038c9d88c4b18a60e9c2978c46800f001c61f8025008300345e88e112721009602d8c37004a04c4007802500b630dc0ba8c3900164d42012c007187e009400780bb001a2f4402880411c2900960058ba900f601f403c8c41189230e40cb8215218605242c7849f0c59001e2d4805b186e003c05d80251886001c32786550cae03fc34b86bf1876097c0b88ec0800f16a400780bb001a2f44031805d0006001a07fc67900b630dc007800b056e060c6228e3502550176007805b186e05c461d8f9d02f2313c05d800d17a201ac9b283372706311a003c025188616a402d8c37001e02ec05a800d17a201443a286671c2a4184327869f000e10d403581d1064e0c0c28a8323188d009602d8c37001e02ec0068bd101be30ec0b89386801f002c0128c4702ae01741e38c4f02f230dc09a8157004a311c02e83c7189e05e40078c3680bb00947538c46801f04bc62580ff004a311c02e8c3f001e00345e8844d08a63134627833709b2072438793ac82af0094623805f017200345e88051001e4e5c02e8c3f049a009462383c1189207a41e38c4f1f6a1ae40978c4b07923b4c629413182e230ea097c025188e0eec75340ff825e03fc625412f825e313c0128c4700be0eac6dd8c5281ff0094623805f0262314c1d880fe826304bc6278025188e017c6dd412f804a311c02f83a9075e312c07fce471891016e0058132804b002c02d80ad0049016e0068bd1001e4e5c02e8c3f049a)) (q (ReplayFast.packedGroup 6 0x1e6c8d182f5092a12d45ca852b09a24b4405c902d06c63dbc0c180911a861e5c0b6452b892a0bd425a91a30b2618b45508d931f96216c231848316061ec431a8b0b144214ac4e847b195ee273450c852b841e06b45e08f6d17710d9e268902d153d067e3cd85930b661e840cf82671bf21ec20cfc5930b660d9c0cf852a8c7718ec05080d50bc52a863cd84b70b6616247b885f7172a18c42bf80b9094a09a40c18c5720ae05a464885e2953f391c7254a9d8c163dc254ac4e90c2642ca506c40b0c6212dc09f92d11dc204cc2b990f908b923ee79684ac91ef167c90548df8bde481242dc85b1546254424a8a95153a41cc50681ab11be15046f58a9f0b6e174424248df9536254428687470e9e1d4c38f86dd152e134451f8631205a167c4678a9e90b74684550468b8b363b8224ac85b10920bd48d191bb20e6218c3cd91c30b26478424a88f7142e257c57781ab021213a43454495a38620e43f983fd11be472c50e8af5053e042424a8e6291bf237c5f588faa39713a41398615039a15046f491911d513ff67fe90a6a38b17fc13a82151a0946ee8d5886aa3631e6c13285930b66178c1f483e1017146ae31a8860a00b13b48024d9384ca094480e8191043a1e6c60782650bee164c2d98d9325ae178a8d4c4f7250d468e8d18868a34b12f496e51a38c6e21828d0c63715352c065808ff2a32f182c6075173889214da580cb010ea10b460cf82d1263145be824853689fb160c27e8d04a2bb38c412251318b1213dc63e93391b4644c41b64adb8c6a2baa4b2cadb0c6a2b522abc5570a7a2592898c02b226144ee2a589629ccf1e6c73351198f36472a5dec79b01724a845de4f6b87f6401a249c35507fa37ac22f90930e3a1c5c3b28ded24164644249464d86aa19348c88f6aa22f16f43cf8532976f2edc39f8da30f3d0b4616884a11e21444e88990411619444e31b863315f52c0e581863515e5306e2828273183543d627b85bd0b0d2a8e5518635153512a63cd8f2b095200b2876c6031d9b1e6c76650e9896a3b2a27ec4fd25c943462c492bea187134422b50c18f36045c92450ad8372166480850a383720922850cded1cdd427e08c84970c0210ca66ec5931f95335e08f8292984f13a48c94beb8a82309a5f0c54120f52f3e5e78cd717d6078c66e4bd997c2054c5ec5095874e0c12836c5991e49094604c8250a0d7346c0f88d58814b0294032506182e605f282dc5951f95416627b85bd0a7107d60fa8c08a0af060c91341c98e8e1d4436b86b70d9a0722820c63515f140063158fa8961340048208b970ab22c22820c54d0a822c0a800c96b133e14fc4d1494b8c1a18444a54fd58c66265a7e8c6351311345668a81ed18253eee3198fb58c6a265a29ac5ff0c02412429a4fb3809e3cba7d4d3190b093e9e24e85509f3b18dc5644f9984e609c45034103820645ca7cacf6103b13e1609d89f5039a0d546604f759d1e11627b0c4f5031e144a62ac3790ee52fbe5c1820f15712f5e5f78bd702a6053462a4b018d6e34fa2a8c551240e4284580856113393d7e5c990df167d05960a481649e9f0bec17b85970f55128625083c305a13d2e31a8b849e933c3c9ab85ad8756093c2e685ac9cd30e941bc83d71cd2021a7a2c6331ded3d0e819861e9e73180c795c413082200b278dc4bf0c593c5e232846f1309352603d807d1a913c3e1d585cd07b93c1627685a1190d3c061ce8f529df311ac4484ef7966222f2778c3411edd3b4e2c784ff04261602763d39d02593b061e292b69c7701e471d4e7f887203c26dcce7f0c3d1ea63d48db880ab014c02a8cac9d73010c17e405981b201640c24eb38816115a008c0110d0324ac31a893286d31f9c084883280b304e425b80d900b21a041b484ad095e36ec2fe85a90afe163c3248e6b22e53abe27b8ef0804b00940b24ea780f6092c33343f581c60fd2751d15b10d53a864ed863713c1250e4a3894f08de250a74fc47f1d424b2274ec5ff0a6515ae1ff813b0ad51f461e2904e8e6f14fc83d46df84260682346c5412025110623383ff09861102345c5410fa1125609d868b252e136c8ef86c288db2084415846d1049055636d86df0e361a3439b8dff02aa136c24a4e938f1e3992747c2c31c660c7a746c5bd1e893a2e27691509d0f0f141b647a9a4c21ea2345c13b252e1a2c0aa4e8585fe406a73cc0bd1fa9398e8368dfe9cbb22143f481091069394e7998de70281392e20584d119723cec22b4e47a04e112c79d8f729c83102c26885d125da1e6479d845d204e16f487c4e358b66174270cc5fb1c3138ce26a8f9e9c4f18d43198b5e9c4303f409a4e198c024e6a70bc141095d382e08081469c0718dc59541cf89860f3c0e740bf82de02fa3cfc4f70f3d376e0b7928286eb03341ba4dd1819a3a326e5c0c12635370e3068ec69b4f05c47474da580f64cca6cac0c72651364e2c490d098a3009c6284c4f83d2313a23fc3ad08fd1f2e07187ca8d0301643404d8f8b3641da6c0c0bd261d35be13292f283e700c40f94d41829a4b12682c589257933f62ca92688f3312cc3cc464182c21902645c1590c8931f62c48c8a98f3035c8dd4c6b80b24a8a62fc59524c9314e0748e8a84ab09547294c518036496a3d9c7b323c1313e12b8fb2989b0a849094a2d854228b2625c55521e931260698f52988f) (ReplayFast.packedGroup 6 0x10cc2048a0ca5072bfc3e752738b363c9a936c473114d48f616f827512c5356e06b82449843182491e4c1d983a30841998d5aa20f035c8834c75841e020463a41bf9ec206fa583c63514fd155631986350aaa2c1a934c59720ed49962078a0ca4b7048400347978bbe4c4c29b45559f2215522b0d29702121e5c365455586ce15542b08cd8a4b3149c77a85c106d9428e919811ea0cf13bc83390278586453279ec5df2232178278bc7b92311375626884b3204d2c1e57c8561132d26862688f3c813702d404d47c18f82220a4aad0930ff524c64aa89308ab7166485145498a9218646ea89690a962c1a2a4c5610ab615244d049759e2e25d27afc4731ebd1cbe7df872f07e548ee276856aa46f2b442f352278c6a2312554caa908d22aaa904d1070489442e2ff910a917f31dc45f5195a32a152c2b08864a32b1fcc2a488008f7b0b743de510ba32a144a869d079206f42ec7ae849c9fbf3f7c2f347a989e61ea27efc3e91e970f8405c4d51893a0e4c801495f92be442c5974b638056007c0e14b4396c62e047bc8b4295fb2bf46a8854b19b137de201845c9aa318d45c04c4ba1320f0c57f4afd8c6a476a2abcc4b0aae312c57e4aff880a12cc57bce1701ea12ba579d23b1e762ec2576c63519fd24e6494893895d718243014add8c1210143014ad187c62b3e1f580b892eb25d42348978959b18d41144a9b86a243dc6d84a5388d61fe24b1c11b12c5293e161914a949314dc29983c725391e2e121878b048928fe2ca808d036e091a50dc04d0865281631585e08b7316e44e7c3130a6d26d631a8b8a92cf229c234889092c70454016495f88ca21f2473c6331e95218e2068d8a90bf03d408f476587fa3f7c73245f58b2641da24fc5930f490d9e1b391a32376127c1b391bb234617d442f88630fe6257c3b281c1172a2a8c20286091bd6239c2db8df520922f7a473c4b3080a182472990af095d218e8dd83671fd60d9c8d191bb093e46ec311829d0bea1d9442f895f11ce1fcc431880f1042489c13791f310cd257e8d1801923752546139849891cf28fc4da88e7140a293c5268a4914aa09c424cc20f0931217e83991ba8f17011c0e2476586ce468c8dd85f50eca16543d9886300321fcc432854124111d962ca849f0c12451413282a91b5241e4216878b1b9a374c14a80d3226606c476782448beb468c1b386092376470c61b925b038217d42028b951bee2a8c81487f32092096a2fac367234630dc8dd91c324b6182425d8f710eb6258c4e78c37101e20844a8895f225e09bc36486cd0eca219c2fa8a9715ba3f9456645f589d6185c2fa83ff10bd257e51f8a4f149a292452a923712b33f9481b8d5092a306b44a8895f12ce49644ac49cfa34646ec8e18367186e12ec3ad86091ee2496c4b18a9b139a2bac57b8cff24b22b3a4b1c9cf12c6294c5768af315fe286c5708ad1225e130c8698d50a4b70aa408c8da9084a37da168c5b30b120b4247bc27f0d921d9447b90ba9bf309a46fc4de989860ffc6f4525989d63f9489e8762a4a713ac928d13d0db5492e1078cc8a493035c24e5247835a0a84356513b841e433227ec13b07fe13f26f7c26f0d592bf689d8afc89330d541ff813b1bde12628fcc04f11f913f68fc8fe485a30b4427e524390720a8c3f9523f8e8e1d7c8db523d8806362a91bca4d0986293a91ac2871f192a7e2688a9e89ab135405c5227834e06a450d521d84e246b274fc4911d3d484e21f8e9ea413218c41088391fe2219a903c9690c6e25828f0c2b70c4537de25d86090c5a37dc0b6804905f23e0416382bd05522eb26fbd30b097618240c1920702d637dc0a4916989a602e26fbc6090c6202e48b485c10b8647846f18df6a40f060c3168049047e0be416382b7052a2eb2358c4d50d6148160a4816a9e23135478851f1a5a215cc2e851ef85560af28f0c7990291477e96885d1078a42ba8ebc9690c6625aa8e5d30505f100360068d68a3430a1c7d951378d4a0a4a859cb470171427631a8a189e7318cc57340a181aa02823cdc79b1e713cae3cd8f2a97871e6c5e14e858f363a12267c79b099d0c6e3cd831a84031e6c10046a38f361a8a2b6c79b0ad91a863cd86a083331e6c0cc400b8f36002a7c6c79b1f1940d63cd92d2802b1e6c00a501b8f3647ba7d7c79b21391ee63cd87b89f231e6c94c4f6f8f3644da0e3c79b038d3d763cd92909eb31e6c9504f478f364a3a796c79b24953ac63cd92729cc71e6c81a4e478f3648d26f2c79b248d36ee3cd923e9b371e6c91e43df8f360f7a6ccc79b23e1362e3cd8f908f7b1e6c3de4d898f36406a648c79b1f5d099e3cd826698af1e6c7ae4bc18f363d625dcc79b1e8d2c0e3cd8dba95bf1e6c7584aa38f363792506c79b1b3125963cd8d9a81731e6c05c402d8f3600b247ec79b1b11216e3cd8d8a8f6316543d947558eaa4542295c7610ea912562c487b28827166c7e543678a5612548d1836722362e54302840b09a238d48168413153e12c425a877fa1f20dbc22e80290265104e0a084131ca514ae8d18367092a470c88d84d114190d9e4b2849505ea12d48d1852b06ce12548d182f50a56067c25a85931f96216c581877f15d22bec58588fd14420fec275827102123de438b86470c2e295a3bfc63515be2bdc50c83fb0c1e13ac13892d90efe1e5e38f8c5a8a57))) (q (q (ReplayFast.packedGroup 6 0x30461c98f20980f17742ed8385178a300c80b81f118210e161c290bc98072f14630432b98060cac60353cb87260bd29d6c63512554de60258dc10c062f0c27981c2a3d3075c93d485d90ba121498a8d7f917624c63198635171d236e44088ad2332226a43ed1e905f5217642e903d275a1864231848920520d6c0398075226e006c06c80db043a0504504824118ee236a42ed3ad0c32118c244887d26622174498860b0b324de43624931959a086c6a781d724f618cc498485da75a1864244846310fa14447e581b9037a4cc456682171a9e35fc9218f430f121c648788ddf10b935fe9e482dd07260e243b88d77229635fa9e4c2f707da4f1e16187709aff15a46bf487da75a18642318acd09124f1c5ba829d1e861e243a487191fc621f29e3c3670c16013c17a82fb00560b0c0e187710726235a445c029003e047a43ec87d1bbe222a9bcd28b00920e7446093791e410a9e1538d68a78b1ef41f642a7996634dc14b82a6a78726a49e0c63713314ef60e1802b032a45326c8ca030c6e27e268aca3b11792f1668a8bc49a7734ec81a4bc5a77a07bc5e24d3b858a06d417d4205840a07b4698832d1a69345610281ed1a2a34ec2b48d32980b4d8c31883c71b21001e0198031000d2f165e28c04830303140c053bf809a013c14a53bd985a304c2b48c34949f4eb48398a4ea777038c13553b9885e4e12233c8a908ce224a941d02906b60a52527c48b24ee4a0c52793b6a507122c93b8631276e36f41e3928309ad4ede3b883ed20870e54793500b816a37348054c239c22075c14790430529307660e8c231ace0cb46af53b58bfe13e427d93b392c60a429d8c97306aa263a2a2c54513454eb69d682a9117a0aa451d53af890a36a29d6c485275636a451d53ab9b5222f29d4c20f13c5435694690d4a7470f3c59550d587ea435415e539d8c1614e46c88e110c020a3a802c27320094e5e839937197423d7e31b8b9096eb4dc414a4ad9a1be3d7c56c4917922e04ec5ba5361a6c21f3a520ce5f1481430e20590c2a72b3dec5c451c1896a2682472c61f0f1213ac47291c0a2db45b422d530189da0ff498052218b324882164d2d121f2350a133c267059202e29c8c2a311bd309662d8b58983f0b7c1798d9a9823307c612856918214e3e0648064a71b06e4976828ea37b13ac3a4877b1fe609b48de431b83620c6a9c5c2e3097d1ef616e8a0d0f794e262cc8fca8f9b065c3e682751b114e1e02f92caa70b4d241485383835644829c0c31926ff1234908537d891a4b2a758c2df1cc502be75880aea6f713b437e4fb3a47204647d953799c32090a1b4c36911054dd6965830d1bc9499e2438d689e5b166428985ff1e59461e2c89003230e12f49334f2da30e3cb29b9c1971d0937e631a8a348f5313bc3d44b098b2637e22abc55716113c3e0678f0e9d1f3a3c9064c43817a310a783c0cd1e0d05fe066817e8d830314360509f8976427a628c02918a1153e30a854e9c2b014470a457d854a15f239dc1770e75314e0198c5290ef182443b46a3803a1a8a007c173001d1a6e069869a9e0f0e9c783417f82e605fa731ce6325894dc60268f08a6df4bc49498134a6b3046483a52af89d60fec95791c095532aa4232884a989717fc9ac8de4824f2bfc1b7812718954dae02682fca337182c059919aa6d30ba416b90210c164b5c6cd84291b154d9618a840308f648429b1c5c301712ee62db902d177217927afc6191ebd4d86170848aa6bf0fec13987b4a6b30c6429c5357834614329aac60b00be362a9a8c091212d4d2616d9338a67b0ffc37e533985de379299bc47304510a9e6a78d69054e34da081c62b0c0648cc08153339bfe2d428fbd1f711414cc60da9136a65b09cc8af53298c6a2a127bfc8450546201242dc2391efd14d631a88a6859b00ac166885a861f182c29a830f1bc94c3e420846f1075297e52f930f14c5297e237846914bd3ed6542846f14cd2b363198acd0aaa26d42a58fb4a64b18d451c528d877a4a32991c26f252d183e307861114dd29ce307861114e54c6e17f8fd383ae097a522c26f14893a7630090491d390f8e1f583e31fa54c5e308860d15114c3e2328a6c9fa716541338fae8bf717ec29a4cb787c616ec2f24c178a7a222a5e4c4ed1fa526ee5a390b3030636624b7c45706821172464c8c9125e02044b745b99376305c5e48cb68aab155497a85b8a60b45fc4ad80b8a5eb256c7a392f4a6030d5489d52f99546179297bcb3b0ac22d6a57ec191226d16e62dc8afc94e3183453852f58b22177c2f083e315454bb613a82771b11335e0158029003e070c66b45b98b721552975c4bb25a54b7608c92d985224b5e17482d71bc94b4e18a847b08061d048f350c7a18e1fb2896c40b027e44b269fc1eb1a7d4b3e014840d24214b2e300827724214b161478295022e379295fd0c11bca0a422dcc7b30b6e189c56885e515460c4c2dc8c8d20913d260678f48a57b012c0164ff7851e0a442668ff68e4716dc56885e5056a2a8c39185b8a26f09d489b52bb940a179c95ccf5d05794ade31a88e8a5470c4c26b52a195a2179294ec2f11e5944ee139913a94e3183c3088a70a53318d45c45209a412090a94bc1091fc1465631a8a368aab15548ca529183ae4532947c0d304894a266ad9240a50f0bcc16f802c881312ec08c82df213e) (ReplayFast.packedGroup 6 0x3e4375802b003a182c6cd843108521f2c7728925872a18b23e5c42918f203e4375802b003a366c21782ff2776293c3e587d50c663be23eacc851ab2343c61982271e3e1faa214c6eb04ea03e4015801d1b3610bc3b8920d0c1610a48a046eb8dd60d9c07c800d0dd61f5402788fd050e248e305850f0c052166434885907a621823eac0f920424a1c1b346eb81f2003437587d5009e0a3447e84f3086612e475693b68fab03e481084f30faa48343b88923005a0bbc1f6492389e603e449687d581f21f5400f811b052617fc94847d589e603e4810802d0586249a2dccbd703c616e2375c6eb0f972b3452746eb81f2003416f82f312c6366c28882ed05521bac14b83ed019635e2375c0f908563f2a2dac601080e258c14944f3801a0aa4245400da5060032244d3bf0b69119e54383218c6e2a4a065c489114e0f44436400d801a03e430580cb052a0c841c2c4311ee10c8607c80cb052a0a3c13a860126de003413d90731ada15441b3842f064224940fc8923042a0a9a190c29502360a3c279892e8197003407c860b019616247b8842708620a442ff827704ea40d48698fa88197003407c804f08ce294c311804f064247ac2a884cd16c6070c84d858d01963b342c28385052e0d9c6ce86ea88cf03e4311804f037206c423387cb0aa21f54148829707da0d9c02f86eb8dd630ca233c0f9085e06e40d8855108ce0a5c1f682f918660b0c3758366924b182c824432b865630022dfd24310d504c67288e3c801b03e4305800d051e0a5413a811b074204c476c842f058648f421883670ee217742df82bc826303e4006828f04ea0a5408d8131074248f421882db0b3a3f2a006c00d01f23b64098804f14a647aa006c51b01f22b7c492813104f6013c52982970aae1334006909b1d7a30cc69b81ed026a0a9a56fc51b1b510a5e14b8ea2924b04c407c804f124a294e0da82df0741249675e93bc8643013c2178f2e826303e41908131124a24be1478275052a046c1d0851b215a0d9c496d20d124f0b6c1f68770924b03e41908295023613cc147492394a6201a42ec6331efd0c860d8832104ca165483c8dcd030a315c07082451d9e178a190c321036e06c40dc80f90f9648341b3877107da1f5616d83a08f97188c2454321864203e40d881b70b6b0b141d0cde527650c8686983a1064206dc0dc859b05f20b0c1f687e50a3741cc2454489879e0f544394321836e06c407c832121aa122414884f380be17ea244c1b7036206e4244846785b6258a190c48b0642373462b821d04890e860d880f904ca3944311848b08ce0e8414881d70bfe409c2fd43a1847606dc0dc84310742122617c82c30fc9119e1f687cb26260b6c60693b2852f456c2334255852e09521c2cdbd2296161a0ffc1ff0a3614746b041ff9a3e146469540f9a4ee03e40ff90d1070a0ad45ba438581f2182c0ff8f710b1212241c282bb140a179c2da83931ba50e1624480f903fe16241c28e4f0bcd122607c860b03fe3dc42c48489057a179c143804f1821122615a838583fe03e42d981ff04ca03e42c482310a4e16042ff8ff683ff41cc24481ff08c603e46b68551226e47a43ed432b9a3e0cb469141ef840a07bc19541ff81f221741c281ff08c613cc15d84890aa230cc6ac87db03d2384469b41ff81f207fc85681b50fa907fe1c2846309e612242a88d6918661f6c0ff82b91ab11f6e7dd880689e70e1407c860b09e60a3414387db10bb06d40dc87d5842a162c278860b0fa91f6e23184890aa233a4653930902a632140238efc89e713cc15e80f90b1613c430582310fab3bd48478c5889e713cc9b7838508c6154461982bd1ad209ec1188e11054e07b469b44f389120e1615493ae86430aa415e40f990ba03e4190903d19fa44dc941902900ea0aa4149826901b212242318f330436282463b87d486430c8442e838509e6393c7b144f390ba0e143ed885d05ea164c1c98fca870b217407c91370642075c15d84f30b224042190c85d01f244dc0eb832109e60e143edc7db0bcd0e1642e80f920e61224231913703ae317c19084f304360bd41c28cdc89e741cc491885c864303e4839848910ba45e493a9003241a17fc2798293252a0e4c190492389120d9c491877105ea0b0c906859322961e5a491c60b279617720fac1f51a5a2fe40f48d0283eb346c0fa8cf4873320043f887f910061ff43f787fb09da09cc220435b86b624bc276892c870b31e41c98c77253e0a4c7998a090fa90d6e4998927124624844928a7126bd04c66b78e19051d03e61ad885d01f20e142428131050e0aec1cc85e51ec6335c8a587e58ee20d9a098c0f9070a121442e83990fca16447fb827503860d9c00f81310ee11f961cc80f910ba0ae42f347db8b260bd21ccce4f01f10e1607c903710b904c66e6831c81f3217407c82a9050e1224098838507323d8c2f28cd722960c821ccc85d01f204c41c282870c16013c43e8c1120050e1624e81b1036e165482d821d048a0e6488043218ee246ea098c2b501f303e442e9079057a0a447288e191e66188c244846314121fa43f287db0faa155409840f990ba0a34025932b20f20a2c7fb811f005203d407c84850c46400c70890bd06420e143b887f310ca21ac80a8838870b09a456f838509623d2c25f50bd90ba0a3414590791f223fda630c4eb0ad5)) (q (ReplayFast.packedGroup 6 0x9425e82a901f2182c04d848d1d220a1c1779197099a406c92781af073e0e2c14b41af80221e94012409b8552009400884bd19ba154407c935920e2356461982f9232e026c305827b1a1e0a4c0d786012632353a17cd3590c160a2434f41999b761444792409583723cb2012c09501f2066407c82a9002202546dd848d05f20a4c6ee92cb00be012415b802485f336ec6ee860b022e0a2478b9294812b0adc04a42978f32481204ac3d500220a5c17a930b023205b40b3809505f20b0c79f80f9209637da1eac41307aa004417a859d1e49104e00882f50826163c792441380220a5c17a930b01f204648f591850526104c90291f1265d104e2ff82f508064c2c3058c411f5247c40a443d580220a5c17a930b01f2046482d8a9d07a9101e31a89f487ab46148ef814886e74554014837280230ad400842879d2212349a4829283d710bc94f4199850e143c351418fa762269a008c2b70021026e027887c80230664008828d050e0aa407c860b031e06f40da81b90b2e0bb416e8407091a41c47e08fdf082615240f5922f06660f542dc8baf01360c7a2dccd53100d0f562a4922f100e0e741ea41eb983230240f58806882730cc6ac8d3703d2146a0c7c01103320a1c15480f90c16063c246842b009e100c2098dbf0385063e0088199051a03e43d185b90036063a2dcc2a9033203e4008828d0f4641c4708843502661aec2a88c331ab2329c69b8ce9196639640b885b88d77164c2f383e921651a8e30586032312499233acee70ee116e6714926a8a8b15144d443d587260f52214c4f705e10e4e5ec8bc683330aa41c9848d0332004407c82f5037a10a42c88f63200617841df84bf0c5e48945d88f3b218510ce0da840789de0bc21c9c011072603e4143840312450f562a6891a87270044143860b26163b947c6419983320044143860b05ea06f479042f18f6e218c016419980220a1c07c860b08060664278860283330044143919b23d5051e27b902a80230aa407c8011028e0bb424691370b2e0b741788de5005a0a4c07987a90a25051e07c814705260aa40089349091a4b2c838827506ee075c0fa805f009206642a88c85186635646878d37017a089c3b9824d1c9906662c98fcb0726179a0a3c04d028e047c0c7c02905f5051e81080f9080601341548e91031d004615b82a9080e051c2468c1f080e0a4c13a81d704b6101c14981470552123421583671e6609dc09982750332155c00883ed07a230c46858ce719623294667803507a9004682d9019002106660a382a9091a101c1b382931e6609d40eb80f90332012421983ed0aa20f446188ce719063bec6674433880e0a4c13a81d70bfe16dc2994199852609dc09981991b350f560a686ba87a30f441e783d512e10f464cb83d112d9066662583190c5e37da0a3c60b0552101c149814720e2180482481f50a35051e07c840705264b2c13a82770bfe1804154860b0f9e10cc0a38da30c56066402f82c303ae0d9c02482491f52086c15b813325c6498433a81f5266e16e45dd881a8b7316e43f446758cea4cdc4034675941222fa2efc80708e61ff2203c2a91d22101a008c2150021101e94f811b204203e4201818f8512182c6c584031cea3dd207cc0f9001a40a40398075207a006c0c1802481f341cc2459315001a101c07c818f05ba398a0c7c5df009e003420380f90cea04649c240f98bbe0a34006840701f2465c5fb804f10fa0d9c02784bd05b610cc72385fd031e453490693b68ceb0bec1b382c30ee20e543d245df801a101c2ef85972539177e006909f08c61a8c07c855123d2146e9a68806880f003428d840901f2101c0278429a792444a203c00d0a36102423180f908524efc9e484068853003428d84091bba04d423180f9029609ec1f691132792045c214451b852e0bd47728119213e47e421944f3900a18dc3fe4429819630bc6578d09194600d4074810b0ce619d434a86551b4e4e4c67282bb1aa9101e4358acd248635a21cccb0d15a60f4c57d40f98a364c5407c82c322960c741e38630852f12ec25e82f481f3003407c9003052e046484f86eb08650a5e8018cdd05e903e6006862b097612dc25e917105ea03e40dc82651ade49c4953821c81f3003425d84bd05ea45c423184b70c56182c7c880f9052e3844733821707323d8c2ef82691e8d0e6620382692376176c1cc8c0711763e944594407a572281214bc00d097612f417a80f90c56404207cc00d097612f46ee84b7052e0a3407c91bb0ee23a640b240f9897a18ac15d80f8852f003425d84bd05ea49d42ff918681f3060c920400da4ee0034154848b052e013c006828d085203e42798433080e3b6480182f889e703e4213800d052e0a1c214828d0f9e12e427985b585be283409b8145020913ce77291eb217612741328c791d9e3fb214bc0f9001a10a4154860b09160a5c76c84f30b6a1f2c21990031f96416c4b190190586075c3f285d90bba14dc2ab87d48f9703e400684290552122c27985b50c1618ac259843103320a4c1b389250ee20b0c3e5492586ce17fc14b848b18f24c4c6ce8cfd0bf63ea40ed855724f60e623e5ceed2296177a375c407009e3b6417c44f39db200740158ee51b3610c480144298852003415491ba885303e4375802b0c1610a40da8195031e3b9425c84f3229a483449287708853) (q (ReplayFast.packedGroup 6 0x1e2431a87490e620aec7f9939485772c645ac8b8316da2ae43f2890e837b06d40de88fd0b690816148829303460a7415d899b040a0c643e542bb826e0a4c0a281b5037a23f408282ba815b26645c68ac104b202b23f2c13b1fad0bee30582fb05a20a4c14881a30f7a1f9418c82048fcb266c14e82050f9729c4319861f0f1218d43a48997170a2e2c85389f68f7b0b9c008412f836a06f447e82e7025d1ea60a491848f4b40849b247a384e6185c8e747718f9e4da424546eb8c1610149b0914112c51aee45b88bd152a224a351c91b16ce2dec7378b8c8d3f24645bb8b651cde2e1a33ad21b12f517ee562891b16ce2dec5478b2712a227fa2efcb6716961b745c642f985f22e622dfcb2317322b0c48c8a8d16ee27ec4a88b648b73049c8228afe8b0f103c6f3456d8ada211a2baca47151a26fc53e8fe5152115b642b82730a8915a6107835521dd15262858fa309d22e722a2c847116e224c4428615184d148645e8875116e224c44f88a911760ffc2618f048a1f2e845958a9316d6280c48f8b7f12a22b2227ec5750341032e0658858804700d4011448998b64cca0f7c1ef12c510ce76684330c0600ac20a44339d9a00b4822924c88270ff499f440d880a12cc08c8af687eb100c3058289022a046c87643d58966392c23d8a9e85a316cc168863087a313a437e43a18b1a3c9a1ccd0e70a090d9618a92ca828f11ec18a92cb028d0c66319896682cf3cfc0b342fb89723b2a17ccac3041e27ea178cb4d27522ac2177c3fb267d0b6e5d18242855308547894297a002385a143cd830731095645d87e91126227c42b88b110ea13f440d423b8c6608ea120c6330a6908ee44888b5110626344574205917a06de31b8b6115822a1c5c38b73171a09cc0db41ef86d62bfa0dbc3ff152903e630584d10ba23cac5d8836b0aee379430140af963a11bc589409b8c6e2dca02fc5ff0b8218c41e1858680530a3c14a801126ea11ec7844011a4ee004200fc2410492163c9cd40118136004407c805f137642b400886230022026c02f802503de007c1024025a58a06c40db92be803f004404d802506ce017c07c802b0052007c11d901d015e3d741b2821c847710340158551086a182c1f682f5023212241618291183a0a1c9668df717ce0f443178d7b196234d46ba82551ae1081600882bc83df017c04d80110c16303c17a923904763c9202fc09b002203e44dd80110c46017a0d7cb89132a0734541405f8136004402f8e63005203e44b287bd00524f1400f809b00223ac407c9071091a06bc33a82ee835f00a49c0405f80be06bc04d801103de0a4408b887c83df017c0f5c28b234106be04d80111f650446311848c80bf004404d828f052a044491c80f90c46180402f937e81370044311809b035e164c0f58011257633720f5c1ef00220bec0d7801104ca07bc07c81eb052e08120d7c1ef03d6004415482fb002206bc02582c31d2e0c7c0dc900a855307bc00882fb01f207bc0f582a900960a2c74b860b086506be00880f9051e18040d7429785160a5c7fb42a98022081214bc28b0c1625949bc860301e612343d441ef81f207ac008829705220a3c02586a503dd0a5e9be80f883df15b4246874083d7026c00881eb040a0bec07c81ef0972337408d811505b60c7c82a81b12015081602f828e83df0c649da9339205507ae04d8011270a004404d811501f2100c9dc921081370044311809a835f1234784801f24c239d422b409b835e026c00881eb052e0bc414a829104ee017c1188e5103b60bd40de81b922ae34ec77a85c503de48bc9038c03160a2c2c80a8a5483df0fb460e83ed055207bc1028bc5186230b46158bdb186a302c1bc852116490aa61f683d107aa320c6a68d75055235ea178c1eb253d0bbe91785bf1ad10a5e0f58011052e0a5417c8290852f03e4305829709de0bbc025828b036a0bc2177c1eb002203e4147828725290aa62b488c8852f0bd40f5c01103d60a4402f801103d60a541488277057606bc07c84030c1647ac908823b212107ae00880f9023604540f587b9247a1a8c14741eb81f207ac13a829683d7026c0d7811b022a0aa4008860b051e07ac17781b11e464152177d15716c60c7a0f5c09b07da07ac3f242a980220bbc15442fb80be0a42177c0f902360454177828b18410bbe00880f9051e09d41438962835f06bc04d801105de0a5417d8fc117ce0bd40de83a087ab15242a243a187da123433a91d685f700441778291052a06bc17cc27704ea180407c848d24220bd418c81bd00590bbe0d7929e849b18bc0998df6835f026c1f6801101f206bc14a829104ea0bbc10f81b91f4e06dc1b383a1050e3f045f383d11aae34d46188ca5049a031c73990b685df00441488277052a47ac15dc2df14190aa6148805f0bf506be0d7827501f20a5e4b182c3022a100c2179210850f0c642fd41af822a046c04d83ed002203e414781af03723e9c6108fc117ce0d9c1e885df085e35e20d7c011051e045407c84030c164de204dc09b0022188a02fd3bf00bd026e04d848d002203e421581eb2006416c8f682948137004407c8025277e026c9c3829081374a7c20181150e824d547ba40259cea4a4c0994011804a00445fb8025002212f466e82a90c16026c15d862d181e0d9c8ab83f5073e425c08c81171d224f1c17d409b8022) (ReplayFast.packedGroup 6 0x12642a28acd14e2349430f856d0f12275c3bd91bd13f909560fb8acd14e20a7430f87890e924d3427e8488831309d42ff860b05520e24765405f815a017c0c481c383ee0bea0c4c04b04ea06240e1821b015a017c3058601259a09dc43b84b31c2e0d4c40388b10b7e206a0f7c2f113dd062602f8189015a09520c4c05f015a012c8e2818903dd017e02580ad00be070c14b81f7070a29c445f8583091318d44504297a5ae00420e1c011015a012c13b82750bfe180430591c50f420a5c4cd92fb06d600b496b848703ee406487b8cd31d723efc3ea405f815a012c136805f031229c40fb8489070a070a2a2c2a3101512661c284dc891329c41c286808313004496b804a80bf012c13a821500be02b48e2860b0c024b347dd84890172062414581f901b6079a244c04b238a02b414e8596883b278495789e685e3278c4ea89ff14020a562a0864c83df09b444f88b123fa151496f880703521aea0e1cacd0c3e1e243c38749038607bc4b289d70c8e13ac4fe41ef83523fcc46d41c383de070c4ee41ef912e0ff432388ad09da22aa0e1cb351622240c5978aad09322d120c4d1a1052902b6025827704ea3624008404b83de0044056804b1db20b8c7fb404b815a07bc0c4828f009621e45b1936a824f278c17891091629012e05681ef03120a3c0258011022a3eb42448b63038606546828127083a09522aac5751ece429a20ec1ef051e00440c4804b015a04542448b631f5a070c0ca8d05024e068c2aa81ef051e3eb405681890096004408a8489038606546828b63024e21cc1c2c63502631ff41518840815b07bc2dc8ff7026216e40c481ef051e068c0839269070a16bc20e8ef7015a1f2a20ed0f126e22d5c056841d16fe2e4c5648b6b123e428438b45af94e218d4319893121e240c43528abf17162d548024385a4d20a3c025860b09e248cc1c241318b7207bc7fb85b903de062414781310096068c708872f0bf61a7c7b685af27851f2e5b48b9108c22d322d7c1b726e202b45018ac9173e2a4c2d7891e8bf712fc7e5858b0a1e17ec7af472f8b7206240838a7110ba3d14566861f0f121c64352ce2718b643c234fc69f051d16e600882e1031207bc14785b520161cbc2dc8b63064a40fa2dcc1ef03120a3c08a804b0c1606d447e93788b6b39ac56b459786321f2a244c1b51b1110ce2c58f94870b165c305843283df0624431801103de0e142fa84890b6a16e40fb82d7024d16e614681070b721a94243821b100e22c444589e313fe27a450085411ce1222e0d4885719f6083c45d45b98c1616e22dfc1a9117613ac42b820f0ae233ac3b187690e961adc69f8ff28b6b0e142fa8489053a041c5388acd0b6a07dc30f87890e921c6445f888b09fb16fc27e488b968618d461291388b6b0e142fa8489081a0b14093458389ba13f631a881489bb2b3430f87890e9206a48538ff3253112262c4932f09f90e16008828d053a041c1c28ed90b260f9424381f70b06122440d8807116206a468488a909ba13946868cd51b9a135a244c1f714e22b3430f87890e921c642da84890b7e18d44f58dff13b516fe0d490a71fe622ca244cb43091218d489c45b594e22b3430f87890e3218d44bc8c5b1309160e2d982b50bc50e160ed828d053a182c1c2848703ee0b444458582870b182c493838504a9160e40d85bf0b0606a42da4927851a076c14e860b14e210bc1c28681111615548fb81a910272054234881291170a745388681159a077a340c6810ffa11a43fc42bb8c6a0aea340cacd0c3e1e243b0868119b218d44ca896d12a63f944c441ef8312218c14681db133607bc24381f70fb6077e69b8d0f24f6077c7308d5883df07bc11dc2e1002107be4318189051a076c11d81ef09fb222c9b541efa042046c206932f0b3a07bc76684fc8477218c49381f704760bea493c18910c6266c1468645124e201c496881a924f25d40c486450236218c3b5899b051a3eec47383191a1e249c6428cd1035239ac6d88ce9016a037426b814f165a23524bac42f03111f2e4cd87ca92e306a42a4496591be27624a8c90d01022c5a497cf671fc908ee431823a925b22c43f48857113e06a409d8cba924f076c93d486380224bd443149158c6e2e322fdc50f0bf613b42d081b70c6e24545b08ac10ad62dca492c461150d160e2c189329247076497e819b1a0923264ba8999130e11844c048bf8c6a221e4c8897923b6237a43ec6cf0f4d160e4c789a7119a261c4a7895712a225ca0c4c1890526218c2fa858310f22d8c6694879a5ea0042431c2411a2902b631b80ad13f11a7e0da860b09e21e6a2c1c01105ce21da0dec637122906de7018b1e83130a44149829d034606f40db818910c63eb40fb887319ba160c45d889f110a424c8728717158637b434f48738346182c16885b490db2e742a089a68313068c14e8a7110c607dc566861f0f121d2438c8acd0312424c28686351671160e1c4858290c700449c590028313221c0c488788adb26dc0e689ec836f0a4c0d18241117a06dc14981bd048215b417180108adb206c45e81a30c1612fc316858b272e18dc05642fb8ada22c2102c931113a0d5443941bd85220a4c0d1829d05f6081476c81bd0b6a155412a4859827633022aac55523ee1f9631a88a51fe61d1c3af884d102a21b47f288948b6b095453885550c3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c0458e44e7836a1ef489b4415881613442e885c51c660f143b3440d8022182c2c584f11f9612fc20592ed0c05012e09d8cc6801b003402584150b6e17ea0c4cab315822ac4561840d03122b1a20ac241001a145445e8637268910364ab8ac90aa62b0a1b1c63314e60c6631a8fbb206243c49c88b8483d707ac42642ef86322b34473863314e6160c31a89312062389c3c48abf16e213ac99e4299a5fa1cfa025c00d00221c8c02582ef06c6003420a840d053107d60fa881a882b0d8c1778415083b4f0c458881b117a07d445d4415801a051417783630022012c30584ef05c60bac187850f0146180c16684150522121c0fb82b7141206f21b1c04b05de00341b1840d159a24c40fb863314e63dfc31a90f11c4e2e141fd88e4881b004430584ef05d60c3c998879a861f0bac187436386c6004400682e305d6028c2778145159a012c305848703ee428c6688c85194e0544983436385de2b3402583630c6629cc7bf8b311172187c3c487870e9222bc7f981a908390d8e1778acd009618cc8198f7f166222e44bf899d0ad62392177c0110096003430584f70b7a4cec05984d70b520bbc87a84a120921cfa177c2151f5a44da0e5c5270f8e4bf49cc40b38b7a13dc059404b801a012c2db801115a2179415a8aa318464ed418985388097072c025801105ce0a6645888bd100e206c9cb81f58aa606a412c8b0104a9072e0068011039616dc56885e5056a2a8c9da83132739072e006804b00220b9c08d81f50b3e18c426b900b06260a7481883190c2207d42cf88e7159a160c3c487870e921b3c24c82730532072c29c84e70bfe13ec27c850712c646fa0fad031063218444738acd0b061e243b084990c6a18cc4988fef13ed046e43b932f0ee210342ce811b06c63794375404b801a13dc2de80110c62012c26b80b386260f0c3cf853880974b5c56e400d809602cc00681f520b6165413282ef0bf6167c29d81f70d02156c45882f10b7229a453a8a8f15220fec2a090068b7309cc2dc84eb0bbe15045b391931695177e95587550e3a177a2dccb4d16d22e7443683fb0b711a06178899f129e255c13986808b7307342748ea88ab71cc4561453b809607d482d82650bf6167c1778595001a02cc29d81f714e22b342c1878d0ab615d49558b068b070e1430f45758c6a2a0a2adcacd14e20a8c30f878d0eb2156c9558e8b1155156e5388acd0546220446f88ac8a77012c0fa905b05de003427e857519b10bbe132801112b63c042ad41f5801a160c0fa82ef14d229d45478a87152614ec54642ef801a160c0fa854513360bc42d782ef0b7114ae80f852b0f051a8e13981cd09da3aa42d088bc8b07003490f9031001a1f6c56681f521e229c4151858283eb1f6c008800d0166012c2cc81b9271a121c0fb81db26624a2c71682b503e915ae1fe9202857713b437e86330f122cc47a1418987f61184803400d8166012c00682bb0e5e416c2ca8ed9096609942fd88b10b3e062439887350d4629d454788f11522297453e8fa10ad51cd6436854109d6246c5b38b270ad62dea351c73111761d5495587350d451cc65628a47158e15043aa4189933206244ab472f8576345235dcb8d0c6e2e7a15dc04b001a02cc53892730d76165433182650bf6167c34f872f05761cc431a8a77150629b44748c6114b11cc61398635159a1cc445284eb0ef21d545b783ff16b51d5627592ad0ea91cc63ac92ab119e2e2215dca7105762a2c53c8a5b11d62a2491d8a6e857747dc56682a30c3e1e2439882ba8e5f1ffc31a8989132a23144b68c6113091aee0068319206229c434f88e71f76076c09b86350d7618cc5c546bb959a0a8c30f878d0eb21e2427481cd0dfa370c656843d1c4d1a7e31a884c8167012c05985b30bf51a064d189871302232461345fb80be00422dfc63514c5165e31a89468aeb18d44c2898d132513f631a897884ef4e444a940b3809602cc13b899b09fa0bc42cb85bf0bf60bbc2ba8a6885df09cc77b90f10c6e2e341778b608bf743ec5a445bf8b2e13f4178804b016609dc23385b984e643c42d785b9173e309c5b545b98c6e2e346138b608b5f2e1c31b8b9a8b2f151427ec0b3243e40c427e8a71009602cc13b899b21e2160e30f87890bde239a2bac92514e915b68f18b728a8b3e7456044fd85463eea24cc633071318d455f42fb8c6a23ca159c633155d0a5e30f86330f1217bc5574277837235b2059c04b002202b468a80b30096182c30092cd001a00442c7932f015a266c70586351faa40bc8c7884d04ee04ec3ef4277998e0734451418985e2253c0c4898e8167012c2c7932f009602cc00880ad1a29095631b8ac08313268c4c388cd09d237a2059c04b001a182c2c78189002218b405681db133640c49398635016507ae234884a81673f548c78319026229c4059861f0f121d2436c81eb04e61f7c09d863305662e2c1058f7b03460b6a0f5cabb219e07340d18d37085a0a4a0c4c04b001a004447380ad8b66017e5689132801b0b9c006404b8096180413b80ad00be06249a4829704aa07aa178c2f114ea184c54742f18c2a185c5b341eb84ea086c3058601259a121c0fb88b11176201c40d81a903d633d467d820f05532b140e68a46852f12d483b838b1c2d095602580ad00be062453893490c161804966826d090e07dc12a934d0912) (ReplayFast.packedGroup 6 0x3414b813113760a740088147269a2b3410288a1049a088427481b10f4e153c368859f0e92017c8538810836306c4555424d8c22160c13b82cd10fa1e1a098c147269a2b341028a7103ee160c3c48719049a0a8c098883d0dba20ea126ca71159a18d412688a085f318d40988886852f08140a38fbb070a0a5c81842959502183414a4297852e0b3e31987c0852f18442a185830f0e1b3c47382970f4e18d4166c8df16750a5e3088543052d09de308827715550a5646f8a62849b237c43d4205828e003408c84bb1e4a08142ca82418f521334810420580223c9425d811923ce08142c782ee840b150c538863312ce160c3c487491f76206431a88e71f9e2e2a0f7c9dd13b2277c4eb83d0828f0044006860b028e0dec277819910f22edc1878acd0c060b34731829d0372167c31987c11e861e243b0885503ea18d44988b1d0ade2dc20dcc63122f64a8c2984147802200349b98147001a04bc319887909f1051e006812f1cce051c0dc86330f8207ba0fac63513ed07be4da863516e22a14151854b1e861e2438c9092837300340978e6721e106c6237884c832f13c400890ad032e06e43e682890dbe36220a3ce671f7504be00881191b7612ec204847b025d049e27483fd1835026e5538ac515622adc5618295158d006e27683fd06aa185489d400d803600345a3860b0136102c2688e35205a004485985f512b6394c3bf8bb08137003400d8b47013616dc00890b31546476204dc0110036003485982691d6a006c00690b304d200441f58ec50136256c0ed8b4706e212fc82d81470362141c45b88b109d207bc4b881a90e8e1d443af86b703ea049c47f8fe51239049e093884707fa09cc89241f596fa254492f41b180360034859801112b6026c56681b10fba18d409889011222243c30688de836318d4006801b03b60044859895b04d20fac7628b4706e2026c0d884bf20b6051c1b28301028a04c4167824d0712184413981f508be088440883f509d2429c1fc8e2283eb2b3426e896513a627d432689da828f051c31a81f511e506c657e821c8137006c006809b09a240b41ea409b803600345a3809b0b6e00445518a0525a5026e00d800d028a100c30592cd002242cc3de82e108f60fac04d8373273606c41fa8301040a051c12088cd123623c448e88dd123213b4209424184820bec17c8a8f14ba2a342aa89be85f3090417c840d13aa28044ff831713dd103620684eb041e104c5938b7b02763f62209c615039a150495890a6881b2e745be81cd027633142708cc285f32c8c5cb8b7717320be40e683551a250bee5438b8d163e2dcc5c889f9039a0d541078d128483063c4c789a7048224ca0a3caa7158a255c52388f5156e2b1c5618147138d08162018373040a0d9431a88c511aa243c474827305f50d960a28635049a0b3c1b2838887eb182c965858724210e2652c8a7715063f6c4dc436584e60bec4f989d31f0a27aa18bc1cd06aa216217dcacd03520bec1078ff31f8a1d1a17dc1af1712370c7bb90a6859f2c645b689f117060d5409d8bef199109364b68989132a3f6c49542418276492a0d8d0b3002211ec3de84030c1617ec51f8d6f26ea06c43018587005a0b3c126420585f60dcc31a81f59576254c5528ab51572290c4e18abd028f02041aa81cd035231c48868cf0813702b41684029828e22f200dc00d0022026c18a801b05c61ac43058241117a22c4102836500520c5c26a9397037a07d2102c00d0022026c00d8241117a0b8c45886b100964e5c10281f583ea201a18bc3150b7a16348d483171da610a20dec59b1eb206f2102c59b0172098c0decf8b01263a2410e409b8036004404d82e31335026e102800d03b6006c0de8145013506f63778414813718cc42b88b7037a201c42381cd0136331a102c535117904561fe82732019006e00d81151179051e45885532781045600d8a3a81f313dc88b404b80220c5430584f70b7a1ebc99d401b959a103400d86330f8240cc18c4029a1ba116c3db81328037003400d86b100220c54206847b028e4b4c9b287a50c56009c266821d1eb209143e29208803700a445e800d081a012c0ed8029133600449e0854501f2134420a801b122a211c0e6840b1d6611741a287bb1a6903e60a288b7108e09cc30a81cd198e026c486890708262462025c029081a266c006860b08060f54966814501f22e7c5bf8a931592247c4d481cd009503e600683d5028a00a43058403259a103440385450a7624544cd81cd198e06f404dc13b013500a6206899b001a00a431987c12062266c308831880373cec0998027003603e2014c40307aa18cc01490311f7626d41b9860b259a07341028d3280530f5400881450c663eec7bf860b08064b34014811507ea4b5c1748aeb1d9a04140948389206218444da8273039a331c14d89170da21d245f04115802210c496c40299f96163c008847b0806182c8f38a1b022a0fd496b937900511036008800d09ce3f4c0ec87bd081a105410e84bf028a4e2427d85070a722e7c5d08b7f14062a4c564891f039a04ec65e45398a7214ee31b8a868a73141c295c63717222e3458f8b730a1f0d5429545079346253c4ab89a71302263c0c789330c2a13b41fe913a89f7003400884e71fa61ef42068415097e4e2431984f9a652184431a893121e227dc5c58abf16e2)) (q (ReplayFast.packedGroup 6 0xb946f240178052006c6c78095001a00a424f801b04f649a409b899b01363db47e0801702320a3424381f70b6a35a469b8c3303da0a9a00bc49f24d2266c02a8b6300220c9c25b8fcb06ee123c3059361090e07dc653838b1a9e34dc6598d771a92063407480f91e3235cc00b810f005e128c771410f9bc205ac1cd8a9a81f335f4318825d242635ca059cdc10a01026e305800d003600a424f809524d2266c09b84b71f9609ec04d8119090e07dc687838b043202cc3008289259a35a469b81e1054d02ce006828f0052127c00d92691336025409b809b0232121c0fb81170432353c07c85fd01663caa07cc29d1a1e04643058f57259a057c0ef8c85044a0d6a059c1db0341026e24f9269133612dc7e58377091e052c1499361216a386424381f700aa34dc6a78d0f00f6063404d84d3016635dc1c884a502d502ce653803b196603a413d80171ae60c9415f8fbd0cde042a00bc2c1002e11fa04dc6010c623d9491640958052006c30590e88097170405c402980360034014809523be00a404a804b001a006c25b8c510022026c0fb80f920b6062408780b3024e04545d08b9b15261e8c5b541158aa622c2059c0f9001a006c25b8029012a3144008809b03ee012c82d80b2821f253c4cf898713021e8c4d340f980520254566800d003612dc6288011013607dc025905b06c502ce9a080f88137046417482d7063600b204ac00d0036182c2c78c9c8097003400d84b7271200a600d800d0052012c268933b23bd012e014801b001a012c04a84b700223f2c2ce8ad10b6e2e5497c4095805216f427b85330b7a18c4305879f09424122025c00d003612dc8018d150052012c006819909de006c25b90030c162b34008830f05d608643cd8603005606d41fc8e6305260a74083848703ee353c7a187890e32107c1598881041e3a82025c5bd039500a6006801b002200a402580950166477c04d81c281f32d045c38b911ed62d8204dc4b7029609ec08c92e1080a461409592d705d20b5c1a683410272125c0d18fc11eda22c42a487470dae026c1268541158a2a3c99689fe8137026c15480f9137e2a441078b0121e63534609935d1a8903e613981cd13fe457c5ce40b38052003400d8aa11a29026e69a8c9b1816032408740958052201a025c029001a006c25b8fcb10f204bc2c591df2786012c45b85471179012e9e18545012a0c8404a90f105e24dc431b8b9f00962daa04ac2f1150e2e345a08b9116c2012e1fd86a28053003400d802900962a8456691df14e2026c0fb85830f121d24059809502620a8c2ba8ff5101502565388acd0b061e243a48635012902ce0fb8a7105f1026e006801b00962a848ef8a71159a00a400892e108be4b5c2c184970f12068c3a4850d0911012e014800d003612dc7e58011133616748f88a71009607dc3198318812b29c440a88a1214e0b32025ca7125c2117c96b8583092e1e243a4935711cd00a6006812f003612dc7e5858b23be21e424c86331efe18d45388acd16be2a1459f8b8b171e0fec15d401b81f20034305801b093e12f45fb8c0f1d96107200dc01b01361ec4006801b01f2012c04a809b016600a408a412793022d242a98b4e822b025487881b70b5e08142b640b3986e051a04dc00d01f2006c0258095002202cc04d899b07c6127204dc12701361654132819704762c9c52e8b23022a2ca211dc89f1162081632688ba832f09942ca8a6916922d2c5a681158eaa167c02f409b824e026c0cb8b2714ba2c5c5958b1516522c842d08114832f16bc44f81970c9a4dc20cbca69169e2d2c2878b4c8167004408c84bb23ce30dc290404b8022012c07c800d0036163c79280b3002202b44cd8545024e15b40cb85af0d76163c792907b0e8e1d3c367871f212607dc7888bbd053a1e9c423419781f2003400d858f1e4a00440568b410c6e2d3a093c94f12ae26044c7899f024e268a059c37b0866065a00dc0f9001a08ec059801b040a24cc4ea89e313de280440889fb07fa0d54803841b0aa6150438b8a0313fe37b48ba4205803602cc006823b01f20044305841d040a141c120809a849b21b45cc4241917609045938a5d162e2c545918b21214e185413983fd1c45090645d820f113e0d541208a8d172e2d2413984ed0c2a0ff48664241925e25c200dc0f910f2364407c8879117a004407c800d047602cc43c801b09de06e4305830f21d609042e182192782096412a8637163e2dcc5c88355041e34f42e78fbf1a8d090610c8d91049a2e845958ac904822dfa126c5450ada18dc58f8b9104830d541078d4a8037119c2838d910a8a15b42958ba1169e2e7c00d8b2a8167182c168800d047603e40088241009602ca120c0111ada0b647d6925881670904233404b809602ca120c99b10ae15b42d7827321e20ff445b8615267d08ee08c84bb025e090207cc00d01f208ec24f885c84770934305800d01f212f4765849f047624c41678acd1e861e243a48fe2849b003407c8bf7093e239a102c5b703723a7456886a10bca0ad414841b1808e216a098c84305461ffa07cc635045204c2025c011062a1ac407c804b259e0db20a3c0110c16046497584bb1e4a4b74059859d26d238fc15b816c81674cec05984d68263051c0068205052e2b3409889bb053a06c49878b070c6a0a520d8c635036108862ca82668363) (ReplayFast.packedGroup 6 0x6c0cc820503122b2c2398b0e840b4bd40504189802e02848bc801b033206d45668619243244bc0d386c90c6a1aa43828ad524de062410441e1839a318a0dac117002e006c87f41998142066467e8f4122f2005c00d927d022e18d44bc826503b204ae30c812a833306640509179002e006c5328acd0c3e1e2470281b5225e13f20dac63513b506666b68acd014245e400b801b14ca187c3c6875924fa076408b8937145620c40e68e8b0b3e066467e8f4103c1066651188e10b2226bc31d808118e5006e0cc80170036028430c8a4b12b642cc52f41998332006c050917924fa076408b8acd0c3206d41328cfd1e8207b409588c283db04240f641b58332006c0509179159a06d20f6c5eb21b2187a0dac1b50f12187c2f6860d252e23b20dace050e321f8c20d88c323ea23420ccc117269e006e00b80a122f249f40ec801b033206d20f0c26522f2076412d41b5822e072c08b9195159a184430f87870d9e045c3d38635141d06668bc8117159a18642378a1311c6289449d8a3712b607347a98cfd18e602044d9418d84ca33f47a0812a80371844050917924fa0764566818d0c3e1e2470292ef25ea489c566801b04ca33f481e825a8037077c308861f0f123814977801a831b02848bc847108de4bd447c8af512c24bbc0e682410d85028600b8117159a18cc0508a67141623bc08490331f6a187c3c48e050e3206d2050c0170c320284878416b89da325a050c6331ada005c08b8acd260e4c9430c92ef021218d436486cb132e2c745c786b50e3e066435290df014227dc04081a7045a083c55f40a18c0e1664316931b082a12fa00bc2e7022e070c30c8117002e028467e903d1ade4bf4132934d02570aac60a40a1802e166499786330c6a2be493685990c0e18b42158b71163a2b34050856706aa34046bb40a19ada2e3a00bc117038605ac12b8117159a005c0508635031a45e4134812b03da07844e6846b216627920f6d0b31b0907860d3912f0d921aa435a8207045e073497f8081163504ae859812a831b18cc31a9031260e06344fb8b1d225e069c040898b0d910636319818c8143005c0b58fbb04d218d44b090b308d6261200bc0170142065e31a89b88143005c0cb80a1159a1844137861f0c6a18cc4fb917903da27ca00bc197014205ac12b8acd034e077c31a903114b223a48bc8081044a005c11741df8c221e3c8974197a75a165c5668fbb22f2252c30f87890d6605ac13485910142095c1378635118a25b44c990b301022614115820b032e2654276877b07fe4cbc4c441978b66149a050c1170476065c0b58635022e028450388e3144a02048b3917903b628dc0e682b518dd065e08b81ca82d70e1431a8815269a07848bc816b0c6a069c0cb8af503be29420cbc16b269a069c0f091790c6a065c52c8b1b03bf09bc0e6864b1459065e102846b02d64d340d38acd03c245e431a845f0c0e065c6c288e9080602045a3824d259a2a0c8578c3914ee0d546328cf10d3a2fd20cbc1a708be45e489786c90d521ad4382819725fe24241268209122630e419b919d1215065e8bc8081045a062410481cd16b609345c4820f1575062619b8bf082d7045c102845f03c245e42c8934d159a181c0b581890256077c2018635140e238c5a381cd01024b340cb87030eae093441890af18723a2c518859f06aa18ec638424d8b2216cc3e38e3524e1065e040845f032e20c461c8a3106aa0dfa102c1e122f24d3408b8acd040a08ec31a89b913e608940e6861f0f0e09063678a2c847718d44d9420583c245e49a68acd040a069c31a82251b72187c3c48e05225e290a112c60d0c222a02102c117213a045c0f091790b224d345668635140e238c5128a370c2202040e6861f0f121e343808759032e20c474584ed0b3e14942f18303079a28bc1be85d106aa28c20cbc1971d8907b60e690fd0f0d07869a681170c6a18cc983903115f22c7451c89f7010244bc13781a70d92381c35a870516be08b40a3820b16e20dfc1a983551dea24c20efc9ad08e626ca0e5c6351275070e86382a3036f0a9440e41b59ff60a0486b8a66834349b48204199a0620a847a18789260e3814150861925de43c20cbc3cd17e1063651c8473143d06265128473142105ae50e8473146d051e2598e40825704ac239916a826318d43199031054228e2097c0fd0c05049e2078126825728bc2358a18824f48a4301411b843a0b6a08cc63315b1045e30c800c81670b1c0594115896a3c0a087ce6b06a103e6409881a8137441c1c94097913e0d5443a40959b1a436c22b4055a2da1152017c5c3139d00a691f8ff2803718d446a4017a28e187a006c01b0052005c1af86ef09a2003424f912d002218c418a85c4802f00a400d8d8f002e0034014849f0036182c04a801124d20b5408d848703ee00bc26680551786026c9b1862f07be060c1148b2d159a107202ac01105aa182c02a86010bfe379404b8183180a02e202ad269099a182c14880551b823e3202ac09b0b8602e415b9350805f003400d8017002202540149269093e046c0fb848704320b5419383770c164b1401786a121820a2430181a10136170c2978055017203e42538de081f304dc25b848f095a0ad40af8c7701f22b344038a030aa627ea07cccb31ae635dc9098d7c813718c4269805589462f02017c0110526))) (q (q (ReplayFast.packedGroup 6 0x78414c85d6833f4ba40c6c05f0b260634102819f080e06b431a87b30435067e02f8503045618440cf82410b662c248598495242e07b430f89c103de1e22120c26f0c22164c2f881ad0c6a1e24356861f0b662c2485987b325ee2aa20cfc19f00bd08ae02f85b3161242cc52f81ed0b7d081602f8831269e18442d98b092166125431a8a27141e28bc1028a36831b093495b826f031a23640d68260831b093495b826f0c22017c31a890111aa23cc11581ad056244746dc405f8a0618640068acd038609740f381a300be18d431981c1031a40c41208fba831b07040d1863504ce198c13b8255150240b40c6922b20262a0a13bd22b0d59099e2ca863504ce09543d98a8084cf18d427486ad0be609bc5318109073108261388a4480bf079c0d18635140e4ba40e0893b00be1ec451b405f8c2213a47bd81cd068e1d1c3a682090ea61e348a885250c3e167c198805f06cd0976566825c84c3404c31a891284bb093412e82a10fb109760f381a3256e09567a69120849b18d447140af815e4a2a0f0c61d0c6640c44fb81e1171508ae4748911248e23520f3c3850029077e2a088ce83430a7c9c1418d8b6244c20c4c0cd17c905560d69252811f04240aa40638832018a00ac017159a06340c481e705720684047824d04560ad4317814b1ad6338c7ac801502e60e8c6b381df09be05fc21a8c3b0995093615a82630c5e052c24780b9002a0e8c6b58ce31ace05cc26f8c3d02fd079e0478189159a063430c800d03ce170c0fac2ab1779023e00b8acd031a06240fa808f057208ac0d08f5923ba077a115c4bb1e4a08f41268168811f005c566818d031207d404781a1017208ac0f386b105dd023e0c190cb011e18ac7ee824d82da03d40a4422b8c3200342c790cb049202e431883c30afe17dc72491ee83eb06240fa826322d218c20facacd031a12dc0c4863109a602e48659057011e189c826801e83cf186400681a103b63eec15581e683bf2b340ef419b9f76076c0cd8e0d03cd077e30c863320662cc418c41898c32005c566800d055606220d0cacd031a06842ca90cb03973d1c85d41a183422b340c685bb0c3200341268f4683432b3430c800d1cce06840fa81cb03be06ac3f241cb906208ac0e541f59cce005c0d082190c32003412e81f5205a462c12a425d802e18640068e67034208645a3837104ab18d467f89f116322db45c18bef1fcd0936551823b830647ba115c23b0c6a3fd450787471f32083c7e241df840e4eb431a91ad13290686566818d0c32003431884d30172060c73b8d98831b06347dd818d0342077c11581ab0c6618d48188241a7063fc455f922b171e1b0c356858f0dae2e2c2de84f704c108ae0c6822a844b11c40f6418d834235bc1058619001a063411281cb040e18d44a990bb0b3e16cc4ca84eb0559089600b8cd9031b186400681a11ade4bf40c641a1834208941158fbb035608be31986350d722afa115c619001a4ba2112c1a1044a08ac10393ad035a46b431a86ad132a12544c9422b835618d49159214844b186400681cb0c3200340d0823b035218d45078a2511c6281c0408225146e1254418820f23690896853887d0e8d086e5418def1711081e1378271127d081613984e9036d07860d68dee83bf005c47341a1802e336447380170c3200340f0863513e233fc58c890f03422fbc0ef41e1802e186400685b30b1218ec31a89f119fe2c644878081092a29fc49181e1170107d698b8df90c6a2e0c53f8b8116da2d640d0826f09da3b520efc0811d9106de23283fb0f6906d683c8dcd18ad06be4528469111d068667f8a35224229fa0cdc1db03f106660cd858083132bb4683412b818639a2057c04502350286124801b98920af200bc017022e006c862934e8037045c00b82a10035005e05090311ada49f462f8d6d0142181c00b8591193a340493e8117043618d45038a8314b2251c53b89b91fd2290a050cd6d014202bc7dd927d18bd0286057801701422e947dd40a1815e3eec050826f025635b4057861122f218d47e88979132a25b4495895313260ff42b4412b815e005c25b90031f7502be09580af03120b9c31981a08313005c057812b01422b3483681df031102be3198d6d025606bc0da81990b3202841378acd0c3202bc3d590f10c2211bc5c78b7117160d541fe81cd09da3aa48c88f1c836b18cc0d78acd0c22187c3c487190256186431a90f121262dc20d7c1992442005a0ccc633033235b409580a1159a18640fa84f903be069c31a8931015e2cc45b88abf0d620d541078219209e33e20cccd6d0256028400b8acd0332077c22f863305922cc20ccc12b031318cc0fa412b802e2e9493e812b1ada317a095c607002e186408b8591193a45e40508acd031204ac0cc81a70556341a0ccc6192432485c4ad90b28257184430f81df0f1218d44ed89f313d604ac4e14189a4fa35b48bc81d901422b3420381a70c6a06bc67b412b87fa4dea050c11725d2005c5d281170c320284509895b2166458a050cacd022e005c2c88607193a184430f87890e3218d492b4017802e045c86380a1002e045c0db40a1802e0a8408b801b85461fb200bc017003616fc00d801709fa02840c48cfd1e8209948bc927d03b2045c09541898036005c0da80a122f249f40ec8acd09fa062448288d3039a069c67b4189802e) (ReplayFast.packedGroup 6 0x37460080e31a2e313c3f942bf8176038c06b8c6f01c2336c06e80951a560b6c0bd8c99057e0d14172cbe70fe505ee32a869702a605ea16dc17305ab18bc69342bf9a3e195434b864f0cf2025469580dd180201440708cdb01ae31bc0718d1701760afc1d681eb1a420b5421a844b195603c40968cbf01ce38dc84642d586163bcc65f42bf8c9e1b9c32980c11a220afc21a862f1a4e0904166d2f119550afe18292c9057e34841c18ec0859302140a58140856f48cc5e1409581c6345c12780dd1802014406b8c6f006201dc0708cdb0176025468f83b5056e349419892630c9e1d140b78171057732fc79f8caa856f025468f83b501c6345c12780dd1802035c637803100ee02ec15b8c4f1c290ade0708cdb02e605bc0b88d27197e4ddc655424d989e345a0cfd07d193102560718d17049e037460080d718de00c403b80e119b602ec5df82c3262610d404a90a9089a111c6938cab076e05cc70a908b1912039c6e0819e812b4c4c19f8da101c6345c127859f01ba300406b8c6f006201dc0708cdb177e025470e8cab049a0ec469092db26b509360b88435058602ec70a908b1912039c126819e812b037460080e119b6349421a80e31a2e093c02880d718de01dc05d8d2709b60edc0b98edf2392052c0a7848f012a32fa00ec01d227d0ace8598484856332545f181e319350abe82f8f2a855b12f430388d6855307045d942a7856a4a82151c4a525c90a661de80b8820b17f42ff8104852b10bc93f41a987fe06a203dc07b1e150a466768838851f12ec3ad424389de38448a641bf837e004450a41bf949a0a54570829915ce164412189c9152e0a440df8ae31ede167c2d981db21c6257457281cd09da083c14792770a46080c5fe42998486272414881bf05322b8a121c29515c2090c1538ae704ca3dbc1518f46854f06fc571824315ca13b454b82910b4225742a3854e854716642f390e31ab5090e14a8ae10b322a5c1378291037e2b8c4ae87a70da2381436c827f1dde068c10585270486098c025429992ba0a5e2a38259039a17a489742958a060d9a0dfc36703ae27244ae829515ce0a5c5748011142a188c14e8259037e16f4572828f152d0a5e14a8f3883af0bfc0eb9066852b16dc0df429389ee31f46de853085230a4c4ae41bf80220a441b3859122f2013c85d81bf0f2d0a4e14f8a4c85232b9c1b390ab0c662ba2147c1a717990a361968007800e019213cc19304f108c611885e08513080c0f48d30850f00441554281818a01aa13bc05700fa0eb4333416d81e60b1c5e1403f82da05a407a803e84cf277489a8a2884c33e8c0d1849d217635bc67e83cd0b3e082c03f91b70f7e0e0212ec1ad09d604e4928916084ab206c1078856849b113c6e040c181823a9a120c6790dce10fc1d98be9211108be97e825a8457176c88c421b8c1648d2102c2ed002d07be4be881a83d7347c1d98d2683c31eec45e41bd857206de94792088247370409141af896a1a2a0d4c4c3190d067e027802c8337175451e418d927224a40d489b08227044c3f581ab1011059e43f873682ab0a1c5c993a31619048e7e182da822706b48d740f98382079a048c15522c1023e30c800d003900a625b813f0951007656681c30052063425e801d0c12235c014809103060074304818d0742140c05c808f09aa38cc0918df6812300a400e8609031a0e8425e8f030a06023c0b382e106ce03e4358933701722f047a180910f12425c3b081070226052496885d106a6167c9058831037a17c430889bc81f30b847928dd501f20e7c0a48113212d03e625e839f02d1023e0c68029003a0e84304808f097a3c0c2818aed033d023e30c81eb035e03e490e9162803b00a40c6819b003a166c1fb81b70306023a0dbc4bd0b360fdc6cb80991efa05a407a81490b5218bc3e1401d836e0ae400e41b7a03a38c4128401d897a166c04c8f7d02d203d400e419b8052063425e86190a060704155819b0c5a2bb45da419b8c3200a40db82ab0a0607040c681830b260b3c0f080b90d62066a0f0c6190556499a0dec8310be23a4c4e24123826603f409141b78c3247bc014818d097a0ad40db8bcb0c5906de014818d097a189c79b80911bc2425c07a927e82cf39d40b341238d62161a047c08f017100769408123003a4a2a0cfcf430f121d24286418d802a068c0c6822f25d1065e772930b001506360148503002a063413290d10b2a09945d48fae831b070400a4029822e00a2047c58d00960d8202fc08f055d00a60e18acd0c32003402f80290c1212e446b8029031a017c0cb8ed90c6618d4818920113ed065e014805f1db24ba2014c18d0052065c0cf86351fe225e497786c90e9a3f8a0cfcff1244d065e014818d256e16fc2758619021207b42be8942805300a402f818d09d6159c9a786110c6a4ba45138a0f1f3206dc0de8a2e80530634014819f032e3fc49d6419fa35a18d49154029831a13ac02f8503269e184497486351366289c507820f1f3206dc51790b31612167c67f8028831b017c0c6859b1e4e06340cf81e100be24c431a8b3d12262af42b08b5d037b42cc5a381bc83c3017c8d886190c6618d498390f1157e07b40848b310dde1d945b8419f831a20c497491b100bd06360c6819f12620e8402f419f80be3b640c6c18d033e017c30c89310c6a4c1c878858d03da)) (q (ReplayFast.packedGroup 6 0x1bdc694862f1a5607fc2d640ab886a112c3608caa80cf42a401140298ac6023c2b24023812a348c05a8d270752008c26f8cdb01b2315c06f8c0118de345c014805381c2025469180bb1a520c5c2e98f928053008c0148d1f016a02546918d2709be336c62b8c6f09b234945df837706f2348487c8f551d5e3bc2014c0b5012a348c69384df19b6315c63780d9180200c406f8d1701c2014c690806706ee0f4c0608d2b058a413c127836f0052313c67940299a2e089c111808119de3444027819100522f9c2f288ca80cf014c69080b5012a348c26f8cdb18ae31bc06c8c0101be345c1d48067043e089c1118cef1a2230fc7b68d2b0ace093c2e689a51dba1c4a033c0b5012a348c26f8cdb18ae31bc06c8c0101be345c070877302ba197a029c0951a46137c66d80df1a2e02d462b8c6f01b230041d480e105820de40298c550cbe196c72a86e52592130c1ab4053812a348c1bc80e10176087c113822319de34447b6856706b21bec37286530e1607cc12c83d88047349c0298d1f015631bc0338cdb01b2037c01182db1a41008e06c8c010062037c68b8023012a348c1d480e1017603041eb8ed70e1a322432e8773043e088c17240c181be345c06c8c0100ee015c04a8d230752038405d80b506ee0c3c68882c504960dbc2b380c11c861abc332904702ee0aea060c2230496015c1088f89030e33bc81a815d018205dc0bc8cbf01f632aa0aec653062d019e03b8057012a348c1d480e1017605cc03381890cce0b2460080db033e345a033c023012a348c1d480e10596300406d8d1704963444033870f0e1a395437c865d02ba34841608379259219a41ab843f197e123c70d8caa82bb0c3c3ce8cef03220572187c377058a3b02165c173012a348c1d480e1017602d4164870f0e7a0f5c1bb83791a420c7c8274023812a348c1d480e1017634ac0118d1701b630041658d2106f20f5c164870e859734ac0118d1701be336c0b980db1802025469183a901c202ec05a82c90e1e1cf41eb84c906ee123c82742c981c2095e3298d8082f71724694402380ee015c04a8d230752038405d80b5177e095c12785cd1e1e0624387870d0e16336c329865d0e8a38ec06c802302f232fc60082db195600c469080fb05920ddc7c193351b8240d2055c0531a3e015c69380e1012a348c06a80d31a2e336c0558d2100fa05ec695824f0b9a06220bdcd271a4201f40698cdb01aa345c02b80951a4603840bd8d11049606240cfc5d31a5105ee69080d501a2300404a8d2302f6008c11a8fac80473004644802319dd05ee16080951a460ea407080bb016a2efc32786590dce1c5474a830507ba145421a843f0b8e1714655857920c502ae06a8d17012a348c1d480e105f2034c66d80d11802025469180e1017605ec06a8d17016a2efc127824b1a5634442bd838d208a0dba029cd2700a6067c69082cb015631bc06a8d17049e092c6958d11071a3b02055cd27012a348c1d480e10156197c33086530e2a019c68b80db061d02ae6938053033e348416580ab1802036c06c8d1719b6093c1258d2b1a223b042bd83771bae1e7483e84b519de32646478191257902ae0cf8d210156025469183a901c202ec18c864f0cb21ce438a83d706ee368c18fc48f09910c6e0a78cbe863303846c0419f812a348c1d480e1049a1c3c38686530cba067c68b80d501b631bc187cd811801067e07080951a462efc127824b1a5634441878c6f06f21e746778191009e0c5c60080d90632067c66d4319816a0b0c1a1802d063e14a49194317989e07ca187c0e101a2300417dcd951a51093607080951a4602ec1eb837918de035417c8d1680a702546918d27075203840298c6f01a203540698d1705f2300466d80951a46038405d817b80a21c3c3858653001e000c032406781c2025417c8d2280a702546918d270752038405d80b500ee019c655805302f21d14336870b0e860f5c1bb83791a42368c24784c7086a10e47aa8d2480cf02546918d270752038405d80b502f6336c06c86ff1802345c018824d00ce196438a82f9a6ce34a2126c24d18010b6e60080311a2e025469183a901c20de40958ed7043e088c6448fad1a2105ee0bd8435026d05ee693817300ee025469183a901c202ec3d6874523921c2c24783d706ee0de40bd40e1812a348c0708d25057f0cd469442b79932038e07a8d2081c30c9c04a8d23016a2efc0708d290672300406d80d101b20b0c7aa90a91a2e31bc66d831f086a11342238d270ba6137c0b98cab00a60adc1278d2b01c63ca215bc0951a460ea403b80bb07b647241bb8379091e05ee6d18d2081c7092c68885bd1c310386193809524ee0caa04ac0e301ae037468b8c6f180202546278e78812b025469580dd1802038466d80d718de02ec5df82bf064e0b6c16a8d2502f63264177842f1b420b0c989804d0a523d3c22382b685df300468f82eb866634a216ac33b1a510afe04a8d2b01c2336c16d80951a56037406b8c6f01c2336c0718d1701760afc16a82ea81eb052c0a78cbf01ea4232175c6510cba194c600805126b636742bd8d111d4e310c0f5814f094a32fa172cc3f1a210b5606e80e305ca0b2c32b86bf012a34ac06e80d718de038c68b83e717ce3b046e58d10857f348415f8d1f067e0baa15fc2bf1a4a193c37380951a564b2421b82d485d7) (q (ReplayFast.packedGroup 6 0x349c0228cdb09be0ea407080bb006e054c03091e50109018601c80951a4602d41bb8379209e3482022c003016a315c06f8c6f1a2e019c022405b833a0852022c0450cbe02d462b8c6f01b230040188039012a348c05d8c55010e34841bb904e808b02d462b8c6f01b20b246004039891e00e402d8cbf008a31bc0a88c99009a000c247803900b632fc0228c6f02a232640149099029617fc5df90a2808b00a40018601091e016c25584b50c5642642588cbf0072052c0698cdb029a326407b80450ed604941458de504ea0dac057405b8072052c799800280a71a5c0c04039807231bc0298cdb01be345c06c8c0101c201b43c840538052349c04a8d2302fe00a46938173012a348c26f83a9187900e60018053012a348c0148d2701a6336c26f80d1017632ac35e86950ca6016a014c003005202ac66d8079012a348c05d80611802036c0688d1718de01dc01c8d252152347c02b83a701ea040464c803700da020c32d8745049e067a080c34d205103d607a80028073018460080d118de000c0558cdb007203d60a5814f1e6632fa01cc061180203446378003005202ac66d8079012a348c77586990e2a03d401c82c3058a347c69083791e0d03d604a8d230156336c001802900f2138c0308c0101a231bc06d8d1700da3cd2071c379058a348203cc1711c4232aa01cc0d118de000c3008bbf007200dc6778c9901ee31aa030c0ab19b6000c04a8d2300c2038c655817100f234942718da900b6195432c86970e2a42e40f98d2101ea31bc06a8101071a2f9c0c981e7100d03d60a980f483e7025469183a5049905b621d86c08203000c07080b50016414407b8101091e32646ed8cbe80f302ac66d80e3195605c403080510006025469180bb2152347c1d381f301aa345c0b686531d4e34440ce828100fa01e46908cbf0202002a140c0610156336c8548d1f03e6035468b805101c632ac0b880951a460e9c0b68653008301040cfc62f1a5505b6030805a81c700a471080028183188c24340ab816a324468b8c5718de036460080030c02038404a8d23177e360432786ab01560ddc1bc8d21058a0a8c8c18cbf0ace01b43c88151193203dc026802d178606746778f891a2102ae0708d810ca219740018c6d0f3a087c1118cef1a22064c10a406d8006019e3008bbf043e088c98c8d1080b730040708d81050231bc06a8be6805310d400180951a46016c69284490896347c6558e1f180200a466f8cdb1b8a019a02dc05b08be000c30080e1012a348c06d80d91a2e336c271806d08b20b0c1a192610a2a18bc7a48d2a80db000c30080fd08a6484202dc0031802016c0298caa80b70254691805b19b6138c05d81711d4a016c66d8171086a038404a8d2301761e04002802280b710d400180e1016a315c6378d810c9e19e402d8cab00cf03c465f81831e65016e001805381fa04ca01ace1f1a4900a622480ab1a3d008e2718e9b24c5000e04a8d230046014c637800300522efc1d583a7074a34ac68f8d21089e0e3481d402980a631bc0338d25018230040698cdb012a348c27180d51a2e00a40cf8bfe8053000c21a805318de034c66d80c11802008c04a8d23177e00140198035193233bc0148d1f0d8232ac228816c8053000c21a805318de034c66d80d50182300401180e10176114c6558be702e23b1a001c0671a4a0304600805318de034c66d80951a46138c06a8d1700a2008c07080bb177e00a468f83a700da34ac12785cd1e1e0dd45ff870b1956000c01980350e8a3264677816f01e632fc1638bc30946016a036c62f004500a60608c0100a631bc04a8d2301aa345c01180e105863c6428a8d2917ce174c6ca86570eba00a2029c06d016a038c66d8c911a2e030460080671a4a038404a8d231b0231b432c821f044e088c38a8cef1a2238ac7b68d2b0af6014c108c3a51a4101b605a802301c6336c6488d170182300407080951a460ddc1bc8d212162159c1088d2b0756093c2e68d8100da193a108c3770046025469183791a4242c424d857303132efc31640e38182300401880671a4a008c07080951a46138c93186510caa196432e86970e2a02fc65f80e306ee0de410840e381c2025469180bb20fa02141eb8c99074a038a07ac0f5193103060c48d1f01b6345c01180e1012a348c05a8bbf05860d0c930831d089e34a479485d3018106260688c6f01b2336c0338d250046025469180bb177e010c0c4837706f2348416284a121624c74151848f197e053c0b782bb027a039c87642bb89c61a147174189812a348c1d380d919b6034463780671a4a008c0708f070e1e1c3472a86f90cba41f464c818900120c1415bc43504b310ec166418981a231bc06c8cdb20fa326405d80850312052c0a7848f02bb191465f40c18bca21a2033ce1f018231bc04a8d2300ce347c1d38023016a30040f98cdb1922345c02980b50046019c68f80c103e6336c6488d17180231bc070815d06ee008c0608c6f012a348c1bc8d21216202d40338d1f03e6336c6488d170e1e09641e98ec517ce188c31a89a884b3025469180671a3e0e9c07082f883e731bc60080951a460e9c07080bb05921a5438781f307ae02fc1bb8379049732fc108d3211a4107ce04a84e51a45062605d907d010a11fc15b40c181c2034406a8c011a2e0bec04a8d230046019c06a8d170c9e) (ReplayFast.packedGroup 6 0xf147868caa816f05740af8d23070602da0afc15f00523002018c0051932054c26f803082bf057c001816d078a02e20b6cd1f074e10d40028c99006e030c032864f0dce0c240ff8d2882c3337c6e28003211205320afc3cd1a3e0ca401a832a82bb0f040694159800a32640a880eb0c9e1a1409e800302ee05361008d26825b000c7749245256504ae0a5815318f231ba05bc3b9000602da080c6930d0e0402087c00519320534692810f023e3002092d07d18dd047e16280430696421a087c005193205bc7758d23021e4b0c69392c71b3a347c24783311bb5043e0b78005193203ac6558d9f180203146298689020304f407ac48f1b39036600183dd0b923b4469540bb87864b94828837718de030c1eb406b82f634aa031c003064e0d0c6008d2901920184387865300d6018c91140ab9b3e3002030c377071a08441eb4031817a360401886551a4e1a5c830404d9a46300419b832b089a3492011cd81017a3c52002c00501b20c9c1a4834b067e34946008d1f1cea32ac21d80d51a4202bc9648c6f0dda31e46e2815f017500160308d2501ea0364691800509c6043c66d40058046349c69180031cea32ac00283a504023482002c0231a4e01846928005086a10ec0558d1e800b001407a8d1f009a05d47988cbe81eb008c69380e18006014e1e380b8809b01846928d2301b20c9c00080090c9e01349c78c00809b39ac002c0611a4a348c06c83270006336c066800506861dbc68f8cab08760e9c0b880090d223462004c6e70cf20c14009812c800b348c66d80231a4e013406c832718020014004805318dd002606680031c26172c1bb838d1a420e941eb870f0e1a194c37c9263264e00246778359046a2c0c80b40059802348c66d80231a4e018469280d9064e052c0188c6f02be32fc0b78eeb0d2a19f40028cab02da03c468f8435015708a41618f18806303340188d810ca2195432e8697010a3e6c05f8377049500160a58c010046349c0308d251a460364193815f197e05bc77586950d261a5c329868724c6001409e848f1b9e347c15b8cde8047008c73a8caa8047008c0a58d230752018469284d901b20c9c0bc843901563004070867901ea04b466d80050cd502ae0308d25087204a469184d90982040406c40239a460ea40308d2509b2130402680d90156008c66d8dab195610e407a80e1180204061a1845b1111038621c832701c234a207ac43902f219e439c8e7f098e32fc2478c8a81c303241d484d90c9e1c2c393806b07ba157423c40239a46018469284d90982013406c8327015603340118cab0872222442f845b197e0d0c0708e7e80a702ac42f831b0fbd008e0b98d23019a0ea40308d2509b2036419380030ede300402983d706ee3d4c63780310045014e0b980530e2103ce5818d2a81833004001865302010186691806119b6033406c834d0682300468f80c1029603d465580f31d06349c0b984df02fa1a5c66f843525e103d606c834d18020334193800301ea1954080cd8100d631bc5f3806383f208fc03140f582961a5c6d340c181b20d0468f834d1802013466d80ab023e03cc65586c1086a0302070cc010006371432a8d8100d631bc5f381f91c2608f4031406181b20c9c001834d068206146918c010192347c0a5816102b231bc65f80311b02193c32886850cba02147cd83771a420b1481f8e63052a01840738cab02ea090409e931f1a4d036631180d90156123206ccd25015636a483840b18196348a055c0b11a4610bc69280ab01c2036443040df886a10e418e83c71a4d036606c8d1f058602c469180f5180210bc69280ab01be32ac070800309c6136466d8d27078e0c7421a8f31197e03c46e286551b0231bc0b0818481eb02ac001929a81c3000c19b929b1801037e2178d250162348c15f842f1a4a02c469180ab01b2347c70e8d2709b2218206cce7501b2100c21786e281b310bc69280b11a460ca40558259037d02ae21780b100060b9c06c80df068636a40558313017102ae6948d250cea02ac69392f1087232aa06fcd29085e349468f82591b522b3444940d9816210bc1708d251a46105c00180d91536000c7a98c6f086a0c9c1a18c011b021954395847509c6061466d40d9885e36a405882e105ce34a46928d2300ee0d448be80d901be34841bc8c6f0c82336c27188a1114614f445440df8006036e6d184cf21f1036643788750a7a21c2058c0b101ab0ee4069c003017102c68218003188e347c69082c101aa34a41a58c01064e10bc6928417159a034c1f983bd077e349c69584370162142423b40d39a522b346d480d30bb62f9c40340d5a086000c623842f07de0efc069cd291b5214dc0ff8acd116d03461978d28817703c465f40b5866210ec057ceab1b0102ae4468c171125025660080c9177e18b40248003047e0e7c6778fc71f0208dc68b8c8926063442043cd1f25920c2469081fb03fd01de001867e80db0de474f4067867234a2030c0f30529016e10f812a808b1f049d5403981862fcc042402980ea000e01c8c6f01a2300406a8d170052349c0228cdb02e6025469184df01c202ec02d8d11000608d464493a680b705cc26f83a9274a3692001c05b000500e60148d27008a336c04a8d2309be0ea407080bb00c20f5c388869702fe019c64c804519b600e40a5814f02b9019e04a8d230052))))) (q (q (q (ReplayFast.packedGroup 6 0x54c0a88cdb197e36bc600832b000e193c7c18cab04820c2c693400b858a008c0028c99000600941c68049013a052c0188c01006600e419383491a46032403286511c4a002c17e8417021a03a40758cab1f0632fa005c04900060e3404e8fc705fe002c0229051096e00f2022c02300720c9c1a48d23006200940588d1f18020324060876d074e34a40248003071a02741e183c5027e34ac0ff8d010b92159c2d3403d80060e347e382c5009a0dba01cc04900060e3404e8fc7058a0bdc8368c40806301240018dad0047001401c8c6f004600f4018838d06860162018c03918de008c01e80032102012c6938d251a3e10dc0f58023000a32640188cbf01d600e4637814b004a0e3408f8d2309b21cec2478d290fa207fc29b888c8047012c693803918de0d4c0018bbf1802008c02280c7018a348c68b8cdb07720e1c63c81630bba0fca025c04b007231bc1c8838f031101760d691fe809b2efc918404b807231bc0018bbf1f8e126c91890b0806300e463780311a4e0f0c252905080630354691803918de34941a984d9009a012c0ad8cdb02e603340be86990e2a02ec3ca803101a5012e01c8c6f06a60354691804b0089013601c8c6f06a6035469180450296012e1c68f40808b300406480228073001464c803919b6054c02280131a4e012c0e98cbe809700e466d80051932054c00980eb02de040408740399a4a001464c804b1802057468f83311b0200e465f815102b203d4009403980960d4c01c8d27094a36741a9804b0072349c252815d0786004c0a58d8d25823722025c005023e004c0a58db4808b0d4c01c80051932054c08f80128073300405e80239a4a34840028c99180200cc06a8d2309b20ea45ff8023006334841e2806a8047349406a8d2309b2300419b83a9000a326401980650cb21c541eb8377209e123c6008d251a460cdc0028c990066019432786590e2a1ce426c83a90046347c21b84c4804703646944013800a348c03a8013009e00e460080231a2e34a45f383390ba6231c4658969043e088c7978d1105b2398c73d40238072001464c804501d232ac03a804b043e008c193832b009a0b0c8ab831c804700e46008005193201140758cbf1a4600dc011837706f2348416282a31a4e00c402dc2b919b500e6009804f000a326403a8d23006e000c69480711b660c9c1a68cdb1a4a138c01c85c90ba634ac68b852d1a42016c13540399a46000c009804f000a326403883431a3e0e9c1a68d251b66336c1938037010e038c01c401380ea000c6778013043e089c1358d168027348c0618005193200dc041865f1caa34a402e8043008a004c00180711b660c9c1a6834319b6349468f84e31e6a0e9c183817303fe2c0c693405d80ea0174025cc01000a326402280e9195603ac65f8791009a3e0a022c005193200dc691804b1a4a019c05d8045180236043288e25021609ec3c8821f00ea017402780851a2e088c73d8d10810b000c135405d843e000c135805c808b000c7dc804480b30b148428da2808b348c0258d2500ce02ec0028c99006e347c0428377008a043433786770d0a1cb402c8d27086e136423a4059858a001464c82a3263a460c65f848f1a82016466d40459a3e012c69280670006011421b814c808b348c03a804b00ce0b140428377082e01146948eb9017e17242e98d2b1a2e0f141b78eb71ad902fe6918d1f074e012c69280670176030c1ee870f0e52186c23c4045882e34941e98044810b348c68f83a70096349403380bb0186001464c803700060214330871507ae13640a640bb8652057468f40678096349469180c3000a326401b80031a420de4042865f0ce604340338c012742001464c80371a463494690837900ce300406180850cc21c541d2800307ae11847a88fb91a3d019e19b80228097348c0028c99006e387c600804b1a420de403380228097387c6008d230186001464c803700fe02dc0588d1f06560a34011864f0cf2012c05d8d272112036a05dc005018601fc05b80b11a3e0a3432c8715074e0b1405d830b02bd012e1bb80b70162347c162800301ce349c31a8d292306012c82c862303fe22da03ac0751a4a171c6918005193200dc05f8d2106f20e9415f8038817f057403a8d250b8e348c0618005193200dc03f8d1f06520e9c01c837706f23484162808719b602fc151931d230632fc24780591802056414640bf9a46347c1d38d250b8e000c69384d917fe19fc6004087874e001464c8037065200e41bc8d2106ee030c2718dd10e221a5c0be80bf02e632fc1518d2680eb021c001834d00e9021e6918005193200dc60080871b02008c327837706f2348405b80b11a3e039c693830b263a057e65f848f02b1039e12080db826e32aa058c3411b79021e6918067180101766008cef1a2e3224907402580060e347a9802501b6021a012c38d00063d4c002907500060e347a982c51f8e009402482fd0b3202c425b805d0fa213c42938e7d0a2502c6001838d1f8e012416282fd0b320622043c38d010e37c40cb842b20060fc405840879a3e01241c680031ea63f1c1628435000a3264193834d069211ec6008d231a520bf401980c9074e0bfc032800b0c9e039c3738161010e32ac225813e816f10d400180b7064e0d041a683491a3e30046918d291b020e9c32786e7060a0c2400981ff02c2) (ReplayFast.packedGroup 6 0x52c0098c6f02c6056c193832b0c9201ba000c00f0016336c0a5801318de348c000802301920082011c0071a42002468f92c90de21964007800b19b6052c0098c6f0002001464c925500431b4c600400f8016336c0018184801310d409b80019a3e002c66d800319560024000843b1a4a06140a58e2d18de0d3c0094001801200040028c99195603a40038d211a3e0b041d680570016336c03e80212592003c33d86f90cba11fc1ac848f0ace008c6938491197e00a40a5815b18de00dc044863d043e061c10682171a2100a60058cdb064e4db40a140238c5e347c0038d2105820eb465580010042003c33d86f906b2159c96483270012001464c80e900ae01f400190171d7633bc01d863d030e0872007c0071a42347c655800100424b2419382c1075a00240028c9901d2015c0058cdb00fa000c5df908901e2349c65f8ebb19de00ec00783590df618fc0c3818b1a22413405c82150572134c0a2801f046e3922007c0031606001c5df8567001d00860028c9901d2001c69082c1075a000c5df86e90dda1be46e28359211203c42b38d27197e2c0c007d017209a4e6a004ccab1a3e001c690800519323004019800f05de0024964400f980200046558d1f086a10fc69382eb000a326401980071a42347c16083ad001e348c06480650c9e196437386e50e2a4c4423f835900420f62007cd1f000e34846db800f091e0e5c23f8c6f04ae1bea010c5a1091e4634695400f9a3e001c6908003077a36dc1f9848f1a5211fc37d8f471caa07fc98840098dda1bc46e28659014a49aa000ccab0002348c1bb8d1f00060024637800f18020d2c9228d2702f2002c66d800f180236bc692843b000a32640038d2124d61a0c37880d12591003e0038d21001e02d4692400f800e34841a4812d05d602ba004ccab0002348c1bb80071a42347c1d6800b19b6001464c8bbf18f23a640ad8163197e05d40078d171b3e300401980c7001234941a48dd307da0efc5d385371a52400c2ab4009866210ec03280090c9d003e63c80490daa3922000c377000a326407480071a42347c16080570016336c03e800306f231bc0248c491f8e31140a58163197e05d400780c9019e300468b8daf046608e46928d1119de10ec000818b0c85003e0ba8005193203a468f800b19b6001c690800f0cf619f43438277027a12446938c57079634ac12782531a2e08cc688400f82ea001464c80071a42347c1d680570016336c935843b1a4a36bc04a400b804200f463780290016014401c400b8016008469184df019a001c690817300fa008c0078ebe8047000c01a80231da234ac12780311a2d008e0148021007a31bc68f8023207a0caa011c0071a420b043298e550042348c0668005193242540119255180100d6010800b1a46137c0668173273d00c6010803d18de01245df82531a2241fc7d840298052347c1938021007a31bc0058d2309be05cc0028c9900060d0c600803100c600d2014c327004200f4637800b1a46137c0668173000e348400182c10082349421b90950dda395434b870f00523baa020c327004200f4637800b1a46137c066817300060d3406086950e1e00a40be403582963d4a011c00b086e00d2010c00b000a32640118021064e011465580e900824a9433d8e250096029c7368d251b3e3004019810d082e0442025c00b008a32ac0208005193203a40108327000e34841d7817300fa391484580c51a2e32d46004041886a10fc02040458042367c6008d2906760ccc6928d1f089a4c4a020d3131a3d008601180ab000e348400583af02e6001464c800300a200cc06280650c9e195437386e500421a5c0be80b9077e0eec6958d1f05824b2498884c30b4a0d72018c03324c6396c85c4023800a04ac64c400b800e34840028c991a4e002c6928023075a0e9468f8d23008200c4600803324c6193c33c833f1c3a0b0c65580df254900c60038d2100460e9401840419a4a0b5405540319b3e348a014c14b00c23d4a011cd270046000c14c40238016349469380071a42001464c80031a4600f406684e318de2c0c6958023180200cc19b926317fe193c32c85cd00921aac38a8d1700c2027c7d881b1043e3444677818b21c1008e0058d251a46000c693803d18de2c0c695802301c2347c0038d21058234a42e48f871caa1c3c6e84023864e40f2005cd27001642a468f8e1f05d63002005cd270062001464c80030052300401980c500ca194432e800b077a0fbc1bb83970249002e0028c991a4e00a46008033018a019432c87150c9e194c8548d1f1a4600f46378049004632ac0b8800a8047349c01e8c6f0092348c0188023037e42a468f80071a420eb41608005193200a46008033018a019432786e7060e184c32c87150ca6015c22f807d00062efc005816f00f232fc07d8b031a560b1c28f802d030e18e407680ef0e4a1002005c0071a420eb416086e7060e015c03e80030e8a010405c8d17079634ac03d85a31a22002c1ec4029806200a201ec0051932054c0094039a07a3002011d0a91a3e001c6908005193210d422592c9004632aa018c327000e34848548d1f05820eb40028c9900060d241a68d23180234a4066803300ca193c3738307160607fa012c0030b9203ca011cdc72549002e1bb8fb0800f008c0028c99001631bc05b80b11a3e035469180130186)) (q (ReplayFast.packedGroup 6 0x42947cb8c370f09017e04b802301361f4c9a68807013a1fac0d792730fde1fec3fb87fd04de025c01187f10276017a04ec7f1012e008c01087ff035a4d3440382710ffa18dc40291110db649e400c8802813712f43fe86350c6e201c8dc8804812f41cc08b880680431ff431b851b100a0064401809b0ffa025c01087f90c42188c14e87f308be1fdc83990b300461fbc134826f1ec60fa43fa877522ee4a5c3fd92d10fa5026e28d87fd012e11f43fc86370041025e6f5851a80430084402409587f6377c276871f23a100867b7802112b63d1a010c435090a10d4010880100220bb401180190b22181404a8941129a13b47b7859f03524a144a2409584de00642c887f30c0a200c2768441250a1fea044c29f052d021e29f8166810b29c4178407b97da18c2033c10902761f22010c59100f6019c16f8020808b01146b64083893a0bfc86985991aa201941a48deb0555019685d8ecf00c901f6112887a802700840098dea80f745e416e824280f306b413891f280ef18247d58075975a0742038c637109901ae2ac81ab1e9a0682033c2430f550196132928909390186006819a805311ec24080291152224c03080670046019403588bb0cc61ec493988b700df13b4034406b80c202b4032c061005212040328e6711750196240802900ce0b9c0f788b11036008c03287e909d6142c0e4885680d3159c44f805107fe361c39991c7108d01960308c370052120403082e71162019c23d8893103612ec45486091ee2215c45d806900ca227a034c4bb0c12130c781895910e9019e240800c80cb008c42b84eb080a140c40d825503de097489e84af0ec64752030c02909023452018c28304de211a014c635011e0b9c4504025878e3e7a011c031004620b403080251069008e41590bf004620cc00c80291fd63dbc2cf88311f2220bc27688231056209c0d4882900c71dd4317879880b316c41494029904a20c44158029104600944168f911ede20bc2cf84ed00b220a48bb81a91042188441340599bd63dbc7c885910052181464e87d702421fb40ed8f4712b609a493b85e717be3d7404d40258a061fb4012882f0a820162012c06310421fb428186230062208c0128553001e20ca018c82b0c6e00c2031c5030fda156402cc02300b1018656685030c660166419802910460096416806300b2068c00580251042008c419859519fa1ecc415807f105e0f3c1c090230e6d00960128e0910490166032837705ea20b4410850d0e8e1d4c3678063103e1fb4030881d00b220bc01187b1106501665fd88270c4a0a743d34025882e0164012882e80cb018c4168065104a14343a786210e3e20ac36e882680cb3824031406180c6018400588090382018c416900f0e8e1d3c37a8707105620b4193881f10122074139860906ee0f3c5f886370fae20cc25d828f1ee204dc41391651062086430b833d09d6083c323843d1951018e416808f106901866f584811041016e0ef8f7720f5016627485050e8e207c3a984e9103a1854139864707f60ff441388290ba2167c0ef87ec80af004401a4053923a24341aa88fe80a3025c45d404d83ca2f52025cc6918e6078c5ed404989da31ea023c875261a1fa2022c5890462149a020c8b7130e0c0c4b5403f935624d449081ad1291002e089800a807b0c549b2847b25a900ee31188068073397492d4035838620d462688468067380401f4031906600a60188029106a023c4168f91105e20743f682ab039a076c00040298052164c3d98eb50bce37ac1f483e10bce2084417881d0fda076c1a781cd0a9a42cc68e8c0b104e0c8c1818288805320742c987b3105e00c4132826921661fb40ed81cd00020aac6f580291e4e20b417184848063443c0e1883480532074417850303b61fb408981c1224500964158025105a3e4431b8832804b18dc41985b7217620240128825043e20bc014882707f6184c40f881d0fda044c13985411cad00a640f88250ba220a41fe84e9103a09cc30a87790e9a429c3f64025904a087c3f68113004a18842e8882108da20a42ac9198804b2074413861707f6207c1398023106637ac24a845f201220c2011c637105500863d58b33009e3b9a009c3411665003e2db82a68017205c41681a70ffd0026839800c800f4b3412d40058b32091a001c4d50c6100060058cdb00120ddc0008003067e348c0038d2106f231bc62482c3009201dc6008327000a326401980c900ca1944712814b188a32fc075810d082e1a6c17e400980ee30040018327000a32640198001067e348c06480650cb21c540038d21074a34a40048d2507ae0f6426c80251a4d002600183410001000e00082c3000610d418e914b026e00041e38d2700ee300421a93131a46032469583a3000a326401980071a4201f465581790012345c1278be71c290026005805a800700040018d230776034a001cd29000a326403b8c01006600040038d21074a032419c8065037e196438a80031956387422680d91a4e1364692400380ee30046948339000a326401980c900ca193c33c8001000649ac0bc80531a4d00060008d9f1a3e30041758005193200cc000800f029600240038d211a3e0b0402b800b19b601f45df80af259202a463786f11c4a056c32c8cbf00d2495407580c70c7a042c68b81a51c9233bc02386d480030004007800b19b6) (ReplayFast.packedGroup 6 0x445d805300ae082c31b88bd003e01844588d931ed221d43b1874b04c1007e4548637117a015c10580011176003472e807311623e4401a88b709da15c43b186c7003d01ce4548637117a015c1058053110a000445d800d00463da43b186c70e961c6c01882611ef2068c43a889319fa024c85940619152000445d9221055a227c43a917710d61ddc742405780a622a402b81a31ade4d0202bc053110a22a4006802300ae018472e80310d961c7c7bc889300db1664454800d0c6e22f413290b3048a0aac71c40618b3222a40068637117a099480182450556025a02bc053116222a400088bb001a008c31b88bd006a23dc138800e80a7000445d8255001a008c00088bb001e015c45880531ed1015e0068023001e000445d88a90c6e22f47c888b709da15c4029c7690dc23bba01ec1a7100d000668a858900021ecc45b40018a2a162400685b3108e008c00a82ab000207740cc81d8805b206c12a91b31f4500ae0048022804f32dc05c401f80463994007401b803e163c04e82630036023402782488037182400f802b0036163c99783a10012009c92c91ca8057002403a4027803e18242c783a1265e00ac788801b06da00b474680270012100c304862f1f1e03f403b402780121f1c8e5401f9fd6000e00d9273007a051c201801f24e600f41b980090386079c566801b086a18240298599037601cc1558145273606f401382bd04c623047ac800309aa0f246b58d5f1ace359460e8c8100da3332029c01f001249cc0f38609080637040e2801f24e6013c0f3403d803e41b461b80aa803f007c61b84bb0012006c30486c511ae0fb40aa855100ae0aac6b3402787da16541328d5b2165007e00d84030c1249cc00f939b004e0fb42ca8265216602341224027880649cc00d814706e60024304939b00ae0aac013815500a2358a00fc01b050e49cc004801b080618249cd8147028a0dcc013801f037a16648e5401f82aa0fb415e80571182332c6b1801f00a631fa013c59504ca06dc83c401f87da0554670401b8806182417382e90012006c9b292d3007a009c31580fd08521ac47ac939b0f15006e0508e0900120ba416b82e708f60b842018609013602c43158123005a006c04e826300f5006e00d808f1c1211ec17080b10c56028445b84e905d20b9c30480270b0e378c13680fd024e02bc8d3833f03463d642f3850b003e1d448a780608163028400482e905ce18248f392310165028623d840323f61d041888e09001207d200dc01b1c120b9c05688e7116101ee2c782ab0162028200dc47b0806006c132826309aa01ea00dc2e70036474a059c11d01ee161a00fc40305d20b5c17382e10c120af4624939b003e3fb46e080b323ce03dc016401b9c12002417482e705c230dc155801b0b5502d674082488157023c473402b8056163c27f80aa8163163c0e281950157084c05540af8c56046a029c14f00a502ae2c08e870b0902a62688af32569029e0a492d10281029613f8022813f16dc950409d9e2202e204dc40b09a2430c2e88d431e7e0c341888af31ee63edc099836f0aee18a4097409782c60af2026cd731a5e07c4614404b809601345e981f118c501360fe804c80cf019c426408784de18543678753224e0a6c29283f902521b8a000c1cd053e0002038c39507d9017e04781d522b60b9c8fb405984b60052014c0290915003e02f801500e2213c8398023010e214400780590039003e311884d0c6e003c42a408780e2213c2a0802303563dec3a886cd034220da038c69f10ae01c442a8f911ede006442890730b3e0054429802309da4bd441b8851003a00842a685231019017e34f885680b301ac41b403b89d206840d585411ffd00768d191ab10d6007400c8866803b468c00e859f1ede0d9a00ec367003a203c010c2ff0b223544032401da3763e4443284ed0c460a7400a8011004631ec42440158a3644a428d8015012e008462e8feb003a1fe2010c51b007613cc30280210ffe017c3fa801d0ff218843f9828f0ffa0f3c3fb85ef0de60cf41808059100216dc646916e80b300843ff8737204a1d3c1a9871f25a2255200ec435007613cc28d805f0fea00843ff8019003a200c7b587f6807713cc28d801500be1fd404b80210ffe00ec3fc8019100600743fb8c5d1bbe124c38e87fb0e9a12dc7d18ba70015007600c88030ff2181401087ff1c121ff43f98087039e007201dc51b09e600843ff86210fe614fc4008623053a025c01187b100321fac40180790fe1005604b8023002a1fdc21187210d9a016401a803a80b3443c00a87f708461c843668097004600ee7fd87ee802b00543fc87fd0c6a3fac403401580421ffc00a808f100d005600a829d00be1fd43fe8435012e008c01087ff0c6e201470487f3010e20043d980590b2a200c005911e803b20043fd85b7205a10148248a48802b005430c803a802b005404b8807006a2b3465040158042025c00a829d003a00ea00ac015100e017c04b809b024202746f58605085a1ff431b91451009027604b812100421e143e987f50fd6002c3b58081085e319a04dc015100e017c04b80230042026c00582850d861b5c3f58605012e008c3f7826f0ffa18dc40287f124f2200c55082d08137005440380970046026c3fb82071fc1026e25d8ba709e50056010805f012e18cc40280150382))) (q (q (ReplayFast.packedGroup 6 0x23c0238009159a01a431a88e7004629fc5c1884d0cc640b4150887b170213b4037890f25de15840f686c316b2117c014808680df16545ca81cb17520882034c06f00d212dc2558631095a10441e28bc106dd01be004804700de03e2036ca7f00da2132037c4b500de01a68c0806880df00240478047159a426465c805f0c6a008c4878a7f10f60a840f6406980ca40b40478047001204e431a8b8113e22e0c4268f9917910196047804711cd0186004805f0089013681886350c664ba498382a100fa21a201ccacd0071011e0268607008e144464e4047809a011c30c8061090e1234268840b00ca0b8c03485d1001240e47e68f5b014d01a620584d10ba2181c0208dfd2636019427890390b8a0c4405440658c0e0024301827912dd0186004804702421864032806103860aac64f4061808e0182032c61920de026c0fb40618012014e31a8023219221ea026c607002e12d47614047840a101402784b30d8a181c02b4045826200e600480391e85010e01a80418012020a01ec0511bf500d62c88007008e00d4982911a806b00d40038047090d00d601a859122fe0034023800905c601147c88edb010a010c030800712f600f44648041159a005c0d18052808322dc4c3894f1302269c04a893c807b00340048041159a22dc0fb804d0a32147469c8c090bb600f2020c1f7055635a201ac007001200d4023804300c23e4490681bf0fe6118c2418051009a01041438d688083014456688b71442274452b851d0a2e14640d38064806b011c7c8800700120c9c906911b08c6120c1938035055635a46ae8acd00822b342a688b6808f00242c8910b1f22001c0228607058e42cc4ad82691d1e179c023914301ae377494a80a900d23c6a036c2a11b7101a664e818302c90196309826f22421b2436187590d9e110a021c0431b3e37647b140618b223d847c881d8800f0bb42c88f2505e60b9c022806100ca2d1c7f591530432051c7c890b304d2179c06e80a30c0e015c0038017031e25cc4ab89a7126631d446640658b224cbc303859105e601840328f25028a015c93a87b9026e0412032c4310c590186213900280af00248a44053804636e434f405180560a9488785f8809337ac2db902d22e640b42db8a48804f188c010801f064e0ad402380270b2a072c24e806501ae02d2013c021056a011c00c829d003e00240c6802700a2012481685b71b6e37d2028c7510d9a014c01140499f46467c5bc40478b263f7a013c01f1fd6140c19382f48043011c44e401f808e22740238051004e00841b3801916ee002400c8a33131e06ac00f85890f6622dc05689ef1ffa014a013c04700a200841b38001113600240118e090c460a743108049056a009a024d159205a015c0308b35166e2984024897680c30fec44c8897107e2fac3fd405794d62d444c18b53009309bc0d5868c80434bd40048a1705223e447b78aef0fe6167c2d9802115e2272c0248a9880a3014456d40398c6a1e24702803880a3015c97a808f00a1015e31a8b70808b16cc0224053a2422902028c63516d9011e31b8894807b41ac0f482031a6d00e6011922b014900c62698aa2805b18cc4da4029970226440e68a7e803f263c53e829f14650036004829d0c4600d2001c59525ce4822000c8a9268200e4458801f000222ec0068023000607bc016803d00521f3c08391cd006100f600f802d096626841a9803c805b000445d8039116213ac454802d001a008c0288069007a224a001c001117600e445884eb115200b400f800d0046198c0018069112500f600088bb007222c4275802d10ea007c0068003216607bc88a881b007222c400088bb005a007c006802300fe011c25d8183001e09740b44039915200b400088bb003e00340118ba50072198c7c88003116e01bc449403991521fa40168047001a008c40d8875003e0b9c00e83cf17e21c2435b8039007a08b201cc00104aa22ea016c8a926823b6400fc00d004600b472e80571036007c39086cd007a00c200fc8a9007200340168e5d003e0d4c4428f79112647040294057915200340168e5d110a008c02b81a300621b2c38f8f79112600e42cd801f06a618dc45e90b301260fa484180538842227a01cc0530072206c02bc00d005a22a431b88bd19fa0aac0da405380a618a401c881b000222ec00f8051001a008c01687e91cba221445481a3220600c445886cb037606cc38f8f2b1ef2224c9cd806c80a700e440d800111760034011802d0fd2221402b81a32206014a02bc039103622a4030805700fe33f49a04061879a12740f040578072206c00088bb10ea22a41c086370e061b1445e874b04c222c2029c6c5116100e643a800d005a1fa410f8081203200e2016c01f000222ec006802300a6206c0078271147622f402b8051096e400c45881ef012200b488281391ff1015e51d88bd00a6000445d8255001a12f410c8f03200607bc1544053803e000402982ad24420142029c8a9268222c400f88851152000400680230b2a0994029874f0ea21c1c38f86cd00ae082c80e92f3048a21d402881a300fe1b7464e8381001e0f343be827d1cbd015e45880530e9e1c7c3a386d7003e0d4c44288a900020034011805700a21b7425b88931f92055c007405784ca165404c8251016a4d2a029c265000222ec130887501fe094200fc8851152) (ReplayFast.packedGroup 5 0x394317808b055e48b2018c027172a2b3c0188053172a2a8a018c0271cce008c3ba8b9511f62a8c3159236804f001c6f5801f00062e540218009004e2a8c2f281db03822f7c00a4027804e399c0118062804f007c73380230eea121400485d1006202a2011c4b50045000e02e8002804b009c9a54003804a099424e800707d600bc0014025804a010c17a40259cce010c00f8009186e1014259804705a612ac0128adc80630154829402f9cce086410e8191172a02e49248cfc803f00bc00f8bb900dd00be00f809f0081007e00f902d0b6e09a401880b9037244ac017401f954640b42db8b47078e2924646802c800b007c0024061809e3b94985821b0389017e00c847d008600240ed805f009218c415a80b900c212740e08e1f04b501862ec8bdf01ae45740e0405f801201240ed804300be08ac5ef81c10cc6135a02fd06500a718bc2f24049a51a16ec6f940419bd6012481685b7005a014c2228c8d078e010202bc4bd00450006000805680bb00046fe405580021e4a029c0011d3901360008102808f000472940458002235a020c0010d4d00e60008c0e806f0004966403580024512016c0012091009e0008dc080470004781402180ba099a00fc0011939001600f80050029007e0038a77004e18dc0104005803e001400e8011004601ac44b402194f2010c53d401f80860082002c327003d00060028605000100a60118eef109900963008f33175a497200dc623000d005e8f08007800200160238007003600140d981bb002e117c02f82631eb213540128054802f011c0038385008200140d18038800b006c023801717ee001c13186c51e0200149a18d6d09ea087200dc047000e1b142cc801b002e0e74124401b959a001c02381a30082006c00480448037011c00d81d505ce456a00dc047000e010400d82ce801b00dc0b88efe800f011c01a8047000e2fdc176802d008e001c0148bf7064e0b8400f800d0012186431a930721e2019c974402d80122b340264007808e00d40148007008e005c7d680091c1e496456681a300c221740298327003e019401683fd268d0196708825e800f011c00b80090346181c0038065026200e2032c0091eb6017c2018dc1038d014e08c8038805b005c0d1861925d235fc818816b0059011e0478488805300a4268805f00ca00a40298acd09a2011c047860f0cc6002431a8cff00d1014e023805303ce00240d18acd00521344047860f12be18d4034c06d0045014e032802900d20024268805f0c320454090848700a62eaa037c00923dd01a630c800900d208ec8b4802880d3011c0148031015500a604780470052239c2d986308053)) (q (ReplayFast.packedGroup 4 0x2132008c6370056205400a884101124d12006c0070002004a002c0071bd6117c00480010846424c00283688003001c0068deb004e1204019800103ae00bc24e801500460074457400d800e37ac0138481006600040eb9273261604d4008842b084a0094770802f093a087c93b842f005a005c02c823d002a032c5e7804b05620034658402f800e00046f58481085600ba000c0071bd6120400d8425005a000415a80308067001c6f584250066000401b848124ee00d402c4001809e000201ac2b5003500ce0038deb084a006c01b848124ee10ac02286c500c2005415a825a805f00bc0388ee0806349dc02c402f800e37ac2158034805309c493c4019856a00643688e050db2397c9548028804f3fac003401d8ab20072011c55f0039007e30a803c803301443d3400b869e37aa001c007003e37ac001862300be0052001c003000e37ac00583e507d20aca005c0071bd6000c70f85931e7a167c02b801f03b6010c004849d0242005400593530fc21a3c2a0805a80170704158800b17ba07c4649400380860bd400386230092000c00c8deb23c2010c00f800915462b4405c849d0bce387c07290190c56022c5e88de320ba0132001c0070086007c0048b951cce00bc00180230eea009c7048031096e478455181db038200cc05c83eb0bca) (q (ReplayFast.packedGroup 3 0x44441400d800e001400d829d005637ac22f8009007e004c9918670800b001c00280390036470c00891a517ee0a7401588af001e22e403c8818800b000c002400b800e099424e800b002a08bc6b74005800e0054008801b053a00ac0008883114e001445781ab002e188444886dd0e421b3472f800e800b004400088830056003436186cb0dae1c7c00c8819001e00a445c858b00090066008800111061664002400d8056004442280011106005489788190b32003445a80190e2e001200cc01500561b3c00f401780020bd2009c02b0012000401040118c6e006c14e802b0012004400a8841268a00ec45085990032) (ReplayFast.packedGroup 2 0x3000e00ac000826f000a004400d829d1bd6117c00792970fcd00060038011003637ac14e802b08be0004004800b001e082494b400b8346010c005800c801300ac00a80010356001400888ef008623aa000c00700360014004800126a60a740158deb08be41a4001800f8002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31717 : (runProg 6 (evenMask 217) (s31717,get4 s31717 0) p31717).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2896 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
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
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h64 h69 h76 h84 h94 h95 h96 h98 h112 h116 h123 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u31 := (R u95 Z1553 95)
  have u93 := (R u127 (R u96 (R u95 Z1583 95) 96) 127)
  have u91 := (R u127 (R u96 (R u95 Z1586 95) 96) 127)
  have u87 := (R u127 (R u96 (R u95 Z1588 95) 96) 127)
  have u79 := (R u127 (R u96 (R u95 Z1589 95) 96) 127)
  have u32 := (R u96 Z1606 96)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31717 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z988,Z5308,Z988,Z988⟩,⟨(R u57 Z2099 57),Z6808,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2963 121)⟩,⟨⟨Z267,(R (R Z4864 u12 12) u76 76),Z267,Z267⟩,⟨(R (R Z1311 u30 30) u58 58),(R (R Z5489 u91 91) u112 112),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2282,(R Z6999 u116 116),Z2282,Z2282⟩,Z3428⟩,⟨⟨(R u65 Z430 65),(R Z5014 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1765,Z5695,Z1765,Z1765⟩,⟨Z2556,Z7516,Z2556,Z2556⟩,Z3672⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5155 u84 84),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),(R Z5838 u112 112),(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,(R Z2767 u125 125),Z3840⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4787 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1077,Z5361,Z1077,Z1077⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z6843,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,(R (R (R Z3118 u116 116) u123 123) u128 128)⟩,⟨⟨(R Z297 u69 69),(R (R (R Z4883 u12 12) u76 76) u112 112),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1398,(R Z5529 u93 93),Z1398,Z1398⟩,⟨Z2332,(R Z7135 u116 116),Z2332,Z2332⟩,Z3503⟩,⟨⟨(R Z489 u76 76),(R (R Z5058 u84 84) u91 91),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1815,Z5738,Z1815,Z1815⟩,⟨Z2632,Z7591,Z2632,Z2632⟩,Z3715⟩,⟨⟨Z859,(R Z5184 u84 84),Z859,Z859⟩,⟨Z1974,Z5869,Z1974,Z1974⟩,Z2826,(R (R Z3986 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R (R Z4806 u12 12) u76 76) u91 91) u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1123 u94 94),(R (R Z5423 u91 91) u93 93),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2210,Z6889,Z2210,Z2210⟩,Z3322⟩,⟨⟨(R u7 Z337 7),(R Z4905 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1672 1),(R (R Z5570 u93 93) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2401,Z7326,Z2401,Z2401⟩,Z3551⟩,⟨⟨(R (R (R Z646 u69 69) u79 79) u93 93),(R (R Z5091 u84 84) u91 91),(R (R (R Z646 u69 69) u79 79) u93 93),(R (R (R Z646 u69 69) u79 79) u93 93)⟩,⟨(R u98 Z1846 98),(R Z5772 u112 112),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2670,(R Z7641 u116 116),Z2670,Z2670⟩,Z3756⟩,⟨⟨(R Z912 u84 84),(R Z5225 u93 93),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u71 Z2016 71),Z6478,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u127 Z2865 127),Z4566⟩⟩,⟨⟨⟨Z141,(R (R (R Z4842 u12 12) u76 76) u112 112),Z141,Z141⟩,⟨(R Z1208 u32 32),(R Z5465 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2243,Z6942,Z2243,Z2243⟩,Z3380⟩,⟨⟨(R u71 Z369 71),Z4942,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u98 Z1749 98),Z5674,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u64 Z2471 64),Z7448,(R u64 Z2471 64),(R u64 Z2471 64)⟩,Z3596⟩,⟨⟨Z689,(R (R Z5131 u84 84) u112 112),Z689,Z689⟩,⟨Z1900,(R Z5800 u112 112),Z1900,Z1900⟩,⟨Z2686,Z7753,Z2686,Z2686⟩,Z3803⟩,⟨⟨Z972,Z5274,Z972,Z972⟩,⟨Z2059,Z6737,Z2059,Z2059⟩,(R (R Z2926 u116 116) u128 128),(R (R Z4745 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4768 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z994,(R Z5321 u91 91),Z994,Z994⟩,⟨(R u121 Z2119 121),Z6814,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z272,(R (R (R Z4869 u12 12) u76 76) u112 112),Z272,Z272⟩,⟨Z1317,(R Z5494 u91 91),Z1317,Z1317⟩,⟨(R Z2292 u76 76),Z7055,(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3445⟩,⟨⟨Z459,(R Z5022 u112 112),Z459,Z459⟩,⟨Z1790,Z5700,Z1790,Z1790⟩,⟨(R (R Z2584 u34 34) u58 58),Z7557,(R (R Z2584 u34 34) u58 58),(R (R Z2584 u34 34) u58 58)⟩,Z3679⟩,⟨⟨(R u1 Z814 1),(R (R Z5165 u84 84) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1955 98),(R Z5843 u112 112),(R u98 Z1955 98),(R u98 Z1955 98)⟩,(R u126 Z2800 126),Z3859⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4791 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5376,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u98 Z2171 98),Z6865,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4887 u12 12) u76 76) u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u96 Z1433 96),(R Z5542 u93 93),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2342 u125 125),Z7203,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3512⟩,⟨⟨Z493,(R Z5065 u84 84),Z493,Z493⟩,⟨Z1823,Z5748,Z1823,Z1823⟩,⟨Z2651,(R Z7595 u116 116),Z2651,Z2651⟩,Z3727⟩,⟨⟨Z877,(R Z5190 u84 84),Z877,Z877⟩,⟨(R u7 Z1986 7),Z6030,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2848,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R (R Z4814 u12 12) u76 76) u93 93),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1128 u94 94),(R Z5443 u91 91),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2220,Z6895,Z2220,Z2220⟩,Z3328⟩,⟨⟨(R u7 Z341 7),(R Z4917 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5584 u93 93),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2425 u63 63),Z7337,(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3568⟩,⟨⟨(R (R (R Z651 u69 69) u79 79) u93 93),(R (R Z5096 u84 84) u91 91),(R (R (R Z651 u69 69) u79 79) u93 93),(R (R (R Z651 u69 69) u79 79) u93 93)⟩,⟨(R u98 Z1855 98),Z5777,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨Z2674,Z7674,Z2674,Z2674⟩,Z3776⟩,⟨⟨(R Z916 u84 84),Z5249,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u71 Z2022 71),(R Z6526 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2884,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4846 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u96 Z1228 96),(R Z5471 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2248,(R Z6957 u116 116),Z2248,Z2248⟩,Z3386⟩,⟨⟨(R u1 Z389 1),(R (R Z4959 u91 91) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u98 Z1753 98),Z5678,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R u57 Z2509 57),(R Z7484 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3644⟩,⟨⟨(R Z702 u94 94),(R Z5135 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1911,Z5812,Z1911,Z1911⟩,⟨Z2735,(R Z7764 u116 116),Z2735,Z2735⟩,Z3809⟩,⟨⟨Z976,Z5283,Z976,Z976⟩,⟨Z2072,Z6782,Z2072,Z2072⟩,(R u57 Z2939 57),(R (R Z4749 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4774 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1046,Z5352,Z1046,Z1046⟩,⟨(R u121 Z2126 121),Z6819,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z3022 57)⟩,⟨⟨Z288,(R (R Z4873 u12 12) u76 76),Z288,Z288⟩,⟨(R Z1337 u94 94),(R Z5504 u91 91),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2310,Z7078,Z2310,Z2310⟩,Z3469⟩,⟨⟨Z472,(R Z5037 u112 112),Z472,Z472⟩,⟨Z1796,Z5711,Z1796,Z1796⟩,⟨(R u98 Z2605 98),Z7568,(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3692⟩,⟨⟨(R u65 Z843 65),(R (R Z5172 u84 84) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1960,(R Z5848 u112 112),Z1960,Z1960⟩,(R u126 Z2809 126),Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4795 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R Z5390 u112 112),Z1103,Z1103⟩,⟨(R u98 Z2180 98),(R Z6876 u116 116),(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z317 7),(R (R Z4892 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R Z5549 u93 93),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨(R Z2347 u125 125),(R Z7285 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3527⟩,⟨⟨Z519,(R Z5070 u84 84),Z519,Z519⟩,⟨Z1827,Z5758,Z1827,Z1827⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z7616 u116 116),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3735⟩,⟨⟨Z895,Z5200,Z895,Z895⟩,⟨(R u7 Z1993 7),Z6294,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2852,(R (R Z4026 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5447 u91 91) u112 112),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2228,(R Z6899 u116 116),Z2228,Z2228⟩,Z3352⟩,⟨⟨(R u71 Z361 71),(R Z4922 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u65 Z1703 65),Z5657,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u127 Z2439 127),(R Z7393 u116 116),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3574⟩,⟨⟨Z657,(R (R Z5103 u84 84) u93 93),Z657,Z657⟩,⟨(R Z1869 u116 116),Z5790,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2678,(R Z7695 u116 116),Z2678,Z2678⟩,Z3783⟩,⟨⟨Z940,Z5256,Z940,Z940⟩,⟨Z2042,Z6713,Z2042,Z2042⟩,(R u64 Z2896 64),Z4703⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4854 u12 12) u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u57 Z1242 57),(R Z5476 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2256,Z6965,Z2256,Z2256⟩,Z3413⟩,⟨⟨(R u1 Z398 1),(R Z4964 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u98 Z1757 98),Z5683,(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u121 Z2538 121),Z7495,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3651⟩,⟨⟨(R u7 Z710 7),(R Z5145 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1921 u69 69),(R Z5820 u112 112),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7825 u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3824⟩,⟨⟨Z980,(R Z5292 u112 112),Z980,Z980⟩,⟨Z2079,Z6795,Z2079,Z2079⟩,(R u57 Z2946 57),(R (R (R (R Z4754 u12 12) u76 76) u84 84) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4781 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R (R Z1073 u69 69) u87 87) u93 93),(R Z5356 u112 112),(R (R (R Z1073 u69 69) u87 87) u93 93),(R (R (R Z1073 u69 69) u87 87) u93 93)⟩,⟨Z2140,Z6835,Z2140,Z2140⟩,Z3071⟩,⟨⟨Z293,(R (R Z4878 u12 12) u76 76),Z293,Z293⟩,⟨(R Z1363 u31 31),(R Z5524 u93 93),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7097,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3475⟩,⟨⟨Z485,Z5045,Z485,Z485⟩,⟨Z1805,(R Z5732 u112 112),Z1805,Z1805⟩,⟨Z2619,Z7583,Z2619,Z2619⟩,Z3708⟩,⟨⟨(R u65 Z851 65),(R (R Z5176 u84 84) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1965,Z5858,Z1965,Z1965⟩,(R u126 Z2816 126),Z3955⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4801 u12 12) u76 76) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1114,(R Z5400 u112 112),Z1114,Z1114⟩,⟨Z2196,Z6885,Z2196,Z2196⟩,Z3317⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R Z4898 u12 12) u76 76),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨(R u96 (R u95 Z1640 95) 96),(R (R Z5566 u93 93) u112 112),(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R u126 Z2391 126),Z7303,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3545⟩,⟨⟨Z599,(R Z5080 u84 84),Z599,Z599⟩,⟨Z1837,(R Z5768 u112 112),Z1837,Z1837⟩,⟨(R Z2665 u123 123),Z7629,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3750⟩,⟨⟨Z908,(R (R Z5215 u91 91) u112 112),Z908,Z908⟩,⟨(R u71 Z2007 71),Z6386,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2857,Z4103⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4838 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1195,(R (R Z5457 u91 91) u112 112),Z1195,Z1195⟩,⟨(R Z2239 u123 123),Z6926,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3359⟩,⟨⟨(R u71 Z365 71),Z4933,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u98 Z1741 98),Z5669,(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2459,Z7412,Z2459,Z2459⟩,Z3591⟩,⟨⟨Z679,(R Z5127 u84 84),Z679,Z679⟩,⟨Z1894,(R Z5796 u112 112),Z1894,Z1894⟩,⟨Z2682,(R Z7728 u116 116),Z2682,Z2682⟩,Z3789⟩,⟨⟨(R (R Z966 u84 84) u87 87),Z5269,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2053,Z6720,Z2053,Z2053⟩,Z2907,(R (R (R Z4736 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4860 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1282 u91 91) u93 93),(R Z5482 u91 91),(R (R Z1282 u91 91) u93 93),(R (R Z1282 u91 91) u93 93)⟩,⟨(R Z2267 u12 12),(R Z6980 u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3422⟩,⟨⟨(R u65 Z422 65),(R Z4995 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u98 Z1761 98),(R Z5690 u112 112),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u121 Z2547 121),Z7506,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3663⟩,⟨⟨(R u7 Z723 7),(R (R Z5150 u84 84) u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1928,Z5828,Z1928,Z1928⟩,⟨Z2758,(R Z7844 u116 116),Z2758,Z2758⟩,Z3833⟩,⟨⟨Z984,(R Z5296 u112 112),Z984,Z984⟩,⟨Z2083,Z6802,Z2083,Z2083⟩,(R u121 Z2952 121),(R (R (R Z4759 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4764 u12 12) u76 76) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z989,Z5310,Z989,Z989⟩,⟨(R u121 Z2112 121),Z6811,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨Z268,(R (R Z4865 u12 12) u76 76),Z268,Z268⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5490 u91 91) u112 112),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2289 u112 112),(R Z7029 u116 116),(R Z2289 u112 112),(R Z2289 u112 112)⟩,Z3430⟩,⟨⟨(R u65 Z431 65),Z5015,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1773,Z5696,Z1773,Z1773⟩,⟨Z2560,Z7518,Z2560,Z2560⟩,Z3674⟩,⟨⟨(R u96 Z798 96),(R Z5157 u84 84),(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u98 Z1951 98),(R Z5839 u112 112),(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R Z2769 u125 125),Z3841⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4788 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1079,Z5363,Z1079,Z1079⟩,⟨(R (R (R Z2162 u34 34) u46 46) u58 58),(R Z6846 u116 116),(R (R (R Z2162 u34 34) u46 46) u58 58),(R (R (R Z2162 u34 34) u46 46) u58 58)⟩,(R (R (R Z3119 u116 116) u123 123) u128 128)⟩,⟨⟨(R Z298 u69 69),(R (R (R Z4884 u12 12) u76 76) u112 112),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1403,(R Z5530 u93 93),Z1403,Z1403⟩,⟨Z2334,Z7163,Z2334,Z2334⟩,Z3505⟩,⟨⟨(R Z490 u76 76),(R (R Z5059 u84 84) u93 93),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1816,Z5741,Z1816,Z1816⟩,⟨Z2635,Z7592,Z2635,Z2635⟩,Z3716⟩,⟨⟨Z864,(R Z5185 u84 84),Z864,Z864⟩,⟨Z1977,Z5974,Z1977,Z1977⟩,Z2832,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1124 u94 94),(R (R (R Z5424 u91 91) u93 93) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2212,Z6890,Z2212,Z2212⟩,Z3323⟩,⟨⟨(R u7 Z338 7),(R (R Z4906 u84 84) u91 91),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5575 u93 93),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2402,Z7327,Z2402,Z2402⟩,Z3563⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z5092 u84 84) u91 91),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u98 Z1848 98),Z5774,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2671,(R Z7650 u116 116),Z2671,Z2671⟩,Z3757⟩,⟨⟨(R Z913 u84 84),(R (R Z5228 u93 93) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2018 71),Z6506,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u127 Z2868 127),Z4571⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4843 u12 12) u76 76),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u96 Z1222 96),(R (R Z5466 u91 91) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2244,Z6946,Z2244,Z2244⟩,Z3382⟩,⟨⟨(R u71 Z370 71),(R Z4945 u112 112),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u98 Z1750 98),Z5675,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2472,(R Z7451 u116 116),Z2472,Z2472⟩,Z3613⟩,⟨⟨Z693,(R Z5132 u84 84),Z693,Z693⟩,⟨Z1902,Z5802,Z1902,Z1902⟩,⟨Z2689,Z7754,Z2689,Z2689⟩,Z3805⟩,⟨⟨Z973,Z5275,Z973,Z973⟩,⟨Z2062,(R Z6746 u116 116),Z2062,Z2062⟩,(R Z2928 u128 128),(R (R Z4746 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1023,(R Z5324 u91 91),Z1023,Z1023⟩,⟨(R u121 Z2121 121),(R Z6816 u116 116),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z284,(R (R Z4870 u12 12) u76 76),Z284,Z284⟩,⟨Z1322,(R Z5495 u91 91),Z1322,Z1322⟩,⟨(R (R Z2293 u76 76) u112 112),Z7064,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3454⟩,⟨⟨(R Z461 u12 12),(R Z5029 u112 112),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1791,Z5703,Z1791,Z1791⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),(R Z7559 u116 116),(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3689⟩,⟨⟨(R u1 Z817 1),(R Z5167 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u98 Z1956 98),(R Z5844 u112 112),(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u126 Z2803 126),Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4792 u12 12) u76 76) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5377,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u98 Z2173 98),(R Z6867 u116 116),(R u98 Z2173 98),(R u98 Z2173 98)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z314 7),(R (R Z4889 u12 12) u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R Z5544 u93 93) u112 112),(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,⟨(R Z2344 u125 125),Z7217,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3517⟩,⟨⟨(R Z514 u12 12),(R (R Z5066 u84 84) u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1824,Z5750,Z1824,Z1824⟩,⟨Z2652,Z7596,Z2652,Z2652⟩,Z3729⟩,⟨⟨Z879,(R Z5193 u91 91),Z879,Z879⟩,⟨(R u7 Z1987 7),Z6154,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2849 u63 63),(R (R Z4014 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4817 u12 12) u76 76) u93 93),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5444 u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2222,Z6896,Z2222,Z2222⟩,Z3339⟩,⟨⟨(R u7 Z342 7),(R Z4918 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1698 65),Z5653,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2426 u63 63),Z7357,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3569⟩,⟨⟨Z652,(R (R Z5097 u84 84) u91 91),Z652,Z652⟩,⟨(R u98 Z1857 98),Z5781,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2675,(R Z7676 u116 116),Z2675,Z2675⟩,Z3778⟩,⟨⟨Z917,Z5250,Z917,Z917⟩,⟨(R u71 Z2023 71),(R Z6562 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2885,Z4675⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4847 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5473 u91 91),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2250,Z6959,Z2250,Z2250⟩,Z3388⟩,⟨⟨(R u1 Z392 1),(R Z4960 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u98 Z1754 98),(R Z5680 u112 112),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R u57 Z2512 57),Z7489,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3645⟩,⟨⟨(R Z703 u94 94),(R Z5136 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1914,Z5814,Z1914,Z1914⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7766 u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3818⟩,⟨⟨Z977,(R Z5285 u112 112),Z977,Z977⟩,⟨Z2075,(R Z6791 u116 116),Z2075,Z2075⟩,(R u57 Z2940 57),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4775 u12 12) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1056,Z5353,Z1056,Z1056⟩,⟨(R u121 Z2128 121),(R Z6827 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3032 57)⟩,⟨⟨Z289,(R (R Z4874 u12 12) u76 76),Z289,Z289⟩,⟨(R Z1339 u94 94),(R Z5506 u91 91),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7082,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3470⟩,⟨⟨Z473,(R Z5038 u112 112),Z473,Z473⟩,⟨Z1797,Z5714,Z1797,Z1797⟩,⟨(R Z2608 u116 116),Z7572,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3694⟩,⟨⟨(R u65 Z845 65),(R (R Z5173 u84 84) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1961 98),(R Z5850 u112 112),(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R u126 Z2812 126),Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4796 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,Z5395,Z1105,Z1105⟩,⟨Z2185,(R Z6879 u116 116),Z2185,Z2185⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u71 Z319 71),(R (R Z4894 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5557 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u126 Z2380 126),(R Z7288 u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3528⟩,⟨⟨(R (R (R Z540 u76 76) u79 79) u91 91),(R Z5071 u84 84),(R (R (R Z540 u76 76) u79 79) u91 91),(R (R (R Z540 u76 76) u79 79) u91 91)⟩,⟨Z1828,Z5759,Z1828,Z1828⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7621 u116 116),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3737⟩,⟨⟨Z897,(R Z5201 u112 112),Z897,Z897⟩,⟨(R u7 Z1995 7),Z6354,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u127 Z2853 127),(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4822 u12 12) u76 76) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5448 u91 91),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2233,Z6900,Z2233,Z2233⟩,Z3353⟩,⟨⟨(R u71 Z362 71),Z4927,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1704 65),Z5661,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u127 Z2441 127),Z7398,(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3579⟩,⟨⟨Z663,(R (R (R Z5108 u84 84) u93 93) u112 112),Z663,Z663⟩,⟨Z1871,Z5791,Z1871,Z1871⟩,⟨Z2679,Z7714,Z2679,Z2679⟩,Z3784⟩,⟨⟨Z942,(R Z5261 u112 112),Z942,Z942⟩,⟨Z2044,Z6717,Z2044,Z2044⟩,Z2897,(R (R (R Z4733 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4856 u12 12) u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u57 Z1248 57),(R Z5478 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2259,(R Z6969 u116 116),Z2259,Z2259⟩,Z3415⟩,⟨⟨(R u65 Z415 65),(R (R Z4972 u93 93) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u98 Z1758 98),(R Z5687 u112 112),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u121 Z2541 121),Z7496,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3653⟩,⟨⟨(R u7 Z714 7),(R Z5146 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1922 u69 69),(R Z5821 u112 112),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2748,(R Z7828 u116 116),Z2748,Z2748⟩,Z3825⟩,⟨⟨Z981,(R Z5293 u112 112),Z981,Z981⟩,⟨(R Z2080 u112 112),Z6796,(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u57 Z2947 57),(R (R (R Z4756 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4782 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1074 u69 69) u93 93),Z5357,(R (R Z1074 u69 69) u93 93),(R (R Z1074 u69 69) u93 93)⟩,⟨(R (R (R Z2157 u34 34) u46 46) u58 58),(R Z6837 u116 116),(R (R (R Z2157 u34 34) u46 46) u58 58),(R (R (R Z2157 u34 34) u46 46) u58 58)⟩,(R u64 Z3088 64)⟩,⟨⟨(R Z294 u69 69),(R (R Z4879 u12 12) u76 76),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1365,(R (R Z5525 u93 93) u112 112),Z1365,Z1365⟩,⟨Z2323,(R Z7105 u116 116),Z2323,Z2323⟩,Z3489⟩,⟨⟨Z486,Z5049,Z486,Z486⟩,⟨Z1808,(R Z5733 u112 112),Z1808,Z1808⟩,⟨Z2620,Z7584,Z2620,Z2620⟩,Z3710⟩,⟨⟨(R u65 Z853 65),(R Z5178 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1966,Z5860,Z1966,Z1966⟩,(R u126 Z2818 126),(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1115,(R Z5401 u112 112),Z1115,Z1115⟩,⟨Z2198,Z6886,Z2198,Z2198⟩,Z3318⟩,⟨⟨Z334,(R (R Z4899 u12 12) u76 76),Z334,Z334⟩,⟨(R u96 Z1649 96),(R (R Z5567 u93 93) u112 112),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u126 Z2393 126),(R Z7318 u116 116),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3546⟩,⟨⟨Z609,(R (R Z5081 u84 84) u112 112),Z609,Z609⟩,⟨Z1838,(R Z5769 u112 112),Z1838,Z1838⟩,⟨Z2667,(R Z7632 u116 116),Z2667,Z2667⟩,Z3752⟩,⟨⟨Z909,(R Z5216 u91 91),Z909,Z909⟩,⟨(R u71 Z2010 71),Z6390,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u127 Z2859 127),(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4839 u12 12) u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1203 u32 32),(R Z5458 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2240 u123 123),Z6928,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3372⟩,⟨⟨(R u71 Z366 71),Z4934,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u98 Z1743 98),Z5670,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2461,Z7413,Z2461,Z2461⟩,Z3593⟩,⟨⟨Z680,(R Z5128 u84 84),Z680,Z680⟩,⟨Z1895,(R Z5797 u112 112),Z1895,Z1895⟩,⟨Z2683,Z7749,Z2683,Z2683⟩,Z3792⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z5270 u112 112),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨Z2054,(R Z6729 u116 116),Z2054,Z2054⟩,Z2914,(R (R (R Z4737 u12 12) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4861 u12 12) u76 76) u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1288,(R Z5485 u91 91),Z1288,Z1288⟩,⟨Z2270,Z6988,Z2270,Z2270⟩,Z3424⟩,⟨⟨(R u65 Z424 65),Z4997,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u98 Z1762 98),(R Z5691 u112 112),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R u121 Z2548 121),Z7508,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3665⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5151 u84 84),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z5830,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨Z2761,(R Z7848 u116 116),Z2761,Z2761⟩,Z3835⟩,⟨⟨Z985,Z5301,Z985,Z985⟩,⟨(R u57 Z2086 57),(R Z6804 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2953 121),(R (R (R Z4760 u12 12) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4765 u12 12) u76 76) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z990,(R Z5315 u91 91),Z990,Z990⟩,⟨(R u121 Z2115 121),Z6812,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z269,(R (R Z4866 u12 12) u76 76),Z269,Z269⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5491 u91 91) u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2290 u76 76) u112 112),(R Z7032 u116 116),(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3441⟩,⟨⟨Z436,Z5016,Z436,Z436⟩,⟨Z1787,Z5698,Z1787,Z1787⟩,⟨(R (R (R Z2581 u34 34) u54 54) u58 58),(R Z7520 u116 116),(R (R (R Z2581 u34 34) u54 54) u58 58),(R (R (R Z2581 u34 34) u54 54) u58 58)⟩,Z3675⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R (R Z5158 u84 84) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1952,(R Z5840 u112 112),Z1952,Z1952⟩,(R Z2770 u125 125),Z3854⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4789 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1082,(R Z5366 u112 112),Z1082,Z1082⟩,⟨(R u98 Z2164 98),Z6847,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4885 u12 12) u76 76) u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1409,(R (R Z5535 u93 93) u112 112),Z1409,Z1409⟩,⟨Z2336,(R Z7165 u116 116),Z2336,Z2336⟩,Z3506⟩,⟨⟨Z491,(R Z5063 u84 84),Z491,Z491⟩,⟨Z1817,Z5743,Z1817,Z1817⟩,⟨Z2637,Z7593,Z2637,Z2637⟩,Z3722⟩,⟨⟨Z866,(R Z5187 u84 84),Z866,Z866⟩,⟨(R u7 Z1981 7),Z5986,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2838,(R (R Z4002 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1126 u94 94),(R (R Z5428 u91 91) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2216,Z6891,Z2216,Z2216⟩,Z3326⟩,⟨⟨(R u7 Z339 7),(R (R Z4914 u84 84) u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z5579 u93 93),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2422 u63 63),Z7328,(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z3564⟩,⟨⟨(R (R (R Z649 u69 69) u79 79) u93 93),(R (R Z5094 u84 84) u91 91),(R (R (R Z649 u69 69) u79 79) u93 93),(R (R (R Z649 u69 69) u79 79) u93 93)⟩,⟨Z1849,Z5775,Z1849,Z1849⟩,⟨Z2672,(R Z7671 u116 116),Z2672,Z2672⟩,Z3763⟩,⟨⟨(R Z914 u84 84),(R Z5231 u93 93),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u71 Z2019 71),Z6514,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2874 u87 87),Z4582⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4844 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u96 Z1223 96),(R Z5468 u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2245,Z6953,Z2245,Z2245⟩,Z3384⟩,⟨⟨Z386,Z4946,Z386,Z386⟩,⟨(R u98 Z1751 98),Z5676,(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨(R u64 Z2474 64),Z7479,(R u64 Z2474 64),(R u64 Z2474 64)⟩,Z3620⟩,⟨⟨(R Z699 u94 94),(R Z5133 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1903,Z5805,Z1903,Z1903⟩,⟨Z2691,(R Z7757 u116 116),Z2691,Z2691⟩,Z3806⟩,⟨⟨Z974,(R Z5278 u112 112),Z974,Z974⟩,⟨Z2068,Z6779,Z2068,Z2068⟩,(R (R Z2929 u116 116) u128 128),(R (R Z4747 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1030,(R Z5328 u93 93),Z1030,Z1030⟩,⟨(R u121 Z2123 121),Z6817,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z3020 57)⟩,⟨⟨Z285,(R (R Z4871 u12 12) u76 76),Z285,Z285⟩,⟨Z1328,(R Z5497 u91 91),Z1328,Z1328⟩,⟨(R (R Z2294 u76 76) u112 112),Z7068,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,Z3456⟩,⟨⟨(R Z462 u12 12),Z5034,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1793,Z5705,Z1793,Z1793⟩,⟨(R (R (R Z2586 u34 34) u54 54) u58 58),Z7561,(R (R (R Z2586 u34 34) u54 54) u58 58),(R (R (R Z2586 u34 34) u54 54) u58 58)⟩,Z3690⟩,⟨⟨(R u1 Z823 1),(R Z5168 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u98 Z1957 98),(R Z5845 u112 112),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u126 Z2806 126),Z3862⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4793 u12 12) u76 76),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5380,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2175,(R Z6872 u116 116),Z2175,Z2175⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z315 7),(R (R Z4890 u12 12) u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5545 u93 93),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R Z2345 u125 125),(R Z7225 u116 116),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3519⟩,⟨⟨(R Z515 u12 12),(R Z5068 u84 84),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1825,(R Z5754 u112 112),Z1825,Z1825⟩,⟨Z2655,Z7613,Z2655,Z2655⟩,Z3732⟩,⟨⟨Z882,Z5196,Z882,Z882⟩,⟨(R u7 Z1990 7),Z6178,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2850 u63 63),(R (R (R Z4021 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R (R (R Z4819 u12 12) u76 76) u93 93) u112 112),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u7 Z1135 7),(R Z5445 u91 91),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2224,Z6897,Z2224,Z2224⟩,Z3341⟩,⟨⟨(R u7 Z343 7),(R Z4919 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u65 Z1700 65),Z5654,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2427 u63 63),(R Z7360 u116 116),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3570⟩,⟨⟨Z653,(R (R Z5098 u84 84) u91 91),Z653,Z653⟩,⟨(R u98 Z1859 98),Z5784,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨Z2676,(R Z7680 u116 116),Z2676,Z2676⟩,Z3780⟩,⟨⟨Z926,(R Z5251 u112 112),Z926,Z926⟩,⟨Z2030,(R Z6646 u116 116),Z2030,Z2030⟩,Z2888,Z4695⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4852 u12 12) u76 76) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1235,(R (R Z5474 u91 91) u112 112),Z1235,Z1235⟩,⟨Z2253,Z6960,Z2253,Z2253⟩,Z3390⟩,⟨⟨(R u1 Z395 1),(R Z4961 u91 91),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u98 Z1755 98),Z5681,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R u57 Z2518 57),Z7490,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3647⟩,⟨⟨(R Z704 u94 94),(R (R Z5141 u84 84) u112 112),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1919 u69 69),(R Z5817 u112 112),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7768 u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3821⟩,⟨⟨Z978,Z5287,Z978,Z978⟩,⟨(R Z2077 u112 112),Z6793,(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u57 Z2941 57),(R (R (R Z4752 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4777 u12 12) u76 76) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5354,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2131,Z6829,Z2131,Z2131⟩,(R u57 Z3033 57)⟩,⟨⟨Z290,(R (R (R Z4876 u12 12) u76 76) u112 112),Z290,Z290⟩,⟨(R Z1340 u94 94),(R Z5522 u93 93),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7093 u116 116),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3471⟩,⟨⟨Z476,(R Z5040 u112 112),Z476,Z476⟩,⟨Z1799,Z5715,Z1799,Z1799⟩,⟨Z2613,(R Z7576 u116 116),Z2613,Z2613⟩,Z3696⟩,⟨⟨(R u65 Z847 65),(R (R Z5174 u84 84) u112 112),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u98 Z1962 98),Z5854,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u126 Z2813 126),Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4797 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R Z5397 u112 112),Z1108,Z1108⟩,⟨Z2189,(R Z6883 u116 116),Z2189,Z2189⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u71 Z322 71),(R (R Z4895 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R (R Z5559 u93 93) u112 112),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨(R u126 Z2382 126),Z7293,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3531⟩,⟨⟨(R (R Z541 u76 76) u79 79),(R (R Z5073 u84 84) u91 91),(R (R Z541 u76 76) u79 79),(R (R Z541 u76 76) u79 79)⟩,⟨Z1835,Z5762,Z1835,Z1835⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7625 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3738⟩,⟨⟨Z899,(R Z5210 u91 91),Z899,Z899⟩,⟨(R u7 Z1996 7),Z6362,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2854,(R (R Z4038 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4823 u12 12) u76 76) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5450 u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2236 u123 123),Z6918,(R Z2236 u123 123),(R Z2236 u123 123)⟩,Z3355⟩,⟨⟨(R u71 Z363 71),(R Z4930 u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u98 Z1739 98),(R Z5665 u112 112),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R u127 Z2444 127),Z7407,(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3585⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5112 u84 84) u93 93),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1879,Z5793,Z1879,Z1879⟩,⟨Z2680,Z7723,Z2680,Z2680⟩,Z3786⟩,⟨⟨Z943,Z5266,Z943,Z943⟩,⟨Z2047,Z6718,Z2047,Z2047⟩,(R u64 Z2898 64),(R (R Z4734 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z4857 u12 12) u76 76),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u121 Z1270 121),(R Z5479 u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2264 u12 12),Z6976,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3417⟩,⟨⟨(R u65 Z418 65),(R Z4977 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u98 Z1759 98),(R Z5688 u112 112),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨(R u121 Z2542 121),Z7497,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3658⟩,⟨⟨(R u7 Z716 7),(R Z5148 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1923 u69 69),Z5825,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2755,(R Z7835 u116 116),Z2755,Z2755⟩,Z3827⟩,⟨⟨Z982,(R Z5294 u112 112),Z982,Z982⟩,⟨(R Z2081 u112 112),Z6800,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z4757 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4784 u12 12) u76 76) u91 91),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u93 93),Z5358,(R (R (R Z1075 u69 69) u87 87) u93 93),(R (R (R Z1075 u69 69) u87 87) u93 93)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6841,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u64 Z3090 64)⟩,⟨⟨(R Z295 u69 69),(R (R Z4880 u12 12) u76 76),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1394,(R Z5526 u93 93),Z1394,Z1394⟩,⟨Z2325,(R Z7126 u116 116),Z2325,Z2325⟩,Z3498⟩,⟨⟨(R Z487 u76 76),Z5052,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1813,(R Z5735 u112 112),Z1813,Z1813⟩,⟨Z2623,(R Z7586 u116 116),Z2623,Z2623⟩,Z3712⟩,⟨⟨(R u65 Z854 65),(R Z5180 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u98 Z1968 98),Z5864,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2821,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4804 u12 12) u76 76) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1118,Z5415,Z1118,Z1118⟩,⟨Z2204,Z6887,Z2204,Z2204⟩,Z3319⟩,⟨⟨(R u7 Z335 7),(R (R Z4901 u12 12) u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R Z5568 u93 93) u112 112),(R (R u96 (R Z1658 u94 94) 96) u128 128),(R (R u96 (R Z1658 u94 94) 96) u128 128)⟩,⟨(R u126 Z2394 126),Z7320,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3547⟩,⟨⟨Z621,(R Z5086 u84 84),Z621,Z621⟩,⟨(R Z1839 u34 34),(R Z5770 u112 112),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2668,Z7637,Z2668,Z2668⟩,Z3753⟩,⟨⟨Z910,(R Z5218 u91 91),Z910,Z910⟩,⟨(R u71 Z2012 71),(R Z6394 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u127 Z2862 127),(R Z4403 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4840 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1205,(R Z5462 u91 91),Z1205,Z1205⟩,⟨(R Z2241 u123 123),Z6932,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3373⟩,⟨⟨(R u71 Z367 71),Z4935,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u98 Z1744 98),Z5672,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u64 Z2462 64),(R Z7421 u116 116),(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3594⟩,⟨⟨Z682,(R Z5129 u84 84),Z682,Z682⟩,⟨Z1897,(R Z5798 u112 112),Z1897,Z1897⟩,⟨Z2684,Z7750,Z2684,Z2684⟩,Z3799⟩,⟨⟨(R (R Z969 u87 87) u91 91),Z5271,(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2055,Z6734,Z2055,Z2055⟩,Z2920,(R (R Z4741 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4862 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1302,(R Z5486 u91 91),Z1302,Z1302⟩,⟨Z2271,(R Z6990 u116 116),Z2271,Z2271⟩,Z3425⟩,⟨⟨(R u65 Z427 65),Z5000,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u98 Z1763 98),Z5693,(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R u121 Z2550 121),(R Z7510 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3670⟩,⟨⟨(R Z780 u12 12),(R Z5152 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5833,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z2764,(R Z7849 u116 116),Z2764,Z2764⟩,Z3837⟩,⟨⟨Z986,Z5303,Z986,Z986⟩,⟨(R u57 Z2089 57),Z6806,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2961 121),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z992,(R (R Z5320 u91 91) u112 112),Z992,Z992⟩,⟨(R u121 Z2117 121),Z6813,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z270,(R (R Z4868 u12 12) u76 76),Z270,Z270⟩,⟨Z1316,(R (R Z5492 u91 91) u112 112),Z1316,Z1316⟩,⟨(R (R Z2291 u76 76) u112 112),Z7054,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,Z3443⟩,⟨⟨Z440,Z5019,Z440,Z440⟩,⟨Z1788,Z5699,Z1788,Z1788⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7529 u116 116),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3677⟩,⟨⟨Z811,(R Z5163 u84 84),Z811,Z811⟩,⟨Z1954,(R Z5841 u112 112),Z1954,Z1954⟩,(R Z2771 u125 125),Z3858⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4790 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z5375 u112 112),Z1088,Z1088⟩,⟨(R u98 Z2167 98),Z6864,(R u98 Z2167 98),(R u98 Z2167 98)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4886 u12 12) u76 76) u112 112),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1415 u12 12) u32 32),(R Z5540 u93 93),(R (R Z1415 u12 12) u32 32),(R (R Z1415 u12 12) u32 32)⟩,⟨Z2339,(R Z7168 u116 116),Z2339,Z2339⟩,Z3509⟩,⟨⟨(R Z492 u76 76),(R Z5064 u84 84),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1818,Z5745,Z1818,Z1818⟩,⟨Z2639,Z7594,Z2639,Z2639⟩,Z3725⟩,⟨⟨Z875,(R Z5188 u84 84),Z875,Z875⟩,⟨(R u7 Z1984 7),(R Z6022 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z2846 u63 63),(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1127 u94 94),(R (R Z5429 u91 91) u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2217,Z6894,Z2217,Z2217⟩,Z3327⟩,⟨⟨(R u7 Z340 7),(R Z4915 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5582 u93 93),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2423,(R Z7330 u116 116),Z2423,Z2423⟩,Z3566⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R (R Z5095 u84 84) u91 91) u112 112),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨Z1853,Z5776,Z1853,Z1853⟩,⟨Z2673,Z7673,Z2673,Z2673⟩,Z3775⟩,⟨⟨Z915,(R Z5233 u93 93),Z915,Z915⟩,⟨(R u71 Z2021 71),Z6518,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2878,Z4631⟩⟩,⟨⟨⟨Z164,(R (R Z4845 u12 12) u76 76),Z164,Z164⟩,⟨Z1224,(R Z5470 u91 91),Z1224,Z1224⟩,⟨Z2247,Z6955,Z2247,Z2247⟩,Z3385⟩,⟨⟨Z387,(R Z4954 u91 91),Z387,Z387⟩,⟨(R u98 Z1752 98),Z5677,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2507,(R Z7481 u116 116),Z2507,Z2507⟩,Z3642⟩,⟨⟨(R Z701 u94 94),(R Z5134 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1905,Z5809,Z1905,Z1905⟩,⟨Z2719,(R Z7761 u116 116),Z2719,Z2719⟩,Z3808⟩,⟨⟨Z975,Z5282,Z975,Z975⟩,⟨Z2069,Z6780,Z2069,Z2069⟩,(R (R Z2930 u116 116) u128 128),(R (R Z4748 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4772 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1032,(R (R Z5333 u93 93) u112 112),Z1032,Z1032⟩,⟨(R u121 Z2125 121),Z6818,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3021 57)⟩,⟨⟨Z287,(R (R Z4872 u12 12) u76 76),Z287,Z287⟩,⟨(R Z1336 u94 94),(R Z5501 u91 91),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2295,Z7069,Z2295,Z2295⟩,Z3458⟩,⟨⟨(R Z466 u12 12),(R Z5036 u112 112),(R Z466 u12 12),(R Z466 u12 12)⟩,⟨Z1794,(R Z5710 u112 112),Z1794,Z1794⟩,⟨(R u98 Z2596 98),(R Z7562 u116 116),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3691⟩,⟨⟨(R u65 Z840 65),(R Z5170 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1959,(R Z5847 u112 112),Z1959,Z1959⟩,(R u126 Z2807 126),Z3864⟩⟩,⟨⟨⟨Z35,(R (R Z4794 u12 12) u76 76),Z35,Z35⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5383 u112 112),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u98 Z2177 98),Z6874,(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R u127 (R u95 Z3257 95) 127)⟩,⟨⟨(R u7 Z316 7),(R (R Z4891 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5548 u93 93),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R Z2346 u125 125),Z7283,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3524⟩,⟨⟨(R Z517 u12 12),(R Z5069 u84 84),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1826,Z5755,Z1826,Z1826⟩,⟨Z2658,Z7614,Z2658,Z2658⟩,Z3733⟩,⟨⟨Z885,Z5198,Z885,Z885⟩,⟨(R u7 Z1992 7),Z6238,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2851 u63 63),(R (R (R Z4022 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u7 Z1139 7),(R Z5446 u91 91),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2226,Z6898,Z2226,Z2226⟩,Z3351⟩,⟨⟨(R u7 Z344 7),Z4921,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u65 Z1701 65),(R Z5656 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2438,(R Z7390 u116 116),Z2438,Z2438⟩,Z3572⟩,⟨⟨Z654,(R (R Z5100 u84 84) u91 91),Z654,Z654⟩,⟨Z1862,Z5786,Z1862,Z1862⟩,⟨Z2677,(R Z7683 u116 116),Z2677,Z2677⟩,Z3782⟩,⟨⟨Z938,Z5252,Z938,Z938⟩,⟨Z2041,(R Z6682 u116 116),Z2041,Z2041⟩,(R u64 Z2895 64),Z4699⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z4853 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u57 Z1239 57),(R Z5475 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2254,Z6961,Z2254,Z2254⟩,Z3412⟩,⟨⟨(R u1 Z396 1),(R Z4963 u91 91),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u98 Z1756 98),Z5682,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u121 Z2535 121),Z7491,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3649⟩,⟨⟨(R u7 Z707 7),(R Z5144 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1920 u69 69),(R Z5818 u112 112),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7823,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3823⟩,⟨⟨Z979,Z5290,Z979,Z979⟩,⟨(R Z2078 u112 112),Z6794,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u57 Z2945 57),(R (R (R (R Z4753 u12 12) u76 76) u84 84) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4778 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5355,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z2136,Z6833,Z2136,Z2136⟩,(R u57 Z3034 57)⟩,⟨⟨Z291,(R (R Z4877 u12 12) u76 76),Z291,Z291⟩,⟨Z1349,(R Z5523 u93 93),Z1349,Z1349⟩,⟨(R (R Z2319 u46 46) u61 61),Z7096,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3472⟩,⟨⟨Z483,Z5044,Z483,Z483⟩,⟨Z1803,Z5730,Z1803,Z1803⟩,⟨Z2616,Z7578,Z2616,Z2616⟩,Z3707⟩,⟨⟨(R u65 Z849 65),(R (R Z5175 u84 84) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u98 Z1963 98),Z5855,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u126 Z2815 126),Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4799 u12 12) u76 76) u91 91) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1112,(R Z5398 u112 112),Z1112,Z1112⟩,⟨Z2194,Z6884,Z2194,Z2194⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u71 Z329 71),(R (R Z4896 u12 12) u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5564 u93 93),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R u126 Z2384 126),Z7294,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3534⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u91 91),(R Z5078 u84 84),(R (R (R Z544 u76 76) u79 79) u91 91),(R (R (R Z544 u76 76) u79 79) u91 91)⟩,⟨Z1836,Z5763,Z1836,Z1836⟩,⟨(R (R Z2664 u116 116) u123 123),(R Z7628 u116 116),(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩,Z3739⟩,⟨⟨Z907,(R Z5214 u91 91),Z907,Z907⟩,⟨(R u7 Z1997 7),Z6382,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u127 Z2856 127),(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4824 u12 12) u76 76) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,(R Z5452 u91 91),Z1182,Z1182⟩,⟨(R Z2238 u123 123),Z6919,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3357⟩,⟨⟨(R u71 Z364 71),Z4931,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u98 Z1740 98),Z5666,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R (R Z2449 u79 79) u112 112),(R Z7409 u116 116),(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,Z3589⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5113 u84 84) u93 93),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1893,Z5794,Z1893,Z1893⟩,⟨Z2681,(R Z7725 u116 116),Z2681,Z2681⟩,Z3787⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z5268,(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨Z2052,Z6719,Z2052,Z2052⟩,(R Z2901 u54 54),(R (R Z4735 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4859 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1271 121),(R (R Z5481 u91 91) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2266 u12 12),Z6978,(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3420⟩,⟨⟨(R u65 Z421 65),Z4994,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u98 Z1760 98),(R Z5689 u112 112),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u121 Z2544 121),(R Z7499 u116 116),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3661⟩,⟨⟨(R u7 Z720 7),(R Z5149 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1924,Z5826,Z1924,Z1924⟩,⟨Z2757,(R Z7838 u116 116),Z2757,Z2757⟩,Z3830⟩,⟨⟨Z983,(R Z5295 u112 112),Z983,Z983⟩,⟨(R Z2082 u112 112),Z6801,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u121 Z2951 121),(R (R (R Z4758 u12 12) u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4785 u12 12) u76 76) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z5360,Z1076,Z1076⟩,⟨(R (R Z2160 u34 34) u58 58),Z6842,(R (R Z2160 u34 34) u58 58),(R (R Z2160 u34 34) u58 58)⟩,(R Z3095 u58 58)⟩,⟨⟨(R Z296 u69 69),(R (R Z4881 u12 12) u76 76),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1396,(R Z5527 u93 93),Z1396,Z1396⟩,⟨Z2330,Z7133,Z2330,Z2330⟩,Z3501⟩,⟨⟨(R Z488 u76 76),Z5054,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1814,(R Z5736 u112 112),Z1814,Z1814⟩,⟨Z2625,Z7590,Z2625,Z2625⟩,Z3713⟩,⟨⟨(R u65 Z856 65),(R Z5181 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u98 Z1969 98),Z5866,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2825,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1121,(R (R Z5419 u91 91) u93 93),Z1121,Z1121⟩,⟨Z2207,Z6888,Z2207,Z2207⟩,Z3321⟩,⟨⟨(R u7 Z336 7),(R Z4904 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1659,(R (R Z5569 u93 93) u112 112),Z1659,Z1659⟩,⟨(R Z2396 u112 112),Z7322,(R Z2396 u112 112),(R Z2396 u112 112)⟩,Z3550⟩,⟨⟨Z632,(R (R (R Z5088 u84 84) u91 91) u93 93),Z632,Z632⟩,⟨(R u98 Z1845 98),(R Z5771 u112 112),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2669,Z7639,Z2669,Z2669⟩,Z3754⟩,⟨⟨(R Z911 u84 84),(R Z5220 u91 91),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u71 Z2013 71),Z6410,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2863,Z4535⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4841 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1207 u32 32),(R Z5464 u91 91),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2242,Z6933,Z2242,Z2242⟩,Z3375⟩,⟨⟨(R u71 Z368 71),Z4940,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u98 Z1746 98),(R Z5673 u112 112),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2463,(R Z7442 u116 116),Z2463,Z2463⟩,Z3595⟩,⟨⟨Z683,(R Z5130 u84 84),Z683,Z683⟩,⟨Z1899,(R Z5799 u112 112),Z1899,Z1899⟩,⟨Z2685,(R Z7752 u116 116),Z2685,Z2685⟩,Z3801⟩,⟨⟨Z971,Z5272,Z971,Z971⟩,⟨Z2057,Z6735,Z2057,Z2057⟩,(R (R Z2925 u116 116) u128 128),(R (R (R Z4744 u12 12) u76 76) u112 112)⟩⟩,⟨⟨⟨Z247,(R (R Z4863 u12 12) u76 76),Z247,Z247⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5488 u91 91) u112 112),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2276,Z6996,Z2276,Z2276⟩,Z3427⟩,⟨⟨(R u65 Z428 65),Z5010,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u98 Z1764 98),Z5694,(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R u121 Z2551 121),Z7512,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3671⟩,⟨⟨(R Z782 u32 32),(R Z5154 u84 84),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z5835,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R Z2766 u125 125),(R Z7851 u116 116),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3839⟩,⟨⟨Z987,Z5305,Z987,Z987⟩,⟨(R u57 Z2095 57),Z6807,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2962 121),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31717 ok31717)
